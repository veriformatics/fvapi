#!/usr/bin/env python3
"""E-A40 C6 birth-aware fresh-live observer (vflab: sudo bpftrace). Allocation = outermost allocator call per
thread (one depth over every probed alloc/free/realloc entry, so an allocator's internal calls count once);
each allocation gets a birth sequence number. Region = outermost active call of a listed function on a thread
(REGIONS lines `name:symbol`, symbols in EXE); entry sequence e_R. fresh_R += size at an allocation inside R;
fresh_R -= size at the free (inside R) of an object born at/after e_R, so frees of pre-entry inputs never count.
realloc: the old block's free + the new block's allocation apply at RETURN; NULL = no change, except a
requested size 0 (glibc frees, returns NULL) = the free. A block resized in place counts its new size fresh
(conservative for a pre-entry block). Requested bytes, not RSS or ownership.
cross = outermost allocations on a thread with no active region while >= 1 region is active anywhere;
overlap = entries of R on a thread while R is active on another, held until R is inactive on every thread, so
every row of an overlapped episode carries it (counters are global: a nonzero value voids the row). Rows:
`R <name> <idx> fresh_ret= fresh_peak= alloc= overlap=` + `FINAL live= peak= alloc= cross=`. One program loads
<= 10 regions on vflab (11 → E2BIG at load: bpftrace exits nonzero). bpftrace stderr passes through to ours.
Windows (C8b; WINDOWS lines `name PARENT START CHECK`, START/CHECK = `call:SYM` (uprobe) | `ret:SYM` (uretprobe),
SYM ≠ PARENT, START ≠ CHECK): W opens at START while PARENT (outermost call on the thread) is active and W is closed,
entry sequence e_W; a START while open counts `restarts` (the window keeps its first opening). On W's thread while
open: live_W += size at an allocation, −= size at the free of an object born at/after e_W; peak_W = max live_W;
alloc_W = Σ sizes; ipeak_W = max live_W since the previous CHECK (or START), its starting value included; an
allocation on another thread counts `x` (voids the row). At each CHECK on W's thread while open:
`C <name> <ep> <k> live= peak= ipeak= alloc= x=` (k = 0, 1, …; non-closing; ipeak restarts from the current live).
At PARENT's outermost exit: `W <name> <ep> checks= live= peak= alloc= restarts= x=` (W closes) | `W <name> <ep>
unopened`; a window still open at END prints `W <name> <ep> open checks= …` (a finding).
SUB cohort (optional 5th WINDOWS field `SUB=s1,s2,…`, exe symbols ≠ PARENT): per-thread depth d (+1 at each SUB
entry, −1 at its return, floor 0); a birth on W's thread while W is open and d > 0 is tagged (per address; every free
and every untagged birth there clears it): sub = live tagged bytes (−= size at the free on W's thread of a tagged birth
born at/after e_W), subp = max sub, suba = Σ tagged sizes, subn = SUB entries on W's thread while W is open. Rows of a
SUB window end ` sub= subp= suba= subn=` (W rows add ` dsub=` = d at close − d at open; ≠ 0 = a finding); a window
without SUB keeps its exact program + rows. A SUB probe on START's or CHECK's symbol + kind joins that block: after
its actions, except at a `ret:` START, where the SUB return runs first (d at open excludes the returning frame);
subn counts the entry that opens W; a CHECK at an entry reports the state before the callee runs.
HIT cohort (optional WINDOWS field `HIT=SYM+OFF,…`, OFF > 0 = a byte offset into exe symbol SYM, decimal | 0x hex;
bpftrace refuses an offset inside an instruction ⇒ no attach, fail closed): hitn = executions of the points on W's
thread while W is open (an opening restarts it at 0); rows of a HIT window end ` hitn=` (after every SUB field). A
loop without calls = no SUB-visible work ⇒ a point on its per-element instruction counts its iterations.

CLI: `fresh-observe.py gen EXE REGIONS [--mode lean|c] [--plant P]` prints the program (rc 2 naming a missing
required allocator symbol or an unknown plant); `fresh-observe.py run EXE REGIONS OUT [--mode M] [--plant P] --
CMD...` runs CMD under it (`bpftrace -c`) and fails closed (rc 3) on a probe-count mismatch, lost/failed/error
text or a frame finding (`findings`). Plants, each must turn `fresh-controls.py` red: birth (frees ignore
births), realloc-entry (old block freed at entry), overlap-reset (each exit clears overlap), map-full
(max_map_keys 4). Library: `generate`, `run`, `attach` / `attach_program` (pid, readiness = the BEGIN line,
which bpftrace 0.25 drains only after its attach loops), `detach`, `rows`, `findings`; `run` + `attach_program`
remove OUT first (`clear`); `windows_of`, `wrows`; `--windows FILE` on gen/run. Window plants (each must turn the
window controls red): window-birth (window frees ignore births), window-restart (a START while open reopens); SUB
plants: sub-free (tagged frees never lower sub), sub-exit (SUB returns never lower d), sub-birth (tagged frees
ignore births); HIT plants: hit-thread (points count on every thread), hit-reset (an opening keeps hitn), hit-entry
(each point probes SYM's entry, its offset dropped)."""

from __future__ import annotations

import re
import subprocess
import sys
import time
from pathlib import Path
from typing import NamedTuple

READY = "fresh-observe: attached"
PLANTS = ("birth", "realloc-entry", "overlap-reset", "map-full", "window-birth", "window-restart", "sub-free",
          "sub-exit", "sub-birth", "hit-thread", "hit-reset", "hit-entry")
REQUIRED = {
    "lean": [("exe", "lean_alloc_small_object_core"), ("exe", "mi_malloc"), ("exe", "mi_free"),
             ("libc", "malloc"), ("libc", "calloc"), ("libc", "realloc"), ("libc", "free")],
    "c": [("libc", "malloc"), ("libc", "calloc"), ("libc", "realloc"), ("libc", "free")],
}
# (binary, symbol, size expression); mimalloc heap entries take the heap first.
ALLOC = [("exe", "lean_alloc_small_object_core", "(int64)(arg0 & 0xffffffff)"),
         ("exe", "mi_malloc", "(int64)arg0"), ("exe", "mi_malloc_small", "(int64)arg0"),
         ("exe", "mi_zalloc", "(int64)arg0"), ("exe", "mi_calloc", "(int64)(arg0 * arg1)"),
         ("exe", "mi_malloc_aligned", "(int64)arg0"), ("exe", "mi_heap_malloc", "(int64)arg1"),
         ("exe", "mi_heap_malloc_small", "(int64)arg1"), ("exe", "mi_heap_zalloc", "(int64)arg1"),
         ("exe", "mi_heap_calloc", "(int64)(arg1 * arg2)"),
         ("libc", "malloc", "(int64)arg0"), ("libc", "calloc", "(int64)(arg0 * arg1)")]
# (binary, symbol, old pointer, size expression)
REALLOC = [("exe", "mi_realloc", "arg0", "(int64)arg1"), ("exe", "mi_heap_realloc", "arg1", "(int64)arg2"),
           ("libc", "realloc", "arg0", "(int64)arg1")]
FREE = [("exe", "mi_free"), ("exe", "mi_free_size"), ("exe", "mi_free_aligned"), ("exe", "mi_free_size_aligned"),
        ("exe", "free_sized"), ("libc", "free"), ("libc", "free_sized")]
FAIL_TEXT = re.compile(r"lost|map full|failed|error", re.IGNORECASE)
# name, PARENT, START, CHECK, SUB symbols[, HIT points]: a 5-tuple (no HIT) keeps its exact program
Window = tuple[str, str, str, str, tuple[str, ...]] | tuple[str, str, str, str, tuple[str, ...], tuple[str, ...]]
HIT_POINT = re.compile(r"^(\S+)\+(0x[0-9a-fA-F]+|[0-9]+)$")


class Check(NamedTuple):
    name: str
    ep: int
    k: int
    live: int
    peak: int
    ipeak: int
    alloc: int
    x: int
    sub: int | None = None
    subp: int | None = None
    suba: int | None = None
    subn: int | None = None
    hitn: int | None = None


class Close(NamedTuple):
    name: str
    ep: int
    checks: int | None  # None = unopened
    live: int
    peak: int
    alloc: int
    restarts: int
    x: int
    is_open: bool  # still open at END
    sub: int | None = None
    subp: int | None = None
    suba: int | None = None
    subn: int | None = None
    dsub: int | None = None
    hitn: int | None = None


def symbols(binary: str) -> set[str]:
    found: set[str] = set()
    for flags in ([], ["-D"]):
        out = subprocess.run(["nm", *flags, binary], capture_output=True, text=True, check=False).stdout
        for line in out.splitlines():
            parts = line.split()
            if len(parts) == 3 and parts[1] in ("T", "W"):
                found.add(parts[2].split("@@")[0])
    return found


def compiled(exe: str, name: str, inside: str = "") -> str:
    """The one function that the compiler made of a Lean name: itself or its specialization (`…___at___…`), of several the one whose own name holds INSIDE."""
    found = [symbol for symbol in symbols(exe) if symbol.split("___at___")[0] == name and inside in symbol and not symbol.endswith("___boxed")]
    if len(found) != 1:
        raise SystemExit(f"fresh-observe: {len(found)} functions {name} in {exe}")
    return found[0]


def libc_of(exe: str) -> str:
    out = subprocess.run(["ldd", exe], capture_output=True, text=True, check=True).stdout
    for line in out.splitlines():
        parts = line.split()
        if parts and parts[0] == "libc.so.6" and len(parts) >= 3:
            return parts[2]
    raise SystemExit(f"fresh-observe: no libc for {exe}")


def regions_of(path: str) -> list[tuple[str, str]]:
    out = []
    for line in Path(path).read_text().splitlines():
        if line.strip():
            name, _, sym = line.strip().partition(":")
            out.append((name, sym))
    return out


def windows_of(path: str) -> list[Window]:
    out: list[Window] = []
    for line in Path(path).read_text().splitlines():
        if line.strip():
            name, parent, start, check, *rest = line.split()
            fields = {f.partition("=")[0]: tuple(f.partition("=")[2].split(",")) for f in rest}
            if len(fields) != len(rest) or not set(fields) <= {"SUB", "HIT"}:
                raise SystemExit(f"fresh-observe: bad window line {line!r}")
            subs = fields.get("SUB", ())
            out.append((name, parent, start, check, subs, fields["HIT"]) if "HIT" in fields
                       else (name, parent, start, check, subs))
    return out


def hit_points(w: Window) -> tuple[str, ...]:
    return w[5] if len(w) == 6 else ()


def generate(exe: str, regions: list[tuple[str, str]], mode: str = "lean", plant: str = "",
             windows: list[Window] | None = None) -> tuple[str, int]:
    """The bpftrace program + its probe count. Raises SystemExit(2) naming a missing required symbol. BEGIN prints
    READY, then `symbols probed=… absent=…` (optional allocator entries: present ones are probed)."""
    if plant and plant not in PLANTS:
        print(f"fresh-observe: unknown plant {plant}", file=sys.stderr)
        raise SystemExit(2)
    libc = libc_of(exe)
    have = {"exe": symbols(exe), "libc": symbols(libc)}
    path = {"exe": exe, "libc": libc}
    missing = [f"{b}:{s}" for b, s in REQUIRED[mode] if s not in have[b]]
    if missing:
        print(f"fresh-observe: missing {' '.join(missing)}", file=sys.stderr)
        raise SystemExit(2)
    exe_syms = have["exe"]
    for name, sym in regions:
        if sym not in exe_syms:
            print(f"fresh-observe: missing region symbol {name}:{sym}", file=sys.stderr)
            raise SystemExit(2)
    wins = windows or []
    for w in wins:
        name, parent, start, check, subs = w[:5]
        ends = [spec.partition(":") for spec in (start, check)]
        if (parent not in exe_syms or start == check or any(k not in ("call", "ret") or s not in exe_syms
                                                            or s == parent for k, _, s in ends)
                or any(s not in exe_syms or s == parent for s in subs) or not all(
                    (m := HIT_POINT.match(h)) and m.group(1) in exe_syms and int(m.group(2), 0) > 0
                    for h in hit_points(w))):
            tail = (f" SUB={','.join(subs)}" if subs else "") + (f" HIT={','.join(hit_points(w))}"
                                                                 if hit_points(w) else "")
            print(f"fresh-observe: bad window {name} {parent} {start} {check}{tail}", file=sys.stderr)
            raise SystemExit(2)
    n = len(regions)
    upd = "".join(
        f" if (@d{i}[tid] > 0) {{ $in = 1; @f{i} = @f{i} + $s; @a{i} = @a{i} + $s;"
        f" if (@f{i} > @p{i}) {{ @p{i} = @f{i}; }} }}" for i in range(1, n + 1))
    birth = "" if plant == "birth" else " && $b >= @e{i}"
    wupd = "".join(
        f" if (@wo{j} == 1) {{ if (@wt{j} == tid) {{ @wf{j} = @wf{j} + $s; @wa{j} = @wa{j} + $s;"
        f" if (@wf{j} > @wp{j}) {{ @wp{j} = @wf{j}; }} if (@wf{j} > @wi{j}) {{ @wi{j} = @wf{j}; }} }}"
        f" else {{ @wx{j} = @wx{j} + 1; }} }}"
        + (f" if (@wo{j} == 1 && @wt{j} == tid && @sd{j}[tid] > 0) {{ @wg{j}[retval] = 1; @ws{j} = @ws{j} + $s;"
           f" @wsa{j} = @wsa{j} + $s; if (@ws{j} > @wsp{j}) {{ @wsp{j} = @ws{j}; }} }}"
           f" else {{ if (@wg{j}[retval] == 1) {{ delete(@wg{j}, retval); }} }}" if w[4] else "")
        for j, w in enumerate(wins, 1))
    wbirth = "" if plant == "window-birth" else " && $b >= @we{j}"
    subfree = "" if plant == "sub-free" else " @ws{j} = @ws{j} - $o;"
    subbirth = "" if plant == "sub-birth" else " && $b >= @we{j}"
    wfrees = "".join(f" if (@wo{j} == 1 && @wt{j} == tid" + wbirth.format(j=j) + f") {{ @wf{j} = @wf{j} - $o; }}"
                     + (f" if (@wg{j}[$p] == 1) {{ if (@wo{j} == 1 && @wt{j} == tid" + subbirth.format(j=j) + ") {"
                        + subfree.format(j=j) + f" }} delete(@wg{j}, $p); }}" if w[4] else "")
                     for j, w in enumerate(wins, 1))
    frees = "".join(
        (f" if (@d{i}[tid] > 0" + birth.format(i=i) + f") {{ @f{i} = @f{i} - $o; }}") for i in range(1, n + 1))
    alloc_ret = ("if (@ad[tid] == 1 && retval != 0) { $s = @q[tid]; @sz[retval] = $s; @born[retval] = @seq;"
                 " @seq = @seq + 1; @live = @live + $s; @tot = @tot + $s; if (@live > @pk) { @pk = @live; }"
                 f" $in = 0;{upd} if ($in == 0 && @active > 0) {{ @cross = @cross + 1; }}{wupd} }}")
    free_body = ("$o = @sz[$p]; if ($o > 0) { $b = @born[$p]; @live = @live - $o;"
                 f"{frees}{wfrees} delete(@sz, $p); delete(@born, $p); }}")
    lines: list[str] = []
    probed: list[str] = []
    absent: list[str] = []
    probes = 1
    for i, (name, sym) in enumerate(regions, 1):
        clear_ov = f"@ov{i} = 0;" if plant == "overlap-reset" else f"if (@act{i} == 0) {{ @ov{i} = 0; }}"
        lines.append(
            f"uprobe:{exe}:{sym} {{ if (@d{i}[tid] == 0) {{ if (@act{i} > 0) {{ @ov{i} = @ov{i} + 1; }}"
            f" else {{ @e{i} = @seq; @f{i} = 0; @p{i} = 0; @a{i} = 0; }} @act{i} = @act{i} + 1;"
            f" @active = @active + 1; }} @d{i}[tid] = @d{i}[tid] + 1; }}")
        lines.append(
            f"uretprobe:{exe}:{sym} {{ if (@d{i}[tid] > 0) {{ @d{i}[tid] = @d{i}[tid] - 1;"
            f" if (@d{i}[tid] == 0) {{ @act{i} = @act{i} - 1; @active = @active - 1;"
            f' printf("R {name} %d fresh_ret=%d fresh_peak=%d alloc=%d overlap=%d\\n",'
            f" @c{i}, @f{i}, @p{i}, @a{i}, @ov{i}); @c{i} = @c{i} + 1; {clear_ov} }} }} }}")
        probes += 2
    for j, w in enumerate(wins, 1):
        name, parent, start, check, subs = w[:5]
        hits = hit_points(w)
        hfmt, harg = (" hitn=%d", f", @wh{j}") if hits else ("", "")
        sfmt = " sub=%d subp=%d suba=%d subn=%d" if subs else ""
        sarg = f", @ws{j}, @wsp{j}, @wsa{j}, @wsn{j}" if subs else ""
        dfmt, darg = (" dsub=%d", f", @sd{j}[tid] - @wso{j}") if subs else ("", "")
        lines.append(f"uprobe:{exe}:{parent} {{ @wd{j}[tid] = @wd{j}[tid] + 1; }}")
        lines.append(
            f"uretprobe:{exe}:{parent} {{ if (@wd{j}[tid] > 0) {{ @wd{j}[tid] = @wd{j}[tid] - 1;"
            f" if (@wd{j}[tid] == 0) {{ if (@wo{j} == 1 && @wt{j} == tid) {{"
            f' printf("W {name} %d checks=%d live=%d peak=%d alloc=%d restarts=%d x=%d{sfmt}{dfmt}{hfmt}\\n",'
            f" @wc{j}, @wn{j}, @wf{j}, @wp{j}, @wa{j}, @wr{j}, @wx{j}{sarg}{darg}{harg}); @wo{j} = 0; }}"
            f' else {{ printf("W {name} %d unopened\\n", @wc{j}); }} @wc{j} = @wc{j} + 1; }} }} }}')
        skind, _, ssym = start.partition(":")
        ckind, _, csym = check.partition(":")
        reopen = (f"@wo{j} = 1; @wt{j} = tid; @we{j} = @seq; @wf{j} = 0; @wp{j} = 0; @wi{j} = 0; @wa{j} = 0;"
                  f" @wn{j} = 0; @wx{j} = 0;"
                  + (f" @ws{j} = 0; @wsp{j} = 0; @wsa{j} = 0; @wsn{j} = 0; @wso{j} = @sd{j}[tid];" if subs else "")
                  + (f" @wh{j} = 0;" if hits and plant != "hit-reset" else ""))
        again = reopen if plant == "window-restart" else f"@wr{j} = @wr{j} + 1;"
        enter = f" @sd{j}[tid] = @sd{j}[tid] + 1; if (@wo{j} == 1 && @wt{j} == tid) {{ @wsn{j} = @wsn{j} + 1; }}"
        leave = "" if plant == "sub-exit" else f" if (@sd{j}[tid] > 0) {{ @sd{j}[tid] = @sd{j}[tid] - 1; }}"
        joined = {(k, s) for k, s in ((skind, ssym), (ckind, csym)) if s in subs}
        tails = {(k, s): (enter if k == "call" else leave) for k, s in joined}
        joint = tails.get((skind, ssym), "")
        head, tail = (joint, "") if skind == "ret" else ("", joint)
        lines.append(f"{'uprobe' if skind == 'call' else 'uretprobe'}:{exe}:{ssym} {{{head} if (@wd{j}[tid] > 0) {{"
                     f" if (@wo{j} == 0) {{ {reopen} @wr{j} = 0; }} else {{ {again} }} }}{tail} }}")
        lines.append(f"{'uprobe' if ckind == 'call' else 'uretprobe'}:{exe}:{csym} {{ if (@wo{j} == 1 && @wt{j} == tid)"
                     f' {{ printf("C {name} %d %d live=%d peak=%d ipeak=%d alloc=%d x=%d{sfmt}{hfmt}\\n", @wc{j},'
                     f" @wn{j}, @wf{j}, @wp{j}, @wi{j}, @wa{j}, @wx{j}{sarg}{harg}); @wn{j} = @wn{j} + 1;"
                     f" @wi{j} = @wf{j}; }}{tails.get((ckind, csym), '')} }}")
        probes += 4
        for sym in subs:
            for kind, body in (("call", enter), ("ret", leave)):
                if (kind, sym) not in joined and body:
                    lines.append(f"{'uprobe' if kind == 'call' else 'uretprobe'}:{exe}:{sym} {{{body} }}")
                    probes += 1
        own = f"@wo{j} == 1" if plant == "hit-thread" else f"@wo{j} == 1 && @wt{j} == tid"
        for point in hits:
            target = point.partition("+")[0] if plant == "hit-entry" else point
            lines.append(f"uprobe:{exe}:{target} {{ if ({own}) {{ @wh{j} = @wh{j} + 1; }} }}")
            probes += 1
    for b, sym, size in ALLOC:
        if sym not in have[b]:
            absent.append(f"{b}:{sym}")
            continue
        probed.append(f"{b}:{sym}")
        lines.append(f"uprobe:{path[b]}:{sym} {{ @ad[tid] = @ad[tid] + 1; if (@ad[tid] == 1) {{ @q[tid] = {size}; }} }}")
        lines.append(f"uretprobe:{path[b]}:{sym} {{ {alloc_ret} @ad[tid] = @ad[tid] - 1; }}")
        probes += 2
    for b, sym, old, size in REALLOC:
        if sym not in have[b]:
            absent.append(f"{b}:{sym}")
            continue
        probed.append(f"{b}:{sym}")
        if plant == "realloc-entry":
            entry = f" if (@ad[tid] == 1) {{ $p = {old}; {free_body} }}"
            ret = ""
        else:
            entry = ""
            ret = (" if (@ad[tid] == 1 && (retval != 0 || @q[tid] == 0)) {"
                   f" $p = @old[tid]; {free_body} }}")
        lines.append(f"uprobe:{path[b]}:{sym} {{ @ad[tid] = @ad[tid] + 1; if (@ad[tid] == 1) {{ @q[tid] = {size};"
                     f" @old[tid] = {old}; }}{entry} }}")
        lines.append(f"uretprobe:{path[b]}:{sym} {{{ret} {alloc_ret} @ad[tid] = @ad[tid] - 1; }}")
        probes += 2
    for b, sym in FREE:
        if sym not in have[b]:
            absent.append(f"{b}:{sym}")
            continue
        probed.append(f"{b}:{sym}")
        lines.append(f"uprobe:{path[b]}:{sym} {{ if (@ad[tid] == 0) {{ $p = arg0; {free_body} }} }}")
        probes += 1
    clears = " ".join(f"clear(@d{i}); clear(@e{i}); clear(@f{i}); clear(@p{i}); clear(@a{i}); clear(@c{i});"
                      f" clear(@ov{i}); clear(@act{i});" for i in range(1, n + 1))
    clears += "".join(f" clear(@wd{j}); clear(@wo{j}); clear(@wt{j}); clear(@we{j}); clear(@wf{j}); clear(@wp{j});"
                      f" clear(@wi{j}); clear(@wa{j}); clear(@wn{j}); clear(@wc{j}); clear(@wr{j}); clear(@wx{j});"
                      + (f" clear(@sd{j}); clear(@wg{j}); clear(@ws{j}); clear(@wsp{j}); clear(@wsa{j});"
                         f" clear(@wsn{j}); clear(@wso{j});" if w[4] else "")
                      + (f" clear(@wh{j});" if hit_points(w) else "")
                      for j, w in enumerate(wins, 1))
    opened = "".join(f' if (@wo{j} == 1) {{ printf("W {w[0]} %d open checks=%d live=%d peak=%d alloc=%d restarts=%d'
                     + (' x=%d sub=%d subp=%d suba=%d subn=%d' if w[4] else ' x=%d')
                     + (' hitn=%d' if hit_points(w) else '') + '\\n", '
                     + f"@wc{j}, @wn{j}, @wf{j}, @wp{j}, @wa{j}, @wr{j}, @wx{j}"
                     + (f", @ws{j}, @wsp{j}, @wsa{j}, @wsn{j}" if w[4] else "")
                     + (f", @wh{j}" if hit_points(w) else "") + "); }"
                     for j, w in enumerate(wins, 1))
    lines.append('END { printf("FINAL live=%d peak=%d alloc=%d cross=%d\\n", @live, @pk, @tot, @cross);'
                 f"{opened} clear(@sz); clear(@born); clear(@q); clear(@old); clear(@ad); clear(@seq); clear(@live);"
                 f" clear(@pk); clear(@tot); clear(@cross); clear(@active); {clears} }}")
    probes += 1
    keys = 4 if plant == "map-full" else 8000000
    head = [f"config = {{ max_map_keys = {keys} }}",
            f'BEGIN {{ @seq = 1; printf("{READY}\\n");'
            f' printf("symbols probed={",".join(probed)} absent={",".join(absent)}\\n"); }}']
    # bpftrace 0.25 cuts what %d, %ld + %lld print to 32 bits; `rows` + `wrows` read the sign back.
    return ("\n".join(head + lines) + "\n").replace("%d", "%llu"), probes


def check_stderr(err: str, probes: int) -> list[str]:
    """Fail-closed findings in bpftrace's stderr: attached count != generated, any lost/failed text."""
    problems = []
    m = re.search(r"Attach(?:ing|ed) (\d+) probes?", err)  # bpftrace 0.25: "Attached N probes"
    if m is None or int(m.group(1)) != probes:
        problems.append(f"attached {m.group(1) if m else 'none'} != generated {probes}")
    problems += list(dict.fromkeys(line for line in err.splitlines()
                                   if FAIL_TEXT.search(line) and "Attach" not in line))
    return problems


def signed(printed: str) -> int:
    """The signed 64-bit number an unsigned print stands for."""
    value = int(printed)
    return value - (value >> 63 << 64)


def rows(text: str) -> tuple[list[tuple[str, int, int, int, int, int]], dict[str, int] | None]:
    out = []
    final = None
    for line in text.splitlines():
        r = re.match(r"R (\S+) (\d+) fresh_ret=(\d+) fresh_peak=(\d+) alloc=(\d+) overlap=(\d+)$", line)
        if r:
            out.append((r.group(1), int(r.group(2)), signed(r.group(3)), signed(r.group(4)), int(r.group(5)),
                        int(r.group(6))))
        f = re.match(r"FINAL live=(\d+) peak=(\d+) alloc=(\d+) cross=(\d+)$", line)
        if f:
            final = {"live": signed(f.group(1)), "peak": int(f.group(2)), "alloc": int(f.group(3)),
                     "cross": int(f.group(4))}
    return out, final


def clear(out: str) -> None:
    """Remove OUT before a launch: a previous run's file (root-owned ⇒ sudo) would end `attach_program`'s
    readiness wait before this bpftrace attaches, and either path would grade its rows as this run's."""
    if subprocess.run(["sudo", "-n", "rm", "-f", "--", out], check=False).returncode or Path(out).exists():
        raise SystemExit(f"fresh-observe: cannot clear {out}")


def _ints(groups: tuple[str | None, ...]) -> list[int | None]:
    return [None if g is None else signed(g) for g in groups]


def wrows(text: str) -> tuple[list[Check], list[Close]]:
    """Window rows: a `Check` per CHECK, a `Close` per close (checks None = unopened); SUB/HIT fields None without."""
    checks: list[Check] = []
    closes: list[Close] = []
    for line in text.splitlines():
        c = re.match(r"C (\S+) (\d+) (\d+) live=(\d+) peak=(\d+) ipeak=(\d+) alloc=(\d+) x=(\d+)"
                     r"(?: sub=(\d+) subp=(\d+) suba=(\d+) subn=(\d+))?(?: hitn=(\d+))?$", line)
        if c:
            v = [signed(g) for g in c.groups()[1:8]]
            checks.append(Check(c.group(1), v[0], v[1], v[2], v[3], v[4], v[5], v[6], *_ints(c.groups()[8:])))
        w = re.match(r"W (\S+) (\d+) (open )?checks=(\d+) live=(\d+) peak=(\d+) alloc=(\d+) restarts=(\d+)"
                     r" x=(\d+)(?: sub=(\d+) subp=(\d+) suba=(\d+) subn=(\d+))?(?: dsub=(\d+))?"
                     r"(?: hitn=(\d+))?$", line)
        if w:
            v = [signed(g) for g in w.groups()[3:9]]
            closes.append(Close(w.group(1), int(w.group(2)), v[0], v[1], v[2], v[3], v[4], v[5], bool(w.group(3)),
                                *_ints(w.groups()[9:])))
        u = re.match(r"W (\S+) (\d+) unopened$", line)
        if u:
            closes.append(Close(u.group(1), int(u.group(2)), None, 0, 0, 0, 0, 0, False))
    return checks, closes


def run(exe: str, regions: list[tuple[str, str]], out: str, cmd: list[str], mode: str = "lean",
        plant: str = "", windows: list[Window] | None = None) -> tuple[str, list[str]]:
    """CMD under the observer; (bpftrace output text, fail-closed problems)."""
    program, probes = generate(exe, regions, mode, plant, windows)
    script = Path(out).with_suffix(".bt")
    script.write_text(program)
    clear(out)
    done = subprocess.run(["sudo", "-n", "bpftrace", "-o", out, "-c", " ".join(cmd), str(script)],
                          capture_output=True, text=True, check=False)
    sys.stderr.write(done.stderr)
    text = Path(out).read_text() if Path(out).exists() else ""
    problems = check_stderr(done.stderr, probes)
    if done.returncode != 0:
        problems.append(f"bpftrace rc {done.returncode}")
    return text, problems


def attach(pid: int, exe: str, regions: list[tuple[str, str]], out: str, mode: str = "lean",
           plant: str = "", windows: list[Window] | None = None) -> tuple[subprocess.Popen[str], int]:
    """The observer on a running pid (`attach_program`) + its probe count."""
    program, probes = generate(exe, regions, mode, plant, windows)
    return attach_program(pid, program, out), probes


def attach_program(pid: int, program: str, out: str) -> subprocess.Popen[str]:
    """bpftrace PROGRAM on a running pid; returns once its BEGIN line (READY) is in OUT (<= 180 s: a loaded machine took more than 60)."""
    script = Path(out).with_suffix(".bt")
    script.write_text(program)
    clear(out)
    proc = subprocess.Popen(["sudo", "-n", "bpftrace", "-p", str(pid), "-o", out, str(script)],
                            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    deadline = time.monotonic() + 180.0
    while time.monotonic() < deadline:
        if Path(out).exists() and READY in Path(out).read_text():
            return proc
        if proc.poll() is not None:
            break
        time.sleep(0.2)
    if proc.poll() is None:
        subprocess.run(["sudo", "-n", "kill", "-INT", str(proc.pid)], check=False)
    _, err = proc.communicate(timeout=120)
    sys.stderr.write(err or "")  # e.g. a load error (E2BIG past the region limit)
    raise SystemExit(f"fresh-observe: not attached within 180 s (rc {proc.returncode})")


def detach(proc: subprocess.Popen[str], out: str, probes: int) -> tuple[str, list[str]]:
    """SIGINT to an attached bpftrace (prints END); (output text, stderr problems). END on a busy machine took over 120 s."""
    subprocess.run(["sudo", "-n", "kill", "-INT", str(proc.pid)], check=False)
    _, err = proc.communicate(timeout=1800)
    sys.stderr.write(err or "")
    text = Path(out).read_text() if Path(out).exists() else ""
    return text, check_stderr(err or "", probes)


def findings(text: str) -> list[str]:
    """Frame verdict (C6 criterion: never relaxed): a missing FINAL row, FINAL cross != 0, any row with
    overlap != 0, any window row with x != 0, a window open at END, a SUB window closing with dsub != 0."""
    found, final = rows(text)
    bad = [f"overlap R {r[0]}#{r[1]}={r[5]}" for r in found if r[5]]
    checks, closes = wrows(text)
    bad += [f"x C {c[0]}#{c[1]}.{c[2]}={c[7]}" for c in checks if c[7]]
    bad += [f"x W {w[0]}#{w[1]}={w[7]}" for w in closes if w[7]]
    bad += [f"open W {w[0]}#{w[1]}" for w in closes if w[8]]
    bad += [f"sub-unbalanced W {w.name}#{w.ep}={w.dsub}" for w in closes if w.dsub]
    if final is None:
        bad.append("no FINAL row")
    elif final["cross"]:
        bad.append(f"cross={final['cross']}")
    return bad


def main(argv: list[str]) -> int:
    mode = "lean"
    plant = ""
    args = list(argv)
    cmd: list[str] = []
    if "--" in args:
        cut = args.index("--")
        args, cmd = args[:cut], args[cut + 1:]
    if "--mode" in args:
        k = args.index("--mode")
        mode = args[k + 1]
        del args[k:k + 2]
    if "--plant" in args:
        k = args.index("--plant")
        plant = args[k + 1]
        del args[k:k + 2]
    windows = None
    if "--windows" in args:
        k = args.index("--windows")
        windows = windows_of(args[k + 1])
        del args[k:k + 2]
    if args[:1] == ["gen"] and len(args) == 3:
        program, _ = generate(args[1], regions_of(args[2]), mode, plant, windows)
        sys.stdout.write(program)
        return 0
    if args[:1] == ["run"] and len(args) == 4 and cmd:
        text, problems = run(args[1], regions_of(args[2]), args[3], cmd, mode, plant, windows)
        problems += findings(text)
        sys.stdout.write(text)
        for p in problems:
            print(f"fresh-observe: FAIL {p}")
        return 3 if problems else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
