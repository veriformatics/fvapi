"""A1–A3 command publication. Determine strace ordinals with a healthy twin, per thread."""
from __future__ import annotations

import re
import signal
import stat
import subprocess
import time
from collections.abc import Iterator
from dataclasses import dataclass
from functools import partial
from pathlib import Path

from TestsU3B import oracle as wire
from TestsU7.live import ENV, ME, TOKEN, Case, Run, launch
from TestsU7.machine import check, same
from TestsU7.reference import KEY, J, keyfile, read_key


def call(r: Run, init: bool, *, structured: bool = True, output: Path | None = None,
         prefix: tuple[str, ...] = ()) -> subprocess.CompletedProcess[bytes]:
    op = ['init'] if init else ['key', 'replace']
    cmd = [str(r.exe), *(['--json'] if structured else []), 'admin', *op, '--state', str(r.state)]
    if output is not None:
        cmd.extend(['--output', str(output)])
    return subprocess.run([*prefix, *cmd], env=ENV, capture_output=True, timeout=18)


def result(p: subprocess.CompletedProcess[bytes], rc: int) -> J:
    same(p.returncode, rc, 'A3 exit')
    check(p.stdout.count(b'\n') == 1 and p.stdout.endswith(b'\n'), 'CLI one JSON line')
    j = wire.decode(p.stdout)
    check(isinstance(j, dict), 'CLI JSON object')
    if rc:
        same(j.get('error'), 'usage' if rc == 2 else 'internal', 'A3 command error')
        check(isinstance(j.get('detail'), str) and bool(j['detail']), 'A3 diagnostic missing')
    return j


def mode(p: Path, expected: int) -> None:
    same(stat.S_IMODE(p.stat().st_mode), expected, 'A2/A3 mode ' + p.name)


def told(r: Run, raw: bytes) -> J:
    check(raw.endswith(b'\n') and len(raw) == 84 and KEY.fullmatch(raw[:-1]), 'A1 exactly one key line')
    stored = r.keys.read_bytes()
    j = read_key(stored)
    assert j, 'A2 canonical key file'
    mode(r.keys, 0o600)
    check(stored == keyfile(raw[:-1], j['caller_id'], j['store_id'], j['created_ms']), 'A2 wrong active digest or id')
    return j


def success(r: Run) -> None:
    start = time.time_ns() // 1000000
    old: J = {}
    ids = set()
    for i in range(5):
        file = r.home / str(i) if i in (1, 2) else None
        structured = i in (2, 3)
        p = call(r, i == 0, structured=structured, output=file)
        same(p.returncode, 0, 'A3 success')
        j = result(p, 0) if structured else {}
        if file:
            mode(file, 0o600)
            raw = file.read_bytes()
            check(raw[:-1] not in p.stdout, 'A3 also told stdout')
        else:
            raw = (j['key'] + '\n').encode() if structured else p.stdout
        active = told(r, raw)
        check(raw[:-1] not in p.stderr, 'A3 also told stderr')
        if structured:
            same(set(j), {'id'} if file else {'id', 'key'}, 'A3 success members')
            same(active['id'], j['id'], 'A3 reported current id')
        if i == 0:
            mode(r.state, 0o700)
            check((r.state / active['store_id'] / 'CURRENT').is_file(), 'A3 published keys before store')
            old = active
        check(start <= active['created_ms'] <= time.time_ns() // 1000000, 'A2 creation time')
        check(active['id'] not in ids, 'A3 reused id')
        ids.add(active['id'])
        for k in ('caller_id', 'store_id'):
            same(active[k], old[k], 'A3 identity changed')
        same({f.name for f in r.state.iterdir()}, {'keys.json', old['store_id']}, 'A3 leaked temporary')


def refused(r: Run) -> None:
    active = r.init()
    old = r.keys.read_bytes()
    out = r.home / 'out'
    result(call(r, True, output=out), 5)
    check(not out.exists() and r.keys.read_bytes() == old, 'init over an existing state')
    r.keys.unlink()
    no_key = result(call(r, True, output=out), 5)
    check('key' in no_key['detail'] and 'store' in no_key['detail'], 'no recovery instruction for missing keys')
    check(not out.exists() and not r.keys.exists(), 'init over CURRENT without a key')
    same([p.name for p in r.state.iterdir()], [active['store_id']], 'A3 lost store')
    result(call(r, False, output=out), 5)
    check(not out.exists(), 'output after refusing missing keys')
    r.keys.write_bytes(old)
    r.keys.chmod(0o600)
    (r.state / active['store_id']).rename(r.home / 'aside')
    j = result(call(r, False), 0)
    same(told(r, (j['key'] + '\n').encode())['caller_id'], active['caller_id'], 'replace needs keys alone')


def unusable(r: Run) -> None:
    dest = r.home / 'exists'
    dest.write_bytes(b'kept')
    for init in (True, False):
        if not init:
            r.init()
        old = r.keys.read_bytes() if r.keys.exists() else None
        for path in (dest, r.home, r.home / 'no-parent' / 'out'):
            j = result(call(r, init, output=path), 2)
            same(set(j), {'error', 'detail'}, 'A3 unusable output members')
            same(dest.read_bytes(), b'kept', 'A3 overwritten output')
            check((not r.state.exists()) if init else r.keys.read_bytes() == old, 'A3 output must come first')


def failed_stdout(r: Run) -> None:
    for init in (True, False):
        command = ['admin', 'init'] if init else ['--json', 'admin', 'key', 'replace']
        with open('/dev/full', 'wb') as full:
            p = subprocess.run([r.exe, *command, '--state', r.state], env=ENV, stdout=full,
                               stderr=subprocess.PIPE, timeout=12)
        same(p.returncode, 5, 'A3 unavailable stdout')
        check(b'replace' in p.stderr and not re.search(rb'fvapi_[0-9a-f]{12}_[0-9a-f]{64}', p.stderr),
              'A3 diagnostic: recovery but no key')
        j = read_key(r.keys.read_bytes())
        assert j, 'A3 no recoverable state'
        recovery = result(call(r, False), 0)
        check(told(r, (recovery['key'] + '\n').encode())['id'] != j['id'], 'A3 recovery reused id')


def usage(r: Run) -> None:
    state = ['--state', str(r.state)]
    for args in [['serve', *state], ['--json', 'admin', 'init', *state], ['admin', 'init'],
                 ['admin', 'key', 'replace', '--state'], ['admin', 'init', *state, *state],
                 ['admin', 'init', *state, '--output'], ['admin', 'key', 'replace', *state, '--bad']]:
        p = subprocess.run([r.exe, '--json', *args], env=ENV, capture_output=True, timeout=5)
        same(set(result(p, 2)), {'error', 'detail'}, 'CLI usage')
        check(not r.state.exists(), 'malformed command made a state')


def rotation(r: Run) -> None:
    with launch(r) as srv, srv.connect() as c:
        before = c.ask()
        new = result(call(r, False), 0)
        c.ask(ME, 401, 'unauthorized', key=TOKEN)
        same(c.ask(key=new['key'].encode()), before, 'A4 rotation on live connection')


@dataclass(frozen=True)
class Site:
    call: str
    n: int
    row: str
    fd: str = ''
    name: str = ''


def classified(path: Path) -> Iterator[Site]:
    counts: dict[tuple[str, str], int] = {}
    pending: dict[str, str] = {}
    for line in path.read_text().splitlines():
        if line.endswith('<unfinished ...>'):
            pending[line.split()[0]] = line.removesuffix('<unfinished ...>')
            continue
        resumed = re.match(r'(\d+)\s+<\.\.\. \w+ resumed>(.*)', line)
        if resumed and resumed[1] in pending:
            line = pending.pop(resumed[1]) + resumed[2]
        m = re.match(r'(\d+)\s+(\w+)\(', line)
        if m:
            key = (m[1], m[2])
            counts[key] = counts.get(key, 0) + 1
            yield Site(m[2], counts[key], line)


TRACE = 'mkdirat,openat,getrandom,write,fsync,renameat,renameat2,close'


def watched(r: Run, init: bool, site: Site | None = None, kill: bool = False) -> subprocess.CompletedProcess[bytes]:
    # -s 0 + raw getrandom: no secret bytes reach a log even for the successful twin.
    args = ['strace', '-qq', '-f', '-s', '0', '-yy', '-o', str(r.home / 'calls'), '-e', 'trace=' + TRACE,
            '-e', 'raw=getrandom']
    if site:
        end = ':signal=SIGKILL' if kill else ''
        if site.name:
            args += ['-P', site.name]
        if site.fd:
            args += ['--trace-fds=' + site.fd]
        repeat = '+' if site.call == 'getrandom' else ''
        args += ['-e', f'inject={site.call}:error=EIO{end}:when={site.n}{repeat}']
    return call(r, init, output=r.home / 'out', prefix=tuple(args))


def choose(r: Run, label: str) -> Site:
    sites = list(classified(r.home / 'calls'))
    state, out = str(r.state), str(r.home / 'out')
    if label in ('store-sync', 'store-close'):
        call_name = 'fsync' if label == 'store-sync' else 'close'
        return next(s for s in sites if s.call == call_name and '/LOCK>' in s.row)
    owner = next(s.row.split()[0] for s in sites if s.call == 'openat' and out in s.row)
    sites = [s for s in sites if s.row.split()[0] == owner]
    publication = next(i for i, s in enumerate(sites) if s.call.startswith('rename') and '"keys.json"' in s.row)
    for i, s in enumerate(sites):
        if label == 'reserve' and s.call == 'openat' and out in s.row:
            return s
        if label == 'mkdir' and s.call == 'mkdirat' and '"state"' in s.row:
            return s
        if label == 'store' and s.call == 'mkdirat' and f'<{state}>' in s.row:
            return s
        if label == 'entropy' and s.call == 'getrandom' and ', 0x20, 0)' in s.row:
            return s
        if label == 'read' and s.call == 'openat' and '"keys.json"' in s.row:
            return s
        if label == 'publish' and i == publication:
            return s
        if label == 'dir-sync' and i > publication and s.call == 'fsync' and f'<{state}>' in s.row:
            return s
        if label == 'dir-open' and i > publication and s.call == 'openat' and f'"{state}"' in s.row:
            return s
        if state + '/keys.json.' in s.row and label == 'temp-' + s.call:
            return s
        if out in s.row and label == 'tell-' + s.call:
            return s
    raise AssertionError('A3 no calibration for ' + label)


def fault(init: bool, label: str, kill: bool, r: Run) -> None:
    twin = Run(r.exe, r.home / 'twin')
    twin.home.mkdir()
    if not init:
        twin.init()
        r.init()
    result(watched(twin, init), 0)
    site = choose(twin, label)
    if label.startswith('tell-') or label == 'reserve':
        site = Site(site.call, 1, site.row, name=str(r.home / 'out'))
    elif label == 'read':
        site = Site(site.call, 1, site.row, name='keys.json')
    elif label == 'dir-sync':
        # The number of this descriptor varies: the store owner closes its
        # descriptors concurrently. Count barriers on this exact directory.
        ordinal = sum(x.row.split()[0] == site.row.split()[0] and x.n <= site.n and x.call == site.call
                      and f'<{twin.state}>' in x.row for x in classified(twin.home / 'calls'))
        site = Site(site.call, ordinal, site.row, name=str(r.state))
    elif site.call in ('close', 'write'):
        # Scope descriptor faults: earlier close/write calls on the runtime's
        # own descriptors are not steps of publication. strace counts per fd
        # filter, per thread, and separately by syscall.
        reserve = choose(twin, 'reserve')
        m = re.search(r'= (\d+)<', reserve.row)
        assert m
        # The temporary file takes the next or the next-but-one descriptor
        # as the engine finishes closing. A broader filter would also hit
        # the owner's sixth close (LOCK) at the publisher's sixth close.
        fds = [str(int(m[1]) + n) for n in (1, 2)]
        if label == 'store-close':
            fds = [site.row.partition('(')[2].partition('<')[0]]
        ordinal = sum(x.row.split()[0] == site.row.split()[0] and x.n <= site.n and x.call == site.call
                      and x.row.partition('(')[2].partition('<')[0] in fds for x in classified(twin.home / 'calls'))
        site = Site(site.call, ordinal, site.row, ','.join(fds))
    prior = r.keys.read_bytes() if r.keys.exists() else None
    p = watched(r, init, site, kill)
    expected_change = label.startswith(('dir-', 'tell-'))
    out = r.home / 'out'
    rows = list(classified(r.home / 'calls'))
    marker = {'reserve': str(out), 'mkdir': '"state"', 'store': f'<{r.state}>', 'entropy': ', 0x20, 0)',
              'read': '"keys.json"', 'publish': '"keys.json"', 'dir-open': f'"{r.state}"',
              'dir-sync': f'<{r.state}>'}.get(label, str(out) if label.startswith('tell-') else str(r.keys) + '.')
    if label in ('store-sync', 'store-close'):
        marker = '/LOCK>'
    check(any(s.call == site.call and s.n == site.n and marker in s.row and (kill or 'INJECTED' in s.row)
              for s in rows),
          f'fault not reached: {label} {site.call}#{site.n}')
    if kill:
        same(p.returncode, -signal.SIGKILL, 'A3 forced end')
        same(r.keys.exists() and r.keys.read_bytes() != prior, expected_change, 'A3 visible after kill')
        if label == 'store-sync':
            old = list(r.state.iterdir())
            check(old and not any((d / 'CURRENT').exists() for d in old), 'interruption after CURRENT')
            recovery = result(call(r, True), 0)
            active = told(r, (recovery['key'] + '\n').encode())
            check(r.state / active['store_id'] not in old, 'init took over a partial store')
            return
        if init and not expected_change:
            check(any((d / 'CURRENT').exists() for d in r.state.iterdir()), 'kill before publication: no complete store')
            result(call(r, True), 5)
            check(not r.keys.exists(), 'init replaced whole store after interrupted publication')
            return
    else:
        j = result(p, 2 if label == 'reserve' else 5)
        if expected_change:
            active = read_key(r.keys.read_bytes())
            assert active, 'A2 published invalid key file'
            same(j.get('id'), active['id'], 'A3 failure missing active id')
            same(set(j), {'error', 'detail', 'id'}, 'A3 failure with output')
            check(prior != r.keys.read_bytes(), 'A3 changed not published')
            if label.startswith('dir-'):
                told(r, out.read_bytes())
                check('power' in j['detail'].lower(), 'no durability warning')
            else:
                check('replace' in j['detail'], 'no way out of failed telling')
        else:
            same(set(j), {'error', 'detail'}, 'unchanged failure members')
            check(not out.exists(), 'A3 output reservation leaked')
            check(not r.keys.exists() if init else r.keys.read_bytes() == prior, 'A3 active keys changed')
            if r.state.is_dir():
                expected = set() if init else {'keys.json', wire.decode(prior or b'')['store_id']}
                same({d.name for d in r.state.iterdir()}, expected, 'A3 temporary or orphan store after refusal')
    # Replace also exercises recovery after a key the command never told.
    next_key = result(call(r, init and not expected_change), 0)
    told(r, (next_key['key'] + '\n').encode())


def cases() -> Iterator[Case]:
    yield Case('admin.success', 'A1–A3', 'canonical file, mode, identity and key destination', success)
    yield Case('admin.refused', 'A3', 'CURRENT or keys already present; replacement with keys alone', refused)
    yield Case('admin.output', 'A3', 'output unavailable but publication started', unusable)
    yield Case('admin.stdout', 'A3/CLI', 'stdout failure before telling a published key', failed_stdout)
    yield Case('admin.usage', 'A3/CLI', 'invalid admin and JSON command lines', usage)
    yield Case('admin.live', 'A3/A4', 'rotated key cached by a standing connection', rotation)
    for init in (True, False):
        name = 'init' if init else 'replace'
        for label in ['reserve', 'entropy', *(['mkdir', 'store', 'store-sync', 'store-close'] if init else ['read']),
                      'temp-openat', 'temp-write', 'temp-fsync', 'temp-close', 'publish',
                      'dir-open', 'dir-sync', 'tell-write', 'tell-fsync', 'tell-close']:
            yield Case(f'admin.{name}-{label}', 'A3', 'EIO during ' + label + ': exit, telling, disk, next command',
                       partial(fault, init, label, False))
        for label in ('publish', 'dir-sync', *(['store-sync'] if init else [])):
            yield Case(f'admin.{name}-kill-{label}', 'A3', 'kill before ' + label + ' then recovery',
                       partial(fault, init, label, True))
