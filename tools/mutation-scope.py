#!/usr/bin/env python3
"""P7b G1: an independent lexical declaration inventory of every production source vs the pinned
parser's listing.

Nested comments, strings and quoted names are opaque. Every source def/abbrev/instance must
have one command-level parser declaration; a wrapper cannot silently erase it. `sites` = its mutation
sites: 0 needs a ruling that names the check covering it (never kill credit), None = Prop-valued, no
code to change.
"""

from collections import Counter
import hashlib
import os
from pathlib import Path
import re

KINDS = ("def", "abbrev", "instance")


def tokens(data):
    text = data.decode("utf-8")
    i, byte = 0, 0
    while i < len(text):
        start = i
        if text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < len(text) and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            if depth:
                raise ValueError("unterminated comment")
        elif text[i] in ('"', '«'):
            stop = '"' if text[i] == '"' else '»'
            i += 1
            while i < len(text):
                if stop == '"' and text[i] == "\\":
                    i += 2
                elif text[i] == stop:
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise ValueError("unterminated string/quoted name")
        elif text[i] == "'" and (character := re.match(r"'(?:\\.|[^'\n])'", text[i:])):
            i += len(character[0])
        elif text[i].isalpha() or text[i] == "_":
            i += 1
            while i < len(text) and (text[i].isalnum() or text[i] in "_'."):
                i += 1
            yield text[start:i], byte
        else:
            i += 1
        byte += len(text[start:i].encode("utf-8"))


def source_files(root: Path, groups: dict[str, list[str]], ungraded: dict[str, str]) -> dict[str, str]:
    """Every grouped production source with its group. Production = every Lean source outside the
    `ungraded` trees (prefix → why no mutant of it is graded): a new tree that defines something is
    refused until it has a group."""
    sources = set()
    for directory, subdirectories, names in os.walk(root):
        subdirectories[:] = [name for name in subdirectories if not name.startswith(".")]
        sources |= {(Path(directory) / name).relative_to(root).as_posix() for name in names if name.endswith(".lean")}
    outside = [prefix for prefix in ungraded if not any(s == prefix or s.startswith(prefix + "/") for s in sources)]
    if outside or not all(reason.strip() for reason in ungraded.values()):
        raise ValueError(f"ungraded tree without a source or a reason: {outside}")
    production = {s for s in sources if not any(s == prefix or s.startswith(prefix + "/") for prefix in ungraded)}
    files: dict[str, str] = {}
    for group, members in groups.items():
        for value in members:
            found = {s for s in production if s == value or s.startswith(value + "/")}
            if not found:
                raise ValueError(f"no production source: {value}")
            if found & set(files):
                raise ValueError(f"target groups overlap: {sorted(found & set(files))}")
            files.update(dict.fromkeys(found, group))
    for relative in sorted(production - set(files)):
        if any(token in KINDS for token, _ in tokens((root / relative).read_bytes())):
            raise ValueError(f"production declarations omitted: {relative}")
    return dict(sorted(files.items()))


def inventory(root: Path, listings: dict[str, dict]) -> list[dict]:
    result = []
    for relative, listing in sorted(listings.items()):
        data = (root / relative).read_bytes()
        source = [(kind, offset) for kind, offset in tokens(data) if kind in KINDS]
        declared = [d for d in listing["decls"] if d["kind"] in KINDS]
        expected = Counter(kind for kind, _ in source)
        observed = Counter(d["kind"] for d in declared)
        if observed != expected:
            raise ValueError(f"{relative}: declaration inventory mismatch (wrapped command?): "
                             f"source={dict(expected)}, parser={dict(observed)}")
        for kind, offset in source:
            hits = [c for c in listing["commands"] if c["start"] <= offset < c["stop"] and
                    c["kind"] == kind and c["names"]]
            if len(hits) != 1:
                raise ValueError(f"{relative}: wrapped command at byte {offset}: {kind}")
        for declaration in declared:
            commands = [c for c in listing["commands"] if declaration["name"] in c["names"]]
            if len(commands) != 1:
                raise ValueError(f"{relative}: declaration command is not unique")
            command = commands[0]
            digest = hashlib.sha256(data[command["start"]:command["stop"]]).hexdigest()
            result.append({"id": f"{relative}:{declaration['name']}", "sites": declaration["sites"],
                           "declaration_sha256": digest})
    return result
