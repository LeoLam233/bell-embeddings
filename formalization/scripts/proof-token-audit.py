#!/usr/bin/env python3
"""Name suspicious tokens outside Lean comments and literal strings.

This lexical preflight is deliberately not a trust gate. The release still
depends on theorem-level transitive axiom checks and complete fresh playback.
"""
from pathlib import Path
import re
import sys

RISK = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|run_tac)\b")

def source_code(s):
    # Preserve newline positions so reported coordinates are original source.
    i, state, depth = 0, "code", 0
    while i < len(s):
        c, nxt = s[i], s[i:i+2]
        if state == "code":
            if nxt == "--":
                state = "line"
            elif nxt == "/-":
                state, depth = "comment", 1
                yield "  "
                i += 2
                continue
            elif c == '"':
                state = "string"
            else:
                yield c
                i += 1
                continue
        elif state == "line" and c == "\n":
            state = "code"
        elif state == "comment" and nxt in ("/-", "-/"):
            depth += 1 if nxt == "/-" else -1
            if not depth:
                state = "code"
            yield "  "
            i += 2
            continue
        elif state == "string":
            if c == "\\" and i + 1 < len(s):
                yield " " + ("\n" if s[i+1] == "\n" else " ")
                i += 2
                continue
            if c == '"':
                state = "code"
        yield "\n" if c == "\n" else " "
        i += 1

found = False
for root in map(Path, sys.argv[1:]):
    if not root.is_dir():
        sys.exit(f"Required source directory not found: {root}")
    for file in sorted(root.rglob("*.lean")):
        for num, line in enumerate("".join(source_code(file.read_text())).splitlines(), 1):
            for match in RISK.finditer(line):
                # Namespaced checkers may mention the standard built-in as a symbol;
                # it still deserves manual review rather than silent exclusion.
                print(f"{file}:{num}:{match.start()+1}: {match.group()}")
                found = True
sys.exit(int(found))
