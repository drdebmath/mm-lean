"""The Lean sources of the ring proof by hand (`RingObliviousHand.lean`, `RingOblivious.lean` and
its `Core.lean`), and the lookup of their declarations.

Moved out of `build_hand_lean.py` on 24 Nov 2026 (`build_crash_lean.py` uses `model_source`).
"""
import os
import re

from sitelib import LEAN

HAND = "MobilityMatters/Theorems/RingObliviousHand.lean"
MODEL = "MobilityMatters/Theorems/RingOblivious.lean"
CORE = "MobilityMatters/Theorems/RingOblivious/Core.lean"
SRC = {f: open(os.path.join(LEAN, f), encoding="utf-8").read().split("\n") for f in (HAND, MODEL, CORE)}


def decl(name, f=HAND):
    """The declaration `name` of file `f`, with its docstring: (line, code)."""
    lines = SRC[f]
    pat = re.compile(r"^(?:def|theorem|lemma|abbrev|structure|inductive|macro|syntax)\s+\"?"
                     + re.escape(name) + r"(?=[\s:(\[{\"]|$)")
    for i, line in enumerate(lines):
        if pat.match(line):
            start = i
            if i > 0 and lines[i - 1].rstrip().endswith("-/"):
                start = i - 1
                while not lines[start].lstrip().startswith("/--"):
                    start -= 1
            end = i
            while end + 1 < len(lines) and lines[end + 1].strip():
                end += 1
            return start + 1, "\n".join(lines[start:end + 1])
    raise KeyError(name)


def model_source(name):
    """Locate a shared declaration, rejecting missing or duplicate definitions."""
    pat = re.compile(r"^(?:def|theorem|lemma|abbrev|structure|inductive|macro|syntax)\s+\"?"
                     + re.escape(name) + r"(?=[\s:(\[{\"]|$)")
    matches = [path for path in (CORE, MODEL) for line in SRC[path] if pat.match(line)]
    if len(matches) != 1:
        raise ValueError(f"expected one definition of {name}, found {matches}")
    return matches[0]
