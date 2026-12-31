#!/usr/bin/env python3
"""Build proof.html from template.html, pulling Lean snippets from the source.

A placeholder {{lean:A-B}} is replaced by lines A..B (1-based, inclusive) of
MobilityMatters/Theorems/RendezvousSSync.lean, and {{sched:A-B}} by lines of
MobilityMatters/Common/Schedule.lean, HTML-escaped, so the page always shows the
code that Lean checked.  Run:  python3 Lean/site/build.py
"""
import html
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(os.path.dirname(HERE), "MobilityMatters", "Theorems", "RendezvousSSync.lean")
SCHED = os.path.join(os.path.dirname(HERE), "MobilityMatters", "Common", "Schedule.lean")


def main():
    files = {
        "lean": open(SRC, encoding="utf-8").read().split("\n"),
        "sched": open(SCHED, encoding="utf-8").read().split("\n"),
    }
    tpl = open(os.path.join(HERE, "template.html"), encoding="utf-8").read()

    def snippet(m):
        lines = files[m.group(1)]
        a, b = int(m.group(2)), int(m.group(3))
        return html.escape("\n".join(lines[a - 1:b]), quote=False)

    out = re.sub(r"\{\{(lean|sched):(\d+)-(\d+)\}\}", snippet, tpl)
    assert "{{" not in out, "unreplaced placeholder"
    with open(os.path.join(HERE, "proof.html"), "w", encoding="utf-8") as f:
        f.write(out)
    print("wrote", os.path.join(HERE, "proof.html"))


if __name__ == "__main__":
    main()
