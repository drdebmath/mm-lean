#!/usr/bin/env python3
"""Move the assumption checks out of the engines and the `Goal.lean` files (12 Nov 2026).

The engines (`MobilityMatters/Assemble/*.lean`) and the families' `Goal.lean` files carried
theorems such as `axesToAssumptions … = Claims.dispersion.assumptions_base := by decide`, so they
imported the claims of the families they check, and a change of one family's statements rebuilt
every file under the engine.  This script moves every such theorem — verbatim, in the same
namespace, so its full name and its statement do not change — to the file
`MobilityMatters/Survey/<Family>/AssumptionChecks.lean` of the family whose claims it names, and
drops the claims imports from the source file.

A *check* is a top-level `theorem`/`lemma` whose code (comments and docstrings left out) names
`Claims.<family>.…`; a theorem that uses a moved theorem moves too, and so does its `#print
axioms`.  The script stops if a declaration that is not a theorem names the claims.

Usage: move_checks.py [--dry-run]
Prints the moved theorems as `<source> -> <target>: <full name>`.
"""
import argparse
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import coupling_report as cr  # noqa: E402
import thin_imports as ti  # noqa: E402

START = re.compile(r"^(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|"
                   r"@\[|noncomputable|private|protected|open|namespace|end|section|variable|"
                   r"set_option|attribute|#print|#check|/--|/-!|--|universe|notation|macro|"
                   r"syntax|local|scoped|mutual|omit|include|import)\b|^(?:@\[|/--|/-!|#)")


def blocks(text):
    """Top-level blocks: (kind, lines).  A docstring is kept with the declaration after it."""
    lines = text.split("\n")
    out, cur, in_doc, doc_open = [], [], False, False
    for line in lines:
        if in_doc:
            cur.append(line)
            if "-/" in line:
                in_doc = False
            continue
        starts = bool(START.match(line))
        if starts and not (doc_open and not line.startswith(("/--", "/-!", "--"))):
            if cur:
                out.append(cur)
            cur = [line]
        elif starts and doc_open:
            cur.append(line)  # the declaration under its docstring
        else:
            cur.append(line)
        doc_open = False
        if line.startswith(("/--", "/-!")) or (line.startswith("/-") and not line.startswith("/--")):
            if "-/" not in line[2:]:
                in_doc = True
            if line.startswith("/--"):
                doc_open = True
        if in_doc is False and cur and cur[0].startswith("/--") and line.rstrip().endswith("-/"):
            doc_open = True
    if cur:
        out.append(cur)
    return out


def head_of(block):
    """The first line of code of a block (after its docstring)."""
    in_doc = False
    for l in block:
        if in_doc:
            if "-/" in l:
                in_doc = False
            continue
        if l.startswith("/-"):
            in_doc = "-/" not in l[2:]
            continue
        if l.strip():
            return l
    return ""


def decl_name(block):
    m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                 r"(theorem|lemma|def|abbrev|instance|example|structure|inductive)\s*([^\s:({\[]*)",
                 head_of(block))
    return (m.group(1), m.group(2)) if m else (None, None)


def plan():
    imports = cr.graph()
    sources = sorted(m for m in imports
                     if (m.startswith("MobilityMatters.Assemble.") or m.endswith(".Goal"))
                     and any(d.startswith("MobilityMatters.Formalization.Claims.") for d in imports[m]))
    moves = {}   # target family dir -> list of (source module, ns stack, opens, variables, block)
    report = []
    edits = {}
    for mod in sources:
        path = cr.path_of(mod)
        text = open(path, encoding="utf-8").read()
        bl = blocks(text)
        # context of every block
        ns, opens, variables, ctx = [], [], [], []
        for b in bl:
            ctx.append((list(ns), list(opens), list(variables)))
            h = b[0]
            m = re.match(r"^namespace (\S+)", h)
            if m:
                ns.append(m.group(1))
            m = re.match(r"^end (\S+)", h)
            if m and ns and ns[-1] == m.group(1):
                ns.pop()
            if h.startswith("open "):
                opens.append(h)
            if h.startswith("variable "):
                variables.append("\n".join(b).rstrip())
        moved = set()
        names = {}
        changed = True
        while changed:
            changed = False
            for i, b in enumerate(bl):
                if i in moved:
                    continue
                kind, name = decl_name(b)
                code = ti.code_of("\n".join(b))
                uses_claims = bool(re.search(r"\bClaims\.[a-z]", code))
                uses_moved = any(re.search(r"(?<![\w.])%s(?![\w'])" % re.escape(n), code)
                                 for n in names.values())
                if b[0].startswith("#print axioms") and any(n in b[0] for n in names.values()):
                    moved.add(i); changed = True
                    continue
                if not (uses_claims or uses_moved):
                    continue
                if kind not in ("theorem", "lemma"):
                    # a model of the source reads the claims (`assumptions := Claims.…`): the
                    # source keeps its claims import, and nothing is moved from it
                    report.append("KEPT %s: its %s `%s` reads the claims"
                                  % (mod, kind, name))
                    moved = set()
                    changed = False
                    break
                moved.add(i); names[i] = name; changed = True
            else:
                continue
            break
        if not moved:
            continue
        here_dir = mod.split(".")[2] if mod.endswith(".Goal") else None
        keep = []
        for i, b in enumerate(bl):
            if i not in moved:
                keep.append(b)
                continue
            code = ti.code_of("\n".join(b))
            fams = sorted(set(re.findall(r"\bClaims\.([a-z][a-z_0-9]*)\.", code)))
            fam_dir = here_dir or (ti.family_file(fams[0]) if fams else None)
            if fam_dir is None:  # a #print or a dependent theorem: with the check it follows
                fam_dir = last_dir
            last_dir = fam_dir
            claims = ["MobilityMatters.Formalization.Claims.%s" % ti.family_file(f) for f in fams]
            moves.setdefault(fam_dir, []).append((mod, ctx[i], b, claims))
            kind, name = decl_name(b)
            if kind:
                report.append("%s -> Survey/%s/AssumptionChecks.lean: %s"
                              % (mod, fam_dir, ".".join(ctx[i][0] + [name])))
        new = "\n".join("\n".join(b) for b in keep)
        if re.search(r"\bClaims\.[a-z]", ti.code_of(new)):
            raise SystemExit("%s still names the claims after the move" % mod)
        new = "\n".join(l for l in new.split("\n")
                        if not l.startswith("import MobilityMatters.Formalization.Claims."))
        edits[path] = new
    return moves, edits, report


def emit(moves):
    files = {}
    for fam_dir, items in sorted(moves.items()):
        imps = []
        for mod, _ctx, _b, claims in items:
            for m in [mod] + claims:
                if m not in imps:
                    imps.append(m)
        lines = ["import %s" % m for m in imps]
        lines += ["", "/-!", "# The assumption checks of the family `%s`" % fam_dir, "",
                  "Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in",
                  "their namespaces (so their names and statements are unchanged), so that the engines",
                  "and the goals import no family's claims: a change of this family's statements",
                  "rebuilds only the files of this family (`scripts/move_checks.py`).", "-/", ""]
        prev = None
        for mod, (ns, opens, variables), b, _claims in items:
            key = (mod, tuple(ns), tuple(opens), tuple(variables))
            if key != prev:
                if prev is not None:
                    lines += ["end %s" % n for n in reversed(prev[1])] + [""]
                lines += ["-- from `%s`" % mod]
                lines += ["namespace %s" % n for n in ns]
                lines += [""] + opens + variables + [""]
                prev = key
            lines += b
            if b[-1].strip():
                lines.append("")
        if prev is not None:
            lines += ["end %s" % n for n in reversed(prev[1])]
        lines.append("")
        files[os.path.join(ROOT, "MobilityMatters", "Survey", fam_dir, "AssumptionChecks.lean")] = \
            "\n".join(lines)
    return files


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--dry-run", action="store_true")
    args = ap.parse_args()
    moves, edits, report = plan()
    print("\n".join(report))
    files = emit(moves)
    print("%d theorems to %d files; %d sources edited" % (len(report), len(files), len(edits)))
    if args.dry_run:
        return
    for p, t in files.items():
        if os.path.exists(p):
            raise SystemExit("%s exists already" % p)
    for p, t in list(edits.items()) + list(files.items()):
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(t)


if __name__ == "__main__":
    main()
