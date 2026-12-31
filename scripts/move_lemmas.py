#!/usr/bin/env python3
"""Move a few lemmas of a proof file into a small lemma file, verbatim (13 Nov 2026).

    move_lemmas.py SOURCE.lean USER.lean NAME [NAME ...] [--dry-run]

The declarations `NAME…` of `SOURCE` (and the declarations of `SOURCE` they use, transitively)
move, word for word and in the same namespaces, sections, `open`s and `variable`s, to the new
file `<SOURCE dir>/<SOURCE name>Lemmas.lean`.  `SOURCE` imports the lemma file in their place, and
`USER` imports the lemma file instead of `SOURCE`.  The lemma file imports the files that declare
the names it uses (within `SOURCE`'s closure), or, failing that, `SOURCE`'s own imports.  Every
changed file must compile (with the lakefile options); if one does not, everything is restored.
No statement or proof text changes: the moved blocks are checked to be byte-identical.
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import coupling_report as cr  # noqa: E402
import move_checks as mc  # noqa: E402
import thin_imports as ti  # noqa: E402

TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*")
PROTECTED = ti.PROTECTED


def ctx_blocks(text):
    """The top-level blocks with the context in force before each: (namespaces, scope lines)."""
    out = []
    scopes = []          # stack of (kind, name, lines opened in it)
    top_lines = []
    for b in mc.blocks(text):
        h = b[0]
        ns = [s[1] for s in scopes if s[0] == "namespace"]
        ctx = list(top_lines) + [l for s in scopes for l in s[2]]
        out.append((ns, ctx, scopes and [(s[0], s[1]) for s in scopes] or [], b))
        m = re.match(r"^namespace (\S+)", h)
        if m:
            scopes.append(("namespace", m.group(1), []))
            continue
        m = re.match(r"^(noncomputable )?section\s*(\S*)", h)
        if m:
            scopes.append(("section", (m.group(1) or "") + "section " + m.group(2), []))
            continue
        m = re.match(r"^end\s*(\S*)\s*$", h)
        if m and scopes:
            scopes.pop()
            continue
        if re.match(r"^(open |variable |set_option |universe )", h) and not re.search(r"\sin\s*$", h):
            line = "\n".join(b).rstrip()
            (scopes[-1][2] if scopes else top_lines).append(line)
    return out


def compile_ok(rel):
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    r = subprocess.run(["lake", "env", "lean", "-DrelaxedAutoImplicit=false",
                        "-DmaxSynthPendingDepth=3", rel], cwd=ROOT, env=env, capture_output=True,
                       text=True, timeout=1200)
    return r.returncode == 0 and not any(": error" in l for l in r.stdout.splitlines()), r.stdout


def build_module(mod):
    env = dict(os.environ, LEAN_NUM_THREADS="3")
    r = subprocess.run(["lake", "build", mod], cwd=ROOT, env=env, capture_output=True, text=True,
                       timeout=1200)
    return r.returncode == 0


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    dry = "--dry-run" in sys.argv
    src_rel, user_rel, names = args[0], args[1], args[2:]
    for r in (src_rel, user_rel):
        if r in PROTECTED:
            raise SystemExit("protected file: %s" % r)
    src, user = os.path.join(ROOT, src_rel), os.path.join(ROOT, user_rel)
    stext, utext = open(src, encoding="utf-8").read(), open(user, encoding="utf-8").read()
    src_mod = cr.module_of(src)
    lem_rel = src_rel[:-5] + "Lemmas.lean"
    lem = os.path.join(ROOT, lem_rel)
    lem_mod = cr.module_of(lem)
    if os.path.exists(lem):
        raise SystemExit("%s exists" % lem_rel)
    cb = ctx_blocks(stext)
    named = {}
    for i, (_ns, _ctx, _sc, b) in enumerate(cb):
        k, n = mc.decl_name(b)
        if n:
            named.setdefault(n.split(".")[-1], []).append(i)
    move = set()
    todo = [i for n in names for i in named.get(n, [])]
    if len(todo) < len(names):
        raise SystemExit("not declared in %s: %s" % (src_rel, [n for n in names if n not in named]))
    while todo:
        i = todo.pop()
        if i in move:
            continue
        move.add(i)
        toks = {t.split(".")[-1] for t in TOK.findall(ti.code_of("\n".join(cb[i][3])))}
        for t in toks & set(named):
            for j in named[t]:
                if j < i and j not in move:
                    todo.append(j)
    moved_names = {mc.decl_name(cb[i][3])[1].split(".")[-1] for i in move}
    for i, (_ns, _ctx, _sc, b) in enumerate(cb):     # their `#print axioms`
        if b[0].startswith("#print") and any(re.search(r"\b%s\b" % re.escape(n), b[0])
                                            for n in moved_names):
            move.add(i)
    # the lemma file: the context of each moved block, reopened as the source has it
    imports = [l for l in stext.split("\n") if l.startswith("import ")]
    body, prev = [], None
    for i in sorted(move):
        ns, ctx, sc, b = cb[i]
        key = (tuple(sc), tuple(ctx))
        if key != prev:
            if prev is not None:
                body += ["end" if k == "section" and not n.split("section ")[-1] else "end " + (n if k == "namespace" else n.split("section ")[-1])
                         for k, n in reversed(prev[0])] + [""]
            for k, n in sc:
                body.append("namespace " + n if k == "namespace" else n.strip())
            body += [""] + list(ctx) + [""]
            prev = key
        body += b + ([""] if b[-1].strip() else [])
    if prev is not None:
        body += ["end" if k == "section" and not n.split("section ")[-1] else "end " + (n if k == "namespace" else n.split("section ")[-1])
                 for k, n in reversed(prev[0])]
    header = ["", "/-!", "# Lemmas of `%s` used by other proof files" % os.path.basename(src_rel), "",
              "Moved on 13 Nov 2026 from `%s`, verbatim and in the same namespaces (the full" % src_rel,
              "names are unchanged), so that a proof file that needs only these lemmas need not import",
              "the whole file (`scripts/move_lemmas.py`).", "-/", ""]
    lem_text_full = "\n".join(imports + header + body + [""])
    new_src_lines = []
    for i, (_ns, _ctx, _sc, b) in enumerate(cb):
        if i not in move:
            new_src_lines += b
    new_src = "\n".join(new_src_lines)
    k = max(i for i, l in enumerate(new_src.split("\n")) if l.startswith("import "))
    sl = new_src.split("\n")
    new_src = "\n".join(sl[:k + 1] + ["import " + lem_mod] + sl[k + 1:])
    ul = utext.split("\n")
    new_user = "\n".join(l if l.strip() != "import " + src_mod else "import " + lem_mod for l in ul)
    print("moving %d blocks (%s) from %s to %s" % (len(move), ", ".join(sorted(moved_names)),
                                                    src_rel, lem_rel))
    if dry:
        print(lem_text_full)
        return
    # the moved text is byte-identical
    for i in move:
        assert "\n".join(cb[i][3]) in lem_text_full
    open(lem, "w", encoding="utf-8").write(lem_text_full)
    open(src, "w", encoding="utf-8").write(new_src)
    ok, out = compile_ok(lem_rel)
    if ok:
        # narrow the lemma file's imports: drop each one it compiles without
        for l in [x for x in imports]:
            cur = open(lem, encoding="utf-8").read()
            trial = "\n".join(x for x in cur.split("\n") if x != l)
            open(lem, "w", encoding="utf-8").write(trial)
            if not compile_ok(lem_rel)[0]:
                open(lem, "w", encoding="utf-8").write(cur)
    ok = ok and build_module(lem_mod) and compile_ok(src_rel)[0]
    if ok:
        open(user, "w", encoding="utf-8").write(new_user)
        ok, out = compile_ok(user_rel)
        if not ok:
            # the user may have used `SOURCE`'s imports through it: give it those it needs
            for l in [x for x in imports if x not in new_user.split("\n")]:
                cur = open(user, encoding="utf-8").read().split("\n")
                kk = max(j for j, x in enumerate(cur) if x.startswith("import "))
                open(user, "w", encoding="utf-8").write("\n".join(cur[:kk + 1] + [l] + cur[kk + 1:]))
            ok, out = compile_ok(user_rel)
            if ok:
                for l in [x for x in imports if x not in utext.split("\n")]:
                    cur = open(user, encoding="utf-8").read()
                    trial = "\n".join(x for x in cur.split("\n") if x != l)
                    open(user, "w", encoding="utf-8").write(trial)
                    if not compile_ok(user_rel)[0]:
                        open(user, "w", encoding="utf-8").write(cur)
    if not ok:
        open(src, "w", encoding="utf-8").write(stext)
        open(user, "w", encoding="utf-8").write(utext)
        os.remove(lem)
        print("FAILED, restored:\n" + "\n".join(out.splitlines()[:6]))
        sys.exit(1)
    print("moved; %s now imports %s" % (user_rel, lem_rel))


if __name__ == "__main__":
    main()
