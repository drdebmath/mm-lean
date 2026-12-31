#!/usr/bin/env python3
"""Move the declarations of a file that read the generated claims out of it, verbatim (13 Nov 2026).

    split_claims_readers.py SOURCE.lean --goal  [--dry-run]
    split_claims_readers.py SOURCE.lean --engine [--dry-run]
    split_claims_readers.py SOURCE.lean --per-variant DIR [--dry-run]

A declaration *reads the claims* when its code names `Claims.<family>.<name>`; the declarations of
`SOURCE` after it that use it read them too (by name, transitively).  They move, word for word and
in the same namespaces, sections, `open`s and `variable`s (and with their `#print axioms` lines,
the attributes, `open … in` prefixes and line comments just above them), to:

* `--goal`: `<SOURCE dir>/GoalChecks.lean` (one file; for a family's `Goal.lean`), which the
  caller adds to the root `MobilityMatters.lean`;
* `--engine`: `<SOURCE without .lean>/<Variant>.lean`, one file per claims variant the moved
  declarations read (`Formalization/Claims/<Family>/<Variant>.lean`); a declaration reading two
  variants is an error;
* `--per-variant DIR`: as `--engine`, the files in `DIR` (a directory under `MobilityMatters`).

With `--reads DIR2`, a use of a declaration of a per-variant file in `DIR2` (written earlier by this
script, so reading the claims of one variant) counts as reading that variant's claims, and the new
file imports that per-variant file too.

Each new file imports `SOURCE` and the claims files it reads; `SOURCE` drops the claims imports it
no longer reads.  The full names, the statements and the proofs are unchanged: every moved block
is checked to occur byte for byte in its new file, and the source keeps every other block.
Nothing is compiled here: build the new modules afterwards (`lake build <module>`).
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import coupling_report as cr  # noqa: E402
import move_checks as mc  # noqa: E402
import move_lemmas as ml  # noqa: E402
import thin_imports as ti  # noqa: E402

TOK = re.compile(r"[A-Za-z_][A-Za-z_0-9'.]*")
CLAIM_REF = re.compile(r"\bClaims\.([a-z][a-z_0-9]*)\.([A-Za-z_][A-Za-z_0-9']*)")
CLAIMS_DIR = os.path.join(ROOT, "MobilityMatters", "Formalization", "Claims")


def claims_index():
    """`family.name` -> the per-variant claims module that declares it."""
    idx = {}
    for d in sorted(os.listdir(CLAIMS_DIR)):
        p = os.path.join(CLAIMS_DIR, d)
        if not os.path.isdir(p):
            continue
        for f in sorted(os.listdir(p)):
            if not f.endswith(".lean"):
                continue
            text = open(os.path.join(p, f), encoding="utf-8").read()
            fam = None
            for line in text.split("\n"):
                m = re.match(r"^namespace (\S+)", line)
                if m and m.group(1) != "Claims":
                    fam = m.group(1).split(".")[-1]
                m = re.match(r"^(?:noncomputable )?(?:def|theorem|abbrev|lemma) ([^\s:({\[]+)", line)
                if m and fam:
                    idx["%s.%s" % (fam, m.group(1))] = "MobilityMatters.Formalization.Claims.%s.%s" % (
                        d, f[:-5])
    return idx


def is_prefix(lines):
    """A block that belongs to the declaration after it: attributes, `open … in`, `set_option …
    in`, or line comments only."""
    code = [l for l in lines if l.strip()]
    if not code:
        return False
    if all(l.lstrip().startswith("--") for l in code):
        return True
    # a doc comment, possibly followed by line comments, before the declaration
    text = "\n".join(code)
    m = re.match(r"^\s*/--.*?-/", text, re.S)
    if m and all(l.lstrip().startswith("--") for l in text[m.end():].split("\n") if l.strip()):
        return True
    joined = " ".join(l.strip() for l in code)
    return bool(re.fullmatch(r"(@\[[^\]]*\]\s*)+", joined)) or \
        bool(re.match(r"^(open|set_option)\b.*\bin$", joined))


def merged_blocks(text):
    """`ml.ctx_blocks`, with the prefix blocks joined to the block after them."""
    cb = ml.ctx_blocks(text)
    out = []
    carry = None
    for ns, ctx, sc, b in cb:
        if carry is not None:
            b = carry + b
            carry = None
        if is_prefix(b) and mc.decl_name(b)[1] is None and not b[0].startswith("#"):
            carry = b
            continue
        out.append([ns, ctx, sc, b])
    if carry is not None:
        out.append([out[-1][0], out[-1][1], out[-1][2], carry] if out else [[], [], [], carry])
    return out


def uses(code_toks, name):
    """Does a block with these tokens name the declaration `name` (relative to its namespace)?
    Also through a projection (`assemble.assumptions`) and, for a function `T.f` in the namespace
    of a type, through dot notation on a constructor (`Variant.silbot.assumptions`)."""
    pre, _, f = name.rpartition(".")
    for t in code_toks:
        if t == name or t.endswith("." + name) or t.startswith(name + ".") or \
                ("." + name + ".") in t:
            return True
        if pre and f and t.endswith("." + f) and (t.startswith(pre + ".") or ("." + pre + ".") in t):
            return True
    return False


def reads_index(d):
    """The declarations of the per-variant files of `d`: full name -> (claims module, module)."""
    out = {}
    for f in sorted(os.listdir(os.path.join(ROOT, d))):
        if not f.endswith(".lean"):
            continue
        p = os.path.join(ROOT, d, f)
        text = open(p, encoding="utf-8").read()
        cl = [l[len("import "):] for l in text.split("\n")
              if l.startswith("import MobilityMatters.Formalization.Claims.")]
        if len(cl) != 1:
            continue
        for ns, _ctx, _sc, b in ml.ctx_blocks(text):
            n = mc.decl_name(b)[1]
            if n:
                out[".".join(ns + [n])] = (cl[0], cr.module_of(p))
    return out


EXTRA = {}           # claims module -> per-variant files to import with it (`--reads`)


def plan(src_rel, mode, outdir=None, reads=None):
    text = open(os.path.join(ROOT, src_rel), encoding="utf-8").read()
    cb = merged_blocks(text)
    idx = claims_index()
    ridx = reads_index(reads) if reads else {}
    groups = {}          # block index -> set of claims modules
    names = {}
    for i, (_ns, _ctx, _sc, b) in enumerate(cb):
        code = ti.code_of("\n".join(b))
        n = mc.decl_name(b)[1]
        if n:
            names[i] = n
        if ridx and not b[0].startswith("#"):
            toks = set(TOK.findall(code))
            for full, (cm, fm) in ridx.items():
                parts = full.split(".")
                if any(uses(toks, ".".join(parts[k:])) for k in range(len(parts) - 1)) or \
                        uses(toks, parts[-1]) and parts[-1].startswith("model_"):
                    groups.setdefault(i, set()).add(cm)
                    EXTRA.setdefault(cm, set()).add(fm)
        refs = CLAIM_REF.findall(code)
        if refs and not b[0].startswith("#"):
            mods = set()
            for fam, nm in refs:
                key = "%s.%s" % (fam, nm)
                if key not in idx:
                    raise SystemExit("%s: unknown claims name Claims.%s" % (src_rel, key))
                mods.add(idx[key])
            groups.setdefault(i, set()).update(mods)
    # the declarations after a moved one that use it move with it
    for j, (_ns, _ctx, _sc, b) in enumerate(cb):
        if b[0].startswith("#"):
            continue
        toks = set(TOK.findall(ti.code_of("\n".join(b))))
        for i in sorted(groups):
            if i < j and i in names and uses(toks, names[i]):
                groups.setdefault(j, set()).update(groups[i])
    moved_names = {names[i] for i in groups if i in names}
    for i, (_ns, _ctx, _sc, b) in enumerate(cb):     # their `#print axioms`
        if b[0].startswith("#print") and i not in groups:
            hit = [k for k in groups if k in names and
                   re.search(r"(^|[\s.])%s\b(?![.'])" % re.escape(names[k]), b[0])]
            if hit:
                groups[i] = set().union(*(groups[k] for k in hit))
    src_mod = cr.module_of(os.path.join(ROOT, src_rel))
    targets = {}
    for i, mods in groups.items():
        if mode == "goal":
            t = os.path.join(os.path.dirname(src_rel), "GoalChecks.lean")
        else:
            if len(mods) != 1:
                raise SystemExit("%s: the block %r reads %d claims variants: %s"
                                 % (src_rel, names.get(i, cb[i][3][0]), len(mods), sorted(mods)))
            v = next(iter(mods)).split(".")[-1]
            base = outdir or src_rel[:-5]
            t = os.path.join(base, v + ".lean")
        targets.setdefault(t, set()).add(i)
    return text, cb, groups, targets, src_mod, moved_names


def render(src_rel, src_mod, cb, groups, blocks_ix, title):
    mods = sorted(set().union(*(groups[i] for i in blocks_ix)))
    extra = sorted(set().union(*[EXTRA.get(m, set()) for m in mods])) if mods else []
    imports = ["import " + src_mod] + ["import " + m for m in extra] + ["import " + m for m in mods]
    body, prev = [], None

    def close(prev):
        return ["end" if k == "section" and not n.split("section ")[-1] else
                "end " + (n if k == "namespace" else n.split("section ")[-1])
                for k, n in reversed(prev[0])]
    for i in sorted(blocks_ix):
        ns, ctx, sc, b = cb[i]
        key = (tuple(sc), tuple(ctx))
        if key != prev:
            if prev is not None:
                body += close(prev) + [""]
            for k, n in sc:
                body.append("namespace " + n if k == "namespace" else n.strip())
            body += [""] + list(ctx) + [""]
            prev = key
        bb = list(b)
        while bb and not bb[-1].strip():
            bb.pop()
        body += bb + [""]
    if prev is not None:
        body += close(prev)
    header = ["", "/-!", "# %s" % title, "",
              "Moved on 13 Nov 2026 from `%s`, verbatim and in the same namespaces (the full" % src_rel,
              "names are unchanged): the declarations that read the generated claims, so that a change",
              "of a statement no longer rebuilds what imports `%s` (`scripts/split_claims_readers.py`)."
              % os.path.basename(src_rel), "-/", ""]
    return "\n".join(imports + header + body + [""])


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    dry = "--dry-run" in sys.argv
    mode = "goal" if "--goal" in sys.argv else "engine"
    outdir = reads = None
    if "--reads" in sys.argv:
        reads = sys.argv[sys.argv.index("--reads") + 1]
        args = [a for a in args if a != reads]
    if "--per-variant" in sys.argv:
        outdir = sys.argv[sys.argv.index("--per-variant") + 1]
        args = [a for a in args if a != outdir]
    src_rel = args[0]
    if src_rel in ti.PROTECTED:
        raise SystemExit("protected file: %s" % src_rel)
    text, cb, groups, targets, src_mod, moved_names = plan(src_rel, mode, outdir, reads)
    if not groups:
        raise SystemExit("%s reads no claims" % src_rel)
    files = {}
    for t, ix in sorted(targets.items()):
        if os.path.exists(os.path.join(ROOT, t)):
            raise SystemExit("%s exists" % t)
        title = ("The claims-reading checks of `%s`" % os.path.basename(src_rel) if mode == "goal"
                 else "The models of `%s` for the variant `%s`" % (src_mod.split(".")[-1],
                                                                   os.path.basename(t)[:-5]))
        files[t] = render(src_rel, src_mod, cb, groups, ix, title)
    # the source: every other block, and the claims imports it still reads
    keep = [b for i, (_ns, _ctx, _sc, b) in enumerate(cb) if i not in groups]
    new_src = "\n".join("\n".join(b) for b in keep)
    still = set(CLAIM_REF.findall(ti.code_of(new_src)))
    idx = claims_index()
    still_mods = {idx.get("%s.%s" % r) for r in still}
    lines = new_src.split("\n")
    new_src = "\n".join(l for l in lines if not (
        l.startswith("import MobilityMatters.Formalization.Claims") and
        l[len("import "):].strip() not in still_mods))
    # checks: every moved block is in its file, every kept line is in the new source
    for t, ix in targets.items():
        for i in ix:
            assert "\n".join(cb[i][3]).rstrip() in files[t], (t, cb[i][3][:2])
    for i, (_ns, _ctx, _sc, b) in enumerate(cb):
        if i not in groups:
            assert "\n".join(b) in new_src or b[0].startswith("import MobilityMatters.Formalization.Claims")
    print("%s: %d blocks move (%s) to %s" % (src_rel, len(groups), ", ".join(sorted(moved_names)),
                                             ", ".join(sorted(targets))))
    if dry:
        for t in sorted(files):
            print("=" * 20, t)
            print(files[t])
        return
    for t, s in files.items():
        os.makedirs(os.path.dirname(os.path.join(ROOT, t)), exist_ok=True)
        open(os.path.join(ROOT, t), "w", encoding="utf-8").write(s)
    open(os.path.join(ROOT, src_rel), "w", encoding="utf-8").write(new_src)


if __name__ == "__main__":
    main()
