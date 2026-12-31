#!/usr/bin/env python3
"""Check that splitting the generated models per variant changed no declaration (12 Nov 2026).

Reads every `MobilityMatters/Survey/<Family>/Models.lean` of a git revision (default `7de9e942`,
the last commit before the per-variant split) and the current files (`Models.lean`,
`Models/*.lean` and, since 13 Nov 2026, the checks files `Models/Assumptions/*.lean`), and compares the set of (full name, text) of every generated declaration — the
text is the declaration with its docstring.  Exit status 0 iff equal.

Since 13 Nov 2026 (the split of the graph-robot engine by assumption) the model declarations of
the variants listed in `generate_models.GRAPHROBOT_SPLIT_VARIANTS` are written differently by design
(composed from the variant's assumption files).  Such a declaration is accepted as changed **only
if** the generated file `Assemble/GraphRobots/SplitCheckVariants.lean`, imported by the root, has its
equality theorem `<family>.model_<v>_eq_assemble : model_<v> = assemble axes_<v> goal_<v>` (and each
added `parts_<v>` its theorem `<family>.parts_<v>_eq`); every
other declaration must be identical.  The same holds since 13 Nov 2026 for the matter families
(`generate_models.MATTER_SPLIT_FAMILIES`, check file `Assemble/Matter/SplitCheckVariants.lean`,
old model `assembleT axes_<v> familyGoal`), where `model_<v>_teamAt` may change its proof only.

**Legacy engines retired (17 Nov 2026, hub task 139).**  The plane families
(`generate_models.PLANE_SPLIT_FAMILIES`), the search families
(`generate_models.SEARCH_SPLIT_FAMILIES`) and the graph-agent families were accepted in the same
way until 17 Nov 2026, each changed model with its theorem "composed model = old engine's model"
(by `rfl`) in the generated `Assemble/{Plane,Search,GraphAgents}/SplitCheckVariants.lean`.  The ten
legacy engines and those check files were then retired to `archive/legacy-engines-2026-11-17/`
(the last build in which the equalities compiled is task 90's root build of 16 Nov 2026), so there
is **no legacy reference** to compare with any more.  For these three groups a changed
`model_<v>` is accepted iff its declaration is **composed** (its body names a builder of the
engine's `Compose` file, `COMPOSED`), and an added `parts_<v>` iff a composed model of its
namespace uses it; they are reported apart from the models that still have an equality theorem,
and never as different or missing because the check file is gone.

Usage: compare_models.py [--rev REV]
       compare_models.py --diff REV

`--diff REV` (20 Nov 2026) is the per-commit check a coordinator 2b needs, like
`compare_claims.py --diff`: it reads the generated model files of git revision REV in the
current layout (`Models.lean`, `Models/*.lean`, `Models/Assumptions/*.lean`) and of the working
tree, and lists the declarations removed, added, changed in statement/body, and changed in
comments/docstring only.  The default mode compares with the pre-split 12 Nov baseline and reads
nothing at a later revision (its old side is the pre-split `Models.lean` layout), so it is no
per-commit check.  `--diff` is a report, not a gate: exit status 0 always (1 on a parse error).
"""
import argparse
import glob
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import generate_models as gm  # noqa: E402


def decls(text):
    out = {}
    lines = text.split("\n")
    ns = None
    for l in lines:
        if l.startswith("namespace "):
            ns = l[len("namespace "):]
            break
    if ns is None:
        return out
    i = lines.index("namespace " + ns)
    j = max(k for k, l in enumerate(lines) if l == "end " + ns)
    for b in gm.model_blocks(lines[i + 1:j]):
        while b and not b[-1].strip():
            b = b[:-1]
        m = gm.block_decl(b)
        if m:
            name = ns + "." + m.group(1)
            if name in out:
                raise SystemExit("duplicate %s" % name)
            out[name] = "\n".join(b)
    return out


def converted():
    """The converted model declarations, each with whether its equality theorem is in place."""
    out = {}
    split = open(gm.SPLIT_CHECK, encoding="utf-8").read() if os.path.exists(gm.SPLIT_CHECK) else ""
    root = open(os.path.join(ROOT, "MobilityMatters.lean"), encoding="utf-8").read().split("\n")
    rooted = "import MobilityMatters.Assemble.GraphRobots.SplitCheckVariants" in root
    for fid, vn in sorted(gm.GRAPHROBOT_SPLIT_VARIANTS):
        fam = next(f for f in gm.FAMILIES if f["id"] == fid)
        ns = "MobilityMatters.Survey.%s.Models" % fam["dir"]
        # the statement; the proof is `rfl` (pilot) or, since stage 2 (13 Nov 2026), a rewrite with
        # the value theorems and the topology's `assemble_eq_*` -- Lean checks it, as the root
        # imports the file
        # the old model is the old engine's `assemble`, or (stage 3, 13 Nov 2026) the old
        # single-family engine's assembler the topology names (`split_check_old`)
        olds = {"assemble"} | {t.get("split_check_old", "assemble")
                               for t in gm.GRAPHROBOT_ASSUMPTION_FILES["topologies"].values()}
        if (fid, vn) in gm.GRID_EGO_GOAL:
            pth = "theorem %s.parts_%s_eq :\n    %s.parts_%s =" % (gm.ident(fid), vn, ns, vn)
            out["%s.model_%s" % (ns, vn)] = rooted and pth in split and gm.GRID_EGO_GOAL[(fid, vn)][1] in split
            continue
        thms = [("theorem %s.model_%s_eq_assemble :\n    %s.model_%s =\n      %s %s.axes_%s\n"
                 "        %s.goal_%s" % (gm.ident(fid), vn, ns, vn, old, ns, vn, ns, vn))
                for old in olds]
        out["%s.model_%s" % (ns, vn)] = rooted and any(
            th + " :=" in split or th + " " in split for th in thms)
    return out


def matter_converted(old_decls):
    """The converted model declarations of the matter split (13 Nov 2026): every `model_<v>` of a
    family in `generate_models.MATTER_SPLIT_FAMILIES`, each with whether its equality theorem
    `<family>.model_<v>_eq_assemble : model_<v> = assembleT axes_<v> familyGoal` is in
    `Assemble/Matter/SplitCheckVariants.lean`, imported by the root; and the added `parts_<v>` with
    their theorems `<family>.parts_<v>_eq`."""
    models, parts = {}, {}
    split = (open(gm.MATTER_SPLIT_CHECK, encoding="utf-8").read()
             if os.path.exists(gm.MATTER_SPLIT_CHECK) else "")
    root = open(os.path.join(ROOT, "MobilityMatters.lean"), encoding="utf-8").read().split("\n")
    rooted = "import MobilityMatters.Assemble.Matter.SplitCheckVariants" in root
    for fid in sorted(gm.MATTER_SPLIT_FAMILIES):
        fam = next(f for f in gm.FAMILIES if f["id"] == fid)
        ns = "MobilityMatters.Survey.%s.Models" % fam["dir"]
        # variants with their own goal (`goals.<family>.variants` of matter_assumption_files.json,
        # hub task 316, 25 Nov 2026): the model is no longer the old engine's (whose goal is the
        # family's), so it has no `model_<v>_eq_assemble`; it is accepted when its parts theorem
        # states the old engine's meanings with only the goal replaced by the variant's own.
        own_goal = {gm.variant_name({"id": vid}): g["meaning"] for vid, g in
                    gm.MATTER_ASSUMPTION_FILES["goals"].get(fid, {}).get("variants", {}).items()}
        for name in old_decls:
            m = re.match(re.escape(ns) + r"\.model_(\w+)$", name)
            if not m or m.group(1).endswith(("_teamAt", "_assumptions")):
                continue
            vn = m.group(1)
            th = ("theorem %s.model_%s_eq_assemble :\n    %s.model_%s =\n      assembleT %s.axes_%s "
                  "%s.familyGoal :=" % (gm.ident(fid), vn, ns, vn, ns, vn, ns))
            pth = "theorem %s.parts_%s_eq :\n    %s.parts_%s =" % (gm.ident(fid), vn, ns, vn)
            if vn in own_goal:
                oth = pth + (" { partsOf %s.axes_%s %s.familyGoal with goal := %s } := rfl"
                             % (ns, vn, ns, own_goal[vn]))
                models[name] = rooted and oth in split
            else:
                models[name] = rooted and th in split
            parts["%s.parts_%s" % (ns, vn)] = rooted and pth in split
    return models, parts


# A composed model: the body of the declaration names a builder of an engine's `Compose` file (or the
# directed side engine's `composeDirected`).  Since the retirement of the legacy engines (17 Nov
# 2026) this is what stands for the equality theorem of a plane, search or graph-agent model.
COMPOSED = re.compile(
    r"(?:\bCompose\.(?:compose\w*|assemble)|\bDirectedAgents\.composeDirected"
    r"|\bAdviceLabelMeasure\.composeArbitraryT)\b"
)


def code_of(text):
    """The text of a declaration without its comments and docstring."""
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def is_composed(text):
    return bool(text) and bool(COMPOSED.search(code_of(text)))


def retired_composed(old_decls, new_decls):
    """The model declarations of the plane, search and graph-agent families whose legacy engine was
    retired on 17 Nov 2026 (hub task 139): every `model_<v>` of such a family that differs from the
    revision compared with (every `model_<v>` for the search families, as before), with whether it
    is composed (`is_composed`); and every `parts_<v>` the split added, with whether a composed
    model of its namespace uses it.  No file of the retired engines is read."""
    models, parts = {}, {}
    for fam in gm.FAMILIES:
        fid = fam["id"]
        search = fid in gm.SEARCH_SPLIT_FAMILIES
        if not (search or fid in gm.PLANE_SPLIT_FAMILIES or fam["assembler"] == "graphagents"):
            continue
        ns = "MobilityMatters.Survey.%s.Models" % fam["dir"]
        for name in old_decls:
            m = re.match(re.escape(ns) + r"\.model_(\w+)$", name)
            if not m or m.group(1).endswith(("_teamAt", "_assumptions")):
                continue
            if not search and new_decls.get(name) == old_decls[name]:
                continue
            models[name] = is_composed(new_decls.get(name, ""))
        users = [code_of(t) for n, t in new_decls.items()
                 if n.startswith(ns + ".") and not n.startswith(ns + ".parts_") and is_composed(t)]
        for name in new_decls:
            m = re.match(re.escape(ns) + r"\.(parts_\w+)$", name)
            if m and name not in old_decls:
                used = re.compile(r"\b%s\b" % re.escape(m.group(1)))
                parts[name] = any(used.search(u) for u in users)
    return models, parts


def statement(text):
    """The statement of a theorem block (the text before its `:=`)."""
    return text.split(":=", 1)[0]


def added_parts():
    """The `parts_<v>` declarations the split adds (stage 2, 13 Nov 2026), each with whether its
    equality theorem `<family>.parts_<v>_eq` (the meanings the old engine reads off the axes) is in
    `SplitCheckVariants.lean`, imported by the root."""
    out = {}
    split = open(gm.SPLIT_CHECK, encoding="utf-8").read() if os.path.exists(gm.SPLIT_CHECK) else ""
    root = open(os.path.join(ROOT, "MobilityMatters.lean"), encoding="utf-8").read().split("\n")
    rooted = "import MobilityMatters.Assemble.GraphRobots.SplitCheckVariants" in root
    for fid, vn in sorted(gm.GRAPHROBOT_SPLIT_VARIANTS):
        fam = next(f for f in gm.FAMILIES if f["id"] == fid)
        ns = "MobilityMatters.Survey.%s.Models" % fam["dir"]
        thm = ("theorem %s.parts_%s_eq :\n    %s.parts_%s =" % (gm.ident(fid), vn, ns, vn))
        out["%s.parts_%s" % (ns, vn)] = rooted and thm in split
    return out


# Model declarations changed **by design** since the split, each with its date and reason; the
# comparison accepts exactly these (each must have changed), every other declaration must be
# identical or converted.
CHANGED_BY_DESIGN = {
    # 13 Nov 2026, defect queue item 34 (hub task 8): the start policy of
    # `ring-oblivious-async-stop` is `towerFree` ([Datta2013Local] Definition 2.1;
    # `GRAPHROBOT_START_OVERRIDES` of `scripts/generate_models.py`); its `parts_` (added by the
    # split, accepted with its equality theorem) changes with it
    "MobilityMatters.Survey.ExplorationLuminous.Models.axes_ring_oblivious_async_stop",
}
# 18-19 Nov 2026, hub tasks 186 and 187 (coordinator rulings of 18 Nov 2026): the MODEL_NOTES of
# six `collision-free-exploration` models (docstrings; two-presence-pebbles-bipartite, two-radius-1
# and two-radius-2 first in ac2eaed1), and `knowledge := .exactN` for the three variants of
# [Das2025Collisionfree] (finding E2; `axes_<v>` and `model_<v>`)
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.CollisionFreeExploration.Models.%s" % n for n in (
    "model_map_trees", "model_two_radius_1", "model_two_radius_2",
    "axes_two_presence", "model_two_presence",
    "axes_two_presence_pebbles", "model_two_presence_pebbles",
    "axes_two_presence_pebbles_bipartite", "model_two_presence_pebbles_bipartite")}
# 19 Nov 2026, hub task 207 (ruling of 19 Nov 2026, M6): the label space of `dispersion` /
# `dynamic-ring` is `.any` (`LABEL_SPACES`; identifiers not charged, `COUNTED_IDS_EXCLUDED`)
CHANGED_BY_DESIGN.add("MobilityMatters.Survey.Dispersion.Models.axes_dynamic_ring")
# 20 Nov 2026, hub task 254 (ruling of 19 Nov 2026, item 6): `byzantine-fsync` frames = chirality,
# multiplicity = strong ([Agmon2006Fault] §2 p. 59; PLANE_UNRECORDED_FIXED, unrecorded)
CHANGED_BY_DESIGN.add("MobilityMatters.Survey.Gathering.Models.axes_byzantine_fsync")
# 25 Nov 2026, hub task 96 (contract-96 route B, independent review F1): `decontamination` /
# `unknown-monotone` has unique ids, synchronous timing and unknown knowledge
# ([Ilcinkas2009Monotonicity] §1.1; `GRAPH_OVERRIDES` of `scripts/generate_models.py`)
CHANGED_BY_DESIGN.add("MobilityMatters.Survey.Decontamination.Models.axes_unknown_monotone")
# 20 Nov 2026, hub tasks 199, 200, 215: label space `.powTeam 2` of the Byzantine dispersion variants
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.Dispersion.Models.axes_%s" % v for v in (
    "byzantine", "byzantine_grid", "strong_byzantine")}
# 25 Nov 2026, hub task 100 (contract approved 25 Nov 2026): `communication = local` for the
# `gathering-graphs` Byzantine variants ([Dieudonne2014Mischief] §1.2, [Bouchard2016Byzantine] p.3;
# `GRAPH_SOURCE_AXES` of `scripts/generate_models.py`): the axes of the two variants (their
# `parts_<v>` change with them; `compare_models.py --diff` lists both, `model_<v>` is unchanged text)
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.GatheringGraphs.Models.axes_%s" % v
                      for v in ("weak_byzantine", "byzantine")}
# 4 Dec 2026, hub task 1645: positive unbounded labels in homonymous gathering.
CHANGED_BY_DESIGN.add("MobilityMatters.Survey.GatheringGraphs.Models.axes_homonymous")
# 25 Nov 2026, hub task 98 (contract-98, C1): the unit is known in the gathering limited variants
# limited-compass-rigid and limited-one-axis ([Poudel2021Gathering] p.4) and limited-fsync
# ([Castenow2022Gathering] p.23:2; `PLANE_UNIT_ROUTING` of `scripts/generate_models.py`)
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.Gathering.Models.axes_%s" % v
                      for v in ("limited_compass_rigid", "limited_one_axis", "limited_fsync")}
# 25 Nov 2026, hub task 318 (ruling of 23 Nov 2026, P1, reversing task 128 D3): label space `.powTeam 2`
# for subgraph-counting-agents ([Chand2025Butterfly] §2.1 p.2, [Chand2026Triangle] §III p.3); the models
# are composed with `composeTSpace` (identifier counted) and `_teamAt` becomes `rfl`
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.SubgraphCountingAgents.Models.%s_%s" % (k, v)
                      for v in ("butterflies", "triangles") for k in ("axes", "model")}
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.SubgraphCountingAgents.Models.model_%s_teamAt" % v
                      for v in ("butterflies", "triangles")}
# 25 Nov 2026, mutual-visibility family 2b (hub tasks 291-294): fat-fsync has the known unit (#291 M1),
# lights-async-time and lights-async-one-axis terminate (#293 F1(a), #292; PLANE_PROGRAM_ROUTING)
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.MutualVisibility.Models.axes_%s" % v
                      for v in ("fat_fsync", "lights_async_time", "lights_async_one_axis")}
# 25 Nov 2026, hub task 307 (contract-307 C2): set patterns for the three [Bose2021Opaque] variants
# (§3.2 p.7) and the terminating reading of opaque-lights-compass (PLANE_PATTERN_SETS/READINGS)
CHANGED_BY_DESIGN |= {"MobilityMatters.Survey.PatternFormation.Models.goal_%s" % v
                      for v in ("opaque_lights", "opaque_lights_compass", "opaque_oblivious_compass")}


MODEL_GLOBS = (r"MobilityMatters/Survey/[^/]+/Models\.lean$",
               r"MobilityMatters/Survey/[^/]+/Models/[^/]+\.lean$",
               r"MobilityMatters/Survey/[^/]+/Models/Assumptions/[^/]+\.lean$")


def _add(into, text, where):
    if gm.BANNER in text:
        d = decls(text)
        dup = set(d) & set(into)
        if dup:
            raise SystemExit("declared twice (%s): %s" % (where, sorted(dup)[:5]))
        into.update(d)


def models_at_rev(rev):
    files = subprocess.run(["git", "ls-tree", "-r", "--name-only", rev, "MobilityMatters/Survey"],
                           cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    out = {}
    for f in sorted(files):
        if any(re.match(g, f) for g in MODEL_GLOBS):
            _add(out, subprocess.run(["git", "show", "%s:%s" % (rev, f)], cwd=ROOT,
                                     capture_output=True, text=True, check=True).stdout, rev)
    return out


def models_in_tree():
    out = {}
    for f in sorted(glob.glob(os.path.join(ROOT, "MobilityMatters/Survey/*/Models.lean")) +
                    glob.glob(os.path.join(ROOT, "MobilityMatters/Survey/*/Models/*.lean")) +
                    glob.glob(os.path.join(ROOT, "MobilityMatters/Survey/*/Models/Assumptions/*.lean"))):
        _add(out, open(f, encoding="utf-8").read(), "working tree")
    return out


def diff_mode(rev):
    def without_comments(text):
        text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        return " ".join(text.split())
    d_old, d_new = models_at_rev(rev), models_in_tree()
    removed = sorted(set(d_old) - set(d_new))
    added = sorted(set(d_new) - set(d_old))
    common = [n for n in d_old if n in d_new and d_old[n] != d_new[n]]
    comment_only = sorted(n for n in common if without_comments(d_old[n]) == without_comments(d_new[n]))
    stated = sorted(set(common) - set(comment_only))
    print("compare_models --diff %s: %d generated model declarations before, %d after"
          % (rev, len(d_old), len(d_new)))
    for label, names in (("removed", removed), ("added", added),
                         ("statement/body changed", stated), ("comment/docstring only", comment_only)):
        print("%s (%d)%s" % (label, len(names), ":" if names else ""))
        for n in names:
            print("  " + n)
    sys.exit(0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rev", default="7de9e942")
    ap.add_argument("--diff", metavar="REV",
                    help="report the generated model declarations changed since REV (no gate)")
    args = ap.parse_args()
    if args.diff:
        diff_mode(args.diff)
    files = subprocess.run(["git", "ls-tree", "-r", "--name-only", args.rev,
                            "MobilityMatters/Survey"], cwd=ROOT, capture_output=True, text=True,
                           check=True).stdout.split()
    old = {}
    for f in files:
        if re.match(r"MobilityMatters/Survey/[^/]+/Models\.lean$", f):
            t = subprocess.run(["git", "show", "%s:%s" % (args.rev, f)], cwd=ROOT,
                               capture_output=True, text=True, check=True).stdout
            if gm.BANNER in t:
                old.update(decls(t))
    new = {}
    for f in sorted(glob.glob(os.path.join(ROOT, "MobilityMatters/Survey/*/Models.lean")) +
                    glob.glob(os.path.join(ROOT, "MobilityMatters/Survey/*/Models/*.lean")) +
                    glob.glob(os.path.join(ROOT, "MobilityMatters/Survey/*/Models/Assumptions/*.lean"))):
        t = open(f, encoding="utf-8").read()
        if gm.BANNER in t:
            d = decls(t)
            dup = set(d) & set(new)
            if dup:
                raise SystemExit("declared twice: %s" % sorted(dup)[:5])
            new.update(d)
    ok = True
    parts = added_parts()
    mconv, mparts = matter_converted(old)
    parts.update(mparts)
    rconv, rparts = retired_composed(old, new)
    extra = set(new) - set(old)
    accepted_parts = sorted(n for n in extra if parts.get(n))
    if accepted_parts:
        print("added by the split by assumption, each with its equality theorem (%d): %s"
              % (len(accepted_parts), ", ".join(n.rsplit(".", 1)[1] for n in accepted_parts)))
    retired_parts = sorted(n for n in extra if rparts.get(n) and n not in accepted_parts)
    if retired_parts:
        print("added by the split by assumption, used by a composed model; legacy reference "
              "retired 17 Nov 2026 (%d): %s"
              % (len(retired_parts), ", ".join(n.rsplit(".", 1)[1] for n in retired_parts)))
    unused_parts = sorted(n for n, okk in rparts.items() if not okk)
    if unused_parts:
        print("added `parts_<v>` that no composed model uses (%d):" % len(unused_parts), unused_parts)
    accepted_parts += retired_parts
    new_cmp = {n: t for n, t in new.items() if n not in accepted_parts}
    if set(old) != set(new_cmp):
        ok = False
        print("only before:", sorted(set(old) - set(new_cmp))[:10])
        print("only after:", sorted(set(new_cmp) - set(old))[:10])
    changed = [n for n in old if n in new and old[n] != new[n]]
    conv = converted()
    conv.update(mconv)
    overlap = sorted(set(conv) & set(rconv))
    if overlap:
        raise SystemExit("in both the equality-theorem and the retired-engine groups: %s" % overlap[:5])
    # Task 33 (14 Nov 2026): docstring-only corrections, never a statement/body exception.
    docstring_only = {'MobilityMatters.Survey.Gathering.Models.model_two_lights_program_lights', 'MobilityMatters.Survey.Gathering.Models.model_lights_ssync_selfstab_program_lights', 'MobilityMatters.Survey.Gathering.Models.model_fcom_sequential_program_lights', 'MobilityMatters.Survey.Gathering.Models.model_two_fcom_ssync_program_lights'}
    def without_comments(text):
        text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        return " ".join(text.split())
    doc_ok = [n for n in changed if n in docstring_only
              and without_comments(old[n]) == without_comments(new[n])]
    if doc_ok:
        print("registered docstring-only changes (%d):" % len(doc_ok), doc_ok)
    changed = [n for n in changed if n not in doc_ok]
    accepted = [n for n in changed if conv.get(n)]
    # composed models of the three retired engines: accepted without an equality theorem
    composed = [n for n in changed if rconv.get(n)]
    conv.update(rconv)
    # the `model_<v>_teamAt` of a converted matter model: its statement is unchanged, its proof
    # names the new assembler's `assembleT_teamAt` (13 Nov 2026)
    team_ok = [n for n in changed if n.endswith("_teamAt") and conv.get(n[:-len("_teamAt")])
               and statement(old[n]) == statement(new[n])]
    if team_ok:
        print("teamAt proofs of the converted models, statements unchanged (%d)" % len(team_ok))
    changed = [n for n in changed if not conv.get(n) and n not in team_ok]
    if accepted:
        print("converted by the split by assumption, each with its equality theorem (%d): %s"
              % (len(accepted), ", ".join(n.rsplit(".", 1)[1] for n in accepted)))
    if composed:
        print("composed by the split by assumption; legacy reference retired 17 Nov 2026, no equality "
              "theorem (%d): %s" % (len(composed), ", ".join(n.rsplit(".", 1)[1] for n in composed)))
    missing = [n for n, okk in conv.items() if not okk and n not in rconv]
    if missing:
        ok = False
        print("converted but without its equality theorem (%d):" % len(missing), missing)
    not_composed = [n for n, okk in rconv.items() if not okk]
    if not_composed:
        ok = False
        print("of a retired engine's family but not composed (%d):" % len(not_composed), not_composed)
    by_design = [n for n in changed if n in CHANGED_BY_DESIGN]
    stale = sorted(CHANGED_BY_DESIGN - set(by_design))
    changed = [n for n in changed if n not in CHANGED_BY_DESIGN]
    if by_design:
        print("changed by design (CHANGED_BY_DESIGN, %d): %s" % (len(by_design), by_design))
    if stale:
        ok = False
        print("CHANGED_BY_DESIGN entries that did not change:", stale)
    if changed:
        ok = False
        print("changed (%d):" % len(changed), changed[:10])
    print("%d generated model declarations: %s" % (
        len(old), ("IDENTICAL" + (" but the %d converted ones" % len(accepted) if accepted else "")
                   + (" and the %d composed ones whose legacy reference is retired" % len(composed)
                      if composed else "")
                   + (" and the %d listed exceptions" % len(by_design) if by_design else ""))
        if ok else "DIFFERENT"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
