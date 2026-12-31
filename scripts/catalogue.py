#!/usr/bin/env python3
"""Build ASSUMPTIONS.md: every assumption of the Mobility Matters atlas and its Lean
formalisation.

Reads the atlas data (../MobilityMatters/data) and the tags in the Lean sources:
  -- atlas: <model-or-problem>/<axis>/<value>   before the defining declaration
  -- result: <exact text of a result's `assumes` entry>
Run from anywhere:  python3 Lean/scripts/catalogue.py
"""
import glob
import json
import os
import re
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.dirname(HERE)
DATA = os.path.join(os.path.dirname(LEAN), "MobilityMatters", "data")
SRC = os.path.join(LEAN, "MobilityMatters")

DECL = re.compile(
    r"^(?:noncomputable\s+|private\s+|protected\s+)*"
    r"(def|theorem|lemma|abbrev|structure|inductive|class|instance)\s+([^\s:(\[{]+)"
)

# Theorems showing that the atlas order on an axis is sound (or that it is not).
ORDER = {
    "mobile-agents-on-graphs/dynamics": "Graphs.Dynamics.monotone",
    "mobile-agents-on-graphs/direction": "Graphs.stronglyConnected_of_connected",
    "mobile-agents-on-graphs/count": "Graphs.AtMostNodes.anyCount",
    "mobile-agents-on-graphs/ids": "Graphs.Ids.solvable_mono",
    "mobile-agents-on-graphs/algorithm": "Graphs.DeterministicStep.toRandomized",
    "mobile-agents-on-graphs/faults": "Graphs.NoFaults.crash, Graphs.CrashFaults.weakByzantine, "
    "Graphs.WeakByzantine.strongByzantine",
    "mobile-agents-on-graphs/communication": "Graphs.localReadable_eq_hop_zero, "
    "Graphs.hopReadable_mono, Graphs.hopReadable_eq_global, Graphs.silentView_eq_card_local",
    "mobile-agents-on-graphs/initial": "Graphs.not_rooted_and_dispersed",
    "mobile-agents-on-graphs/topology": "Graphs.IsTreeTopology.isBipartite, "
    "Graphs.IsGrid.isBipartite, Graphs.IsHypercube.isBipartite (order is *incomplete*)",
    "mobile-agents-on-graphs/timing": "Schedule.fsyncAsAsync, Schedule.fsyncAsAsync_isEpoch",
    "mobile-robots-in-the-plane/scheduler": "Schedule.IsFSync.isSSync, "
    "Schedule.IsSequential.isSSync, Schedule.not_isSequential_and_isFSync, "
    "Schedule.fsyncAsAsync_cmAtomic",
    "mobile-robots-in-the-plane/frames": "Plane.Frames.monotone, "
    "Plane.compass_iff_oneAxis_and_chirality",
    "mobile-robots-in-the-plane/body": "Plane.FatConfig.injective",
    "mobile-robots-in-the-plane/movement": "Plane.RigidMove.nonRigid",
    "mobile-robots-in-the-plane/multiplicity": "Plane.weakSnapshot_of_strong, "
    "Plane.plainSnapshot_of_weak",
    "mobile-robots-in-the-plane/visibility": "Plane.seesLimited_of_unlimited",
    "mobile-robots-in-the-plane/memory": "Plane.LUMI_subsumes, Plane.subsumes_OBLOT, "
    "Plane.FSTA_FCOM_incomparable",
    "mobile-robots-in-the-plane/faults": "Plane.PlaneNoFaults.crash, Plane.PlaneCrash.byzantine",
    "mobile-robots-in-the-plane/ids": "Plane.anonymous_iff_homonymous_one",
    "programmable-matter/orientation": "Matter.CommonDirection.full_of_chirality, "
    "Matter.FullOrientation.commonDirection, Matter.FullOrientation.flip_eq",
    "programmable-matter/scheduler": "Matter.SequentialScheduler.atomic, "
    "Matter.SequentialScheduler.strong",
    "programmable-matter/connectivity": "Matter.StaysConnected.connectedAtEnds",
    "search-in-geometric-domains/speeds": "Search.EqualSpeeds.distinct",
    "search-in-geometric-domains/communication": "Search.FaceToFace.senderReceiver, "
    "Search.SenderReceiver.wireless",
    "search-in-geometric-domains/faults": "Search.NoFaults.crash, Search.CrashFaults.byzantine",
    "exploration/termination": "Problems.Termination.goal_anti",
    "exploration-recolourable/termination": "Problems.Termination.goal_anti",
    "exploration/knowledge": "Problems.KnowsMap.card_eq, Problems.KnowsExactN.boundN",
    "exploration/markers": "Problems.onePebble_iff",
    "exploration/advice": "Problems.forAll_some",
    "exploration-recolourable/recolouring": "Problems.Recolouring.allows_mono",
    "exploration-recolourable/colouring": "Problems.AdversarialColouring.uniform, "
    "Problems.UniformColouring.designer",
    "exploration-recolourable/view": "Problems.ownView_of_neighbourView",
    "exploration-recolourable/memory": "Problems.ObliviousAgent.toFinite",
    "exploration-recolourable/network": "Problems.IsTreeNetwork.isCactus",
    "exploration-luminous/visibility": "Problems.ballView_mono",
    "exploration-luminous/chirality": "Problems.snapshotUpTo_subgroup",
    "exploration-luminous/scheduler": "Schedule.IsFSync.isSSync",
    "exploration-luminous/goal": "Problems.ExploreInfinitelyOften.perpetual",
    "rendezvous/graph-size": "Problems.FiniteGraph.locallyFinite, "
    "Problems.LocallyFiniteGraph.countable",
    "treasure-hunt/graph-size": "Problems.FiniteGraph.locallyFinite, "
    "Problems.LocallyFiniteGraph.countable",
    "rendezvous/start": "Problems.simultaneous_iff_delay_zero",
    "treasure-hunt/help": "Problems.NoHelp.withAdvice",
    "gathering/team": "Problems.gatherAny_iff",
    "evacuation/goal": "Problems.queenTime_le_evacTime, Problems.searchTime_le_queenTime",
    "linear-search/goal": "Problems.searchTime_le_queenTime, Problems.queenTime_le_evacTime",
    "evacuation/domain": "Search.diskExit_any",
    "hybrid-shape-formation/space": "Problems.triToFCC_adj, Problems.triToFCC_node",
    "centralised-transformations/mechanism": "Problems.RotationMove.rotationOrSliding",
}

# Values that are deliberately not formalised, with the reason.
NOT_FORMALISED = {}


def scan_lean():
    atlas, result, problem = defaultdict(list), defaultdict(list), defaultdict(list)
    for path in sorted(glob.glob(os.path.join(SRC, "**", "*.lean"), recursive=True)):
        rel = os.path.relpath(path, LEAN)
        lines = open(path, encoding="utf-8").read().split("\n")
        ns = []
        last_decl = None
        for i, line in enumerate(lines):
            m = re.match(r"^namespace\s+(\S+)", line)
            if m:
                ns.append(m.group(1))
            m = DECL.match(line)
            if m:
                last_decl = m.group(2)
        # second pass to resolve tags
        last_decl = None
        for i, line in enumerate(lines):
            m = DECL.match(line)
            if m:
                last_decl = m.group(2)
            t = re.match(r"^\s*-- (atlas|result|problem): (.+)$", line)
            if not t:
                continue
            name, where = None, i + 1
            j, in_doc = i + 1, False
            while j < len(lines):
                s = lines[j].strip()
                if in_doc:
                    if s.endswith("-/"):
                        in_doc = False
                    j += 1
                    continue
                if s.startswith("--") or s == "":
                    j += 1
                    continue
                if s.startswith("/--"):
                    in_doc = not s.endswith("-/")
                    j += 1
                    continue
                m = DECL.match(s)
                if m:
                    name, where = m.group(2), j + 1
                break
            if name is None:  # a tag inside a definition (e.g. a match arm)
                name = last_decl
            short = ns[0].replace("MobilityMatters.", "") if ns else ""
            full = f"{short}.{name}" if short and not name.startswith(short + ".") else name
            entry = (full, f"{rel}:{where}")
            {"atlas": atlas, "result": result, "problem": problem}[t.group(1)][
                t.group(2).strip()].append(entry)
    return atlas, result, problem


def lean_cell(entries):
    return "<br>".join(f"`{n}` ([{loc.split(':')[0].split('/')[-1]}:{loc.split(':')[1]}]({loc.replace(':', '#L')}))"
                       for n, loc in entries)


def md_escape(s):
    return s.replace("|", "\\|").replace("\n", " ")


REPS = {}
_rp = os.path.join(LEAN, "data", "representatives.json")
if os.path.exists(_rp):
    REPS = json.load(open(_rp, encoding="utf-8"))


def rep_cell(key):
    r = REPS.get(key)
    if not r:
        return ""
    where = f" (`{r['variant']}`)" if r.get("variant") else " (no catalogued setting yet)"
    return f"{r['problem_name']}{where}"


def index_cell(r):
    """The Lean column of one value, from its entry of `assumption_index.resolve_all`."""
    def one(x):
        return f"`{x['decl']}` ([{x['file'].split('/')[-1]}:{x['line']}]({x['file']}#L{x['line']}))"
    if r["canonical"]:
        cell = one(r["canonical"])
        if r["status"] == "mapped":
            cell += " (untagged; reviewed index)"
        if r["alternatives"]:
            cell += "<br>alternatives: " + "; ".join(one(a) for a in r["alternatives"])
        return cell
    if r["status"] == "missing":
        m = r["missing"]
        return ("**missing**: " + md_escape(m["reason"])
                + (" Tasks: " + ", ".join(f"#{i}" for i in m["tasks"]) + "." if m["tasks"] else ""))
    return "**not yet formalised** (unreviewed)"


def axis_rows(owner, axis, atlas, index=None):
    rows, done, total = [], 0, 0
    for v in axis["values"]:
        key = f"{owner}/{axis['id']}/{v['id']}"
        total += 1
        ent = atlas.get(key, [])
        r = (index or {}).get(key)
        if r is not None:
            done += bool(r["canonical"])
            cell = index_cell(r)
        elif ent:
            done += 1
            cell = lean_cell(ent)
        else:
            cell = NOT_FORMALISED.get(key, "**not yet formalised**")
        rows.append(
            f"| `{v['id']}` | {v.get('level', '')} | {md_escape(v.get('definition', v.get('label', '')))} | "
            f"{cell} | {rep_cell(key)} |"
        )
    return rows, done, total


def main():
    import assumption_index
    atlas, result, problem = scan_lean()
    # every key through the reviewed index: fails on an ambiguous or stale entry (repair 5, 23 Nov 2026)
    index = assumption_index.resolve_all(assumption_index.survey_keys(DATA), atlas, root=LEAN)
    status = assumption_index.counts(index)
    out, tot_done, tot_all = [], 0, 0
    body = []
    known_keys = set()

    def emit_axes(owner, axes, title):
        nonlocal tot_done, tot_all
        body.append(f"\n## {title}\n")
        for ax in axes:
            rows, d, t = axis_rows(owner, ax, atlas, index)
            tot_done += d
            tot_all += t
            for v in ax["values"]:
                known_keys.add(f"{owner}/{ax['id']}/{v['id']}")
            body.append(f"\n### `{ax['id']}`: {ax['name']}  ({d}/{t})\n")
            order = ORDER.get(f"{owner}/{ax['id']}")
            if order:
                body.append(f"Order / relations proved: {', '.join(f'`{x.strip()}`' for x in order.split(','))}\n")
            body.append("| value | level | atlas definition | Lean | example problem (catalogued setting) |\n"
                        "| --- | --- | --- | --- | --- |")
            body.extend(rows)

    models = sorted(glob.glob(os.path.join(DATA, "models", "*.json")))
    for p in models:
        m = json.load(open(p, encoding="utf-8"))
        emit_axes(m["id"], m["axes"], f"Model: {m['name']}")
    body.append("\n# Problem-specific axes\n")
    for p in sorted(glob.glob(os.path.join(DATA, "problems", "**", "*.json"), recursive=True)):
        pr = json.load(open(p, encoding="utf-8"))
        if pr.get("axes"):
            emit_axes(pr["id"], pr["axes"], f"Problem: {pr.get('name', pr['id'])} (`{pr['id']}`)")

    # Result-level assumptions
    assumes, pre = Counter(), Counter()
    where = defaultdict(set)
    for p in sorted(glob.glob(os.path.join(DATA, "problems", "**", "*.json"), recursive=True)):
        pr = json.load(open(p, encoding="utf-8"))
        for var in pr.get("variants", []):
            for r in var.get("results", []):
                for a in r.get("assumes", []) or []:
                    assumes[a] += 1
                    where[a].add(pr["id"])
            for lb in var.get("lower_bounds", []):
                for a in lb.get("preconditions", []) or []:
                    pre[a] += 1
    mapped = sum(1 for a in assumes if a in result)
    body.append("\n# Assumptions stated on individual results (`assumes`)\n")
    body.append(
        "These are not axes: knowledge or model details that one algorithm needs. "
        f"{len(assumes)} distinct entries; {mapped} are tagged with a Lean definition "
        "(the recurring model-level ones). The rest are instance-, parameter- or "
        "algorithm-specific (e.g. *specific initial positions and colours*, "
        "*fewer than 25 states*) and are formalised only together with the result "
        "they belong to.\n"
    )
    body.append("| assumption | uses | problems | Lean |\n| --- | --- | --- | --- |")
    for a, c in sorted(assumes.items(), key=lambda x: (-(x[0] in result), -x[1], x[0])):
        body.append(f"| {md_escape(a)} | {c} | {', '.join(sorted(where[a]))} | "
                    f"{lean_cell(result[a]) if a in result else ''} |")
    body.append(
        f"\nLower-bound `preconditions` ({len(pre)} distinct) describe the instance or "
        "theorem a lower bound uses, not an assumption of the model; they are listed "
        "in `result-preconditions.tsv`.\n"
    )
    with open(os.path.join(LEAN, "result-preconditions.tsv"), "w", encoding="utf-8") as f:
        f.write("uses\tprecondition\n")
        for a, c in sorted(pre.items(), key=lambda x: (-x[1], x[0])):
            f.write(f"{c}\t{a}\n")

    stray = sorted(set(atlas) - known_keys)
    head = [
        "# Assumptions of Mobility Matters, formalised in Lean",
        "",
        "Generated by `scripts/catalogue.py` from `../MobilityMatters/data` and the `-- atlas:` / "
        "`-- result:` tags in `MobilityMatters/`. Do not edit by hand.",
        "",
        f"**Axis values formalised: {tot_done} / {tot_all}.** "
        f"Result-level assumptions tagged: {mapped} / {len(assumes)}.",
        "",
        f"Axis values by source (`scripts/assumption_index.py`, `data/assumption-index.json`): "
        f"{status.get('tagged', 0)} with one `-- atlas:` tag, {status.get('chosen', 0)} with several tags and a reviewed "
        f"choice, {status.get('mapped', 0)} untagged with a reviewed declaration in a specialised engine, "
        f"{status.get('missing', 0)} missing in Lean (with the hub tasks that would supply them), "
        f"{status.get('unreviewed', 0)} unreviewed.",
        "",
        "Every axis value is one assumption. The *level* is the atlas's: 0 assumes "
        "nothing, higher is stronger, equal levels are alternatives. "
        "`MobilityMatters.AtlasAxis` formalises this order; "
        "the *Order / relations* line names the theorems that check it against "
        "the formal definitions.",
    ]
    if stray:
        head += ["", "Tags with no matching atlas value: " + ", ".join(f"`{s}`" for s in stray)]
    with open(os.path.join(LEAN, "ASSUMPTIONS.md"), "w", encoding="utf-8") as f:
        f.write("\n".join(head + body) + "\n")
    print(f"axis values {tot_done}/{tot_all}; results {mapped}/{len(assumes)}; stray {stray}; index {status}")


if __name__ == "__main__":
    main()
