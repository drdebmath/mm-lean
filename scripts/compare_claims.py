#!/usr/bin/env python3
"""Check that splitting the claims changed no declaration (12 Nov 2026).

Reads the single `Claims.lean` of a git revision (default `e87ac5cd`, the last commit before the
split) and the per-family files of a directory (default the library's
`MobilityMatters/Formalization`, i.e. `Claims/<Family>.lean`), and compares

* the set of (full name, declaration text) of every `def`/`theorem`/`abbrev`, the text running
  from the declaration line to the next blank line, with its docstring and comment lines above;
* each family's body (`namespace <family>` … `end <family>`), byte for byte.

Exit status 0 iff both are equal.

Usage: compare_claims.py [--rev REV] [--dir DIR]
       compare_claims.py --diff REV [--dir DIR]

`--diff REV` (19 Nov 2026) is the check a coordinator 2b needs: it compares the per-family
`Claims/**/*.lean` files of git revision REV with those of the working tree (or DIR) and lists
the declarations removed, added, changed in statement, and changed in comments/docstring only.
It is a report, not a gate: exit status 0 always (1 on a parse error).
"""
import argparse
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def decls(text):
    """(full name, text) of every declaration, with the comments and docstring above it."""
    out = {}
    ns = []
    lines = text.split("\n")
    pending = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^namespace (\S+)$", line)
        if m:
            ns.append(m.group(1)); pending = []; i += 1; continue
        if line.startswith("section "):
            pending = []; i += 1; continue
        m = re.match(r"^end (\S+)$", line)
        if m:
            if ns and ns[-1] == m.group(1):
                ns.pop()
            pending = []; i += 1; continue
        m = re.match(r"^(?:noncomputable )?(?:def|theorem|abbrev) (\S+)", line)
        if m:
            body = [line]
            j = i + 1
            while j < len(lines) and lines[j].strip():
                body.append(lines[j]); j += 1
            name = ".".join(ns + [m.group(1)])
            if name in out:
                raise SystemExit("duplicate declaration %s" % name)
            out[name] = "\n".join(pending + body)
            pending = []
            i = j
            continue
        if line.strip():
            pending.append(line)
        else:
            if pending and not pending[-1].startswith(("/--", "--")):
                pending = []
        i += 1
    return out


def bodies(text):
    """family namespace -> its body, for the namespaces directly under `Claims`."""
    out = {}
    for m in re.finditer(r"^namespace (?!Claims$)(\w+)\n(.*?)^end \1$", text, re.M | re.S):
        if m.group(1) != "Claims":
            out[m.group(1)] = m.group(2)
    return out


def pieces(text):
    """family -> (header lines, {variant: its `section` block}), from one or several files."""
    out = {}
    for m in re.finditer(r"^namespace (?!Claims$)(\w+)\n(.*?)^end \1$", text, re.M | re.S):
        fam, body = m.group(1), m.group(2)
        i = body.find("\nsection ")
        header = body[:i + 1] if i >= 0 else body
        secs = {s.group(1): s.group(0) for s in
                re.finditer(r"^section (\w+)\n.*?^end \1$", body, re.M | re.S)}
        h, sec = out.get(fam, (header, {}))
        if h != header:
            h = "HEADERS DIFFER"
        dup = set(sec) & set(secs)
        if dup:
            raise SystemExit("variant section twice: %s %s" % (fam, sorted(dup)))
        sec.update(secs)
        out[fam] = (h, sec)
    return out


# Declarations changed **by design** since the split, each with its date and reason; the comparison
# accepts exactly these (each must have changed, and its variant's `section` may differ), and
# every other declaration must be identical.
CHANGED_BY_DESIGN = {
    # 13 Nov 2026, defect queue item 34 (hub task 8): the start of `ring-oblivious-async-stop` is
    # the adversary's, towerless ([Datta2013Local] Definition 2.1), and the two rows on the number
    # of robots are stated uniformly per ring size (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`)
    "Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_oblivious_async_stop_0":
        ("exploration_luminous", "ring_oblivious_async_stop"),
    "Claims.exploration_luminous.obligation_optimal_agents_ring_oblivious_async_stop":
        ("exploration_luminous", "ring_oblivious_async_stop"),
}


# 14 Nov 2026, hub task 27: live-survey refresh of exactly two variants.
# Existing declaration bodies are unchanged; these are source documentation edits.
CHANGED_BY_DESIGN.update({'Claims.exploration.obligation_Adamson2026Exploration_temporal_offline_3': ('exploration', 'temporal_offline'), 'Claims.exploration.obligation_lb_Carnevale2026Hiding_temporal_offline_1': ('exploration', 'temporal_offline'), 'Claims.exploration.obligation_optimal_time_temporal_offline': ('exploration', 'temporal_offline'), 'Claims.exploration.open_temporal_offline_exploration_0': ('exploration', 'temporal_offline'), 'Claims.exploration.open_temporal_offline_exploration_1': ('exploration', 'temporal_offline'), 'Claims.treasure_hunt.obligation_TaShma2014Deterministic_finite_0': ('treasure_hunt', 'finite'), 'Claims.treasure_hunt.obligation_Xin2007Faster_finite_1': ('treasure_hunt', 'finite'), 'Claims.treasure_hunt.open_finite_treasure_hunt_0': ('treasure_hunt', 'finite')})
# Two unreadable parametric result bounds and one text-only open placeholder.
ADDED_BY_DESIGN = {'Claims.exploration.obligation_Bastide2025Improved_temporal_offline_4': ('exploration', 'temporal_offline'), 'Claims.treasure_hunt.obligation_Xin2026Faster_finite_2': ('treasure_hunt', 'finite'), 'Claims.treasure_hunt.open_finite_treasure_hunt_2': ('treasure_hunt', 'finite')}


# 14 Nov 2026, hub task 36: ten colour-optimality rows the survey records as a constant order or
# an interval (`COLOUR_ORDER_OPTIMALITY` of `scripts/formalize.py`) are now stated.  Each was a
# comment block before; the comparison attaches a comment block to the declaration after it, so
# the declaration that followed each one loses those comment lines and nothing else
# (`COMMENT_ONLY`: checked below, the text without its `--` lines must be identical).
_TASK36 = [("gathering", "two_fcom_rigid", "open_two_fcom_rigid_gathering_0"),
           ("gathering", "lights_async", "open_lights_async_gathering_0"),
           ("mutual_visibility", "lights_async_time", "obligation_optimal_time_lights_async_time"),
           ("mutual_visibility", "lights_fsync_chirality",
            "open_lights_fsync_chirality_mutual_visibility_0"),
           ("mutual_visibility", "fat", "open_fat_mutual_visibility_0"),
           ("mutual_visibility", "crash", "open_crash_mutual_visibility_0"),
           ("mutual_visibility", "crash_one_axis", "open_crash_one_axis_mutual_visibility_0"),
           ("mutual_visibility", "crash_ssync", "open_crash_ssync_mutual_visibility_0"),
           ("uniform_circle_formation", "opaque_lights", "obligation_optimal_time_opaque_lights"),
           ("uniform_circle_formation", "opaque_lights_fsync",
            "obligation_optimal_time_opaque_lights_fsync")]
ADDED_BY_DESIGN.update({"Claims.%s.obligation_optimal_colours_%s" % (f, v): (f, v)
                        for f, v, _ in _TASK36})
COMMENT_ONLY = {"Claims.%s.%s" % (f, n): (f, v) for f, v, n in _TASK36}
# hub task 323 (ruling of 23 Nov 2026): the Dieudonne ssync row on the source's team class n ≥ 3, n ∉ {4, 6, 8}
CHANGED_BY_DESIGN['Claims.uniform_circle_formation.obligation_Dieudonne2008Circle_ssync_0'] = ('uniform_circle_formation', 'ssync')
# hub task 251 (ruling of 22 Nov 2026): colours optimality restated to three-robot teams
CHANGED_BY_DESIGN['Claims.exploration_luminous.obligation_optimal_colours_torus_fsync_perpetual_chirality'] = ('exploration_luminous', 'torus_fsync_perpetual_chirality')
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 14 Nov 2026, hub task 38: the five "No pebbles." colour rows of `collision-free-exploration`
# are stated (`ColourComplexityIs M 0`); four following declarations lose the comment block that
# was attached to them (the fifth, of `map_graphs`, is followed by a comment-only row).
_F38 = "collision_free_exploration"
ADDED_BY_DESIGN.update({"Claims.%s.obligation_optimal_colours_%s" % (_F38, v): (_F38, v)
                        for v in ("map_trees", "map_graphs", "labelled_trees", "labelled",
                                  "two_radius_2")})
COMMENT_ONLY.update({"Claims.%s.%s" % (_F38, n): (_F38, v) for v, n in [
    ("map_trees", "obligation_optimal_time_map_trees"),
    ("labelled_trees", "obligation_optimal_time_labelled_trees")]})
# 18 Nov 2026, hub task 187 (ruling of 18 Nov): both open rows of `two_radius_2` become NOT STATED
# (OPEN_NOT_STATED of `scripts/formalize.py`): open_0 negated Papin2026 Thm 9.1, open_1 was `True`.
REMOVED_BY_DESIGN = {"Claims.%s.open_two_radius_2_collision_free_exploration_%d" % (_F38, i): (_F38, "two_radius_2")
                     for i in (0, 1)}
CHANGED_BY_DESIGN.update(COMMENT_ONLY)
# 18 Nov 2026, hub task 191 (APPROVAL #191): the six impossibility rows of `base` and `single`
# are restated over the concrete model (`CONCRETE_QUESTION_ON` of `scripts/formalize.py`), and
# their three open rows (`True`) become NOT STATED (`OPEN_NOT_STATED`).
REMOVED_BY_DESIGN.update({"Claims.deciding_agents.open_%s_deciding_agents_%d" % (v, i):
                          ("deciding_agents", v) for v, i in (("base", 0), ("single", 0),
                                                              ("single", 1))})
CHANGED_BY_DESIGN.update({"Claims.deciding_agents.%s_%s" % (n, v): ("deciding_agents", v)
                          for v in ("base", "single")
                          for n in ("obligation_optimal_memory", "obligation_optimal_time")})
CHANGED_BY_DESIGN.update({"Claims.deciding_agents.obligation_lb_Fraigniaud2017Decidability_%s_0" % v:
                          ("deciding_agents", v) for v in ("base", "single")})
# 18 Nov 2026, hub task 192 (ruling of 18 Nov 2026 on CONTRACT #192): the three impossibility
# rows of `single-size` and the result of `single-map` are restated over the concrete model
# (`CONCRETE_QUESTION_ON`); the open row of `single-size` (`True`) and the three rows of
# `single-whiteboards` (no model) become NOT STATED (`OPEN_NOT_STATED`, `RESULT_NOT_STATED`).
REMOVED_BY_DESIGN.update({"Claims.deciding_agents.open_single_size_deciding_agents_0":
                          ("deciding_agents", "single_size")})
REMOVED_BY_DESIGN.update({"Claims.deciding_agents.%s" % n: ("deciding_agents", "single_whiteboards")
                          for n in ("obligation_Izumi2022Deciding_single_whiteboards_0",
                                    "obligation_lb_Izumi2022Deciding_single_whiteboards_0",
                                    "obligation_optimal_memory_single_whiteboards")})
CHANGED_BY_DESIGN.update({"Claims.deciding_agents.%s" % n: ("deciding_agents", "single_size")
                          for n in ("obligation_lb_Fraigniaud2017Decidability_single_size_0",
                                    "obligation_optimal_memory_single_size",
                                    "obligation_optimal_time_single_size")})
CHANGED_BY_DESIGN["Claims.deciding_agents.obligation_Fraigniaud2017Decidability_single_map_0"] = (
    "deciding_agents", "single_map")
# 18 Nov 2026, hub task 193 (rulings of 15:42 and 16:45): the rows of `verification` are stated over
# the hand-written model `axes_verification` + `MAV` (`CONCRETE_QUESTION_ON`); the lower bound and
# the theorem `verifyAssumptions_verification` are new, open 1 is NOT STATED (`OPEN_NOT_STATED`).
CHANGED_BY_DESIGN.update({"Claims.deciding_agents.%s" % n: ("deciding_agents", "verification")
                          for n in ("obligation_optimal_memory_verification",
                                    "obligation_optimal_time_verification",
                                    "open_verification_deciding_agents_0")})
ADDED_BY_DESIGN.update({"Claims.deciding_agents.%s" % n: ("deciding_agents", "verification")
                        for n in ("obligation_lb_Bampas2018Mobile_verification_0",
                                  "verifyAssumptions_verification")})
REMOVED_BY_DESIGN["Claims.deciding_agents.open_verification_deciding_agents_1"] = (
    "deciding_agents", "verification")
# 19 Nov 2026, hub task 186 (rulings of 18 Nov 2026, commit A): R4 and R6 of `two_presence` are
# stated on the simultaneous starts (`INSTANCE_CLASS`); R12, open_1 of `two_presence_pebbles`, is
# NOT STATED (`OPEN_NOT_STATED`).  The colour optimality of `two_presence_pebbles` and its
# bipartite variant (survey status "gap", hub tasks 186 R9 and 187 B3) keep their conjunction;
# both rows are ADDED_BY_DESIGN already (hub task 37).
CHANGED_BY_DESIGN.update({"Claims.%s.%s" % (_F38, n): (_F38, "two_presence")
                          for n in ("obligation_lb_Das2025Collisionfree_two_presence_0",
                                    "obligation_optimal_time_two_presence")})
REMOVED_BY_DESIGN["Claims.%s.open_two_presence_pebbles_collision_free_exploration_1" % _F38] = (
    _F38, "two_presence_pebbles")
# 19 Nov 2026, hub tasks 186 and 187 (commit B, finding E2): the three variants of
# [Das2025Collisionfree] record `knowledge = exact-n`; the assumption lists and the docstrings of
# the result rows that quote them change (text only).
CHANGED_BY_DESIGN.update({"Claims.%s.%s" % (_F38, n): (_F38, v) for v, n in [
    ("two_presence", "assumptions_two_presence"),
    ("two_presence_pebbles", "assumptions_two_presence_pebbles"),
    ("two_presence_pebbles", "obligation_Das2025Collisionfree_two_presence_pebbles_0"),
    ("two_presence_pebbles_bipartite", "assumptions_two_presence_pebbles_bipartite"),
    ("two_presence_pebbles_bipartite",
     "obligation_Das2025Collisionfree_two_presence_pebbles_bipartite_0")]})
# 19 Nov 2026, hub task 203 (ruling of 19 Nov 2026): four upper rows of `crash_grid` and
# `crash_grid_oriented` are NOT STATED (`RESULT_NOT_STATED`: square grid, orientation, known n),
# restated by planned task 354 (and 141). Comment-only changes are not compared.
REMOVED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", v) for v, n in [
    ("crash_grid", "obligation_Banerjee2024UnorientedGrids_crash_grid_0"),
    ("crash_grid_oriented", "obligation_Banerjee2024UnorientedGrids_crash_grid_oriented_0"),
    ("crash_grid_oriented", "obligation_Banerjee2025OrientedGridsFT_crash_grid_oriented_1"),
    ("crash_grid_oriented", "obligation_optimal_memory_crash_grid_oriented")]})
# 19 Nov 2026, hub task 197 (ruling of 19 Nov 2026, item 6): both open rows of `async` (`True`)
# become NOT STATED (`OPEN_NOT_STATED`).
REMOVED_BY_DESIGN.update({"Claims.dispersion.open_async_dispersion_%d" % i: ("dispersion", "async")
                          for i in (0, 1)})
# 19 Nov 2026, hub task 200 (ruling of 19 Nov 2026, R1 and R5): the [Banerjee2025OrientedGridsFT] row
# of `byzantine_grid` and its time optimality are NOT STATED (`RESULT_NOT_STATED`), restated after
# planned task 354 (FU-1) and FU-2.
REMOVED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", "byzantine_grid")
                          for n in ("obligation_Banerjee2025OrientedGridsFT_byzantine_grid_0",
                                    "obligation_optimal_time_byzantine_grid")})

# 19 Nov 2026, hub task 210 (ruling of 19 Nov 2026, item 1): the [Kumar2026Grid] row of
# `grid_oriented` and both its optimality rows are NOT STATED (`RESULT_NOT_STATED`: square grid,
# orientation), restated unchanged by planned task 354.
REMOVED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", "grid_oriented")
                          for n in ("obligation_Kumar2026Grid_grid_oriented_0",
                                    "obligation_optimal_memory_grid_oriented",
                                    "obligation_optimal_time_grid_oriented")})
# 19 Nov 2026, hub task 209 (ruling of 19 Nov 2026, item 1): the [Kshemkalyani2020Grids],
# [Banerjee2024UnorientedGrids] Thm 6 and [Himani2025TriangularGrids] rows of `grid` and its memory
# optimality are NOT STATED (`RESULT_NOT_STATED`: square grid, orientation, known n; triangular
# grids), restated by planned tasks 354 and 141 (H25: no triangular topology).
REMOVED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", "grid")
                          for n in ("obligation_Kshemkalyani2020Grids_grid_0",
                                    "obligation_Banerjee2024UnorientedGrids_grid_1",
                                    "obligation_Himani2025TriangularGrids_grid_2",
                                    "obligation_optimal_memory_grid")})

# 19 Nov 2026, hub task 199 (ruling of 19 Nov 2026, R1): the [Molla2021ByzantineGraphs] row of
# `byzantine` is NOT STATED (`RESULT_NOT_STATED`: agents not given n, GA-known-n; Byzantine agents
# may jump, GA-byz-move), restated after planned tasks 141 (extended) and 355.
REMOVED_BY_DESIGN["Claims.dispersion.obligation_Molla2021ByzantineGraphs_byzantine_0"] = (
    "dispersion", "byzantine")

# 19 Nov 2026, hub task 180 (ruling of 19 Nov 2026): R7 and R9 of `anonymous_small_team` (false in
# the model: entry port charged, D2) and R11, R14 of `connected` (no model) become NOT STATED.
REMOVED_BY_DESIGN.update({"Claims.collaborative_exploration.%s" % n: ("collaborative_exploration", v)
                          for v, n in (("anonymous_small_team", "obligation_Disser2019Pebbles_anonymous_small_team_0"),
                                       ("anonymous_small_team", "obligation_optimal_memory_anonymous_small_team"),
                                       ("connected", "obligation_Mutzari2026Competitive_connected_0"),
                                       ("connected", "open_connected_collaborative_exploration_0"))})

# 19 Nov 2026, hub task 194 (ruling of 19 Nov 2026 and its coordinator 2b): the three results of
# `dynamic_monotone` become NOT STATED (no model, no FTEA dynamics; row 0's diameter team class).
REMOVED_BY_DESIGN.update({"Claims.decontamination.obligation_Bar2026Monotone_dynamic_monotone_%d" % i:
                          ("decontamination", "dynamic_monotone") for i in (0, 1, 2)})
# 19 Nov 2026, hub task 195 (ruling of 19 Nov 2026, item 3, and its coordinator 2b): the result of
# `trees` becomes NOT STATED (no model, GA-map; the every-team form is false, #195 T3).
REMOVED_BY_DESIGN["Claims.decontamination.obligation_Barriere2002Capture_trees_0"] = (
    "decontamination", "trees")
# 25 Nov 2026, hub task 96 (coordinator ruling of 25 Nov 2026 on the step-1 contract): the result of
# `unknown_monotone` ([Ilcinkas2009Monotonicity] Thm 4) becomes NOT STATED (no writable whiteboards,
# GA-wb; the generated statement dropped mcs(G,v0) and was false at the old model).
REMOVED_BY_DESIGN["Claims.decontamination.obligation_Ilcinkas2009Monotonicity_unknown_monotone_0"] = (
    "decontamination", "unknown_monotone")
# 19 Nov 2026, hub task 185 (coordinator ruling of 19 Nov 2026): open_0 of `labelled` (the
# placeholder `True`) is NOT STATED (`OPEN_NOT_STATED`, R5; it was COMMENT_ONLY under hub task 38);
# the lower bound and the time optimality of `map_graphs` are stated with `∆*`
# (`SPANNING_TREE_ROWS` of `scripts/formalize.py`, hub task 62 step 2b, R11 and R13).
REMOVED_BY_DESIGN["Claims.%s.open_labelled_collision_free_exploration_0" % _F38] = (
    _F38, "labelled")
ADDED_BY_DESIGN.update({"Claims.%s.%s" % (_F38, n): (_F38, "map_graphs")
                        for n in ("obligation_lb_Czyzowicz2017Collisionfree_map_graphs_0",
                                  "obligation_optimal_time_map_graphs")})

# 19 Nov 2026, hub task 183 (ruling of 19 Nov 2026, item (4), coordinator 2b): the lower bound of
# `tree_global` ([Disser2020General] Thm 2.1, `TreeRevelationLower`, from #53) is stated
# (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`).
ADDED_BY_DESIGN["Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0"] = (
    "collaborative_exploration", "tree_global")
# 19 Nov 2026, hub task 182 (ruling of 19 Nov 2026, item 7): R7 and R10 of `tree_async_whiteboards`
# (no model: agent-written whiteboards not assembled, engine finding GA-wb) become NOT STATED.
REMOVED_BY_DESIGN.update({"Claims.collaborative_exploration.%s" % n: ("collaborative_exploration", "tree_async_whiteboards")
                          for n in ("obligation_Cosson2025Asynchronous_tree_async_whiteboards_0",
                                    "open_tree_async_whiteboards_collaborative_exploration_0")})

# 19 Nov 2026, hub task 181 (ruling of 19 Nov 2026): G1 of `graphs_global` (GA-map, GA-global), L1 of
# `large_global` (GA-global, GA-known-n; false for c > 2 by Thm 4.1 (ii)) and LL1 of `large_local`
# (GA-known-n) become NOT STATED (`RESULT_NOT_STATED`); the [Dereniowski2015Fast] lower bounds and Θ(D)
# optimality rows of both large variants are stated (`LARGE_TEAM_ROWS`, from #53).
REMOVED_BY_DESIGN.update({"Claims.collaborative_exploration.%s" % n: ("collaborative_exploration", v)
                          for v, n in (("graphs_global", "obligation_Cosson2023BFDN_graphs_global_0"),
                                       ("large_global", "obligation_Dereniowski2015Fast_large_global_0"),
                                       ("large_local", "obligation_Dereniowski2015Fast_large_local_0"))})
ADDED_BY_DESIGN.update({"Claims.collaborative_exploration.%s" % n: ("collaborative_exploration", v)
                        for v, n in (("large_global", "obligation_lb_Dereniowski2015Fast_large_global_0"),
                                     ("large_global", "obligation_optimal_time_large_global"),
                                     ("large_local", "obligation_lb_Dereniowski2015Fast_large_local_0"),
                                     ("large_local", "obligation_optimal_time_large_local"))})

# 19 Nov 2026, hub task 184 (ruling of 19 Nov 2026, items (4), (6), (8), coordinator 2b): the lower
# bound of `tree_n_agents` ([Disser2020General] Thm 2.5, `DepthSquaredLower`, from #53) is stated
# (`REVIEWED_LOWER_BOUNDS`), and so is the survey batch's [Fraigniaud2006Collective] row of
# `tree_n_agents` (Lemma 3.3, STATED ONLY, GA-global); R11 and R14 of `tree_whiteboards` (no model:
# agent-written whiteboards not assembled, engine finding GA-wb) become NOT STATED.
ADDED_BY_DESIGN.update({"Claims.collaborative_exploration.%s" % n: ("collaborative_exploration", "tree_n_agents")
                        for n in ("obligation_lb_Disser2020General_tree_n_agents_0",
                                  "obligation_Fraigniaud2006Collective_tree_n_agents_1")})
REMOVED_BY_DESIGN.update({"Claims.collaborative_exploration.%s" % n: ("collaborative_exploration", "tree_whiteboards")
                          for n in ("obligation_Fraigniaud2006Collective_tree_whiteboards_0",
                                    "open_tree_whiteboards_collaborative_exploration_0")})

# 19 Nov 2026, hub task 126 (APPROVAL #126 of 18 Nov 2026, (a)): the four positive rows of
# `mst-agents` are false in the current models (D1 output by node index, D2 weights not in the
# view) and are NOT STATED (`RESULT_NOT_STATED`) until planned hub task 142 restates them.
REMOVED_BY_DESIGN.update({"Claims.mst_agents.%s" % n: ("mst_agents", v) for n, v in (
    ("obligation_Kshemkalyani2024AgentLE_arbitrary_0", "arbitrary"),
    ("obligation_Kshemkalyani2025NearLinear_arbitrary_1", "arbitrary"),
    ("obligation_Kshemkalyani2024AgentLE_dispersed_0", "dispersed"),
    ("obligation_Chand2025Trees_dispersed_1", "dispersed"))})

# 19 Nov 2026, hub task 201 (ruling of 19 Nov 2026): the [Molla2020WeakRing] row of
# `byzantine_ring` and both optimality rows are NOT STATED (`RESULT_NOT_STATED`: GA-known-n,
# GA-follow, GA-byz-move), restated after planned tasks 141 (extended) and 355.
REMOVED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", "byzantine_ring")
                          for n in ("obligation_Molla2020WeakRing_byzantine_ring_0",
                                    "obligation_optimal_memory_byzantine_ring",
                                    "obligation_optimal_time_byzantine_ring")})
# 19 Nov 2026, hub task 253 (ruling of 18 Nov 2026, Q1): the [Gervasi2004Flocking] row of `basic`
# and its colours optimality are NOT STATED (`RESULT_NOT_STATED`, `OPTIMALITY_NOT_STATED`): the
# variant has no model (E1) and the source proves no convergence (sect. 5 p.337).
REMOVED_BY_DESIGN.update({"Claims.flocking.%s" % n: ("flocking", "basic")
                          for n in ("obligation_Gervasi2004Flocking_basic_0",
                                    "obligation_optimal_colours_basic")})
# 3 Dec 2026, hub task 373 2b (after #222/#278): [Georgiou2023OptimalCircle] Thm 3 of
# `disk_search_byzantine` and its tight time optimality are restated over `CertifiedSearch` for
# `3 ≤ k` (outside-observer certification at f = 1 requires k ≥ 3; baseline had `2 ≤ k`).
# [Czyzowicz2021Byzantine] Thm 1 of `line_byzantine` is restored with its exact `3 ≤ k`, ratio 9
# statement over `CertifiedSearch`.
CHANGED_BY_DESIGN.update({"Claims.evacuation.%s" % n: ("evacuation", "disk_search_byzantine")
                          for n in ("obligation_Georgiou2023OptimalCircle_disk_search_byzantine_0",
                                    "obligation_optimal_time_disk_search_byzantine")})
CHANGED_BY_DESIGN["Claims.linear_search.obligation_Czyzowicz2021Byzantine_line_byzantine_0"] = (
    "linear_search", "line_byzantine")
# 25 Nov 2026, hub task 279 (coordinator ruling of 23 Nov 2026): the [Chrobak2015GroupSearch]
# Theorem 4 row of `two_speeds` is restated from the ratio `9` to `9v` on `v ≥ 1/3` (its `9d` is
# a raw time; the model's ratio is time/(d/v)): a strengthening, reproved by `A*`.
CHANGED_BY_DESIGN["Claims.linear_search.obligation_Chrobak2015GroupSearch_two_speeds_0"] = (
    "linear_search", "two_speeds")
# 19 Nov 2026, hub task 301 (ruling of 19 Nov 2026, R1-R4): the four rows of online-exploration
# `planar` are NOT STATED (RESULT_NOT_STATED for result 0, lower 0 and the time optimality;
# OPEN_NOT_STATED for open 0): the family has no model (planned task 152).
REMOVED_BY_DESIGN.update({"Claims.online_exploration.%s" % n: ("online_exploration", "planar")
                          for n in ("obligation_Kalyanasundaram1994Constructing_planar_0",
                                    "obligation_lb_Baligacs2026Lower_planar_0",
                                    "obligation_optimal_time_planar",
                                    "open_planar_online_exploration_0")})
# 19 Nov 2026, hub task 221 (ruling of 19 Nov 2026, item 1): `σ` of [Czyzowicz2018Priority] is the
# number of servants, so Thm 1 is restated in the team (k >= 5) and Thm 5 is added (RNeedsAt).
CHANGED_BY_DESIGN["Claims.evacuation.obligation_Czyzowicz2018Priority_disk_priority_0"] = (
    "evacuation", "disk_priority")
ADDED_BY_DESIGN["Claims.evacuation.obligation_lb_Czyzowicz2018Priority_disk_priority_0"] = (
    "evacuation", "disk_priority")
# 19 Nov 2026, hub task 224 (ruling of 19 Nov 2026, items 1 and 2; APPROVAL #61 D2): Half-Chord of
# [Lamprou2020Fast] Thm 5 is restated per value of the fast robot's speed (V >= 2), and the lower
# bound is the #61 preview row (RNeedsOn on each slice, c in [2.745, 2.755)).
CHANGED_BY_DESIGN["Claims.evacuation.obligation_Lamprou2020Fast_disk_two_speeds_0"] = (
    "evacuation", "disk_two_speeds")
ADDED_BY_DESIGN["Claims.evacuation.obligation_lb_Lamprou2020Fast_disk_two_speeds_0"] = (
    "evacuation", "disk_two_speeds")
# 25 Nov 2026, hub task 93 (contract of 25 Nov 2026): [Georgiou2023WeightedLine] Thm 3.6 one weight at a
# time (RNeedsOn on each slice w = W), beside the unchanged RNeedsAt row.
ADDED_BY_DESIGN["Claims.evacuation.obligation_lb_Georgiou2023WeightedLine_line_weighted_wireless_0_per_weight"] = (
    "evacuation", "line_weighted_wireless")
# 25 Nov 2026, hub task 317 (ruling of 25 Nov 2026, C1): the [Derakhshandeh2016Universal] result, its
# lower bound and the time tightness of shape-formation-amoebots / universal are NOT STATED
# (RESULT_NOT_STATED: E1, and TB1, a matter program cannot read the target).
REMOVED_BY_DESIGN.update({"Claims.shape_formation_amoebots.%s" % n: ("shape_formation_amoebots", "universal")
                          for n in ("obligation_Derakhshandeh2016Universal_universal_0",
                                    "obligation_lb_Derakhshandeh2016Universal_universal_0",
                                    "obligation_optimal_time_universal")})
# 25 Nov 2026, hub task 318 (ruling of 23 Nov 2026, P1): labels at most n^2 (`.powTeam 2`), so the
# butterflies and triangles rows read their memory and time bounds in log n (VALUE_REWRITE).
CHANGED_BY_DESIGN.update({"Claims.subgraph_counting_agents.%s" % n: ("subgraph_counting_agents", v)
                          for v, n in (("butterflies", "obligation_Chand2025Butterfly_butterflies_0"),
                                       ("triangles", "obligation_Chand2026Triangle_triangles_0"))})
# 25 Nov 2026, mutual-visibility family 2b (hub tasks 291-294, rulings of 25 Nov 2026): the six
# lower-bound rows are NOT STATED (weak termination, [DiLuna2017Mutual] fn.1 p.55; fat-fsync: not
# reproved for discs) and the six colour optimality rows are replaced by their upper halves `_upper`
# (repair 6; the old statements were ColourComplexityIsT, so these are removals plus additions).
_MV_VARS = ("fat_fsync", "fsta_ssync", "lights", "lights_async_one_axis", "lights_async_time",
            "lights_ssync_nonrigid")
REMOVED_BY_DESIGN.update({"Claims.mutual_visibility.obligation_optimal_colours_%s" % v: ("mutual_visibility", v)
                          for v in _MV_VARS})
REMOVED_BY_DESIGN["Claims.mutual_visibility.obligation_lb_Alsaedi2022Fat_fat_fsync_0"] = ("mutual_visibility", "fat_fsync")
REMOVED_BY_DESIGN.update({"Claims.mutual_visibility.obligation_lb_DiLuna2017Mutual_%s_0" % v: ("mutual_visibility", v)
                          for v in _MV_VARS if v != "fat_fsync"})
ADDED_BY_DESIGN.update({"Claims.mutual_visibility.obligation_optimal_colours_%s_upper" % v: ("mutual_visibility", v)
                        for v in _MV_VARS})
COMMENT_ONLY.update({
    "Claims.mutual_visibility.obligation_lb_DiLuna2017Mutual_crash_one_axis_0": ("mutual_visibility", "crash_one_axis"),
    "Claims.mutual_visibility.obligation_lb_Sharma2021Constant_lights_async_time_1": ("mutual_visibility", "lights_async_time"),
    "Claims.leader_election_amoebots.open_randomized_stationary_leader_election_amoebots_0": (
        "leader_election_amoebots", "randomized_stationary")})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)
# 25 Nov 2026, hub task 99 (contract-99 C1): [Lamani2010Ring] App. A, the four-robot Exploration-odd
# algorithm, restated on its class (odd n > 7, at most 4 robots; RESULT_RESTATED).
CHANGED_BY_DESIGN["Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_ssync_0"] = (
    "oblivious_exploration", "ring_ssync")
# 25 Nov 2026, hub task 307 (contract-307 C1/C6): [Bose2021Opaque] Thm 7 restated on its class
# (`¬ MirrorPairedStart`, at most 6 colours) and the opaque-lights open question NOT STATED (refutable, Thm 2).
CHANGED_BY_DESIGN["Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_0"] = (
    "pattern_formation", "opaque_lights")
REMOVED_BY_DESIGN["Claims.pattern_formation.open_opaque_lights_pattern_formation_0"] = (
    "pattern_formation", "opaque_lights")
# 25 Nov 2026, hub task 274 (ruling of 25 Nov 2026, C1-C2): the randomized-chirality,
# randomized-stationary and self-stabilising rows of leader-election-amoebots are NOT STATED
# (E1, no coins, expanded starts; RESULT_NOT_STATED).
REMOVED_BY_DESIGN.update({"Claims.leader_election_amoebots.%s" % n: ("leader_election_amoebots", v) for v, n in (
    ("self_stabilising", "obligation_Chalopin2025SelfStab_self_stabilising_0"),
    ("randomized_chirality", "obligation_Daymude2017Improved_randomized_chirality_1"),
    ("randomized_chirality", "obligation_Derakhshandeh2015Leader_randomized_chirality_0"),
    ("randomized_stationary", "obligation_Warner2026FaultTolerant_randomized_stationary_0"),
    ("randomized_stationary", "obligation_optimal_moves_randomized_stationary"),
    ("self_stabilising", "obligation_optimal_moves_self_stabilising"))})
# 19 Nov 2026, hub task 296 (ruling of 19 Nov 2026, items 2 and 4): [Devismes2012Grid]'s three-robot
# result and the agents optimality of oblivious-exploration `grid` are false over every grid
# ((2,2) needs 4, (3,3) needs 5); restated on the class `instances` (INSTANCE_CLASS).
CHANGED_BY_DESIGN.update({"Claims.oblivious_exploration.%s" % n: ("oblivious_exploration", "grid")
                          for n in ("obligation_Devismes2012Grid_grid_0",
                                    "obligation_optimal_agents_grid")})
# 19 Nov 2026, hub task 219 (ruling of 19 Nov 2026, (2) option A; SE-budget): the
# [Behrouz2025Byzantine] rows of `disk_byzantine_f2f` and `disk_byzantine_wireless` (bounds for
# every f; the budget is the variant constant f = 1, where result 0 states the bound) are NOT STATED.
REMOVED_BY_DESIGN.update({"Claims.evacuation.obligation_Behrouz2025Byzantine_%s_1" % v: ("evacuation", v)
                          for v in ("disk_byzantine_f2f", "disk_byzantine_wireless")})
# 19 Nov 2026, hub task 189 (ruling of 19 Nov 2026): the [Katreniak2011Convergence] and
# [Kirkpatrick2024Separating] rows of `limited_async` and its colours optimality are NOT STATED
# (`RESULT_NOT_STATED`: no k-ASYNC scheduler, engine finding PE5, and no connected start), restated
# over a k-ASYNC model (planned follow-ups of hub task 189).
REMOVED_BY_DESIGN.update({"Claims.convergence.%s" % n: ("convergence", "limited_async")
                          for n in ("obligation_Katreniak2011Convergence_limited_async_0",
                                    "obligation_Kirkpatrick2024Separating_limited_async_1",
                                    "obligation_optimal_colours_limited_async")})
# 19 Nov 2026, hub tasks 202, 204, 205, 206 (rulings of 19 Nov 2026, coordinator 2b):
# #202 G1: the [Pattanayak2021Tolerating] and [Chand2023FaultTolerant] rows of `crash` are restricted
# to the rooted starts (`INSTANCE_CLASS`, parameter `instances`); #204/#205 R2: the Ω(k) rows of
# `directed` / `directed_hop` likewise; #206 R2 Option A: the [Saxena2025PathConnected] row of
# `dynamic_global` is restated as its case T = 1 (`RESULT_RESTATED`).
CHANGED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", v) for v, n in [
    ("crash", "obligation_Pattanayak2021Tolerating_crash_0"),
    ("crash", "obligation_Chand2023FaultTolerant_crash_1"),
    ("directed", "obligation_lb_Italiano2022Directed_directed_0"),
    ("directed_hop", "obligation_lb_Italiano2022Directed_directed_hop_0"),
    ("dynamic_global", "obligation_Saxena2025PathConnected_dynamic_global_1")]})
# #204 R3/R5 and #205 R3/R4 (with #43's 2b): the Thm 4 rows (`REVIEWED_LOWER_BOUNDS`) and the Thm 2
# rows over a `ModelWithClass` (`CLASS_IMPOSSIBLE_ROWS`) are stated.
ADDED_BY_DESIGN.update({"Claims.dispersion.%s" % n: ("dispersion", v) for v, n in [
    ("directed", "obligation_lb_Italiano2022Directed_directed_1"),
    ("directed", "obligation_lb_Italiano2022Directed_directed_3"),
    ("directed_hop", "obligation_lb_Italiano2022Directed_directed_hop_1"),
    ("directed_hop", "obligation_lb_Italiano2022Directed_directed_hop_2")]})

# Hub tasks 201, 204, 205, 206: comment-only changes (`VARIANT_NOTES` above each variant's first
# declaration; the comment blocks of the newly stated rows move to them).
COMMENT_ONLY.update({"Claims.dispersion.%s" % n: ("dispersion", v) for v, n in [
    ("byzantine_ring", "assumptions_byzantine_ring"),
    ("byzantine_ring", "obligation_lb_Molla2020WeakRing_byzantine_ring_0"),
    ("byzantine_ring", "open_byzantine_ring_dispersion_0"),
    ("directed", "assumptions_directed"),
    ("directed", "obligation_lb_Italiano2022Directed_directed_4"),
    ("directed_hop", "assumptions_directed_hop"),
    ("directed_hop", "obligation_lb_Italiano2022Directed_directed_hop_3"),
    ("dynamic_global", "assumptions_dynamic_global")]})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 19 Nov 2026, hub task 214 (ruling of 19 Nov 2026, coordinator 2b): the [Gorain2022Silent] row of
# `silent` is restricted to the rooted starts (`INSTANCE_CLASS`, parameter `instances`) and its bounds
# are restated in the team (`VALUE_REWRITE`, L = k - 1 in the model); the [Das2025SilentRing] row of
# `silent_ring` is NOT STATED (`RESULT_NOT_STATED`: GA-ports, no known L), restated by the planned
# follow-up (oriented ring, composed models with L).  The two open questions after a withdrawn
# comment block change in their comments only.
CHANGED_BY_DESIGN["Claims.dispersion.obligation_Gorain2022Silent_silent_0"] = ("dispersion", "silent")
REMOVED_BY_DESIGN["Claims.dispersion.obligation_Das2025SilentRing_silent_ring_0"] = (
    "dispersion", "silent_ring")
COMMENT_ONLY.update({"Claims.dispersion.%s" % n: ("dispersion", v) for v, n in [
    ("silent", "open_silent_dispersion_0"),
    ("silent_ring", "open_silent_ring_dispersion_0")]})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 20 Nov 2026, hub task 225 (ruling of 19 Nov 2026, item 1): disk-weighted-wireless result 0 restated
# one weight at a time (SE-per-slice, `REAL_PARAM_VARIANTS` per_value), formerly unconstrained.
CHANGED_BY_DESIGN["Claims.evacuation.obligation_Georgiou2025WeightedDisk_disk_weighted_wireless_0"] = (
    "evacuation", "disk_weighted_wireless")
# 20 Nov 2026, hub task 227 (ruling of 19 Nov 2026, items 1 and 3): line-weighted-f2f result 0 restated
# as the uniform 4+2√2 (formerly unconstrained); the [Bampas2019Speeds] line-wireless lower bound
# restricted to its source's two robots (`LOWER_TEAM_TABLE`).
CHANGED_BY_DESIGN.update({"Claims.evacuation.%s" % n: ("evacuation", v) for v, n in (
    ("line_weighted_f2f", "obligation_Georgiou2023WeightedLine_line_weighted_f2f_0"),
    ("line_wireless", "obligation_lb_Bampas2019Speeds_line_wireless_1"))})

# Hub tasks 218, 383 and 384: the vertex-based Dobrev upper row stays NOT STATED. The
# collision-aware builder (#383) restates Dobrev Theorems 1 and 2 and replaces the Algorithm 1
# placeholder; the labelled dynamic-ring engine (#384, coordinator 2b 3 Dec 2026) restates the
# Mandal and Das three-agent ring rows over `Assemble.DynamicRing.Labelled`.
REMOVED_BY_DESIGN.update({"Claims.dynamic_exploration.%s" % n: ("dynamic_exploration", v) for v, n in (
    ("v_1_interval", "obligation_Dobrev2020Exploration_v_1_interval_1"),)})
COMMENT_ONLY["Claims.dynamic_exploration.obligation_lb_DiLuna2020Dynamic_ring_0"] = (
    "dynamic_exploration", "ring")
CHANGED_BY_DESIGN.update(COMMENT_ONLY)
CHANGED_BY_DESIGN.update({"Claims.dynamic_exploration." + n: ("dynamic_exploration", "ring")
                          for n in ("obligation_Mandal2023Live_ring_1",
                                    "obligation_Das2022Landmark_ring_2")})
CHANGED_BY_DESIGN.update({"Claims.dynamic_exploration." + n: ("dynamic_exploration", "v_1_interval")
                          for n in ("obligation_Dobrev2020Exploration_v_1_interval_0",
                                    "obligation_lb_Dobrev2020Exploration_v_1_interval_0",
                                    "open_v_1_interval_dynamic_exploration_0")})

# 20 Nov 2026, hub task 228 (rulings of 19-20 Nov 2026; EV-rays-deadline): the rays-junction rows
# restated, upper on the slice m = k (`∀ k ≥ 2, RClaimAt … (realParam .rays = k)`), lower
# `RNeedsAt` on k ≤ m (`REAL_PARAM_VARIANTS` force), formerly the plain constant rows.
CHANGED_BY_DESIGN.update({"Claims.evacuation.%s" % n: ("evacuation", "rays_junction") for n in (
    "obligation_Brandt2020Rays_rays_junction_0",
    "obligation_lb_Brandt2020Rays_rays_junction_0",
    "obligation_optimal_time_rays_junction")})

# 20 Nov 2026, hub task 232: the three designer-labels rows are NOT STATED (no model: advice = labels
# unimplemented).
REMOVED_BY_DESIGN.update({"Claims.exploration.%s" % n: ("exploration", "designer_labels") for n in (
    "obligation_Cohen2008Label_designer_labels_0", "obligation_Cohen2008Label_designer_labels_1",
    "obligation_optimal_memory_designer_labels")})

# hub task 233 (coordinator ruling of 20 Nov 2026, item (a)): the three directed-labelled result rows
# (GA-bidirected) and the directed-pebble result row (no model) are NOT STATED (`RESULT_NOT_STATED`).
REMOVED_BY_DESIGN.update({"Claims.exploration.%s" % n: ("exploration", "directed_labelled") for n in (
    "obligation_Deng1999Exploring_directed_labelled_0", "obligation_Albers2000Exploring_directed_labelled_1",
    "obligation_Fleischer2005Exploring_directed_labelled_2")})
REMOVED_BY_DESIGN["Claims.exploration.obligation_Fraigniaud2004Digraphs_directed_pebble_0"] = (
    "exploration", "directed_pebble")

# hub task 236 (coordinator ruling of 20 Nov 2026, item (a)): one-pebble and pebbles have no model
# (engine finding GA-no-pebble); the two one-pebble rows and three pebbles rows are NOT STATED
# (`RESULT_NOT_STATED`; the pebbles lower bound and memory optimality also read bits, not pebbles).
REMOVED_BY_DESIGN.update({"Claims.exploration.%s" % n: ("exploration", v) for v, n in (
    ("one_pebble", "obligation_Fraigniaud2005Space_one_pebble_0"),
    ("one_pebble", "obligation_lb_Fraigniaud2006Reduced_one_pebble_0"),
    ("pebbles", "obligation_Disser2019Pebbles_pebbles_0"),
    ("pebbles", "obligation_lb_Disser2019Pebbles_pebbles_0"),
    ("pebbles", "obligation_optimal_memory_pebbles"))})

# hub task 235 (coordinator ruling of 20 Nov 2026, items (a1), (a2), (a4)), updated by hub task
# 394 (coordinator 2b, 3 Dec 2026): the memoryless-pebbles result (no model, source does not state
# it) is NOT STATED (`RESULT_NOT_STATED`); the known-n memory lower bound of [Disser2019Pebbles]
# Cor. 25 is stated (`REVIEWED_LOWER_BOUNDS`, from #47 D2); the dynamic-ring result (Thm 3) and
# lower bound (Thm 4) of [Ilcinkas2018Ring] are restated over `Assemble.DynamicRingInterval`.
CHANGED_BY_DESIGN["Claims.exploration.obligation_Ilcinkas2018Ring_dynamic_ring_0"] = (
    "exploration", "dynamic_ring")
ADDED_BY_DESIGN["Claims.exploration.obligation_lb_Ilcinkas2018Ring_dynamic_ring_0"] = (
    "exploration", "dynamic_ring")
REMOVED_BY_DESIGN["Claims.exploration.obligation_Pattanayak2024Memoryless_memoryless_pebbles_0"] = (
    "exploration", "memoryless_pebbles")
ADDED_BY_DESIGN["Claims.exploration.obligation_lb_Disser2019Pebbles_known_n_0"] = (
    "exploration", "known_n")

# hub task 234 (coordinator ruling of 20 Nov 2026, item (a)): the directed-pebble-known-n result (no
# model) and the dynamic-labelled results 0-1 and lower bounds 0, 2 (GA-static-dynamics, GA-nbr-ids,
# trees admitted) are NOT STATED (`RESULT_NOT_STATED`).
REMOVED_BY_DESIGN["Claims.exploration.obligation_Bender2002Pebble_directed_pebble_known_n_0"] = (
    "exploration", "directed_pebble_known_n")
REMOVED_BY_DESIGN.update({"Claims.exploration.%s" % n: ("exploration", "dynamic_labelled") for n in (
    "obligation_Sudo2026Tight_dynamic_labelled_0", "obligation_Sudo2026Tight_dynamic_labelled_1",
    "obligation_lb_Sudo2026Tight_dynamic_labelled_0", "obligation_lb_Sudo2026Tight_dynamic_labelled_2")})
# hub task 238 (coordinator ruling of 22 Nov 2026): temporal-offline has no model; its five results,
# two lower bounds and the time optimality are NOT STATED (`RESULT_NOT_STATED`).
REMOVED_BY_DESIGN.update({"Claims.exploration.%s" % n: ("exploration", "temporal_offline") for n in (
    'obligation_Erlebach2021Temporal_temporal_offline_0',
    'obligation_Kammer2026Weisfeiler_temporal_offline_1',
    'obligation_Lahtin2026Exploration_temporal_offline_2',
    'obligation_Adamson2026Exploration_temporal_offline_3',
    'obligation_lb_Erlebach2021Temporal_temporal_offline_0',
    'obligation_lb_Carnevale2026Hiding_temporal_offline_1',
    'obligation_optimal_time_temporal_offline')})
# The Bastide row was added after the baseline (ADDED_BY_DESIGN), so its withdrawal is neither an
# addition nor a removal; three of the withdrawn rows had been changed by design before.
ADDED_BY_DESIGN.pop("Claims.exploration.obligation_Bastide2025Improved_temporal_offline_4", None)
for _n in ("obligation_Adamson2026Exploration_temporal_offline_3",
           "obligation_lb_Carnevale2026Hiding_temporal_offline_1",
           "obligation_optimal_time_temporal_offline"):
    CHANGED_BY_DESIGN.pop("Claims.exploration." + _n, None)
# 20 Nov 2026, hub task 231: [Pattanayak2018TwoExits] f2f result, f2f time optimality and wireless
# result NOT STATED (RESULT_NOT_STATED).
REMOVED_BY_DESIGN.update({"Claims.evacuation.%s" % n: ("evacuation", v) for v, n in (
    ("two_exits_f2f", "obligation_Pattanayak2018TwoExits_two_exits_f2f_0"),
    ("two_exits_f2f", "obligation_optimal_time_two_exits_f2f"),
    ("two_exits_wireless", "obligation_Pattanayak2018TwoExits_two_exits_wireless_0"))})

# 20 Nov 2026, hub task 277 (ruling of 19 Nov 2026, R1/R5, R3/R7): the leader-election-plane results
# and colours optimalities are NOT STATED (characterisations, not all-instance results; no model).
REMOVED_BY_DESIGN.update({"Claims.leader_election_plane.%s" % n: ("leader_election_plane", v) for v, n in (
    ("disoriented", "obligation_Dieudonne2013Geoleader_disoriented_0"),
    ("disoriented", "obligation_optimal_colours_disoriented"),
    ("fat_transparent", "obligation_GanChaudhuri2015Leader_fat_transparent_0"),
    ("fat_transparent", "obligation_optimal_colours_fat_transparent"))})
COMMENT_ONLY.update({
    "Claims.leader_election_plane.obligation_lb_Dieudonne2013Geoleader_disoriented_0": (
        "leader_election_plane", "disoriented"),
    "Claims.evacuation.obligation_lb_Pattanayak2018TwoExits_two_exits_f2f_0": ("evacuation", "two_exits_f2f"),
    "Claims.evacuation.obligation_lb_Pattanayak2018TwoExits_two_exits_wireless_0": (
        "evacuation", "two_exits_wireless")})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 22 Nov 2026, hub task 257 (ruling of 22 Nov 2026, (1)-(2); as hub task 277): the gathering
# fat-transparent results and colours optimality are NOT STATED (no model; conditional/orderable sources).
REMOVED_BY_DESIGN.update({"Claims.gathering.%s" % n: ("gathering", "fat_transparent") for n in (
    "obligation_GanChaudhuri2010Transparent_fat_transparent_0",
    "obligation_GanChaudhuri2015Leader_fat_transparent_1",
    "obligation_optimal_colours_fat_transparent")})
# 22 Nov 2026, hub task 256 (ruling of 22 Nov 2026, (2); as hub tasks 277, 257): the gathering
# fat and fat-few results and colours optimalities are NOT STATED (no model).
REMOVED_BY_DESIGN.update({"Claims.gathering.%s" % n: ("gathering", v) for v, n in (
    ("fat", "obligation_Agathangelou2013Fat_fat_0"),
    ("fat", "obligation_optimal_colours_fat"),
    ("fat_few", "obligation_Czyzowicz2009Fat_fat_few_0"),
    ("fat_few", "obligation_optimal_colours_fat_few"))})
# 23 Nov 2026, hub task 298 (ruling of 22 Nov 2026, item 1): R1, R2 stated on the sources' ring sizes
# (ClaimOn over M.size), R4 AgentComplexityIsOn over 4 < M.size (no generated model).
for _n in ("obligation_Devismes2013Probabilistic_ring_randomized_ssync_0",
           "obligation_Devismes2010Small_ring_randomized_ssync_1",
           "obligation_optimal_agents_ring_randomized_ssync"):
    CHANGED_BY_DESIGN["Claims.oblivious_exploration." + _n] = ("oblivious_exploration", "ring_randomized_ssync")
# 23 Nov 2026, hub task 267 (contract ruling of 23 Nov 2026): infinite-grid-rr and
# non-vertex-transitive-rr routed to their engines; H2, G1, G2, N1, N4 restated, G3, G4, N2 added.
for _v, _n in (("hypercube_rr", "obligation_lb_Cicerone2025Gathering_hypercube_rr_0"),
               ("infinite_grid_rr", "obligation_Cicerone2025Gathering_infinite_grid_rr_0"),
               ("infinite_grid_rr", "obligation_lb_Cicerone2025Gathering_infinite_grid_rr_0"),
               ("non_vertex_transitive_rr", "obligation_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0"),
               ("non_vertex_transitive_rr", "open_non_vertex_transitive_rr_gathering_oblivious_graphs_0")):
    CHANGED_BY_DESIGN["Claims.gathering_oblivious_graphs." + _n] = ("gathering_oblivious_graphs", _v)
for _v, _n in (("infinite_grid_rr", "obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1"),
               ("infinite_grid_rr", "obligation_optimal_time_infinite_grid_rr"),
               ("non_vertex_transitive_rr", "obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0")):
    ADDED_BY_DESIGN["Claims.gathering_oblivious_graphs." + _n] = ("gathering_oblivious_graphs", _v)
# 22 Nov 2026, hub task 250 (ruling of 22 Nov 2026, (2)-(3)): the colour lower bound of ring-fsync-stop
# is stated over the programs with a towerless designated start and rings of at least eight nodes
# (the old row is refuted in the Lean model); the open question is not stated.
CHANGED_BY_DESIGN["Claims.exploration_luminous.obligation_lb_Datta2013Local_ring_fsync_stop_1"] = (
    "exploration_luminous", "ring_fsync_stop")
REMOVED_BY_DESIGN["Claims.exploration_luminous.open_ring_fsync_stop_exploration_luminous_0"] = (
    "exploration_luminous", "ring_fsync_stop")

# 22 Nov 2026, hub task 247 (ruling of 22 Nov 2026, (2)): the phi = 2 crash result row is stated on the
# source's range n >= 5 ([Ooshita2024Crash] Theorem 11), a ClaimOn over 5 <= M.size.
CHANGED_BY_DESIGN['Claims.exploration_luminous.obligation_Ooshita2024Crash_ring_async_perpetual_crash_phi2_0'] = ('exploration_luminous', 'ring_async_perpetual_crash_phi2')

# 9 Dec 2026, hub task 764 (after #154 P1 switched grid-async-perpetual-chirality to the
# node-exclusive goal `ExclusivePerpetual.meaning`): R1-R3 carry the reviewed fair-SSYNC
# [Bramas2026AsyncGrid] Thm 2 reading comments (same `Question M finite^4` statement), and the
# separate towers-allowed open question is withdrawn via `OPEN_NOT_STATED` (superseding #240).
REMOVED_BY_DESIGN["Claims.exploration_luminous.open_grid_async_perpetual_chirality_exploration_luminous_0"] = (
    "exploration_luminous", "grid_async_perpetual_chirality")
for _n764 in (
    "obligation_lb_Bramas2026AsyncGrid_grid_async_perpetual_chirality_0",
    "obligation_optimal_agents_grid_async_perpetual_chirality",
    "obligation_optimal_colours_grid_async_perpetual_chirality",
):
    COMMENT_ONLY["Claims.exploration_luminous." + _n764] = (
        "exploration_luminous", "grid_async_perpetual_chirality")
    CHANGED_BY_DESIGN["Claims.exploration_luminous." + _n764] = (
        "exploration_luminous", "grid_async_perpetual_chirality")

# 14 Nov 2026, hub task 37: five agent/colour optimality intervals of three graph families are
# stated (`COLOUR_ORDER_OPTIMALITY`); four following declarations lose their comment block.
_T37 = [("black_hole_search", "emerging_sync", "obligation_optimal_agents_emerging_sync",
         "open_emerging_sync_black_hole_search_0"),
        ("collision_free_exploration", "two_presence_pebbles",
         "obligation_optimal_colours_two_presence_pebbles",
         "open_two_presence_pebbles_collision_free_exploration_0"),
        ("collision_free_exploration", "two_presence_pebbles_bipartite",
         "obligation_optimal_colours_two_presence_pebbles_bipartite", None),
        ("exploration_recolourable", "recolourable", "obligation_optimal_colours_recolourable",
         "obligation_optimal_memory_recolourable"),
        ("exploration_recolourable", "label_guided", "obligation_optimal_colours_label_guided",
         "obligation_optimal_memory_label_guided")]
ADDED_BY_DESIGN.update({"Claims.%s.%s" % (f, a): (f, v) for f, v, a, _ in _T37})
COMMENT_ONLY.update({"Claims.%s.%s" % (f, n): (f, v) for f, v, _, n in _T37 if n})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 14 Nov 2026, hub task 39: three exact teams that are quantities of the instance are stated
# (`COLOUR_ORDER_OPTIMALITY`, measure `agents`); one following declaration loses its comments.
# 16 Nov 2026, hub task 86 (review of 15 Nov, #39): the third, `obligation_optimal_agents_tokens`,
# is withdrawn (it contradicts `obligation_Dobrev2013Tokens_tokens_0`; `OPTIMALITY_NOT_STATED` of
# `scripts/formalize.py`), so it is no longer added.
_T39 = [("black_hole_search", "async_whiteboards", "obligation_optimal_agents_async_whiteboards",
         "obligation_optimal_time_async_whiteboards"),
        ("broadcast_agents", "dynamic_complete", "obligation_optimal_agents_dynamic_complete",
         None)]
ADDED_BY_DESIGN.update({"Claims.%s.%s" % (f, a): (f, v) for f, v, a, _ in _T39})
COMMENT_ONLY.update({"Claims.%s.%s" % (f, n): (f, v) for f, v, _, n in _T39 if n})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 14 Nov 2026, hub task 40: two lower bounds wired by review (`REVIEWED_LOWER_BOUNDS`); the
# declaration after each loses the comment block that is now the new declaration's.
_T40 = [("collaborative_exploration", "tree_n_agents",
         "obligation_lb_Disser2020General_tree_n_agents_1",
         "open_tree_n_agents_collaborative_exploration_0"),
        ("uniform_deployment_graphs", "dynamic_ring_exact",
         "obligation_lb_Shibata2022Almost_dynamic_ring_exact_0",
         "obligation_optimal_memory_dynamic_ring_exact")]
ADDED_BY_DESIGN.update({"Claims.%s.%s" % (f, a): (f, v) for f, v, a, _ in _T40})
COMMENT_ONLY.update({"Claims.%s.%s" % (f, n): (f, v) for f, v, _, n in _T40 if n})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 15 Nov 2026, hub task 76 (defect queue item 41): the FSYNC row of [Feletti2023Schedulers]
# states the time as `O(1)`; "three cycles" count the paper's own part only (p. 23).  A statement
# change, by design; the variant's other declarations are identical.
CHANGED_BY_DESIGN.update({
    "Claims.uniform_circle_formation.obligation_Feletti2023Schedulers_opaque_lights_fsync_1":
        ("uniform_circle_formation", "opaque_lights_fsync")})

# 16 Nov 2026, hub task 86: comment-only changes.  The reading of
# `obligation_optimal_colours_opaque_lights_fsync` (added by task 37, so not compared) is
# corrected.  The reviewed reason of the omitted colour optimality of `exploration_recolourable/once`
# (`OPTIMALITY_NOT_STATED`) is the comment block above `obligation_optimal_memory_once`; its file
# belongs to hub task 58, which writes it, so the change is allowed but not yet required.
MAY_CHANGE_COMMENT_ONLY = {
    "Claims.exploration_recolourable.obligation_optimal_memory_once":
        ("exploration_recolourable", "once")}
# The withdrawn tokens optimality leaves a comment block (its reviewed reason) at the end of the
# section `black_hole_search/tokens`, attached to no declaration: the section differs from the
# pre-split one in that comment only (every declaration of it is still compared above).
SECTION_COMMENT_ONLY = {("black_hole_search", "tokens")}

# 16 Nov 2026, hub task 64: comment-only changes.  The reviewed reasons of two omitted lower bounds
# of `pattern-sequences` (`LOWER_NOT_STATED` of `scripts/formalize.py`) extend their comment blocks.
# In `lights_async` the block is attached to the next declaration, whose statement and docstring
# stay identical (checked through `COMMENT_ONLY`); in `dancing_sequential` it is followed by
# comment-only rows, so only the section differs, in comments.
COMMENT_ONLY["Claims.pattern_sequences.obligation_lb_Das2020Luminous_lights_async_1"] = (
    "pattern_sequences", "lights_async")
CHANGED_BY_DESIGN.update(COMMENT_ONLY)
SECTION_COMMENT_ONLY.add(("pattern_sequences", "dancing_sequential"))

# 16 Nov 2026, hub task 68 (APPROVAL #68): the lower bound of `map_construction/team`
# ([Das2007Map] Lemma 2.2) is stated per instance by review (`REVIEWED_LOWER_BOUNDS` of
# `scripts/formalize.py`).  An addition only: it replaces a comment block that no declaration
# follows, so the variant's two other declarations stay identical.
ADDED_BY_DESIGN["Claims.map_construction.obligation_lb_Das2007Map_team_0"] = (
    "map_construction", "team")



# 19 Nov 2026, hub task 215 (ruling of 19 Nov 2026, (3), (4)): the [Molla2021ByzantineGraphs] Thm 6 row
# of `strong_byzantine` is restricted to the rooted starts (`INSTANCE_CLASS`, parameter `instances`,
# the source's gathered start); the [Moses2024Shepherd] row is NOT STATED (`RESULT_NOT_STATED`: no
# trusted shepherd, GA-shepherd; GA-known-n).
CHANGED_BY_DESIGN["Claims.dispersion.obligation_Molla2021ByzantineGraphs_strong_byzantine_0"] = (
    "dispersion", "strong_byzantine")
REMOVED_BY_DESIGN["Claims.dispersion.obligation_Moses2024Shepherd_strong_byzantine_1"] = (
    "dispersion", "strong_byzantine")
# The variant's assumptions and the Ω(k) row change in their comments only (the VARIANT_NOTES block
# and the withdrawn [Moses2024Shepherd] comment block attach to the next declaration).
COMMENT_ONLY.update({"Claims.dispersion.%s" % n: ("dispersion", "strong_byzantine") for n in (
    "assumptions_strong_byzantine", "obligation_lb_Kshemkalyani2019Efficient_strong_byzantine_0")})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)

# 22 Nov 2026, hub task 241 (ruling of 22 Nov 2026): three open rows of grid-async-perpetual-phi2
# and -phi3 become NOT STATED (OPEN_NOT_STATED of `scripts/formalize.py`).  All three are in the
# baseline and in no other by-design list.
REMOVED_BY_DESIGN.update({"Claims.exploration_luminous.open_%s_exploration_luminous_%d" % (v, i):
                          ("exploration_luminous", v)
                          for v, i in [("grid_async_perpetual_phi2", 0), ("grid_async_perpetual_phi2", 1),
                                       ("grid_async_perpetual_phi3", 0)]})
# 22 Nov 2026, hub task 178 (ruling of 20 Nov 2026, item 6): two result rows become NOT STATED
# (RESULT_NOT_STATED of `scripts/formalize.py`).
REMOVED_BY_DESIGN.update({
    "Claims.centralised_transformations.obligation_Michail2019Transformation_rotation_0":
        ("centralised_transformations", "rotation"),
    "Claims.centralised_transformations.obligation_Almethen2020Pushing_sliding_1":
        ("centralised_transformations", "sliding"),
})
# 22 Nov 2026, hub task 237 (rulings of 22 Nov 2026, C3): the randomized result row becomes NOT
# STATED (RESULT_NOT_STATED of `scripts/formalize.py`; the graph-agent engine has no random source).
REMOVED_BY_DESIGN["Claims.exploration.obligation_Aleliunas1979Random_randomized_0"] = (
    "exploration", "randomized")
# 22 Nov 2026, hub task 266 (pilot audit of oblgather, ruling of 20 Nov 2026, R2, R3, R5-R8): the
# complete-graph rows are stated on the sources' classes (per instance on the ungatherable
# starts, each-instance Omega on the Fibonacci starts, the open question on the gatherable
# starts, one question per occupancy for round robin); the grid result has no model.
_G266 = "gathering_oblivious_graphs"
CHANGED_BY_DESIGN.update({"Claims.%s.%s" % (_G266, n): (_G266, v) for n, v in [
    ("obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0", "complete_fsync_strong"),
    ("obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1", "complete_fsync_strong"),
    ("open_complete_fsync_strong_gathering_oblivious_graphs_0", "complete_fsync_strong"),
    ("obligation_lb_Cicerone2025Gathering_complete_rr_0", "complete_rr"),
    ("obligation_optimal_time_complete_rr", "complete_rr")]})
REMOVED_BY_DESIGN["Claims.%s.obligation_DAngelo2016Gathering_grid_async_blind_0" % _G266] = (
    _G266, "grid_async_blind")

# 22 Nov 2026, hub task 239 (ruling of 22 Nov 2026, item 1): the open question of trees-stop is stated
# on the class of the lower-bound row, trees of maximum degree at most 3 (`OPEN_STATED`); before: `True`.
CHANGED_BY_DESIGN["Claims.exploration.open_trees_stop_exploration_0"] = ("exploration", "trees_stop")


def without_comments(text):
    return "\n".join(l for l in text.split("\n") if not l.startswith("--"))


def claims_at_rev(rev):
    """The concatenated per-family claims files of a git revision."""
    files = subprocess.run(["git", "ls-tree", "-r", "--name-only", rev,
                            "MobilityMatters/Formalization/Claims/"],
                           cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    return "\n".join(subprocess.run(["git", "show", "%s:%s" % (rev, f)], cwd=ROOT,
                                     capture_output=True, text=True, check=True).stdout
                     for f in sorted(files) if f.endswith(".lean"))


def claims_in_dir(fam_dir):
    parts = []
    for root, _dirs, files in sorted(os.walk(fam_dir)):
        for f in sorted(files):
            if f.endswith(".lean"):
                parts.append(open(os.path.join(root, f), encoding="utf-8").read())
    return "\n".join(parts)


# Repair 6 of the formalisation audit of 23 Nov 2026 (`TIGHT_RENAMED` of `scripts/formalize.py`,
# ledger `Formalization/TightnessLedger.json`): a survey record "tight" of which the model states
# one half only is stated under the name of that half; the statement is unchanged.  Each entry:
# old name -> new name.  `--diff` reports such a pair as **renamed** when the two declarations are
# identical but for the name and the three comment lines the generator adds (`One half only`).
RENAMED_BY_DESIGN = {"Claims.%s.%s" % (f, n): "Claims.%s.%s_%s" % (f, n, h) for f, n, h in [
    ("black_hole_search", "obligation_optimal_time_async_sod", "upper"),
    ("dispersion", "obligation_optimal_memory_dynamic_ring", "upper"),
    ("energy_delivery", "obligation_optimal_time_path_uniform", "upper"),
    ("exploration", "obligation_optimal_memory_designer_ports", "upper"),
    ("gathering", "obligation_optimal_time_defected_distance_fsync", "upper"),
    ("gathering", "obligation_optimal_time_defected_fsync", "upper"),
    ("mutual_visibility", "obligation_optimal_time_lights", "upper"),
    ("scattering", "obligation_optimal_time_limited", "lower"),
    ("scattering", "obligation_optimal_time_ssync_randomized", "upper")]}


def _renamed_same(old_name, new_name, old_text, new_text):
    """The declaration `new_name` is `old_name` renamed, with the repair-6 note and nothing else."""
    def strip(text, name):
        lines = [l for l in text.split("\n") if not l.startswith((
            "-- **One half only**", "-- tightness is stated, under the name",
            "-- The survey's \"tight\" is therefore not"))]
        return "\n".join(lines).replace("def %s " % name.rsplit(".", 1)[1], "def <row> ", 1)
    return strip(old_text, old_name) == strip(new_text, new_name)


def diff_mode(rev, fam_dir):
    d_old, d_new = decls(claims_at_rev(rev)), decls(claims_in_dir(fam_dir))
    renamed = sorted((o, n) for o, n in RENAMED_BY_DESIGN.items()
                     if o in d_old and n in d_new and o not in d_new
                     and _renamed_same(o, n, d_old[o], d_new[n]))
    for o, n in renamed:
        d_new[o] = d_old[o]   # compared as unchanged; reported below
        del d_new[n]
    removed = sorted(set(d_old) - set(d_new))
    added = sorted(set(d_new) - set(d_old))
    common = [n for n in d_old if n in d_new and d_old[n] != d_new[n]]
    comment_only = sorted(n for n in common if without_comments(d_old[n]) == without_comments(d_new[n]))
    stated = sorted(set(common) - set(comment_only))
    print("compare_claims --diff %s: %d declarations before, %d after" % (rev, len(d_old), len(d_new)))
    for label, names in (("removed", removed), ("added", added),
                         ("statement changed", stated), ("comment/docstring only", comment_only)):
        print("%s (%d)%s" % (label, len(names), ":" if names else ""))
        for n in names:
            print("  " + n)
    print("renamed by design, statement unchanged (RENAMED_BY_DESIGN, repair 6) (%d)%s"
          % (len(renamed), ":" if renamed else ""))
    for o, n in renamed:
        print("  %s -> %s" % (o, n.rsplit(".", 1)[1]))
    sys.exit(0)


# 23 Nov 2026, hub task 326 (ruling of 23 Nov 2026, item (2)): [Flocchini2026Universal] Thm 1 is an
# FSYNC impossibility; NOT STATED for `sequential` (RESULT_NOT_STATED).  The colours optimality row
# changes in its comments only (the withdrawn block attaches to it).
REMOVED_BY_DESIGN["Claims.universal_pattern_formation.obligation_lb_Flocchini2026Universal_sequential_0"] = (
    "universal_pattern_formation", "sequential")


# 23 Nov 2026, hub task 321 (ruling of 23 Nov 2026): Mondal2017 and Mondal2020 rows NOT STATED.
REMOVED_BY_DESIGN.update({"Claims.uniform_circle_formation.%s" % n: ("uniform_circle_formation", v) for v, n in [
 ("fat_ssync", "obligation_Mondal2017Uniform_fat_ssync_0"),
 ("fat_ssync", "obligation_optimal_colours_fat_ssync"),
 ("fat_async_limited", "obligation_Mondal2020Uniform_fat_async_limited_0"),
 ("fat_async_limited", "obligation_optimal_colours_fat_async_limited")]})
# 23 Nov 2026, hub task 270 (ruling of 20 Nov 2026, R2, R5, R6): three k-grouping rows NOT STATED.
REMOVED_BY_DESIGN.update({"Claims.k_grouping.%s" % n: ("k_grouping", v) for v, n in [
 ("no_compass", "obligation_optimal_colours_no_compass"),
 ("randomized_ssync", "obligation_Efrima2009Partition_randomized_ssync_0"),
 ("randomized_ssync", "obligation_optimal_colours_randomized_ssync")]})

# hub task 265 (coordinator ruling of 23 Nov 2026): the gathering-graphs results of `anonymous`,
# `homonymous` and `labelled` and the lower bound of `anonymous` are NOT STATED
# (`RESULT_NOT_STATED`), and the open question of `labelled` (placeholder `True`) is NOT STATED
# (`OPEN_NOT_STATED`); restated after the planned engine/model tasks.
REMOVED_BY_DESIGN.update({"Claims.gathering_graphs.%s" % n: ("gathering_graphs", v) for n, v in (
    ("obligation_Dieudonne2016Anonymous_anonymous_0", "anonymous"),
    ("obligation_lb_Dieudonne2016Anonymous_anonymous_0", "anonymous"),
    ("obligation_Devismes2026Homonymous_homonymous_0", "homonymous"),
    ("obligation_Bouchard2023Chatter_labelled_0", "labelled"),
    ("obligation_Molla2023Fast_labelled_1", "labelled"),
    ("open_labelled_gathering_graphs_0", "labelled"))})
# The three variant sections change only by these removals: their assumptions are unchanged.
_T265_SECTIONS = {"Claims.gathering_graphs.assumptions_%s" % v: ("gathering_graphs", v)
                  for v in ("anonymous", "homonymous", "labelled")}
COMMENT_ONLY.update(_T265_SECTIONS)
CHANGED_BY_DESIGN.update(_T265_SECTIONS)


# 22 Nov 2026, hub task 258 (ruling of 22 Nov 2026, (2), (3), (7)).
REMOVED_BY_DESIGN.update({"Claims.gathering.%s" % n: ("gathering", "homonymous") for n in (
    "obligation_Asahiro2025MAS_homonymous_0",
    "obligation_optimal_colours_homonymous")})
CHANGED_BY_DESIGN.update({"Claims.gathering.%s" % n: ("gathering", "fsta_ssync") for n in (
    "obligation_Terai2023Gathering_fsta_ssync_0",
    "obligation_Otaka2026TwoState_fsta_ssync_1")})



# 22 Nov 2026, hub task 260 (ruling of 22 Nov 2026, (1)-(2)): the ASYNC open question of
# lights-ssync-selfstab is NOT STATED (`OPEN_NOT_STATED`; it was the negation of the SSYNC result
# row); its note block attaches to the next declaration.  limited-compass gets a VARIANT_NOTES block
# (the lower bound is discharged over the disconnected-start sibling model); comments only.
REMOVED_BY_DESIGN["Claims.gathering.open_lights_ssync_selfstab_gathering_0"] = (
    "gathering", "lights_ssync_selfstab")
COMMENT_ONLY.update({
    "Claims.gathering.open_lights_ssync_selfstab_gathering_1": ("gathering", "lights_ssync_selfstab"),
    "Claims.gathering.assumptions_limited_compass": ("gathering", "limited_compass")})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)


# 23 Nov 2026, coordinator 2b: entries the patches of hub tasks 245, 258, 259 described but did not post.
CHANGED_BY_DESIGN["Claims.exploration_luminous.open_grid_fsync_stop_exploration_luminous_0"] = ("exploration_luminous", "grid_fsync_stop")
CHANGED_BY_DESIGN["Claims.gathering.open_lights_async_gathering_0"] = ("gathering", "lights_async")
COMMENT_ONLY.update({"Claims.gathering.obligation_lb_Asahiro2025MAS_homonymous_0": ("gathering", "homonymous"),
                     "Claims.gathering.open_homonymous_gathering_0": ("gathering", "homonymous")})
CHANGED_BY_DESIGN.update(COMMENT_ONLY)
# hub task 322 (ruling of 23 Nov 2026, decision (i)): the [Pattanayak2024TimeColor] row gains its
# endpoint conjunct (Corollary 2, p. 11: O(log log n) epochs, O(1) colours) and loses the stale
# "could not be read off" comment.
CHANGED_BY_DESIGN['Claims.uniform_circle_formation.obligation_Pattanayak2024TimeColor_opaque_lights_2'] = (
    'uniform_circle_formation', 'opaque_lights')


# 25 Nov 2026, hub task 319 (ruling of 23 Nov 2026, A1, F1-F3, F6-F8): the advice result, the three
# delayed-treasure results and the three open questions of treasure-hunt / finite are NOT STATED
# (RESULT_NOT_STATED / OPEN_NOT_STATED of scripts/formalize.py).  The three rows that hub task 27
# changed and the two it added are withdrawn with them.
for _n in ("obligation_TaShma2014Deterministic_finite_0", "obligation_Xin2007Faster_finite_1",
           "open_finite_treasure_hunt_0"):
    del CHANGED_BY_DESIGN["Claims.treasure_hunt." + _n]
for _n in ("obligation_Xin2026Faster_finite_2", "open_finite_treasure_hunt_2"):
    del ADDED_BY_DESIGN["Claims.treasure_hunt." + _n]
REMOVED_BY_DESIGN.update({"Claims.treasure_hunt.%s" % n: ("treasure_hunt", v) for v, n in [
    ("advice", "obligation_Miller2015Tradeoffs_advice_0"),
    ("finite", "obligation_TaShma2014Deterministic_finite_0"),
    ("finite", "obligation_Xin2007Faster_finite_1"),
    ("finite", "open_finite_treasure_hunt_0"),
    ("finite", "open_finite_treasure_hunt_1")]})

# 25 Nov 2026, hub task 290 (contract-290.md C-d, indep-290.md): the open questions of
# mutual-visibility / crash-ssync and fat are NOT STATED (OPEN_NOT_STATED of scripts/formalize.py,
# with the cited pages); they were True placeholders.
for _v in ("crash_ssync", "fat"):
    for _i in (0, 1):
        _n = "Claims.mutual_visibility.open_%s_mutual_visibility_%d" % (_v, _i)
        REMOVED_BY_DESIGN[_n] = ("mutual_visibility", _v)
        CHANGED_BY_DESIGN.pop(_n, None); COMMENT_ONLY.pop(_n, None)

# 25 Nov 2026, hub task 320 (contract-320.md C4, indep-320.md): infinite-degrees R1 and the two
# memory-optimality rows are NOT STATED, the labelled open question is OPEN_NOT_STATED, the labelled
# result is restated over `Model.WithNat` (bound at the first-hit sibling) and the #52 lower bound is added.
REMOVED_BY_DESIGN.update({"Claims.treasure_hunt.%s" % n: ("treasure_hunt", v) for v, n in [
    ("infinite_degrees", "obligation_Pattanayak2024Treasure_infinite_degrees_0"),
    ("infinite_degrees", "obligation_optimal_memory_infinite_degrees"),
    ("labelled", "obligation_optimal_memory_labelled"),
    ("labelled", "open_labelled_treasure_hunt_0")]})
ADDED_BY_DESIGN["Claims.treasure_hunt.obligation_lb_Bouchard2023Almost_labelled_0"] = ("treasure_hunt", "labelled")
# hub task 65 step 2b (APPROVAL #65, 16 Nov 2026; coordinator, 26 Nov 2026): the two "not O" lower
# bounds of [Coleman2024Linear], verbatim from the accepted preview (shape `RNotBigOAt`)
for _v in ("line_one_away_distance", "line_one_away_none"):
    ADDED_BY_DESIGN["Claims.moving_target_search.obligation_lb_Coleman2024Linear_%s_0" % _v] = (
        "moving_target_search", _v)
CHANGED_BY_DESIGN["Claims.treasure_hunt.obligation_Bouchard2023Almost_labelled_0"] = ("treasure_hunt", "labelled")


# Hub task 300 (ruling of 23 Nov 2026): EC1/GN2/GN3 restated, EC2/EC3 added,
# GN4 and MF1–MF3 withdrawn, GN6–GN9 and MF4 retained as text.
CHANGED_BY_DESIGN.update({
    "Claims.online_exploration.obligation_Gehnen2025Graph_estimates_complete_0":
        ("online_exploration", "estimates_complete"),
    "Claims.online_exploration.obligation_Baligacs2026Sublogarithmic_general_1":
        ("online_exploration", "general"),
    "Claims.online_exploration.obligation_Klimm2026Sublogarithmic_general_2":
        ("online_exploration", "general"),
})
ADDED_BY_DESIGN.update({
    "Claims.online_exploration." + n: ("online_exploration", "estimates_complete")
    for n in ("obligation_lb_Gehnen2025Graph_estimates_complete_0",
              "obligation_optimal_time_estimates_complete")
})
REMOVED_BY_DESIGN.update({
    "Claims.online_exploration." + n: ("online_exploration", variant)
    for variant, names in (
        ("general", ("obligation_lb_Baligacs2026Lower_general_0",
                     *("open_general_online_exploration_%d" % i for i in range(4)))),
        ("minor_free", ("obligation_Baligacs2026Exploration_minor_free_0",
                        "obligation_lb_Baligacs2026Lower_minor_free_0",
                        "obligation_optimal_time_minor_free",
                        "open_minor_free_online_exploration_0")),
    )
    for n in names
})
SECTION_COMMENT_ONLY.add(("online_exploration", "minor_free"))


# 23 Nov 2026, hub task 299 (ruling of 23 Nov 2026): online-exploration cycles-randomized / estimates.
# R4 (time optimality: a gap) and R5, R6, E4 (placeholder `True`) are NOT STATED; E1 is restated
# on `Model.WithReal "estimateRatio"` and E2 is emitted (the #60 preview).
REMOVED_BY_DESIGN.update({"Claims.online_exploration.%s" % n: ("online_exploration", v) for v, n in [
    ("cycles_randomized", "obligation_optimal_time_cycles_randomized"),
    ("cycles_randomized", "open_cycles_randomized_online_exploration_0"),
    ("cycles_randomized", "open_cycles_randomized_online_exploration_1"),
    ("estimates", "open_estimates_online_exploration_0")]})
ADDED_BY_DESIGN["Claims.online_exploration.obligation_lb_Gehnen2025Graph_estimates_0"] = ("online_exploration", "estimates")
CHANGED_BY_DESIGN["Claims.online_exploration.obligation_Gehnen2025Graph_estimates_0"] = ("online_exploration", "estimates")
# 8 Dec 2026, hub task 69 (coordinator 2b; re-contract approved 8 Dec 2026): Daymude2021Energy
# Thm 9 (PDF p. 12), the per-(n,s) Omega(n/s) lower bound over Assemble/Matter/Energy.lean.
ADDED_BY_DESIGN["Claims.energy_distribution_amoebots.obligation_lb_Daymude2021Energy_unfair_0"] = (
    "energy_distribution_amoebots", "unfair")

# 2 Dec 2026, combined moving-target-search coordinator 2b (hub tasks 283, 284, 285, 287):
# #283 item 3 (rulings of 23 and 26 Nov 2026): the one-robot toward-distance lower bound and the
# lower half of its optimality row are read on moving targets (`RNeedsAt … (0 < u) … 3`,
# `MOVING_LOWER`), a strengthening; #284 R1 (ruling of 23 Nov 2026): the toward-none adversary
# premise asks for capture only on the instances with `0 < u` (a weaker premise, so a
# strengthening), for the three toward-none variants.
CHANGED_BY_DESIGN.update({
    "Claims.moving_target_search.%s" % n: ("moving_target_search", v) for v, n in [
        ("line_one_toward_distance", "obligation_lb_Coleman2022Line_line_one_toward_distance_0"),
        ("line_one_toward_distance", "obligation_optimal_time_line_one_toward_distance"),
        ("line_one_toward_none", "obligation_lb_Coleman2022Line_line_one_toward_none_0"),
        ("line_one_toward_none", "obligation_optimal_time_line_one_toward_none"),
        ("line_two_f2f_toward_none", "obligation_lb_Jawhar2026Linear_line_two_f2f_toward_none_0"),
        ("line_two_f2f_toward_none", "obligation_optimal_time_line_two_f2f_toward_none"),
        ("line_two_sr_toward_none", "obligation_lb_Jawhar2025Linear_line_two_sr_toward_none_0"),
        ("line_two_sr_toward_none", "obligation_optimal_time_line_two_sr_toward_none")]})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rev", default="e87ac5cd")
    ap.add_argument("--diff", metavar="REV",
                    help="compare the per-family claims files of REV with the working tree")
    ap.add_argument("--dir", default=os.path.join(ROOT, "MobilityMatters", "Formalization"))
    args = ap.parse_args()
    if args.diff:
        diff_mode(args.diff, os.path.join(args.dir, "Claims"))
    old = subprocess.run(["git", "show", "%s:MobilityMatters/Formalization/Claims.lean" % args.rev],
                         cwd=ROOT, capture_output=True, text=True, check=True).stdout
    fam_dir = os.path.join(args.dir, "Claims")
    new_parts = []
    for root, _dirs, files in sorted(os.walk(fam_dir)):
        for f in sorted(files):
            if f.endswith(".lean"):
                new_parts.append(open(os.path.join(root, f), encoding="utf-8").read())
    new = "\n".join(new_parts)
    # 14 Nov 2026: the new segment-search family has no pre-split counterpart.
    # Admit exactly its reviewed declarations, never changes to existing families.
    added = {"Claims.segment_search.assumptions_" + v for v in
             ("two_unknown", "two_known", "any_unknown", "any_known")}
    added |= {"Claims.segment_search.obligation_" + lb + "Kranakis2026Segment_" + v + "_0"
              for lb in ("", "lb_") for v in
              ("two_unknown", "two_known", "any_unknown", "any_known")}
    # survey batch of 18 Nov 2026: the fifth variant, disk evacuation (reviewed rows)
    added |= {"Claims.segment_search.assumptions_two_disk_evacuation",
              "Claims.segment_search.obligation_Kranakis2026Disk_two_disk_evacuation_0",
              "Claims.segment_search.obligation_lb_Kranakis2026Segment_two_disk_evacuation_0"}
    # 4 Dec 2026, coordinator 2b of hub task 88: the three-circle model of Theorem 3.2 and the
    # proved restriction lemma emitted in TwoUnknown.lean (reviewed with the task's patch)
    added |= {"Claims.segment_search.model_two_unknown_three_circles",
              "Claims.segment_search.two_unknown_lower_of_three_circles"}
    nd = decls(new)
    actual = {n for n in nd if n.startswith("Claims.segment_search.")}
    if actual:
        if actual != added:
            raise SystemExit("segment-search added declarations differ from the reviewed inventory")
        print("added family segment_search: 5 assumptions, 10 obligations, 1 model, 1 lemma")
        new = re.sub(r"^namespace segment_search\n.*?^end segment_search$", "", new,
                     flags=re.M | re.S)
    d_old, d_new = decls(old), decls(new)
    b_old, b_new = bodies(old), bodies(new)
    # since 12 Nov 2026 a family's body is spread over its variants' files: compare the family
    # header and every variant's `section` block instead
    p_old, p_new = pieces(old), pieces(new)
    allowed_sections = (set(CHANGED_BY_DESIGN.values()) | set(ADDED_BY_DESIGN.values())
                        | set(MAY_CHANGE_COMMENT_ONLY.values()) | SECTION_COMMENT_ONLY)
    if p_old != p_new:
        ok_p = True
        for fam in sorted(set(p_old) | set(p_new)):
            if p_old.get(fam) != p_new.get(fam):
                ho, so = p_old.get(fam, ("", {}))
                hn, sn = p_new.get(fam, ("", {}))
                vchanged = {v for v in so if v in sn and so[v] != sn[v]}
                if (ho == hn and set(so) == set(sn)
                        and all((fam, v) in allowed_sections for v in vchanged)):
                    print("family %s: variants changed by design (CHANGED_BY_DESIGN): %s"
                          % (fam, sorted(vchanged)))
                    continue
                ok_p = False
                print("family %s: header %s; variants only before %s, only after %s, changed %s"
                      % (fam, "same" if ho == hn else "DIFFERENT", sorted(set(so) - set(sn)),
                         sorted(set(sn) - set(so)), sorted(v for v in so if v in sn and so[v] != sn[v])))
    else:
        ok_p = True
    b_old = b_new = {}  # replaced by the per-variant comparison above
    ok = True
    actual_added = set(d_new) - set(d_old)
    if actual_added == set(ADDED_BY_DESIGN):
        print("added by design (14 Nov 2026, hub tasks 27 and 36 to 40):", sorted(actual_added))
    moved = [n for n in list(COMMENT_ONLY) + list(MAY_CHANGE_COMMENT_ONLY) if n in d_old and n in d_new
             and without_comments(d_old[n]) != without_comments(d_new[n])]
    if moved:
        print("COMMENT_ONLY declarations whose statement or docstring changed:", moved)
        sys.exit(1)
    removed = set(d_old) - set(d_new)
    # hub task 347 (25 Dec 2026): a text-only open question is a comment, no longer `Prop := True`
    text_only = {n for n in removed if ".open_" in n and without_comments(d_old[n]).rstrip().endswith(":=\n  True")}
    if text_only:
        print("text-only open questions, now comments (hub task 347): %d" % len(text_only))
    removed -= text_only
    if removed & set(REMOVED_BY_DESIGN):
        print("removed by design (REMOVED_BY_DESIGN):", sorted(removed & set(REMOVED_BY_DESIGN)))
    if removed - set(REMOVED_BY_DESIGN) or actual_added != set(ADDED_BY_DESIGN):
        ok = False
        print("names only before:", sorted(removed - set(REMOVED_BY_DESIGN))[:20])
        print("names only after:", sorted(set(d_new) - set(d_old))[:20])
    changed = [n for n in d_old if n in d_new and d_old[n] != d_new[n]]
    unlisted = [n for n in changed if n not in CHANGED_BY_DESIGN and n not in MAY_CHANGE_COMMENT_ONLY]
    stale = sorted(set(CHANGED_BY_DESIGN) - set(changed))
    if unlisted:
        ok = False
        print("declarations whose text changed (%d):" % len(unlisted), unlisted[:20])
    if stale:
        ok = False
        print("CHANGED_BY_DESIGN entries that did not change:", stale)
    if changed and not unlisted:
        print("declarations changed by design (CHANGED_BY_DESIGN, %d): %s" % (len(changed), changed))
    if set(b_old) != set(b_new):
        ok = False
        print("families only before/after:", sorted(set(b_old) ^ set(b_new)))
    bchanged = [f for f in b_old if f in b_new and b_old[f] != b_new[f]]
    if bchanged:
        ok = False
        print("family bodies that changed:", bchanged)
    ok = ok and ok_p
    nvar = sum(len(v[1]) for v in p_old.values())
    print("%d declarations, %d families, %d variant sections: %s"
          % (len(d_old), len(p_old), nvar,
             ("IDENTICAL but the %d listed exceptions" % len(CHANGED_BY_DESIGN)) if ok
             else "DIFFERENT"))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
