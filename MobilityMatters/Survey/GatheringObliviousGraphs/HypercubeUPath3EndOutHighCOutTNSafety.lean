module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnSchedidOk
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared

@[expose] public section

/-!
# Hypercubes, round robin: three-robot round-robin safety criterion

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_three_safe` | PROVED |

Proof.  Three robots, round robin `0, 1, 2` (`tnAct t = t % 3`), positions `tnPos` from a
recursion with the adversary's frames `tnF`: at an injective state the frame of `hTriple`; at a
two-site state the frame of `hPair` when `forbidTwo = false` and the active robot is at distance
`2` from the other site, else the frame `1`.  With the frame `1` both sites have the same view
(`tn_view_common`), so a stay there is a stay of every robot.  The invariant `tnInv`: the state is
injective, or two sites at distance `≥ 2`, and if `forbidTwo` and the distance is `2`, the active
robot is a tower member or the common answer is to stay.  A tower member's move along one edge
restores three sites; a singleton's move from distance `≥ 3` leaves distance `≥ 2` and the next
robot is a tower member (`tn_inv_step`).  The run is never gathered.  Helpers `tn_actId`,
`tn_schedId_ok`, `tn_mkExec` are copies of `HypercubeUPath3StarIn.lean` §1;
`hview_none_eq_ite` and `not_solves_of` come from `Shared/Helpers09.lean` (`tn_hviewN` and
`tn_not_solves_of` are compatibility aliases of them for one outside file).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNSafety

open MobilityMatters.Formalization

open MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Survey.GatheringObliviousGraphs
export MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared (TW tn_actId tn_schedId tn_schedId_ok tn_mkExec tdist flipW tdist_comm ne_of_tdist tdist_flip flipW_ne hdest_one_some hframe_one fin3_cases inj_of3 cover3 occ_iff swap2 sym2 tn_view_common tn_view_pair tnAct tnAct_ne tnF tnStep tnPos tnInv tn_not_gathered tn_inv_step tn_three_safe)

/-! ## 1. Views and executions (copied from `HypercubeUPath3StarIn.lean` §1) -/

/-- Kept for `HypercubeUPath3ClawStayQLeafROutWStayBackNear`, which uses this name; the shared
lemma is `Helpers09.hview_none_eq_ite`. -/
theorem tn_hviewN {d k : ℕ} (c : Fin k → TW d) (p : TW d) (π : Equiv.Perm (Fin d))
    (z : TW d) : hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Helpers09.hview_none_eq_ite c p π z

/-- Kept for `HypercubeUPath3ClawStayQLeafROutWStayBackNear`, which uses this name; the shared
lemma is `Helpers09.not_solves_of`. -/
theorem tn_not_solves_of {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → TW d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  Helpers09.not_solves_of e h

/-! ## 2. Distances, flips, three robots -/

/-! ## 3. The run and its invariant -/

/-! ## 4. The criterion -/

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNSafety
