module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers09
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcHdestMap
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TcSchedidOk
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared

@[expose] public section

/-!
# Hypercubes, round robin: explicit three-robot cycle for the merging answers

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, with the placement
quantifier of §3 p.4 ("If there exists a gathering algorithm for all the placements of robots
corresponding to C, we say that C is gatherable").  Fixed helper for #1455, over the native
no-multiplicity round-robin axes `Models.axes_hypercube_rr`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_hook_cycle` | PROVED |

Proof.  Robots `0, 1, 2` start on `x = flipR y a`, `z = flipR y b`, `y`, round robin `0, 1, 2`;
write `q = flipR x e`.  Round 0: `x → q` (`hE`, frame `1`).  Round 1: `z → y` (`hHook`, frame `1`).
Round 2: the robot `2` on the tower `y` moves to `x` (`hD`; on the answer `e` the adversary uses
the frame `swap a e`, which fixes the view: `tc_swap_view`).  The positions are then `q, y, x`,
the image of the start under the cube automorphism `φ = hframe c σ` (`c = x ⊕ σ y`,
`σ = swap a b * swap a e`, so `σ a = e`, `σ b = a`, `φ y = x`).  The execution repeats the
three-round block under the powers `φ^n` (`tc_pow`), with the frames `σ^n * π`; views and moves
carry over by composing frames (`Helpers09.hview_map` and `tc_hdest_map`, the latter copied from
`HypercubeUPath3EndOutQ3.lean`), and every state has two robots on distinct nodes, which `φ^n`
keeps distinct (`Helpers09.hframe_inj`).  So the run is never gathered (`tc_cycle`).  No simulation or
exhaustive search.  Helpers `tc_actId`, `tc_schedId_ok`, `tc_mkExec` are copies of
`HypercubeUPath3StarIn.lean` §1; `hview_none_eq_ite`, `not_solves_of` and the frame lemmas
`hframe_comp`, `hframe_inj`, `hframe_unitW`, `hview_map` come from `Shared/Helpers09.lean`.
Import closure: the stub's (`Models.HypercubeRr`) plus `Shared/Helpers09.lean`, which imports only it.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNCycle

open MobilityMatters.Formalization

open MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Survey.GatheringObliviousGraphs
export MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3TNShared (flipR TW tc_view_occ tc_actId tc_schedId tc_schedId_ok tc_mkExec tc_hdest_map tc_flip_flip tc_flip_comm tc_flip_ne tc_hframe_flip tc_hframe_centre tc_hdest_one tc_swap_view tc_pow tc_A tc_A_zero tc_A_succ tc_pos tc_F tc_step_map tc_cycle tc_B tc_main tn_hook_cycle)

/-! ## Cube automorphisms (copied from `HypercubeUPath3EndOutQ3.lean`) -/

/-! ## Words and flips -/

/-! ## The cycle under the powers of an automorphism -/

/-! ## The explicit three rounds -/

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNCycle
