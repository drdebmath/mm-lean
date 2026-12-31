module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.RingSsyncBlind
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.RingAsyncWeak
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.NonVertexTransitiveRr
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.InfiniteGridRr
public import MobilityMatters.Formalization.Claims.GatheringObliviousGraphs.GridAsyncBlind
public import MobilityMatters.Assemble.ObliviousGridGathering
public import MobilityMatters.Survey.GatheringObliviousGraphs.GridClasses

@[expose] public section

/-!
# Statement preview: start-distance and start-class rows of `gathering-oblivious-graphs`
(task #51, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator)
into `Formalization/Claims/GatheringObliviousGraphs/{RingSsyncBlind,RingAsyncWeak,
NonVertexTransitiveRr,InfiniteGridRr,GridAsyncBlind}.lean`, namespace
`Claims.gathering_oblivious_graphs`, for the entries the coordinator approved (APPROVAL #51
(1/3)–(3/3), notes of 15 Nov 2026).  They are written here in the namespace
`Previews.gathering_oblivious_graphs` so that they do not clash with the generated names.
Each is a statement only: no proof is given (status STATED ONLY).

Note for 2b: `RingSsyncBlind.lean` now imports only `Framework.Core`; the new row uses
`QuestionOnT`, so it needs `Formalization.TeamFromInstance.Core` (as `RingAsyncWeak.lean`).
`NeedsOmegaTimeT` and `ThetaBoundTimeTOn` are in `TeamFromInstance.Omega`
(`InfiniteGridRr.lean` and `NonVertexTransitiveRr.lean` import `TeamFromInstance.Core` only).

`M.startDistance` is the field of `Framework.Core`: it is populated only by the engines
`Assemble/ObliviousGraphGatheringNVT.lean` (`assembleNVT`) and
`Assemble/ObliviousGridGathering.lean` (`assembleInfiniteGrid`), each of which proves that it
is positive on starts that are not gathered and unbounded on admitted starts (of the class, for
the grid).  The generator must read it only in the two variants routed to these engines
(`START_DISTANCE_VARIANTS`), since its default elsewhere is the junk `0`, which makes a row
with the growth clause of `NeedsOmegaTimeT` false, not vacuous.

| entry | source | Lean | status |
|---|---|---|---|
| ring-ssync-blind, lower bound 0 (impossible) | [Klasing2008Ring] Prop 2.1 p.33 (PDF p.7) | `obligation_lb_Klasing2008Ring_ring_ssync_blind_0` | GENERATED (hub task 269, Lean 7f88876d5, per instance); preview retired 25 Nov 2026 |
| ring-async-weak, lower bound 2 (impossible, `k = 4`, `n = 7`) | [DEmidio2018Characterizing] Thm 3.5 p.9 | `obligation_lb_DEmidio2018Characterizing_ring_async_weak_2` | STATED ONLY |
| non-vertex-transitive-rr, lower bound 0 (`Ω(d)`) | [Cicerone2025NonVertexTransitive] Lemma 1 p.4 | `obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0` | STATED ONLY |
| infinite-grid-rr, lower bound 1 (`Ω(d)`, class not `U_ST`) | [Cicerone2025Gathering] Lemma 1 p.4 | `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1` | STATED ONLY |
| infinite-grid-rr, optimality time (`Θ(d)`, class not `U_ST`) | [Cicerone2025Gathering] Lemma 1 p.4, Thm 5 p.21 (`O(n+m)` p.23) | `obligation_optimal_time_infinite_grid_rr` | STATED ONLY |
| grid-async-blind, lower bound 0 (impossible on the class) | [DAngelo2016Gathering] Thm 2 p.4, Thm 4 p.6 (scope: Thm 1 p.3) | `obligation_lb_DAngelo2016Gathering_grid_async_blind_0` | STATED ONLY |
| infinite-grid-rr, the alternative `{C(1×2), C(1×3)}` | [Cicerone2025Gathering] Thm 6 p.23 (only sketched) | none | reported only |
-/

namespace Previews

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs

-- The preview `obligation_lb_Klasing2008Ring_ring_ssync_blind_0` was retired on 25 Nov 2026: the row is
-- generated per instance (hub task 269, Lean 7f88876d5, `Claims.gathering_oblivious_graphs`).

/-- **Survey lower bound [DEmidio2018Characterizing]** on the measure `time`: at least
\\text{impossible}.  Bottleneck: asynchrony.
Source: [DEmidio2018Characterizing] Theorem 3.5, PDF p.9 (journal p.65): "The problem of gathering
4 robots disposed on a ring of 7 nodes cannot be solved in async."  Global weak multiplicity
detection (Definition 2.2) and dispersed starts (§3, p.5), as in the variant.  Stated word for
word: on the ring of `7` nodes, the team of `4` fails on some admitted start.
Reported, not stated: the exploration (§3.3, p.9) was run from the symmetric start (i) of their
Fig. 3 (axis through a node); the pruning by Lemmas 3.2–3.4 uses that (i) can generate every
other start, and the proof is computer-assisted (57 600 strategies), so "from start (i)" is how
the proof was run, not a claim of the paper.
**Model fidelity**: any model bound to this row must have CORDA pending moves (Look and Move
separated, robots moving on stale snapshots; p.10: "the occurrence of pending moves is
crucial").  Atomic-round async contains SSYNC, where the same robots gather (Theorem 4.2, p.10),
so the row would be false there. -/
def obligation_lb_DEmidio2018Characterizing_ring_async_weak_2 (M : Model)
    (hassumptions : M.assumptions = Claims.gathering_oblivious_graphs.assumptions_ring_async_weak) :
    Prop :=
  QuestionOnT M (fun w => M.size w = 7) (Bound.exact 4) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Cicerone2025NonVertexTransitive]** on the measure `time`: at least
\\Omega(d).  Bottleneck: distance.
Source: [Cicerone2025NonVertexTransitive] Lemma 1, p.4: "Given an initial configuration
C=(G,λ), any resolution algorithm for Gathering on C under RR requires Ω(∆(C)) epochs", where
`∆(C)` is the largest distance between two occupied nodes (p.3); with a worst-case start,
`∆(C) = diam(G)` (p.4).  `d` is `M.startDistance`, the largest graph distance between two
occupied start nodes.  No class: every start on a graph that is not vertex-transitive is
gatherable (Theorem 1 with terminal orbits, p.6; Theorem 5 without, p.13), so the hypothesis of
the row is met by some algorithm.
Intended model: `assembleNVT nvtRrAxes gatheringGoal` (`Assemble/ObliviousGraphGatheringNVT.lean`;
`nvt_startDistance_pos`, `nvt_startDistance_unbounded`, `nvt_admitted_exists`). -/
def obligation_lb_Cicerone2025NonVertexTransitive_non_vertex_transitive_rr_0 (M : Model)
    (hassumptions :
      M.assumptions = Claims.gathering_oblivious_graphs.assumptions_non_vertex_transitive_rr) :
    Prop :=
  NeedsOmegaTimeT M (fun w => M.startDistance w)

/-- **Survey lower bound [Cicerone2025Gathering]** on the measure `time`: at least \\Omega(d).
Bottleneck: distance.
Source: [Cicerone2025Gathering] Lemma 1, p.4, printed as "requires Ω(diam(G)) epochs"; its proof
shows `∆(C)/2` epochs (the two robots at distance `∆(C)` must meet, and each moves at most one
edge per epoch), and on the infinite grid `diam(G)` is infinite, so `d = ∆(C)` (the survey's
reading) is the faithful one.  `d` is `M.startDistance`.
The precondition on the **instances** (`INSTANCE_CLASS`): the class is a parameter `instances`,
bound to the starts not in `U_ST` (`notUST` of `Assemble/ObliviousGridGathering.lean`;
[Cicerone2025Gathering] §6.2, p.20: the `(1×2)`-configuration and the `(2×2)`-configuration with
three occupied nodes).  Without the class the row is vacuous: `C(1×2)` is ungatherable under RR
(Theorem 1, p.6), so no algorithm meets the hypothesis.  Lemma 1 holds for every start, so the
restriction to the class follows from it.  A proof counts only bound to that class, with a
witness that it is inhabited (`grid_admitted_exists`, `grid_startDistance_unbounded`).
Intended model: `assembleInfiniteGrid infiniteGridRrAxes gatheringGoal`. -/
def obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1 (M : Model)
    (hassumptions : M.assumptions = Claims.gathering_oblivious_graphs.assumptions_infinite_grid_rr)
    (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.startDistance w) instances

/-- **Survey optimality**: the measure `time` of the variant "Infinite grid, round robin" is
tight.  $\\Theta(d)$ epochs.
Upper side: [Cicerone2025Gathering] Theorem 5, p.21: "If C ∉ U_ST, then the Gathering problem
can be optimally solved in C under the RR scheduler", by algorithm `A_ST` in `O(n + m)` epochs
for the `m × n` rectangle enclosing the robots (p.23), which is `O(∆(C))`.
Lower side: `obligation_lb_Cicerone2025Gathering_infinite_grid_rr_1` (Lemma 1, p.4).
Both on the class `instances`, bound to the starts not in `U_ST` (`notUST`, p.20) through
`INSTANCE_CLASS`.  Reported only: Theorem 6 (p.23) gives the alternative class excluding
`{C(1×2), C(1×3)}` instead, and is only sketched.
Intended model: `assembleInfiniteGrid infiniteGridRrAxes gatheringGoal`. -/
def obligation_optimal_time_infinite_grid_rr (M : Model)
    (hassumptions : M.assumptions = Claims.gathering_oblivious_graphs.assumptions_infinite_grid_rr)
    (instances : M.World → Prop) : Prop :=
  ThetaBoundTimeTOn M instances Bound.finite (Bound.finite) (Bound.finite)
    (Bound.bigO (fun w => M.startDistance w)) (fun w => M.startDistance w)

/-- **Survey lower bound [DAngelo2016Gathering]** on the measure `time`: at least
\\text{impossible}.  Bottleneck: symmetry breaking.
Sources: [DAngelo2016Gathering] Theorem 2, p.4: "If a configuration C is periodic, or symmetric
with respect to an axis passing through edges (i.e., dividing the grid into two halves from the
even side), then C is ungatherable"; periodic: invariant under rotations of 90 or 180 degrees
(Definition 1, p.3).  Theorem 2 sits in §3.2 "Odd × even grids" and §3.3 reuses it for even ×
even grids; on odd × odd grids every start is gatherable (Theorem 1, p.3), so the class excludes
them.  Theorem 4, p.6: on the `2 × 2` grid with more than one node occupied and no multiplicity
detection, every configuration is ungatherable.
The precondition on the **instances** (`INSTANCE_CLASS`): the class is a parameter `instances`,
bound to the starts whose occupied set is `GridClasses.Ungatherable`
(`Survey/GatheringObliviousGraphs/GridClasses.lean`).  Shape: per instance, every algorithm
fails on every start of the class.
**Model fidelity**: the variant has no model; a later finite-grid engine must include every
SSYNC schedule (the three-occupied case of Theorem 4 rests on [Klasing2008Ring], whose adversary
is SSYNC; under FSYNC the two ends of an L on the `2 × 2` grid both step onto the middle node and
gather), and must not be routed as `model_grid_async_blind` unless it is CORDA async. -/
def obligation_lb_DAngelo2016Gathering_grid_async_blind_0 (M : Model)
    (hassumptions : M.assumptions = Claims.gathering_oblivious_graphs.assumptions_grid_async_blind)
    (instances : M.World → Prop) : Prop :=
  ∀ alg : M.Algo, ∀ w : M.World, instances w → ¬ M.Solves alg w

/-! ## The intended models meet the assumption hypotheses -/

open MobilityMatters.Assemble.ObliviousGraphGathering in
theorem intended_model_non_vertex_transitive_rr_assumptions :
    (assembleNVT nvtRrAxes gatheringGoal).assumptions =
      Claims.gathering_oblivious_graphs.assumptions_non_vertex_transitive_rr := rfl

open MobilityMatters.Assemble.ObliviousGraphGathering in
theorem intended_model_infinite_grid_rr_assumptions :
    (assembleInfiniteGrid infiniteGridRrAxes gatheringGoal).assumptions =
      Claims.gathering_oblivious_graphs.assumptions_infinite_grid_rr := rfl

end gathering_oblivious_graphs

end Previews
