module

public import MobilityMatters.Survey.BlackHoleSearch.Generated
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.LowerBound

@[expose] public section

/-!
# Black hole search, `async-whiteboards`: the lower bound `Δ + 1` over the generated model

The generated model `Models.model_async_whiteboards` is the asynchronous whiteboard model of
[Dobrev2006Searching], §2.1, on simple 2-connected graphs, the agents knowing `n` (an
algorithm is a protocol for every size and every bound on the ports, `KnownAlgo`).  This file
proves the survey's lower bound over it:

| source / obligation | Lean name | status |
|---|---|---|
| [Dobrev2006Searching] Thm 3.4 p.9, `lb_Dobrev2006Searching_async_whiteboards_0`: at least `Δ + 1` agents | `lb_async_whiteboards` (from `theorem3_4_cover`; the proof is `Lemmas/LowerBound.lean`, hub task 614) | PROVED |
| non-vacuity: two agents solve the triangle | `async_whiteboards_nonvacuous` | PROVED |

The paper's Theorem 3.4 (`Dobrev2006Searching.theorem3_4`, used here in its covering-walk form
`theorem3_4_cover`) gives, for a protocol and a team of
at most `Δ` agents, a graph on *some* type of `n` nodes; the instances of the model live on
`Fin n`.  The bridge is a **relabelling** of the nodes (`relabel`): the execution on
the relabelled graph is the relabelled execution (`run_sim`), so the protocol solves the one
instance exactly when it solves the other (`solves_relabel_iff`), and the relabelling keeps
the graph simple, 2-connected and of the same maximum degree.  The relabelling lemmas live in
`Lemmas/Relabel.lean` (hub task 451) and are re-exported here under their old names.

Non-vacuity (`async_whiteboards_nonvacuous`): two agents running the triangle protocol solve the
triangle, an instance of the model; so the model is not degenerate.

**The goal of this model is the covering walk since 10 Nov 2026** (`Assemble.BlackHole.coverGoal`,
`proof/bhs-goal-repair.md`): a survivor stops with a walk from its node that avoids the black
hole and passes through every other node (`BlackHoleModel.SolvesCover`), because with the old
goal (a port path to the black hole) no protocol works
(`BlackHoleNoLinkCertificate.no_protocol_knows_a_link`).  The lower bound is re-proved over it
from `theorem3_4_cover` and `solvesCover_relabel_iff` (the relabelling of a covering walk,
`trace_relabel`, `coversSafe_relabel`); the witness is the triangle protocol with the covering
output (`triangleCoverKnownAlgo`: the survivor reports the walk back to the home base).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboards

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models

/-! ## Relabelling the nodes of a port-labelled graph

The one copy is `Lemmas/Relabel.lean` (hub task 451); the old names are kept here. -/

export MobilityMatters.Survey.BlackHoleSearch.Relabel (relabel relabel_degree relabel_nbr
  relabel_rev follow_relabel solved_relabel solves_relabel_iff trace_relabel coversSafe_relabel
  solvedBy_relabel solvesBy_relabel_iff solvesCover_relabel_iff noLoops_relabel
  maxDegreeLE_relabel twoConnected_relabel)

/-! ## The lower bound -/

/-- **The survey's lower bound [Dobrev2006Searching] for `async-whiteboards`: at least `Δ + 1`
agents — PROVED in the generated model.**  For every `d ≥ 3`, no algorithm of at most `d`
agents (knowing `n`, and `d` as the bound on the ports) solves every simple 2-connected
instance of maximum degree at most `d`: on `d + 4` nodes, the graph of Theorem 3.4
(`Papers.Dobrev2006Searching.theorem3_4_cover`, the covering-walk form), relabelled onto `Fin (d + 4)`, defeats it. -/
theorem lb_async_whiteboards :
    Claims.black_hole_search.obligation_lb_Dobrev2006Searching_async_whiteboards_0
      model_async_whiteboards model_async_whiteboards_assumptions :=
  LowerBound.lb_async_whiteboards

/-! ## Non-vacuity -/

/-- The triangle algorithm, as an algorithm of agents that know `n`: on two ports, the coded
triangle protocol; elsewhere, waiting; two agents.  (Its survivor reports a port path to the
black hole: the witness of the goal `Solved`, the goal of this model before 10 Nov 2026.) -/
noncomputable def triangleKnownAlgo : KnownAlgo .async where
  P _ D := Proofs.triangleAlgo.P D
  k := 2

/-- The triangle protocol with the **covering output** (`triangleCoverProtocol`: the survivor
reports the walk back to the home base), coded by natural numbers, on two ports; elsewhere,
waiting. -/
noncomputable def triangleCoverP (D : ℕ) : Protocol ℕ ℕ D :=
  match D with
  | 2 => Proofs.encProtocol triangleCoverProtocol Fin.val Proofs.decodeFin2 (fun _ => 0)
      (fun _ => ())
  | D => Proofs.waitProtocol D

/-- The triangle algorithm with the covering output, as an algorithm of agents that know `n`:
two agents. -/
noncomputable def triangleCoverKnownAlgo : KnownAlgo .async where
  P _ D := triangleCoverP D
  k := 2

/-- **The model is not degenerate**: two agents solve the triangle, an instance of the model
(of maximum degree `2`), for the model's goal, the covering walk (10 Nov 2026: the survivor
stops at a neighbour of the home base with the walk back home, which avoids the black hole and
passes through both safe nodes; `triangleCover_solves`).  The lower bound
`lb_async_whiteboards` is therefore not vacuous: the model has algorithms that meet the goal,
and the classes of maximum degree at most `d ≥ 3` contain the triangle, so every algorithm
admits an instance of each of them. -/
theorem async_whiteboards_nonvacuous :
    ∃ alg w, (model_async_whiteboards).admits alg w ∧ (model_async_whiteboards).Solves alg w := by
  refine ⟨(triangleCoverKnownAlgo : Algo axes_async_whiteboards), Generated.triangleGraphInst,
    (fun h => nomatch h), ?_⟩
  intro b hb
  change SolvesCover (ring 3 le_rfl 2 le_rfl) 0 b (triangleCoverP 2) 2
  exact Proofs.solvesCover_encode triangleCoverProtocol Fin.val Proofs.decodeFin2 (fun _ => 0)
    (fun _ => ()) (fun s => Fin.ext (Nat.mod_eq_of_lt s.isLt)) (fun _ => rfl) _ _ _
    (triangleCover_solves (ring 3 le_rfl 2 le_rfl) 0 b (by rfl) (fun _ => rfl)
      (ring_noLoops (n := 3) le_rfl le_rfl) hb)

#print axioms solves_relabel_iff
#print axioms solvesCover_relabel_iff
#print axioms lb_async_whiteboards
#print axioms async_whiteboards_nonvacuous

end MobilityMatters.Survey.BlackHoleSearch.GeneratedWhiteboards
