module

public import MobilityMatters.Formalization.Bound.Gathering.LimitedCompass
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Survey.Gathering.LimitedCompassProgram
public import MobilityMatters.Survey.Gathering.LimitedCompassSolves

@[expose] public section

/-!
# Gathering, variant `limited_compass`: the three audited rows

Hub task #914, over `model_limited_compass` after the coordinator's 2b of 27 Nov 2026 (the unit of
the frames is `known`: [Flocchini2005Limited] p.156 `Diagonal_Movement` reads `V`; with V common,
units of V are a common unit, p.149 fn.1).  All three rows rest on one theorem, `claim`: the
oblivious program `LimitedCompassProgram.flAlgo` (the paper's algorithm, §3 pp.154-156, with
`V = 1`) solves every admitted instance (`LimitedCompassSolves.fl_solves`, [Flocchini2005Limited]
Theorem 4.2, PDF p.20: from every start whose distance graph at radius V is connected, ASYNC,
every team).

| source | Lean name | status |
|---|---|---|
| [Flocchini2005Limited] Thm 4.2 (`obligation_Flocchini2005Limited_limited_compass_0`) | `obligation_Flocchini2005Limited_limited_compass_0` | PROVED (restricted: rigid in effect, every move has length <= V, Lemma 4.1, while the paper allows any minimum step delta > 0; proof in subtasks #1808-#1823, all submitted) |
| survey optimality "colours tight, no colours" | `obligation_optimal_colours_limited_compass` | as the row above (the lower half `0 <= coloursAt` proved here) |
| Lemma 4.7 lower bound, generated over the connected-start model (`obligation_lb_..._0`) | `obligation_lb_Flocchini2005Limited_limited_compass_0_refuted` | REFUTED at this model by the solver (hub #260 option (a)); its source content (disconnected start) is proved over `Proofs.model_disconnected_compass` |

**Limits.**  The time optimality ("unknown") has no proposition.  The non-rigidity is vacuous in
this model (`nonRigid 1`, V = 1).  Since 26 Dec 2026 the two upper rows are bound to the model with any
minimum step `δ > 0` and proved there: `Gathering/LimitedCompassNonRigid.lean` (hub task #7303).
-/

namespace MobilityMatters.Survey.Gathering.RowsLimitedCompass
open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Gathering.Models

theorem claim :
    ClaimT model_limited_compass Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite
      Bound.finite := by
  refine ⟨LimitedCompassProgram.flAlgo, 0,
    ⟨⟨⟨⟨2, ⟨fun _ => 0, 0⟩⟩, by change 2 ≤ 2; omega, trivial, ?_⟩,
      Assemble.Plane.Compose.composeT_admits _ _ _ _, trivial⟩, ?_, trivial, trivial,
      fun w _ => LimitedCompassSolves.fl_solves w⟩⟩
  · exact Assemble.Plane.Compose.connected_const (by norm_num) 1 (by norm_num) 0
  · intro w _
    exact le_of_eq rfl

theorem obligation_Flocchini2005Limited_limited_compass_0 :
    Claims.gathering.obligation_Flocchini2005Limited_limited_compass_0
      (M := model_limited_compass) (hassumptions := model_limited_compass_assumptions) := claim

theorem obligation_optimal_colours_limited_compass :
    Claims.gathering.obligation_optimal_colours_limited_compass
      (M := model_limited_compass) (hassumptions := model_limited_compass_assumptions) :=
  ⟨claim, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

theorem obligation_lb_Flocchini2005Limited_limited_compass_0_refuted :
    ¬ Claims.gathering.obligation_lb_Flocchini2005Limited_limited_compass_0_at_model := by
  intro h
  obtain ⟨alg, C, hm⟩ := claim
  exact h ⟨alg, C, hm.finite⟩

end MobilityMatters.Survey.Gathering.RowsLimitedCompass
