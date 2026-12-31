module

public import MobilityMatters.Survey.ObliviousExploration.GeneratedRing

@[expose] public section

/-!
# The upper-bound rows of `oblivious-exploration` on rings: what the generated models can state

**Finding (5 Nov 2026).**  In the generated ring models (`obliviousRingModel`) a program is
admitted on the rings with `0 < k < n`.  A program with **no robot** is admitted on no ring, so
it "solves every ring it admits" vacuously.  The Framework's `Claim` had no guard, unlike
`QuestionOn`, and was then true for every bound on the agents; since 5 Nov 2026 it asks the
witness to admit an instance, so this vacuous witness is ruled out
(`zeroProgram_not_witness`).  The shapes that ask
something of *every* solver -- `NeedsOmegaTime` (row 6), `ThetaBoundTime` (row 7),
`AgentComplexityIs` (row 14) -- are **false** there for the same reason
(`lamani_time_shape_diagnostic`, `optimal_time_shape_diagnostic`, their old shapes written out;
rows 6 and 7 are NOT STATED since hub task 297, the model having no move measure; the third,
`devismes_optimal_shape_diagnostic` on `ring-randomized-ssync`, was removed on 12 Nov 2026 with
that variant's model, defect queue item 38).  These are facts about the shape of the model, **not**
results and not refutations of the survey; they are kept as diagnostics for the fix.

**The faithful statement.**  The survey records every one of these results under a
precondition (`assumes` in the survey's data): `gcd(n, 5) = 1` (row 2), odd `n > 7` (row 8),
`n ≥ 10`, `3 ∤ n` (rows 15, 16), `n > 8` (row 12), rigid starts and `5 ≤ k ≤ n - 3` (row 17).
The shape `ClaimOn` below is the dual of `QuestionOn`: some algorithm meets the bounds, admits
an instance of the class (the guard), and solves every admitted instance of the class.  With
the class `True` it is `Claim` (`ClaimOn.claim`), which carries the same guard.

| obligation (in the shape `ClaimOn`, the survey's precondition) | theorem | status |
|---|---|---|
| rows 15, 16: three robots, exclusive perpetual, `n ≥ 10`, `3 ∤ n` | `berard_claimOn`, `blin_claimOn` | proved over the **exact** generated model `Models.model_ring_exclusive_perpetual`, non-vacuously (the guard) |

Row 15's algorithm ([Blin2010Exclusive]) is not correct under the papers' ASYNC; the existential
statement of the row is discharged by the corrected algorithm of [Berard2016Formal]
(`CorrectedThree.program`), as row 16.
-/

namespace MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper

open MobilityMatters.Formalization MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-! ## The shape `ClaimOn` -/

/-- With the class of every instance, `ClaimOn` gives `Claim`. -/
theorem ClaimOn.claim {M : Model} {a c b t : Bound M.World}
    (h : ClaimOn M (fun _ => True) a c b t) : Claim M a c b t := by
  obtain ⟨alg, ha, hc, hb, ht, ⟨w, hw, -⟩, hall⟩ := h
  exact ⟨alg, ha, hc, hb, ht, ⟨w, hw⟩, fun w hw => hall w hw trivial⟩

/-- `ClaimOn` and `QuestionOn` on the same class and bounds are contradictory: the two shapes
are each other's negation (up to the guard). -/
theorem ClaimOn.not_questionOn {M : Model} {P : M.World → Prop} {a c b t : Bound M.World}
    (h : ClaimOn M P a c b t) : ¬ QuestionOn M P a c b t := fun hq => hq h

/-! ## The diagnostic: a program that admits nothing -/

/-- The **program with no robot**. -/
def zeroProgram : ObliviousRingProgram where
  robots := 0
  initPos := fun _ _ i => i.elim0
  compute := fun _ _ => .stay

/-- The program with no robot is admitted on no ring, in each of the three ring models (the
variant `ring-randomized-ssync` has no model since 12 Nov 2026, defect queue item 38). -/
theorem zeroProgram_not_admitted (w : ObliviousRingInstance) :
    ¬ Models.model_ring.admits zeroProgram w ∧ ¬ Models.model_ring_ssync.admits zeroProgram w ∧
      ¬ Models.model_ring_exclusive_perpetual.admits zeroProgram w := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd h.1 (lt_irrefl 0)

/-- **The guard rules the vacuous witness out** (5 Nov 2026): since the Framework's `Claim`
asks the witness to admit an instance (`∃ w, M.admits alg w`), an algorithm that admits no
instance witnesses no `Claim`.  Before the guard, the program with no robot made rows 2 and 16
vacuously true over the generated models (the diagnostics `lamani_five_vacuous`,
`berard_vacuous`, now withdrawn: they are false). -/
theorem not_witness_of_admits_nothing {M : Model} (alg : M.Algo)
    (hnone : ∀ w, ¬ M.admits alg w) : ¬ ∃ w, M.admits alg w :=
  fun ⟨w, hw⟩ => hnone w hw

/-- The program with no robot is not a witness of a `Claim` over the generated ring model. -/
theorem zeroProgram_not_witness : ¬ ∃ w, Models.model_ring.admits zeroProgram w :=
  not_witness_of_admits_nothing (M := Models.model_ring) zeroProgram
    (fun w => (zeroProgram_not_admitted w).1)

/-- **Diagnostic, not a result**: the old shape of row 6 (`Ω(n)` moves, `NeedsOmegaTime`), written
out, is **false** over the generated model `ring`: the program with no robot solves every ring it
admits (none), and has no admitted ring to be slow on.  The row is NOT STATED since hub task 297
(the model has no move measure). -/
theorem lamani_time_shape_diagnostic :
    ¬ NeedsOmegaTime Models.model_ring (fun w => Models.model_ring.size w) := by
  intro h
  obtain ⟨c, -, hN⟩ := h zeroProgram (fun w hw => absurd hw (zeroProgram_not_admitted w).1)
  obtain ⟨w, hw, -⟩ := hN 0
  exact (zeroProgram_not_admitted w).1 hw

/-- **Diagnostic, not a result**: the old shape of row 7 (`ThetaBoundTimeT` since 12 Nov 2026),
written out, is false over the generated model `ring`, for the reason of row 6: its lower half
needs an admitted ring of the program with no robot, and there is none.  The row is NOT STATED
since hub task 297. -/
theorem optimal_time_shape_diagnostic :
    ¬ ThetaBoundTimeT Models.model_ring (Bound.atMost (fun _ => 5)) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => Models.model_ring.size w)) (fun w => Models.model_ring.size w) := by
  intro h
  obtain ⟨c, -, hN⟩ := h.2 zeroProgram (fun w hw => absurd hw (zeroProgram_not_admitted w).1)
  obtain ⟨w, hw, -⟩ := hN 0
  exact (zeroProgram_not_admitted w).1 hw

/-! ## Rows 15 and 16, in the shape `ClaimOn`, over the exact generated model -/

/-- The precondition of [Blin2010Exclusive] and [Berard2016Formal]: `n ≥ 10`, `3 ∤ n`. -/
def BerardRing (w : Models.model_ring_exclusive_perpetual.World) : Prop :=
  10 ≤ Models.model_ring_exclusive_perpetual.size w ∧
    ¬ 3 ∣ Models.model_ring_exclusive_perpetual.size w

/-- **Row 16 ([Berard2016Formal]) — PROVED over the exact generated model, under the survey's
precondition**: three oblivious robots explore every ring of `n ≥ 10`, `3 ∤ n` nodes
exclusively and perpetually, from every tower-free start, against every fair round schedule
(the corrected algorithm, `CorrectedThree.program`; node and edge safety are proved).  The
guard holds: the algorithm is admitted on the ring of ten nodes. -/
theorem berard_claimOn :
    ClaimOn Models.model_ring_exclusive_perpetual BerardRing
      (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite := by
  refine ⟨Variants.ObliviousExploration.CorrectedThree.program, fun _ => ?_, trivial, trivial,
    trivial, ⟨GeneratedRing.ring 10 (by norm_num), ⟨by decide, by decide⟩, by decide, by decide⟩,
    ?_⟩
  · show Variants.ObliviousExploration.CorrectedThree.program.robots ≤ 3
    decide
  · rintro w - ⟨h10, h3⟩
    exact GeneratedRing.correctedThree_solves h10 h3

/-- **Row 15 ([Blin2010Exclusive]) — the same proposition as row 16**, discharged by the
corrected algorithm (the published one is not correct under the papers' ASYNC). -/
theorem blin_claimOn :
    ClaimOn Models.model_ring_exclusive_perpetual BerardRing
      (Bound.atMost (fun _ => 3)) Bound.finite Bound.finite Bound.finite :=
  berard_claimOn

/-- The generated source-restricted upper bounds, under the model's fair-round scheduler. -/
theorem berard_generated :
    Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1
      Models.model_ring_exclusive_perpetual Models.model_ring_exclusive_perpetual_assumptions :=
  MobilityMatters.Formalization.ClaimOn.claimTOn_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) berard_claimOn

theorem blin_generated :
    Claims.oblivious_exploration.obligation_Blin2010Exclusive_ring_exclusive_perpetual_0
      Models.model_ring_exclusive_perpetual Models.model_ring_exclusive_perpetual_assumptions :=
  MobilityMatters.Formalization.ClaimOn.claimTOn_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl) blin_claimOn

end MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper

#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper.berard_claimOn
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper.blin_claimOn
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper.lamani_time_shape_diagnostic
#print axioms MobilityMatters.Survey.ObliviousExploration.GeneratedRingUpper.optimal_time_shape_diagnostic
