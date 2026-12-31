module

public import MobilityMatters.Survey.PatternFormation.TeamShapes
public import MobilityMatters.Assemble.Plane.Compose

@[expose] public section

/-!
# Pattern formation: the booked rows, in the team-from-instance shapes (6 Nov 2026)

The generated obligations of the family are now stated with `ClaimT`,
`ColourComplexityIsT` and `QuestionT` over models assembled by `Assemble.Plane.assembleT`:
**one program** for every team of the obligation's team class, the team being supplied by
the instance.  The team classes are the sources' restrictions (odd teams for the one-axis
rows of [Flocchini2008Arbitrary]; `n ≥ 4` for [Dieudonne2010Leader]; `n ≥ 5` for
[Bramas2016Probabilistic]; `n ≥ 3` for [Bose2020Fat]; the obstruction teams `3k + 2`,
`k > 1`, for the impossibility of [Bose2021Opaque]).

**What is proved.**  Six rows (9–12, 21, 26) hold on the **exact-two sub-family**
(`Bound.exact 2`), not on the uniform generated obligations: the witness is the idle program
of two robots where the patterns are sets (`Scope.idle_two_solves_set`), and the program
`CompassTwo.ctProgram`, which reads the pattern, for the multiset compass variant of row 21.
These are degenerate (two robots have one pattern of distinct points up to similarity), and
for `one-axis` team 2 is even, so it lies **outside** the source's odd-team class.  The ASYNC
models have SSYNC execution semantics.

**What is withdrawn.**  The refutations of rows 22–24 at team 2 (`not_obligation_..._team2`)
were refutations from the shape of the former fixed-team model.  The generated `QuestionT`
now ranges over the obstruction teams `3k + 2`, `k > 1` only, where no two-robot program is
admitted, so these theorems no longer apply and are removed.

The lemmas `claim_team2_of_patternSet`, `colours_zero_team2_of_patternSet`, `ct_claim_team2`
and `compass_multiset_claim_team2` speak of the fixed-team model and are kept as building blocks.
Since 16 Nov 2026 (task 90) they are stated over the composed model of the parts of the axes,
`compose axes goal (partsOf axes goal)` (the legacy `Assemble.Plane.assemble`), and each is proved
equivalent to its legacy statement in `Assemble/Plane/RestateCheck.lean`.
-/

namespace MobilityMatters.Survey.PatternFormation.Proofs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Formalization
open MobilityMatters.Survey.PatternFormation.Models MobilityMatters.Survey.PatternFormation.Scope
open MobilityMatters.Survey.PatternFormation.TeamShapes
open MobilityMatters.Assemble.Plane.Compose (compose compose_admits_instance)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf memoryOf_access)

/-- **Where the patterns are sets, the idle program of two oblivious robots meets the
claim** with no colours, finite memory and finite time (TEAM 2). -/
theorem claim_team2_of_patternSet (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hps : goal.patternSet = true)
    (hT : TeamOk goal.team 2) (hobl : axes.memory = .oblivious) :
    Claim (compose axes goal (partsOf axes goal)) Bound.finite (Bound.atMost (fun _ => 0))
      Bound.finite Bound.finite := by
  refine ⟨⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
      (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩,
    trivial, ?_, trivial, trivial, compose_admits_instance _ _ _, ?_⟩
  · intro _
    show (memoryOf axes.memory).colours (idlePlaneAlgo axes 2).c ≤ 0
    rw [hobl]
    exact Nat.le_refl _
  · rintro ⟨⟨k, inst⟩, hwf⟩ hk
    change 2 = k at hk
    subst hk
    exact idle_two_solves_set axes goal hfl hfam hread hfat hps hT inst hwf

/-- **Where the patterns are sets, the colour complexity of oblivious robots is `0`**,
witnessed by the idle program of two robots (TEAM 2); the lower half is `0 ≤ c`. -/
theorem colours_zero_team2_of_patternSet (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hps : goal.patternSet = true)
    (hT : TeamOk goal.team 2) (hobl : axes.memory = .oblivious) :
    ColourComplexityIs (compose axes goal (partsOf axes goal)) 0 := by
  obtain ⟨alg, -, hc, -, -, hall⟩ :=
    claim_team2_of_patternSet axes goal hfl hfam hread hfat hps hT hobl
  refine ⟨⟨alg, ?_, hall⟩, fun _ _ => Nat.zero_le _⟩
  show (memoryOf axes.memory).colours alg.2.1.c ≤ 0
  rw [hobl]
  exact Nat.le_refl _

open MobilityMatters.Survey.PatternFormation.CompassTwo

/-- **The program of two robots meets the claim** of every fault-free, deterministic,
asynchronous compass variant with multiset patterns (no multiplicity detection, unlimited
visibility, rigid moves), with one colour at most (TEAM 2), under either reading of ASYNC
(event runs since 11 Nov 2026: `CompassTwo.ct_solves_any`). -/
theorem ct_claim_team2 (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .patternFormation) (hread : goal.reading ≠ .multiplicity)
    (hfatr : goal.reading ≠ .fat)
    (hfl : axes.faults = .none) (hsch : axes.scheduler = .async) (hfr : axes.frames = .compass)
    (hm : axes.multiplicity = .none) (hv : axes.visibility = .unlimited)
    (hrig : axes.movement.movement = .rigid) (hdet : axes.algorithm = .deterministic)
    (hT : TeamOk goal.team 2) (c : ℕ) (hc : 1 ≤ c) :
    Claim (compose axes goal (partsOf axes goal)) Bound.finite (Bound.atMost (fun _ => c))
      Bound.finite Bound.finite := by
  refine ⟨⟨2, ctProgram axes, ctProgram_admissible axes goal hdet hT⟩, trivial, ?_, trivial,
    trivial, compose_admits_instance _ _ _, fun w hw =>
      ct_solves_any axes goal hfam hread hfatr hfl hsch hfr hm hv hrig hdet hT w hw.symm⟩
  intro _
  show (memoryOf axes.memory).colours (ctProgram axes).c ≤ c
  cases axes.memory
  · exact Nat.zero_le _
  all_goals exact hc

/-- **The transparent twin of `opaque-oblivious-compass` has a claim at team 2 under atomic
rounds** (superseded 11 Nov 2026: the ASYNC runs are now event runs, and the program's proof is
a round proof; this is the old statement, read on `axes_compass.atomic`): no colour, the
program of two robots. -/
theorem compass_multiset_claim_team2_ssync :
    Claim (compose { axes_compass with atomicAsync := true } goal_opaque_oblivious_compass
        (partsOf { axes_compass with atomicAsync := true } goal_opaque_oblivious_compass))
      Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite := by
  refine ⟨⟨2, ctProgram { axes_compass with atomicAsync := true },
      ctProgram_admissible { axes_compass with atomicAsync := true }
      goal_opaque_oblivious_compass rfl (by show 2 ≤ 2; omega)⟩, trivial, ?_, trivial, trivial,
    compose_admits_instance _ _ _, fun w hw => ct_solves
      { axes_compass with atomicAsync := true } goal_opaque_oblivious_compass rfl (by decide)
      (by decide) rfl rfl rfl rfl rfl
      (by norm_num [minStep, axes_compass, PlaneMovement.movement]) rfl
      (by show 2 ≤ 2; omega) w hw.symm rfl⟩
  intro _
  exact Nat.le_refl _

/-- Row 9: an exact-two result outside the source's odd-team class. -/
theorem proof_Flocchini2008Arbitrary_one_axis_0_team2 :
    ClaimT model_one_axis (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  obligation_Flocchini2008Arbitrary_one_axis_0_team2

/-- Row 10: exact-two colour complexity, outside the odd-team class. -/
theorem proof_optimal_colours_one_axis_team2 :
    ColourComplexityIsT model_one_axis 0 (Bound.exact 2) :=
  obligation_optimal_colours_one_axis_team2

/-- Row 11: the idle program solves the exact-two sub-family. -/
theorem proof_Flocchini2008Arbitrary_compass_0_team2 :
    ClaimT model_compass (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  obligation_Flocchini2008Arbitrary_compass_0_team2

/-- Row 12: exact-two colour complexity. -/
theorem proof_optimal_colours_compass_team2 :
    ColourComplexityIsT model_compass 0 (Bound.exact 2) :=
  obligation_optimal_colours_compass_team2

/-- Row 21, **superseded 11 Nov 2026**: the two-robot compass program forms each input
multiset pattern under the **atomic-round** reading of ASYNC (`axes_opaque_lights_compass.atomic`).
Its proof is a round proof (a per-round invariant and potential); the row is proved under the
event semantics by `proof_Bose2021Opaque_opaque_lights_compass_0_team2` (same day). -/
theorem proof_Bose2021Opaque_opaque_lights_compass_0_team2_ssync :
    ClaimT (Compose.composeT { axes_opaque_lights_compass with atomicAsync := true }
        goal_opaque_lights_compass
        (partsOf { axes_opaque_lights_compass with atomicAsync := true }
          goal_opaque_lights_compass) (memoryOf_access _))
      (Bound.exact 2) (Bound.atMost (fun _ => 3)) .finite .finite :=
  obligation_Bose2021Opaque_opaque_lights_compass_0_team2_ssync

/-- **Row 21** (event semantics of ASYNC, 11 Nov 2026): the two-robot compass program forms
each input multiset pattern of two points in every admitted event run
(`CompassTwo.ct_solves_event`). -/
theorem proof_Bose2021Opaque_opaque_lights_compass_0_team2 :
    ClaimT model_opaque_lights_compass (Bound.exact 2)
      (Bound.atMost (fun _ => 3)) .finite .finite :=
  obligation_Bose2021Opaque_opaque_lights_compass_0_team2

/-- Row 26: the idle program solves the exact-two fat set-pattern sub-family. -/
theorem proof_Alsaedi2025Pattern_fat_randomized_fsync_0_team2 :
    ClaimT model_fat_randomized_fsync (Bound.exact 2)
      (Bound.atMost (fun _ => 7)) .finite .finite :=
  obligation_Alsaedi2025Pattern_fat_randomized_fsync_0_team2

/-- **`fat-lights` admits no team of two**: its goal asks for `n ≥ 3` robots ([Bose2020Fat]
§2), so the degenerate two-robot witness of row 26 is not available for row 25. -/
theorem fat_lights_no_team_two : ¬ TeamOk goal_fat_lights.team 2 := by
  show ¬ (3 ≤ 2)
  omega

end MobilityMatters.Survey.PatternFormation.Proofs
