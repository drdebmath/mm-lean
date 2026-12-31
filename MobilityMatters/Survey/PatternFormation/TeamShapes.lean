module

public import MobilityMatters.Survey.PatternFormation.CompassTwo
public import MobilityMatters.Survey.PatternFormation.Models.FatLights
public import MobilityMatters.Survey.PatternFormation.Models.FatRandomizedFsync
public import MobilityMatters.Formalization.Claims.PatternFormation.FatRandomizedFsync
public import MobilityMatters.Formalization.Claims.PatternFormation.FatLights
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.FatLights
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.FatRandomizedFsync
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OneAxis
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueLightsCompass
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.OpaqueObliviousCompass
public import MobilityMatters.Survey.PatternFormation.Models.Assumptions.Compass
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.Symmetry

@[expose] public section

/-! # PatternFormation: team-from-instance models

The generated models (`Models.lean`, on `Assemble.Plane.Compose.composeT`) and these aliases use a
single program for the instance's team (the aliases are the generated models, by `rfl`; since
16 Nov 2026, task 90, they no longer go through the legacy `Assemble.Plane.assembleT`).  The
  restatements in `ClaimsT` agree definitionally
with the generated obligations (the `example`s below).  The team-two statements at the end
are restricted sub-family results (`Bound.exact 2`), the witnesses of the booked rows 9–12,
21 and 26. -/

namespace MobilityMatters.Survey.PatternFormation.TeamShapes

open MobilityMatters.Formalization MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.PatternFormation.Models

noncomputable def model_async_disoriented_T : Model := Compose.composeT axes_async_disoriented
    goal_async_disoriented parts_async_disoriented rfl
noncomputable def model_chirality_T : Model := Compose.composeT axes_chirality goal_chirality
    parts_chirality rfl
noncomputable def model_one_axis_T : Model := Compose.composeT axes_one_axis goal_one_axis
    parts_one_axis rfl
noncomputable def model_compass_T : Model := Compose.composeT axes_compass goal_compass
    parts_compass rfl
noncomputable def model_randomized_T : Model := Compose.composeT axes_randomized goal_randomized
    parts_randomized rfl
noncomputable def model_randomized_chirality_T : Model := Compose.composeT
    axes_randomized_chirality goal_randomized_chirality parts_randomized_chirality rfl
noncomputable def model_opaque_lights_T : Model := Compose.composeT axes_opaque_lights
    goal_opaque_lights parts_opaque_lights rfl
noncomputable def model_limited_T : Model := Compose.composeT axes_limited goal_limited
    parts_limited rfl
noncomputable def model_opaque_lights_compass_T : Model := Compose.composeT
    axes_opaque_lights_compass goal_opaque_lights_compass parts_opaque_lights_compass rfl
noncomputable def model_opaque_oblivious_compass_T : Model := Compose.composeT
    axes_opaque_oblivious_compass goal_opaque_oblivious_compass parts_opaque_oblivious_compass rfl
noncomputable def model_fat_lights_T : Model := model_fat_lights
noncomputable def model_fat_randomized_fsync_T : Model := model_fat_randomized_fsync

open MobilityMatters.Survey.PatternFormation.Scope
open MobilityMatters.Survey.PatternFormation.CompassTwo
open MobilityMatters.Assemble.Plane.Compose (compose composeT composeT_claim_exact_of_solver
  compose_admits_instance)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf memoryOf memoryOf_access)

/-! Rows 9–12, 21 and 26 are team-two sub-family results. Their full uniform
rows remain stated only; in particular row 9's team two is outside the paper's
odd-team hypothesis. -/

namespace ClaimsT
def obligation_Flocchini2008Arbitrary_one_axis_0 : Prop :=
  ClaimT model_one_axis_T
    (Bound.atLeast (fun w => if model_one_axis_T.team w % 2 = 0
      then model_one_axis_T.team w + 1 else 0))
    (Bound.atMost (fun _ => 0)) .finite .finite
def obligation_optimal_colours_one_axis : Prop :=
  ColourComplexityIsT model_one_axis_T 0
    (Bound.atLeast (fun w => if model_one_axis_T.team w % 2 = 0
      then model_one_axis_T.team w + 1 else 0))
def obligation_Flocchini2008Arbitrary_compass_0 : Prop :=
  ClaimT model_compass_T .finite (Bound.atMost (fun _ => 0)) .finite .finite
def obligation_optimal_colours_compass : Prop := ColourComplexityIsT model_compass_T 0
def obligation_Bose2021Opaque_opaque_lights_compass_0 : Prop :=
  ClaimT model_opaque_lights_compass_T .finite (Bound.atMost (fun _ => 3)) .finite .finite
def obligation_Alsaedi2025Pattern_fat_randomized_fsync_0 : Prop :=
  ClaimT model_fat_randomized_fsync_T .finite (Bound.atMost (fun _ => 7)) .finite .finite
/-- The source also restricts the start: since hub task 306 the row is the sufficiency half of
[Bose2020Fat] Thm 1, on the starts with no robot-free mirror line (`¬ MirrorPairedStart`). -/
def obligation_Bose2020Fat_fat_lights_0 : Prop :=
  ClaimTOn model_fat_lights_T
    (fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2)
    (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 10)) .finite .finite
/-- [Bose2021Opaque] Theorem 1, on the obstruction teams `3k + 2`, `k > 1`. -/
def obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0 : Prop :=
  QuestionT model_opaque_oblivious_compass_T
    (Bound.atLeast (fun w => if 8 ≤ model_opaque_oblivious_compass_T.team w ∧
      model_opaque_oblivious_compass_T.team w % 3 = 2 then 0
      else model_opaque_oblivious_compass_T.team w + 1)) .finite .finite .finite
end ClaimsT

/-! The restatements agree definitionally with the generated obligations. -/

example : ClaimsT.obligation_Flocchini2008Arbitrary_one_axis_0 =
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_one_axis_0 model_one_axis
      model_one_axis_assumptions := rfl

example : ClaimsT.obligation_optimal_colours_one_axis =
    Claims.pattern_formation.obligation_optimal_colours_one_axis model_one_axis
      model_one_axis_assumptions := rfl

example : ClaimsT.obligation_Flocchini2008Arbitrary_compass_0 =
    Claims.pattern_formation.obligation_Flocchini2008Arbitrary_compass_0 model_compass
      model_compass_assumptions := rfl

example : ClaimsT.obligation_optimal_colours_compass =
    Claims.pattern_formation.obligation_optimal_colours_compass model_compass
      model_compass_assumptions := rfl

example : ClaimsT.obligation_Bose2021Opaque_opaque_lights_compass_0 =
    Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_compass_0
      model_opaque_lights_compass model_opaque_lights_compass_assumptions := rfl

-- `obligation_Alsaedi2025Pattern_fat_randomized_fsync_0` is NOT STATED since hub task 306 (a w.h.p.
-- result over a coin-free engine): `ClaimsT.obligation_Alsaedi2025Pattern_fat_randomized_fsync_0`
-- and the team-two theorem below are degenerate facts about the model, not evidence for a row.

example : ClaimsT.obligation_Bose2020Fat_fat_lights_0 =
    Claims.pattern_formation.obligation_Bose2020Fat_fat_lights_0 model_fat_lights
      model_fat_lights_assumptions
      (fun w => ¬ MobilityMatters.Assemble.Plane.Symmetry.MirrorPairedStart w.1.2) := rfl

example : ClaimsT.obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0 =
    Claims.pattern_formation.obligation_lb_Bose2021Opaque_opaque_oblivious_compass_0
      model_opaque_oblivious_compass model_opaque_oblivious_compass_assumptions := rfl

/-- The exact-two sub-family is not in the one-axis source's odd-team class: the booked
row 9 is a result on a sub-family **outside** the generated obligation's team class. -/
theorem one_axis_two_not_in_class (u : model_one_axis_T.Algo) (w : model_one_axis_T.World)
    (C : ℕ) (h2 : model_one_axis_T.team w = 2) :
    ¬ (Bound.atLeast (fun w => if model_one_axis_T.team w % 2 = 0
      then model_one_axis_T.team w + 1 else 0)).teamIn C w (model_one_axis_T.teamAt u w) := by
  change ¬ (if w.1.1 % 2 = 0 then w.1.1 + 1 else 0) ≤ w.1.1
  change w.1.1 = 2 at h2
  rw [h2]
  decide

/-- The team class of the one-axis source is precisely the odd teams. -/
theorem one_axis_odd_team_class (u : model_one_axis_T.Algo) (w : model_one_axis_T.World)
    (C : ℕ) :
    (Bound.atLeast (fun w => if model_one_axis_T.team w % 2 = 0
      then model_one_axis_T.team w + 1 else 0)).teamIn C w
      (model_one_axis_T.teamAt u w) ↔ model_one_axis_T.team w % 2 ≠ 0 := by
  change (if w.1.1 % 2 = 0 then w.1.1 + 1 else 0) ≤ w.1.1 ↔ w.1.1 % 2 ≠ 0
  split <;> omega

/-- The obstruction class is precisely the teams `3k + 2` with `k > 1`. -/
theorem opaque_obstruction_team_class (u : model_opaque_oblivious_compass_T.Algo)
    (w : model_opaque_oblivious_compass_T.World) (C : ℕ) :
    (Bound.atLeast (fun w => if 8 ≤ model_opaque_oblivious_compass_T.team w ∧
      model_opaque_oblivious_compass_T.team w % 3 = 2 then 0
      else model_opaque_oblivious_compass_T.team w + 1)).teamIn C w
      (model_opaque_oblivious_compass_T.teamAt u w) ↔
      ∃ k : ℕ, 1 < k ∧ model_opaque_oblivious_compass_T.team w = 3 * k + 2 := by
  change (if 8 ≤ w.1.1 ∧ w.1.1 % 3 = 2 then 0 else w.1.1 + 1) ≤ w.1.1 ↔
    ∃ k : ℕ, 1 < k ∧ w.1.1 = 3 * k + 2
  constructor
  · intro hle
    have h : 8 ≤ w.1.1 ∧ w.1.1 % 3 = 2 := by split at hle <;> omega
    exact ⟨w.1.1 / 3, by omega, by omega⟩
  · rintro ⟨k, hk, heq⟩
    have h : 8 ≤ w.1.1 ∧ w.1.1 % 3 = 2 := by constructor <;> omega
    simp [h]

/-- Generic team-two result for fault-free pattern formation with a pattern set: if
`axes.faults = .none`, the goal is `.patternFormation` with `goal.patternSet = true`, its reading is
not `.multiplicity` (and `.fat` only on a fat body), and `TeamOk goal.team 2` holds, then
`composeT axes goal (partsOf axes goal) (memoryOf_access _)` satisfies `ClaimT` with
`Bound.exact 2`, colour bound `Bound.atMost (fun _ => q)` (any `q` with
`(if axes.memory = .oblivious then 0 else 1) ≤ q`) and both remaining slots `.finite`. The witness
is the two-robot program `idlePlaneAlgo axes 2` (no robot moves), and correctness is
`idle_two_solves_set`. It is used by the one-axis and compass `_team2` theorems below. -/
theorem idle_set_exact_two (axes : PlaneAxes) (goal : PlaneGoal)
    (hfl : axes.faults = .none) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfat : goal.reading = .fat → axes.body = .fat)
    (hps : goal.patternSet = true) (hT : TeamOk goal.team 2)
    (q : ℕ) (hc : (if axes.memory = .oblivious then 0 else 1) ≤ q) :
    ClaimT (composeT axes goal (partsOf axes goal) (memoryOf_access _)) (Bound.exact 2)
      (Bound.atMost (fun _ => q)) .finite .finite := by
  let alg : (compose axes goal (partsOf axes goal)).Algo :=
    ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo axes 2),
      (partsOf axes goal).admitsIdle axes goal (memoryOf_access _) 2 hT⟩
  have hc' : (compose axes goal (partsOf axes goal)).colours alg ≤ q := by
    show (memoryOf axes.memory).colours (idlePlaneAlgo axes 2).c ≤ q
    revert hc
    cases axes.memory <;> exact id
  apply composeT_claim_exact_of_solver (partsOf axes goal) (memoryOf_access _) alg q hc'
    (compose_admits_instance axes goal alg)
  rintro ⟨⟨k, inst⟩, hwf⟩ hk
  change 2 = k at hk
  subst k
  exact idle_two_solves_set axes goal hfl hfam hread hfat hps hT inst hwf

/-- Team-two sub-family version of the one-axis row `obligation_Flocchini2008Arbitrary_one_axis_0`:
on `model_one_axis_T`, `ClaimT` with `Bound.exact 2`, colour bound `Bound.atMost (fun _ => 0)` and
`.finite` in the last two slots. Obtained from `idle_set_exact_two`. Team two lies outside the
odd-team class of the generated row (see `one_axis_two_not_in_class`). -/
theorem obligation_Flocchini2008Arbitrary_one_axis_0_team2 :
    ClaimT model_one_axis_T (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  idle_set_exact_two axes_one_axis goal_one_axis rfl rfl (by decide) (fun h => nomatch h)
    rfl (show 2 ≤ 2 from le_rfl) 0 (by decide)

/-- Team-two sub-family version of the compass row `obligation_Flocchini2008Arbitrary_compass_0`: on
`model_compass_T`, `ClaimT` with `Bound.exact 2`, colour bound `Bound.atMost (fun _ => 0)` and
`.finite` in the last two slots. Obtained from `idle_set_exact_two`. -/
theorem obligation_Flocchini2008Arbitrary_compass_0_team2 :
    ClaimT model_compass_T (Bound.exact 2) (Bound.atMost (fun _ => 0)) .finite .finite :=
  idle_set_exact_two axes_compass goal_compass rfl rfl (by decide) (fun h => nomatch h)
    rfl (show 2 ≤ 2 from le_rfl) 0 (by decide)

/-- Team-two sub-family version of `obligation_optimal_colours_one_axis`:
`ColourComplexityIsT model_one_axis_T 0 (Bound.exact 2)`. The first component is
`obligation_Flocchini2008Arbitrary_one_axis_0_team2`. The second is the lower-bound half, which
holds trivially because the colour count `0` is the least natural number. -/
theorem obligation_optimal_colours_one_axis_team2 :
    ColourComplexityIsT model_one_axis_T 0 (Bound.exact 2) :=
  ⟨obligation_Flocchini2008Arbitrary_one_axis_0_team2,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

/-- Team-two sub-family version of `obligation_optimal_colours_compass`:
`ColourComplexityIsT model_compass_T 0 (Bound.exact 2)`. The first component is
`obligation_Flocchini2008Arbitrary_compass_0_team2`. The second is the lower-bound half, which holds
trivially because the colour count `0` is the least natural number. -/
theorem obligation_optimal_colours_compass_team2 :
    ColourComplexityIsT model_compass_T 0 (Bound.exact 2) :=
  ⟨obligation_Flocchini2008Arbitrary_compass_0_team2,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

/-- Team-two sub-family fact for `model_fat_randomized_fsync_T`: `ClaimT` with `Bound.exact 2`,
colour bound `Bound.atMost (fun _ => 7)` and `.finite` in the last two slots. The witness is the
idle two-robot program `idlePlaneAlgo`. The contact rule `.touchAllowed` changes only the goal
fields, so the proof reuses `idle_two_solves_set` on the parts with those fields replaced, and adds
that a constant (never-moving) run is collision free under `touchAllowed`. As noted above, this is a
degenerate fact about the model (the source row is NOT STATED), not evidence for that row. -/
theorem obligation_Alsaedi2025Pattern_fat_randomized_fsync_0_team2 :
    ClaimT model_fat_randomized_fsync_T (Bound.exact 2) (Bound.atMost (fun _ => 7))
      .finite .finite := by
  let A := axes_fat_randomized_fsync
  let G := goal_fat_randomized_fsync
  let X := parts_fat_randomized_fsync
  let alg : (compose A G X (some .touchAllowed)).Algo :=
    ⟨2, PlaneProgram.ofAlgo (idlePlaneAlgo A 2),
      X.admitsIdle A G rfl 2 (show 2 ≤ 2 from le_rfl)⟩
  -- The contact rule changes only the goals, so the existing uniform transfer
  -- applies to the parts with those goal fields replaced.
  let swept : Compose.Parts := { X with goal := { X.goal with
    holdsRun := fun faults {_} {_} {_} e p => Compose.withContact (some .touchAllowed)
      (fun t i => (e.conf t i).1.1) (X.goal.holdsRun faults e p)
    holdsRunFrom := fun faults {_} {_} {_} e p T => Compose.withContact (some .touchAllowed)
      (fun t i => (e.conf t i).1.1) (X.goal.holdsRunFrom faults e p T)
    holdsEv := fun faults {_} pos crashed atCrash p => Compose.withContact (some .touchAllowed)
      pos (X.goal.holdsEv faults pos crashed atCrash p)
    holdsEvFrom := fun faults {_} pos crashed atCrash p T => Compose.withContact (some .touchAllowed)
      pos (X.goal.holdsEvFrom faults pos crashed atCrash p T) } }
  let alg' : (compose A G swept).Algo := alg
  change ClaimT (composeT A G swept rfl) (Bound.exact 2) _ .finite .finite
  apply composeT_claim_exact_of_solver swept rfl alg' 7 (by decide)
    (compose_admits_instance A G alg')
  rintro ⟨⟨k, inst⟩, hwf⟩ hk
  change 2 = k at hk
  subst k
  have old := idle_two_solves_set A G rfl rfl (by decide) (fun _ => rfl) rfl
    (show 2 ≤ 2 from le_rfl) inst hwf
  refine ⟨rfl, ?_⟩
  intro h e hi hsch hframes hfaults
  have hnf := (X.none_holdsRun (goal := G) e rfl).1 hfaults
  have hpos : (fun t i => (e.conf t i).1.1) = fun _ => inst.start := by
    funext t i
    rw [idle_positions_const A e hnf t i, hi]
    rfl
  refine ⟨old.2 h e hi hsch hframes hfaults, ?_⟩
  rw [hpos]
  exact collisionFreeRun_constant_touchAllowed hwf.2.1

/-- Row 21 under the **atomic-round** reading of ASYNC (superseded 11 Nov 2026 by the event
form `obligation_Bose2021Opaque_opaque_lights_compass_0_team2` below). -/
theorem obligation_Bose2021Opaque_opaque_lights_compass_0_team2_ssync :
    ClaimT (composeT { axes_opaque_lights_compass with atomicAsync := true }
        goal_opaque_lights_compass
        (partsOf { axes_opaque_lights_compass with atomicAsync := true }
          goal_opaque_lights_compass) (memoryOf_access _))
      (Bound.exact 2) (Bound.atMost (fun _ => 3)) .finite .finite := by
  let alg : (compose { axes_opaque_lights_compass with atomicAsync := true }
      goal_opaque_lights_compass (partsOf { axes_opaque_lights_compass with atomicAsync := true }
        goal_opaque_lights_compass)).Algo :=
    ⟨2, ctProgram { axes_opaque_lights_compass with atomicAsync := true },
      ctProgram_admissible _ _ rfl (show 2 ≤ 2 from le_rfl)⟩
  apply composeT_claim_exact_of_solver _ (memoryOf_access _) alg 3 (by decide)
    (compose_admits_instance _ _ alg)
  intro w hw
  exact ct_solves { axes_opaque_lights_compass with atomicAsync := true }
    goal_opaque_lights_compass rfl
    (by decide) (by decide) rfl rfl rfl rfl rfl
    (by norm_num [minStep, axes_opaque_lights_compass, PlaneMovement.movement]) rfl
    (show 2 ≤ 2 from le_rfl) w hw.symm rfl


/-- **Row 21 under the event semantics of ASYNC** (11 Nov 2026): the two-robot compass program
forms each input pattern of two points in every admitted event run (stale snapshots, separate
*Look*, *Compute*, *Move*), with rigid moves (`CompassTwo.ct_solves_event`). -/
theorem obligation_Bose2021Opaque_opaque_lights_compass_0_team2 :
    ClaimT model_opaque_lights_compass_T (Bound.exact 2) (Bound.atMost (fun _ => 3))
      .finite .finite := by
  let alg : (Compose.compose axes_opaque_lights_compass goal_opaque_lights_compass
      parts_opaque_lights_compass).Algo :=
    ⟨2, ctProgram axes_opaque_lights_compass,
      ctProgram_admissible _ _ rfl (show 2 ≤ 2 from le_rfl)⟩
  apply composeT_claim_exact_of_solver _ rfl alg 3 (by decide)
    (compose_admits_instance _ _ alg)
  intro w hw
  exact ct_solves_event axes_opaque_lights_compass goal_opaque_lights_compass rfl
    (by decide) (by decide) rfl ⟨rfl, rfl⟩ rfl rfl rfl rfl rfl
    (show 2 ≤ 2 from le_rfl) w hw.symm

end MobilityMatters.Survey.PatternFormation.TeamShapes
