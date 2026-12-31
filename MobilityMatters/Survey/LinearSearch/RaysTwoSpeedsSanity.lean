module

public import MobilityMatters.Survey.LinearSearch.Rays
public import MobilityMatters.Survey.LinearSearch.SmartCowRays
public import MobilityMatters.Survey.LinearSearch.Proofs
public import MobilityMatters.Techniques.LinePlan.Motions

@[expose] public section

/-!
# Sanity of the models `rays`, `rays-randomized` and `two-speeds` of `linear-search` (hub task 279)

The audit of hub task 279 (coordinator ruling of 23 Nov 2026) asks for two machine-checked facts
per model: **some algorithm meets the goal on some admitted instance**, and **not every algorithm
does**.  So the goal of each model is neither empty nor trivial.

| model | solver on an admitted instance | an admitted algorithm that solves no instance |
|---|---|---|
| `model_rays` | the spiral of [BaezaYates1993Searching] (`Rays.spiral_solves`) | the idle strategy |
| `model_rays_randomized` | SmartCow of [Kao1996Randomized] (`SmartCowRays.rcow_solves`, `m = 2`) | the idle strategy |
| `model_two_speeds` | the mimicry strategy (`Proofs.mimicrySearchStrategy_solves`) | the idle strategy |

The idle strategy (`Compose.idleStrategy`, admissible by `Compose.idleStrategy_admissible`)
keeps every robot at the start `0`; the target of every admitted instance is at distance at least
`1` (radius `≥ 1` on the star, `|x| ≥ 1` on the line), so no robot ever reaches it.

The solver of `two-speeds` is the mimicry strategy of `Proofs.lean` rather than `A*`
(`TwoSpeedsBampas.bampas_solves`, which solves every admitted instance too): it keeps the import
closure of this file within the budget of `scripts/check_closure.py` (`TwoSpeedsBampas.lean` alone
has 142 files).
-/

namespace MobilityMatters.Survey.LinearSearch.RaysTwoSpeedsSanity

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.LinearSearch.Models
open MobilityMatters.Survey.EvacuationRows.LinePlan (line_facts)

/-! ## `rays` -/

/-- The idle strategy as an algorithm of `model_rays`. -/
noncomputable def idleRays : Models.model_rays.Algo :=
  ⟨idleStrategy 1, idleStrategy_admissible Models.parts_rays (show Problems.RobotsOne 1 from rfl)
    rfl (Or.inl rfl) rays_startIn (Or.inl rfl) Model.Algorithm.Deterministic.admitsCoinFree⟩

/-- The idle strategy finds the target of no instance of `model_rays`. -/
theorem idleRays_not_solves (w : Models.model_rays.World) :
    ¬ Models.model_rays.Solves idleRays w := by
  intro h
  have hw : WellFormed Models.parts_rays w.1 := w.2
  obtain ⟨-, -, hD, hhidden, -, hstart, -⟩ := (hw.2.2.1 : Family.Domain.Rays.meaning.ok w.1)
  obtain ⟨i, t, -, -, -, hpos⟩ := h
  have hsh : w.1.start = w.1.hidden := hpos
  have hn : ‖w.1.start‖ = ‖w.1.hidden‖ := by rw [hsh]
  rw [hstart, hhidden, norm_zero, MobilityMatters.Techniques.Search.Star.norm_rayPoint,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.1.radius)] at hn
  linarith

/-- **Sanity of `model_rays`**: the spiral solves an admitted instance, and the idle strategy is
admitted on an instance and solves none. -/
theorem rays_sanity :
    (∃ alg : Models.model_rays.Algo, ∃ w : Models.model_rays.World,
        Models.model_rays.admits alg w ∧ Models.model_rays.Solves alg w) ∧
    (∃ alg : Models.model_rays.Algo, (∃ w : Models.model_rays.World,
        Models.model_rays.admits alg w) ∧ ∀ w, ¬ Models.model_rays.Solves alg w) :=
  ⟨⟨Rays.spiralAlgorithm, ⟨_, Rays.canonical_instance_wellFormed⟩, rfl,
      Rays.spiral_solves _⟩,
    ⟨idleRays, ⟨⟨_, Rays.canonical_instance_wellFormed⟩, rfl⟩, idleRays_not_solves⟩⟩

/-! ## `rays-randomized` -/

/-- The idle strategy as an algorithm of `model_rays_randomized`. -/
noncomputable def idleRaysRandomized : Models.model_rays_randomized.Algo :=
  ⟨idleStrategy 1, idleStrategy_admissible Models.parts_rays_randomized
    (show Problems.RobotsOne 1 from rfl) rfl (Or.inl rfl) rays_startIn (Or.inl rfl)
    Model.Algorithm.Randomized.admitsCoinFree⟩

/-- The idle strategy finds the target of no instance of `model_rays_randomized`, in no outcome
of its (point-mass) distribution. -/
theorem idleRaysRandomized_not_solves (w : Models.model_rays_randomized.World) :
    ¬ Models.model_rays_randomized.Solves idleRaysRandomized w := by
  intro h
  have hw : WellFormed Models.parts_rays_randomized w.1 := w.2
  obtain ⟨-, -, hD, hhidden, -, hstart, -⟩ := (hw.2.2.1 : Family.Domain.Rays.meaning.ok w.1)
  obtain ⟨-, -, t, hall, -⟩ := h
  obtain ⟨i, -, hpos⟩ := hall ((fun _ => 0), 1) (List.mem_singleton_self _)
  have hsh : w.1.start = w.1.hidden := hpos
  have hn : ‖w.1.start‖ = ‖w.1.hidden‖ := by rw [hsh]
  rw [hstart, hhidden, norm_zero, MobilityMatters.Techniques.Search.Star.norm_rayPoint,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.1.radius)] at hn
  linarith

/-- **Sanity of `model_rays_randomized`**: SmartCow (two rays, `c = 1`, `N = 1`) solves the
admitted two-ray instance, and the idle strategy is admitted on it and solves no instance. -/
theorem rays_randomized_sanity :
    (∃ alg : Models.model_rays_randomized.Algo, ∃ w : Models.model_rays_randomized.World,
        Models.model_rays_randomized.admits alg w ∧ Models.model_rays_randomized.Solves alg w) ∧
    (∃ alg : Models.model_rays_randomized.Algo, (∃ w : Models.model_rays_randomized.World,
        Models.model_rays_randomized.admits alg w) ∧
      ∀ w, ¬ Models.model_rays_randomized.Solves alg w) :=
  ⟨⟨SmartCowRays.rcowAlg (m := 2) (c := 1) (N := 1) le_rfl one_pos Nat.one_pos,
      ⟨SmartCowRays.mInst 2, SmartCowRays.mInst_wf le_rfl⟩, rfl,
      SmartCowRays.rcow_solves le_rfl one_pos Nat.one_pos _ rfl⟩,
    ⟨idleRaysRandomized, ⟨⟨SmartCowRays.mInst 2, SmartCowRays.mInst_wf le_rfl⟩, rfl⟩,
      idleRaysRandomized_not_solves⟩⟩

/-! ## `two-speeds` -/

/-- The idle strategy as an algorithm of `model_two_speeds`. -/
noncomputable def idleTwoSpeeds : Models.model_two_speeds.Algo :=
  ⟨idleStrategy 2, idleStrategy_admissible Models.parts_two_speeds
    (show Problems.RobotsTwo 2 from rfl) rfl (Or.inr rfl) line_startIn (Or.inl rfl)
    Model.Algorithm.Deterministic.admitsCoinFree⟩

/-- The idle strategy brings no robot to the target of any instance of `model_two_speeds`
(the fault budget is `0`, so robot `0` is not faulty). -/
theorem idleTwoSpeeds_not_solves (w : Models.model_two_speeds.World) :
    ¬ Models.model_two_speeds.Solves idleTwoSpeeds w := by
  intro h
  have hw : WellFormed Models.parts_two_speeds w.1 := w.2
  have hcard : w.1.faulty.card ≤ 0 := hw.2.2.2.2.2.1
  have hf : w.1.faulty = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  obtain ⟨hx, hdist, -, -⟩ := line_facts (P := Models.parts_two_speeds) rfl hw
  obtain ⟨t, -, -, hpos⟩ := h ⟨0, Nat.zero_lt_two⟩ (by simp [hf])
  have hsh : w.1.start = w.1.hidden := hpos
  rw [hsh, dist_self] at hdist
  linarith

/-- The unit-speed two-robot instance on the line, admitted in `model_two_speeds`. -/
theorem lineWorld_wf : WellFormed Models.parts_two_speeds (instanceOf .line .one 2) :=
  wellFormed_instanceOf Models.parts_two_speeds .line .one 2
    (show Problems.RobotsTwo 2 from rfl) (by norm_num)
    (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (by first | trivial | exact fun h => nomatch h)

/-- **Sanity of `model_two_speeds`**: the mimicry strategy solves the admitted unit-speed instance,
and the idle strategy is admitted on it and solves no instance. -/
theorem two_speeds_sanity :
    (∃ alg : Models.model_two_speeds.Algo, ∃ w : Models.model_two_speeds.World,
        Models.model_two_speeds.admits alg w ∧ Models.model_two_speeds.Solves alg w) ∧
    (∃ alg : Models.model_two_speeds.Algo, (∃ w : Models.model_two_speeds.World,
        Models.model_two_speeds.admits alg w) ∧ ∀ w, ¬ Models.model_two_speeds.Solves alg w) :=
  ⟨⟨Proofs.mimicryAlgorithm, ⟨_, lineWorld_wf⟩, rfl, Proofs.mimicrySearchStrategy_solves _⟩,
    ⟨idleTwoSpeeds, ⟨⟨_, lineWorld_wf⟩, rfl⟩, idleTwoSpeeds_not_solves⟩⟩

#print axioms rays_sanity
#print axioms rays_randomized_sanity
#print axioms two_speeds_sanity

end MobilityMatters.Survey.LinearSearch.RaysTwoSpeedsSanity
