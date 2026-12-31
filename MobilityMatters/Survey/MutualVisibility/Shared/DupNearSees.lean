module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore

@[expose] public section

/-!
# Mutual visibility, fat robots: two near robots see each other

Shared by `PhaseCertLookS1Lead` (`ld_near_sees`) and `PhaseCertLookS1Dodge` (`near_sees`), which
each had a copy of the proof.

| Lean name | status |
|---|---|
| `ld_near_sees` (two robots less than `2 √3` apart see each other) | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared
open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- **Two robots less than `2 √3` apart see each other**: a third unit disc at distance at least
`2` from both cannot meet the open segment between their centres. -/
theorem ld_near_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i j : Fin k) (hij : i ≠ j) (hd : dist (c i) (c j) ^ 2 < 12) : SeesFatBoundary c i j := by
  apply seesFatBoundary_of_openSegment (hsep i j hij)
  intro l hli hlj
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, hz⟩
  rw [Metric.mem_closedBall] at hz
  have h1 := pc_sep_sq (hsep l i hli)
  have h2 := pc_sep_sq (hsep l j hlj)
  have h3 := (pc_unit_sq _ _).1 hz
  rw [pc_dist_sq] at hd
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
  have hb' : b = 1 - a := by linarith
  subst hb'
  have key : a * ((c l 0 - c i 0) ^ 2 + (c l 1 - c i 1) ^ 2) +
      (1 - a) * ((c l 0 - c j 0) ^ 2 + (c l 1 - c j 1) ^ 2) =
      ((a * c i 0 + (1 - a) * c j 0 - c l 0) ^ 2 + (a * c i 1 + (1 - a) * c j 1 - c l 1) ^ 2) +
      a * (1 - a) * ((c i 0 - c j 0) ^ 2 + (c i 1 - c j 1) ^ 2) := by ring
  have hab4 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * a - 1)]
  have hpos : 0 < a * (1 - a) := mul_pos ha hb
  have hm := mul_lt_mul_of_pos_left hd hpos
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hb.le]

end MobilityMatters.Survey.MutualVisibility.Shared
