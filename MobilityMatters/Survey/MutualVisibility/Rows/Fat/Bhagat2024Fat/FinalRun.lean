module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Final
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.FinalSettle
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Safety

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): once every robot is placed, all see each other (S7 in the run)

Piece of hub task #3401 (S7 of #3395/#924 in the run), [Bhagat2024Fat] Lemma 3.16, §3.6
(p. 93).  **To prove** `final_sight`: after the pivots are ready at `t₀`, from a time `t` at
which every robot other than the pivots is placed, within `24` epochs there is a time at which
every two robots see each other (boundary sight).  No robot is below `L_p` any more, so no
expansion starts (`pivotRule`, `freeRule`: `lowS = ∅`); a running expansion ends; then both pivots
show `pivot` and every robot is on the upper semicircle `S(t)` (`ArrangedAt`), at pairwise distance
at least `2` (`Stmts.SafetyStmt`, hub task #3398) with the spacing `3` of the `u_k`; conclude by
`Final.semicircle_sees`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.16 (all robots on `S(t*)` see each other) | `final_sight` | PROVED from `FinalSettle.settle` (#3627), `Arranged.arranged_holds_of_ready` (#3416) and `Safety.safety` (#3398) |
| (helper) two robots on one horizontal line | `fr_dist_h` | PROVED |
| (helper) `Final.semicircle_sees` without `hsp` and the upper-half condition (its proof uses neither) | `fr_circle_sees` | PROVED |
| [Bhagat2024Fat] Lemma 3.16, static half: `ArrangedAt`, pivots `pivot`/`free`, all others `vertex`, `FatConfig` => sight | `fr_sight` | PROVED |

Status (hub task #3420, 23 Dec 2026): PROVED, no `sorry` in the import chain.  The static half
`fr_sight` puts every robot on the circle with centre `((x_a + x_b) / 2, L_p)` and radius
`|x_a - x_b| / 2`.  `final_sight` takes the time from the dynamic half `FinalSettle.settle` (within
24 epochs both pivots show `pivot`, `prefree` or `free` and every other robot `vertex`), the
arranged invariant from `Arranged.arranged_holds_of_ready`, and `FatConfig` from `Safety.safety`
(`SweptFree.touchAllowed`, `SweptFree.fatConfig_endpoints`).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.FinalRun

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: two points on one horizontal line are `|Δx|` apart. -/
theorem fr_dist_h (x y : P) (h : x 1 = y 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, h, sub_self,
    abs_zero, sq_abs]
  simp [Real.sqrt_sq_eq_abs]

/-- Helper: `Final.semicircle_sees` without the spacing and upper-half hypotheses (its proof uses
neither). -/
theorem fr_circle_sees {n : ℕ} (c : Config n) (O : P) (R : ℝ)
    (hfat : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) (hon : ∀ i, dist (c i) O = R) :
    ∀ i j, i ≠ j → SeesFatBoundary c i j := by
  intro i j hij
  have hR' : ∀ m, ‖c m - O‖ = R := fun m => by rw [← dist_eq_norm]; exact hon m
  have hd : ∀ m m', m ≠ m' → 2 ≤ ‖(c m - O) - (c m' - O)‖ := fun m m' h => by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]; exact hfat m m' h
  have hR1 : 1 ≤ R := by
    have h1 := hfat i j hij
    have h2 := dist_triangle (c i) O (c j)
    rw [dist_comm O (c j), hon i, hon j] at h2
    linarith
  have hR0 : 0 < R := by linarith
  have hsph : ∀ m, c m + R⁻¹ • (O - c m) ∈ Metric.sphere (c m) 1 := fun m => by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hR0.le), ← dist_eq_norm, dist_comm O (c m), hon m,
      inv_mul_cancel₀ hR0.ne']
  refine ⟨_, hsph i, _, hsph j, ?_⟩
  intro l hli hlj
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hxl⟩
  rw [segment_eq_image] at hx
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hxl
  have hR : 1 < R := Final.three_on_circle_radius (c i - O) (c j - O) (c l - O) R (hR' i)
    (hR' j) (hR' l) (hd i j hij) (hd i l (Ne.symm hli)) (hd j l (Ne.symm hlj))
  have key := Final.inner_chord_clear (c i - O) (c j - O) (c l - O) R θ hR (hR' i) (hR' j)
    (hR' l) hθ0 hθ1 (hd i l (Ne.symm hli)) (hd j l (Ne.symm hlj))
  have hid : (1 - θ) • (c i + R⁻¹ • (O - c i)) + θ • (c j + R⁻¹ • (O - c j)) - c l =
      (1 - R⁻¹) • ((1 - θ) • (c i - O) + θ • (c j - O)) - (c l - O) := by
    module
  rw [hid] at hxl
  linarith

/-- Helper (static part of Lemma 3.16): in the arranged configuration with both pivots `pivot`
or `free` and every other robot `vertex`, all robots lie on `S(t)` and see each other. -/
theorem fr_sight {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (a b : Fin k) (t₀ t' : ℕ) (hA : ArrangedAt r a b t₀ t')
    (hpa : colAt r t' a = cPivot ∨ colAt r t' a = cPrefree ∨ colAt r t' a = cFree)
    (hpb : colAt r t' b = cPivot ∨ colAt r t' b = cPrefree ∨ colAt r t' b = cFree)
    (hv : ∀ l, l ≠ a → l ≠ b → colAt r t' l = cVertex) (hF : FatConfig (r.posAt t')) :
    ∀ i j, i ≠ j → SeesFatBoundary (r.posAt t') i j := by
  obtain ⟨-, -, -, hya, hyb, -, -, -, -, hcirc⟩ := hA
  have hO0 : (!₂[(r.posAt t' a 0 + r.posAt t' b 0) / 2, r.posAt t₀ a 1] : P) 0 =
      (r.posAt t' a 0 + r.posAt t' b 0) / 2 := by simp
  have hO1 : (!₂[(r.posAt t' a 0 + r.posAt t' b 0) / 2, r.posAt t₀ a 1] : P) 1 =
      r.posAt t₀ a 1 := by simp
  refine fr_circle_sees (r.posAt t') !₂[(r.posAt t' a 0 + r.posAt t' b 0) / 2, r.posAt t₀ a 1]
    (|r.posAt t' a 0 - r.posAt t' b 0| / 2) hF ?_
  intro l
  by_cases hla : l = a
  · rw [hla, fr_dist_h _ _ (by rw [hO1, hya]), hO0,
      show r.posAt t' a 0 - (r.posAt t' a 0 + r.posAt t' b 0) / 2 =
        (r.posAt t' a 0 - r.posAt t' b 0) / 2 by ring, abs_div]
    norm_num
  by_cases hlb : l = b
  · rw [hlb, fr_dist_h _ _ (by rw [hO1, hyb]), hO0,
      show r.posAt t' b 0 - (r.posAt t' a 0 + r.posAt t' b 0) / 2 =
        -((r.posAt t' a 0 - r.posAt t' b 0) / 2) by ring, abs_neg, abs_div]
    norm_num
  exact hcirc hpa hpb l (hv l hla hlb)

/-- **Mutual visibility within 24 epochs once every robot is placed** ([Bhagat2024Fat]
Lemma 3.16). -/
theorem final_sight
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hall : ∀ l, l ≠ a → l ≠ b → colAt r t l ∈ vertFam) :
    ∀ T, r.EpochsOn d.crashedᶜ 24 t T → ∃ t', t' ≤ T ∧ ∀ i j, i ≠ j → SeesFatBoundary (r.posAt t') i j := by
  intro T hT
  obtain ⟨t', htt', ht'T, hpa, hpb, hv⟩ :=
    FinalSettle.settle k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hall T hT
  refine ⟨t', ht'T, ?_⟩
  have hA := Arranged.arranged_holds_of_ready k inst hk hinj hfat r d hadm a b hU t₀ hR t'
    (le_trans ht htt')
  have hF : FatConfig (r.posAt t') :=
    (SweptFree.fatConfig_endpoints (SweptFree.touchAllowed
      (Fat.Bhagat2024Fat.Safety.safety k inst hk hinj hfat r d hadm t'))).1
  exact fr_sight r a b t₀ t' hA hpa hpb hv hF

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.FinalRun
