module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove

@[expose] public section

/-!
# Shared helpers of `PhaseCertS2NoEntPreEnt` and `PhaseCertS2NoEntPreWin` (hub task #6618)

| source | Lean name | status |
|---|---|---|
| (helper) strict betweenness of absolute values on one side of `0` | `dup_e_between` | PROVED |
| (helper, geometry, #3638) a robot below another sees a robot above it other than a high robot `i` | `dup_e_low_sees` | PROVED |
| (helper, rule) the horizontal move is longer than every horizontal offset of a seen lower robot | `dup_e_hd` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- On one side of `0`, a value strictly between `u` and `w` has its absolute value strictly
between theirs (as `B4Window.bw_between`). -/
theorem dup_e_between (u w z : ℝ) (huw : 0 < u * w) (huz : 0 < u * z) (hlt : |u| < |w|)
    (h1 : min u w < z) (h2 : z < max u w) : |u| < |z| ∧ |z| < |w| := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · have hw : w < 0 := by
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    have hz : z < 0 := by
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    rw [abs_of_neg hu, abs_of_neg hw] at hlt
    have hwu : w ≤ u := by linarith
    rw [min_eq_right hwu] at h1
    rw [max_eq_left hwu] at h2
    rw [abs_of_neg hu, abs_of_neg hz, abs_of_neg hw]
    constructor <;> linarith
  · rw [hu, zero_mul] at huw
    exact absurd huw (lt_irrefl 0)
  · have hw : 0 < w := by
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    have hz : 0 < z := by
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    rw [abs_of_pos hu, abs_of_pos hw] at hlt
    have hwu : u ≤ w := by linarith
    rw [min_eq_left hwu] at h1
    rw [max_eq_right hwu] at h2
    rw [abs_of_pos hu, abs_of_pos hz, abs_of_pos hw]
    constructor <;> linarith

/-- **A robot below another sees a robot above it other than a high robot `i`** (plane geometry,
#3638): move `i` far below every robot, apply `MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SeesAbove.sees_above`, and note that the sight
segment stays below the real disc of `i`. -/
theorem dup_e_low_sees {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (i d e0 : Fin k) (he0i : e0 ≠ i) (hde0 : c d 1 < c e0 1) (Z : ℝ)
    (hZ : ∀ j, j ≠ i → c j 1 ≤ Z) (hi : Z + 2 < c i 1) :
    ∃ e, e ≠ d ∧ e ≠ i ∧ c d 1 < c e 1 ∧ SeesFatBoundary c d e := by
  classical
  have hdi : d ≠ i := by
    intro h
    rw [h] at hde0
    linarith [hZ e0 he0i]
  obtain ⟨L, hLj⟩ : ∃ L : ℝ, ∀ j, L + 3 ≤ c j 1 := by
    refine ⟨c d 1 - 3 - ∑ j, |c j 1 - c d 1|, fun j => ?_⟩
    have h1 : |c j 1 - c d 1| ≤ ∑ j, |c j 1 - c d 1| :=
      Finset.single_le_sum (f := fun j => |c j 1 - c d 1|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 := neg_abs_le (c j 1 - c d 1)
    linarith
  set c' : Fin k → P := Function.update c i !₂[c i 0, L] with hc'
  have hc'i : c' i = !₂[c i 0, L] := by rw [hc']; simp
  have hc'o : ∀ j, j ≠ i → c' j = c j := by
    intro j hj
    rw [hc']
    simp [hj]
  have hL1 : (!₂[c i 0, L] : P) 1 = L := by simp
  have hfar : ∀ j, j ≠ i → 2 ≤ dist (c' i) (c j) := by
    intro j hj
    rw [hc'i]
    have hd := pc_dist_sq (!₂[c i 0, L] : P) (c j)
    rw [hL1] at hd
    have h3 := hLj j
    have h9 : 9 ≤ (L - c j 1) ^ 2 := by nlinarith
    have hdn := dist_nonneg (x := (!₂[c i 0, L] : P)) (y := c j)
    by_contra hn
    have hn' := not_le.1 hn
    nlinarith [sq_nonneg ((!₂[c i 0, L] : P) 0 - c j 0)]
  have hsep' : ∀ a b, a ≠ b → 2 ≤ dist (c' a) (c' b) := by
    intro a b hab
    by_cases ha : a = i
    · rw [ha] at hab ⊢
      rw [hc'o b (Ne.symm hab)]
      exact hfar b (Ne.symm hab)
    · by_cases hb : b = i
      · rw [hb] at hab ⊢
        rw [hc'o a ha, dist_comm]
        exact hfar a ha
      · rw [hc'o a ha, hc'o b hb]
        exact hsep a b hab
  obtain ⟨e, hed, he1, hse⟩ := MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SeesAbove.sees_above c' hsep' d
    ⟨e0, by rw [hc'o d hdi, hc'o e0 he0i]; exact hde0⟩
  have hei : e ≠ i := by
    intro h
    rw [h, hc'i, hc'o d hdi, hL1] at he1
    linarith [hLj d]
  rw [hc'o d hdi, hc'o e hei] at he1
  refine ⟨e, hed, hei, he1, ?_⟩
  obtain ⟨p, hp, q, hq, hall⟩ := hse
  rw [hc'o d hdi] at hp
  rw [hc'o e hei] at hq
  refine ⟨p, hp, q, hq, fun j hjd hje => ?_⟩
  by_cases hji : j = i
  · rw [hji, Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hw, hwb⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := pc_segment_parameter p q w hw
    rw [Metric.mem_closedBall] at hwb
    have hv := (pc_vertical (by rw [dist_comm]; exact hwb)).1
    have hw1 : (p + t • (q - p) : P) 1 = p 1 + t * (q 1 - p 1) := by simp
    rw [hw1] at hv
    have hpd : dist (c d) p ≤ 1 := by rw [dist_comm]; exact (Metric.mem_sphere.1 hp).le
    have hqd : dist (c e) q ≤ 1 := by rw [dist_comm]; exact (Metric.mem_sphere.1 hq).le
    have hp1 := (pc_vertical hpd).2
    have hq1 := (pc_vertical hqd).2
    have hd1 := hZ d hdi
    have he1' := hZ e hei
    nlinarith
  · have h := hall j hjd hje
    rwa [hc'o j hji] at h

/-- **The horizontal move is longer than every horizontal offset of a seen lower robot**
(rule level, local coordinates). -/
theorem dup_e_hd (p : P) (O : Finset (P × Col)) (x : P × Col) (hx : x ∈ oth p O)
    (hb : x.1 1 < p 1) :
    |x.1 0 - p 0| < 8 * ((oth p O).card : ℝ) * (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := by
  have hne : (oth p O).Nonempty := ⟨x, hx⟩
  have hfar : dist x.1 p ≤ farD p O := by
    unfold farD
    rw [dite_eq_left hne]
    exact Finset.le_sup' (fun y : P × Col => dist y.1 p) hx
  have hbne : (belowS p O).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, hb⟩⟩
  have hgap : hl2Y p O < p 1 := by
    unfold hl2Y
    rw [dite_eq_left hbne]
    exact (Finset.sup'_lt_iff hbne).2 (fun y hy => (Finset.mem_filter.1 hy).2)
  have hc : (1 : ℝ) ≤ (oth p O).card := by exact_mod_cast Finset.card_pos.2 hne
  have hce := Nat.le_ceil (farD p O + (p 1 - hl2Y p O))
  have hax := pc_abs_x x.1 p
  have hd0 := dist_nonneg (x := x.1) (y := p)
  have hC0 : (0 : ℝ) ≤ (⌈farD p O + (p 1 - hl2Y p O)⌉₊ : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hc hC0
  nlinarith

end MobilityMatters.Survey.MutualVisibility.Shared
