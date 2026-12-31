module

public import MobilityMatters.Techniques.LinePlan.Motions
public import MobilityMatters.Techniques.Excursions.Ends
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two

@[expose] public section

/-!
# Two robots of speeds `1` and `v` on the line: the algorithm `A*` of [Bampas2019Speeds]

[Bampas2019Speeds] Section 3.1, Proposition 3.1 and Corollary 3.2, over the parts of the composed
engine.  The fast robot walks the cow path of factor `c = (1+a)/(2a)`, `a = min(v, 1/3)` (`Y`); the
slow one walks it at speed `a` from time `4` (`Z`); the fast robot finds the target, meets the slow
one (`meet_facts`), and both are at the target by `Bof a · |x|` (`arrive_le`).

* `bampas`: the strategy; `bampas_admissible`: its admissibility for every fault-free face-to-face
  line parts with two robots of distinct speeds; `bampas_reaches`: both robots reach the target
  within the ratio `ratioOf v`.

No model of a family is used.  Moved verbatim from `Survey/LinearSearch/TwoSpeedsBampas.lean`
(hub task #4672; the namespace is unchanged), which keeps the rows.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Techniques.Excursions (exIdx ePos exIdx_spec exIdx_eq ePos_le
  ePos_at ePos_lip ePos_leg ePos_nonneg gEnd gEnd_zero gEnd_succ gEnd_strictMono gEnd_nonneg
  gEnd_unbounded)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The parameters -/

/-- The slow robot's walking speed, `a = min(v, 1/3)`. -/
noncomputable def aOf (v : ℝ) : ℝ := min v (1 / 3)

/-- The expansion factor `c = (1+a)/(2a)`. -/
noncomputable def cOf (a : ℝ) : ℝ := (1 + a) / (2 * a)

/-- The ratio `(1+3a)/(a(1-a))` of the absolute time to the distance. -/
noncomputable def Bof (a : ℝ) : ℝ := (1 + 3 * a) / (a * (1 - a))

/-- The survey's competitive ratio, as the generated row writes it. -/
noncomputable def ratioOf (v : ℝ) : ℝ :=
  if v ≤ (1 : ℝ) / (3 : ℝ) then ((1 : ℝ) + (3 : ℝ) * v) / ((1 : ℝ) - v) else (9 : ℝ) * v

section params

variable {a : ℝ}

/-- For `0 < a ≤ 1/3`, the expansion factor `c = (1+a)/(2a)` is at least `2`. -/
theorem c_ge (ha0 : 0 < a) (ha : a ≤ 1 / 3) : 2 ≤ cOf a := by
  unfold cOf
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- For `0 < a ≤ 1/3`, the expansion factor satisfies `1 < c`. -/
theorem c_gt (ha0 : 0 < a) (ha : a ≤ 1 / 3) : 1 < cOf a := by
  linarith [c_ge ha0 ha]

/-- For `0 < a`, the defining relation `a (2c - 1) = 1` of the expansion factor. -/
theorem c_rel (ha0 : 0 < a) : a * (2 * cOf a - 1) = 1 := by
  unfold cOf
  field_simp
  ring

/-- For `0 < a`, the relation `2a (c - 1) = 1 - a`, a rearrangement of `c_rel`. -/
theorem c_rel' (ha0 : 0 < a) : 2 * a * (cOf a - 1) = 1 - a := by
  have := c_rel ha0
  linarith

/-- `B = (c+1)(2c-1)/(c-1)`. -/
theorem B_eq (ha0 : 0 < a) (ha : a ≤ 1 / 3) :
    Bof a = (cOf a + 1) * (2 * cOf a - 1) / (cOf a - 1) := by
  have hc := c_gt ha0 ha
  have hr := c_rel ha0
  have h1a : 1 - a ≠ 0 := by linarith
  have hc1 : cOf a - 1 ≠ 0 := by linarith
  unfold Bof
  rw [div_eq_div_iff (mul_ne_zero ha0.ne' h1a) hc1]
  linear_combination (2 - (cOf a + 1) * (1 - a)) * hr

/-- For `0 < a ≤ 1/3`, the ratio `B(a) = (1+3a)/(a(1-a))` is positive. -/
theorem B_pos (ha0 : 0 < a) (ha : a ≤ 1 / 3) : 0 < Bof a := by
  unfold Bof
  apply div_pos (by linarith)
  apply mul_pos ha0 (by linarith)

/-- The ratio of the survey over the slow speed is `B(min(v, 1/3))`. -/
theorem ratio_div {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    ratioOf v / min 1 v = Bof (aOf v) := by
  rw [min_eq_right hv1]
  unfold ratioOf aOf Bof
  split_ifs with h
  · rw [min_eq_left h]
    have : 1 - v ≠ 0 := by linarith
    field_simp
  · rw [min_eq_right (by linarith)]
    field_simp
    norm_num

end params

/-! ## 2. The cow path with factor `c` -/

/-- The side of excursion `j`, `(-1)^j`. -/
noncomputable def sg (j : ℕ) : ℝ := (-1) ^ j

/-- The side sign `sg j = (-1)^j` has absolute value `1`. -/
theorem abs_sg (j : ℕ) : |sg j| = 1 := by simp [sg]

/-- The side sign has period two: `sg (j+2) = sg j`. -/
theorem sg_add_two (j : ℕ) : sg (j + 2) = sg j := by simp [sg, pow_add]

/-- Consecutive excursions are on opposite sides: `sg (j+1) = - sg j`. -/
theorem sg_succ (j : ℕ) : sg (j + 1) = - sg j := by simp [sg, pow_succ]

/-- The ends of the excursions. -/
noncomputable def Ends (a : ℝ) : ℕ → ℝ := gEnd (cOf a)

/-- **The cow path**: during excursion `j`, at the depth `ePos` on the side `(-1)^j`. -/
noncomputable def Y (a t : ℝ) : ℝ := sg (exIdx (Ends a) t) * ePos (Ends a) t

section path

variable {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 3)
include ha0 ha

/-- For `0 < a ≤ 1/3`, the excursion ends start at `0`, are strictly increasing, and are unbounded. -/
theorem ends_facts : Ends a 0 = 0 ∧ StrictMono (Ends a) ∧ ∀ t, ∃ j, t < Ends a (j + 1) :=
  ⟨gEnd_zero _, gEnd_strictMono (c_gt ha0 ha), gEnd_unbounded (c_gt ha0 ha)⟩

/-- For `0 < a ≤ 1/3`, excursion `j` has length `2 c^j`: `E_(j+1) = E_j + 2 c^j`. -/
theorem ends_succ (j : ℕ) : Ends a (j + 1) = Ends a j + 2 * cOf a ^ j := by
  have := gEnd_succ (c_gt ha0 ha) j
  unfold Ends; linarith

/-- For `0 < a ≤ 1/3`, the cow path starts at the origin: `Y a 0 = 0`. -/
theorem Y_zero : Y a 0 = 0 := by
  unfold Y
  have h := ePos_at (Ends a) 0
  rw [(ends_facts ha0 ha).1] at h
  rw [h, mul_zero]

/-- **The cow path moves at unit speed.** -/
theorem Y_lip : Lip1 (Y a) := by
  obtain ⟨hE0, hE, hunb⟩ := ends_facts ha0 ha
  intro s t hs hst
  have hmono := MobilityMatters.Techniques.Excursions.exIdx_mono hE0 hE hunb hs hst
  rcases eq_or_lt_of_le hmono with h | h
  · unfold Y
    rw [h, ← mul_sub, abs_mul, abs_sg, one_mul]
    exact (ePos_lip _ s t).trans (le_of_eq (abs_of_nonneg (by linarith)))
  · have hs' := exIdx_spec hE0 hunb hs
    have ht' := exIdx_spec hE0 hunb (hs.trans hst)
    have hle := hE.monotone (show exIdx (Ends a) s + 1 ≤ exIdx (Ends a) t by omega)
    have e1 := ePos_le (Ends a) s (exIdx (Ends a) s + 1)
    have e2 := ePos_le (Ends a) t (exIdx (Ends a) t)
    rw [abs_of_nonpos (by linarith)] at e1
    rw [abs_of_nonneg (by linarith)] at e2
    unfold Y
    have hp1 := ePos_nonneg (Ends a) s
    have hp2 := ePos_nonneg (Ends a) t
    calc |sg (exIdx (Ends a) t) * ePos (Ends a) t - sg (exIdx (Ends a) s) * ePos (Ends a) s|
        ≤ |sg (exIdx (Ends a) t) * ePos (Ends a) t| +
            |sg (exIdx (Ends a) s) * ePos (Ends a) s| := abs_sub _ _
      _ = ePos (Ends a) t + ePos (Ends a) s := by
          rw [abs_mul, abs_mul, abs_sg, abs_sg, one_mul, one_mul, abs_of_nonneg hp1,
            abs_of_nonneg hp2]
      _ ≤ t - s := by linarith

/-- On the way back of excursion `j`, the depth is the time to its end. -/
theorem ePos_back (j : ℕ) {t : ℝ} (h1 : Ends a j + (Ends a (j + 1) - Ends a j) / 2 ≤ t)
    (h2 : t ≤ Ends a (j + 1)) : ePos (Ends a) t = Ends a (j + 1) - t := by
  have hE := (ends_facts ha0 ha).2.1.monotone
  have hk := hE (Nat.le_succ j)
  apply le_antisymm
  · have := ePos_le (Ends a) t (j + 1)
    rwa [abs_of_nonpos (by linarith), neg_sub] at this
  · rw [ePos, Metric.le_infDist ⟨_, Set.mem_range_self (f := Ends a) 0⟩]
    rintro _ ⟨i, rfl⟩
    rw [Real.dist_eq]
    rcases le_or_gt i j with hi | hi
    · have := hE hi
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := hE (Nat.succ_le_of_lt hi)
      rw [abs_of_nonpos (by linarith)]; linarith

/-- **Out**: in excursion `j`, at the time `E_j + s`, `s ≤ c^j`, the path is at `(-1)^j s`. -/
theorem Y_out (j : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ cOf a ^ j) :
    Y a (Ends a j + s) = sg j * s := by
  obtain ⟨hE0, hE, hunb⟩ := ends_facts ha0 ha
  have hsucc := ends_succ ha0 ha j
  have hcj : 0 < cOf a ^ j := pow_pos (by linarith [c_gt ha0 ha]) j
  have hEj : 0 ≤ Ends a j := by rw [← hE0]; exact hE.monotone (Nat.zero_le j)
  unfold Y
  rw [exIdx_eq hE0 hE hunb (by linarith) (by linarith) (by linarith),
    ePos_leg hE.monotone j (by linarith) (by linarith)]
  ring

/-- **Back**: in excursion `j`, at the time `E_{j+1} - s`, `s ≤ c^j`, the path is at
`(-1)^j s`. -/
theorem Y_back (j : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ cOf a ^ j) :
    Y a (Ends a (j + 1) - s) = sg j * s := by
  obtain ⟨hE0, hE, hunb⟩ := ends_facts ha0 ha
  have hsucc := ends_succ ha0 ha j
  have hcj : 0 < cOf a ^ j := pow_pos (by linarith [c_gt ha0 ha]) j
  have hEj : 0 ≤ Ends a j := by rw [← hE0]; exact hE.monotone (Nat.zero_le j)
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · subst h0
    unfold Y
    rw [sub_zero, ePos_at]; ring
  · unfold Y
    rw [exIdx_eq hE0 hE hunb (by linarith) (by linarith) (by linarith),
      ePos_back ha0 ha j (by linarith) (by linarith)]
    ring

/-- **From `p_k` to `p_{k+1}`**: at the time `E_k + c^k + s`, `s ≤ c^k + c^(k+1)`, the path is
at `(-1)^k (c^k - s)`. -/
theorem Y_seg (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ cOf a ^ k + cOf a ^ (k + 1)) :
    Y a (Ends a k + cOf a ^ k + s) = sg k * (cOf a ^ k - s) := by
  have hsucc := ends_succ ha0 ha k
  rcases le_or_gt s (cOf a ^ k) with h | h
  · have := Y_back ha0 ha k (s := cOf a ^ k - s) (by linarith) (by linarith)
    rw [show Ends a (k + 1) - (cOf a ^ k - s) = Ends a k + cOf a ^ k + s by linarith] at this
    exact this
  · have := Y_out ha0 ha (k + 1) (s := s - cOf a ^ k) (by linarith) (by linarith)
    rw [show Ends a (k + 1) + (s - cOf a ^ k) = Ends a k + cOf a ^ k + s by linarith,
      sg_succ] at this
    rw [this]; ring

end path

/-! ## 3. The slow robot's walk -/

/-- The slow robot's reference walk in its own clock `u = a t`: wait until `u = 4a`, then the
cow path. -/
noncomputable def Yd (a u : ℝ) : ℝ := Y a (max (u - 4 * a) 0)

/-- The slow robot's reference walk in real time. -/
noncomputable def Z (a t : ℝ) : ℝ := Yd a (a * t)

/-- For `0 < a ≤ 1/3`, the slow robot's reference walk in its own clock moves at most at unit speed (it is `Lip1`). -/
theorem Yd_lip {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 3) : Lip1 (Yd a) := by
  intro s t hs hst
  have hm : max (s - 4 * a) 0 ≤ max (t - 4 * a) 0 := max_le_max (by linarith) le_rfl
  have := Y_lip ha0 ha _ _ (le_max_right _ _) hm
  refine this.trans ?_
  rcases le_or_gt (t - 4 * a) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by linarith)]; linarith
  · rw [max_eq_left h1.le]
    rcases le_or_gt (s - 4 * a) 0 with h2 | h2
    · rw [max_eq_right h2]; linarith
    · rw [max_eq_left h2.le]; linarith

/-- For `0 < a` and `t ≥ 4`, the slow robot's reference walk is the cow path at speed `a`, started at time `4`: `Z a t = Y a (a (t - 4))`. -/
theorem Z_eq {a t : ℝ} (ha0 : 0 < a) (ht : 4 ≤ t) : Z a t = Y a (a * (t - 4)) := by
  unfold Z Yd
  rw [max_eq_left (by nlinarith)]
  ring_nf

/-- For `0 < a ≤ 1/3` and `t ≤ 4`, the slow robot has not started and stays at the origin: `Z a t = 0`. -/
theorem Z_early {a t : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 3) (ht : t ≤ 4) : Z a t = 0 := by
  unfold Z Yd
  rw [max_eq_right (by nlinarith), Y_zero ha0 ha]

/-! ## 4. The target, the discovery and the meeting -/

/-- The parity of the side of `x`. -/
noncomputable def bOf (x : ℝ) : ℕ := if 0 < x then 0 else 1

open Classical in
/-- The number of rounds before the excursion that finds `x`. -/
noncomputable def mOf (a x : ℝ) : ℕ :=
  if h : ∃ m : ℕ, |x| ≤ cOf a ^ (2 * m + bOf x) then Nat.find h else 0

/-- The excursion in which `R` finds `x`. -/
noncomputable def Kx (a x : ℝ) : ℕ := 2 * mOf a x + bOf x

/-- The discovery time. -/
noncomputable def Fx (a x : ℝ) : ℝ := Ends a (Kx a x) + |x|

/-- The meeting time. -/
noncomputable def Mx (a x : ℝ) : ℝ :=
  if Kx a x = 0 then 2
  else if Kx a x = 1 then (2 + 2 * |x| - 4 * a) / (1 - a)
  else Ends a (Kx a x) + cOf a ^ (Kx a x - 2) + 2 * (|x| - cOf a ^ (Kx a x - 2)) / (1 - a)

/-- The meeting point: where the slow robot is at the meeting time. -/
noncomputable def Px (a x : ℝ) : ℝ := Z a (Mx a x)

section target

variable {a x : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 3) (hx : 1 ≤ |x|)
include ha0 ha hx

omit hx in
/-- For `0 < a ≤ 1/3`, the round count `mOf a x` is the least `m` with `|x| ≤ c^(2m + b)`: the excursion `Kx` reaches `|x|`, and every earlier same-side excursion falls short. -/
theorem mOf_spec : |x| ≤ cOf a ^ (2 * mOf a x + bOf x) ∧
    ∀ m < mOf a x, cOf a ^ (2 * m + bOf x) < |x| := by
  classical
  have hc := c_gt ha0 ha
  have hex : ∃ m : ℕ, |x| ≤ cOf a ^ (2 * m + bOf x) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| hc
    refine ⟨n, hn.le.trans (pow_le_pow_right₀ hc.le (by omega))⟩
  unfold mOf
  rw [dite_eq_left hex]
  exact ⟨Nat.find_spec hex, fun m hm => not_le.mp (Nat.find_min hex hm)⟩

omit ha0 ha hx in
/-- The side of excursion `Kx a x` times `|x|` is `x`: the excursion goes to the side of the target. -/
theorem sg_K : sg (Kx a x) * |x| = x := by
  unfold Kx
  rw [show sg (2 * mOf a x + bOf x) = sg (bOf x) by simp [sg, pow_add, pow_mul]]
  unfold bOf sg
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; ring

omit hx in
/-- For `0 < a ≤ 1/3`, the cow path is at the target `x` at the discovery time `Fx a x`. -/
theorem Y_F : Y a (Fx a x) = x := by
  unfold Fx
  rw [Y_out ha0 ha (Kx a x) (abs_nonneg x) (mOf_spec ha0 ha).1, sg_K]

/-- For `0 < a ≤ 1/3`, the discovery time is nonnegative. -/
theorem F_nonneg : 0 ≤ Fx a x := by
  unfold Fx
  have := gEnd_nonneg (c_gt ha0 ha) (Kx a x)
  unfold Ends
  linarith [abs_nonneg x]

/-- **The three cases of the meeting**: `R` reaches the meeting point exactly at the meeting
time, and `r` reaches the target from there by `B |x|`. -/
theorem meet_facts :
    Fx a x ≤ Mx a x ∧ |Px a x - x| = Mx a x - Fx a x ∧
      Mx a x + |x - Px a x| / a ≤ Bof a * |x| := by
  have hc2 := c_ge ha0 ha
  have hr := c_rel ha0
  have hr' := c_rel' ha0
  have hBeq := B_eq ha0 ha
  have h1a : 0 < 1 - a := by linarith
  have hspec : |x| ≤ cOf a ^ Kx a x := (mOf_spec ha0 ha).1
  have hmin := (mOf_spec (x := x) ha0 ha).2
  have hsgK : sg (Kx a x) * |x| = x := sg_K
  have hb : bOf x = 0 ∨ bOf x = 1 := by unfold bOf; split_ifs <;> simp
  rcases Nat.eq_zero_or_pos (mOf a x) with hm | hm
  · rcases hb with hb | hb
    · -- `K = 0`: the target is at `1`
      have hK : Kx a x = 0 := by unfold Kx; omega
      rw [hK] at hspec hsgK
      have hX : |x| = 1 := le_antisymm (by simpa using hspec) hx
      have hx1 : x = 1 := by rw [← hsgK, hX]; simp [sg]
      have hF : Fx a x = 1 := by unfold Fx; rw [hK, hX]; simp [Ends, gEnd_zero]
      have hM : Mx a x = 2 := by unfold Mx; simp only [hK, ↓reduceIte]
      have hP : Px a x = 0 := by unfold Px; rw [hM]; exact Z_early ha0 ha (by norm_num)
      rw [hF, hM, hP, hx1]
      refine ⟨by norm_num, by norm_num, ?_⟩
      rw [show |(1 : ℝ) - 0| = 1 by norm_num, abs_one, mul_one]
      have e : Bof a - (2 + 1 / a) = 2 * (1 + a) / (1 - a) := by
        unfold Bof; field_simp; ring
      have : 0 ≤ 2 * (1 + a) / (1 - a) := div_nonneg (by linarith) h1a.le
      linarith
    · -- `K = 1`: the target is in `[-c, -1]`
      have hK : Kx a x = 1 := by unfold Kx; omega
      rw [hK] at hspec hsgK
      set X := |x| with hXdef
      have hXc : X ≤ cOf a := by simpa using hspec
      have hx1 : x = -X := by rw [← hsgK]; simp [sg]
      have hE1 : Ends a 1 = 2 := by
        have := ends_succ ha0 ha 0; rw [(ends_facts ha0 ha).1] at this; simpa using this
      have hF : Fx a x = 2 + X := by unfold Fx; rw [hK, hE1]
      have hM : Mx a x = (2 + 2 * X - 4 * a) / (1 - a) := by
        unfold Mx; simp only [hK, one_ne_zero, ↓reduceIte]; rfl
      set s := a * (2 * X - 2) / (1 - a) with hs
      have hs0 : 0 ≤ s := div_nonneg (by nlinarith) h1a.le
      have hs1 : s ≤ 1 := by
        rw [hs, div_le_one h1a]; nlinarith
      have hM4 : 4 ≤ Mx a x := by
        rw [hM, le_div_iff₀ h1a]; nlinarith
      have hMs : a * (Mx a x - 4) = s := by
        rw [hM, hs]; field_simp; ring
      have hP : Px a x = s := by
        unfold Px
        rw [Z_eq ha0 hM4, hMs]
        have := Y_out ha0 ha 0 hs0 (by simpa using hs1)
        rw [(ends_facts ha0 ha).1, zero_add] at this
        rw [this]; simp [sg]
      have hMF : Mx a x - Fx a x = s + X := by
        rw [hM, hF, hs]; field_simp; ring
      refine ⟨by linarith, ?_, ?_⟩
      · rw [hP, show s - x = s + X by rw [hx1]; ring, abs_of_nonneg (by linarith), hMF]
      rw [hP, show x - s = -(s + X) by rw [hx1]; ring, abs_neg, abs_of_nonneg (by linarith)]
      have hMv : Mx a x = s + X + (2 + X) := by linarith
      rw [hMv, hs]
      unfold Bof
      have key : (a * (2 * X - 2) / (1 - a) + X + (2 + X)) +
          (a * (2 * X - 2) / (1 - a) + X) / a =
          (1 + 3 * a) / (a * (1 - a)) * X - 4 * a / (1 - a) := by
        field_simp; ring
      rw [key]
      have : 0 ≤ 4 * a / (1 - a) := div_nonneg (by linarith) h1a.le
      linarith
  · -- `K ≥ 2`: the previous visit of the side, `p_k`, `k = K - 2`, missed the target
    set k := 2 * (mOf a x - 1) + bOf x with hk
    have hK : Kx a x = k + 2 := by unfold Kx; omega
    have hKne0 : Kx a x ≠ 0 := by omega
    have hKne1 : Kx a x ≠ 1 := by omega
    have hmiss := hmin (mOf a x - 1) (by omega)
    rw [← hk] at hmiss
    rw [hK] at hspec hsgK
    set y := cOf a ^ k with hy
    set X := |x| with hXdef
    have hy0 : 0 < y := pow_pos (by linarith) k
    have hc2y : cOf a ^ (k + 2) = cOf a ^ 2 * y := by rw [hy, pow_add]; ring
    have hc1y : cOf a ^ (k + 1) = cOf a * y := by rw [hy, pow_succ]; ring
    rw [hc2y] at hspec
    rw [sg_add_two] at hsgK
    set δ := X - y with hδ
    have hδ0 : 0 < δ := by linarith
    have hEk1 := ends_succ ha0 ha k
    have hEk2 := ends_succ ha0 ha (k + 1)
    rw [hc1y] at hEk2
    have hEk0 : 0 ≤ Ends a k := by
      have := gEnd_nonneg (c_gt ha0 ha) k; exact this
    have hF : Fx a x = Ends a (k + 2) + X := by unfold Fx; rw [hK]
    have hM : Mx a x = Ends a (k + 2) + y + 2 * δ / (1 - a) := by
      unfold Mx; simp only [hKne0, hKne1, ↓reduceIte]; rw [hK, show k + 2 - 2 = k by omega]
    set s := 2 * a * δ / (1 - a) with hs
    have hs0 : 0 ≤ s := div_nonneg (by nlinarith) h1a.le
    -- the meeting identity: `r` is at `p_k` at the second visit of `R`
    have hEk : Ends a k = 2 * (y - 1) / (cOf a - 1) := by
      show gEnd (cOf a) k = _; unfold gEnd; rw [hy]
    have hc1 : 0 < cOf a - 1 := by linarith
    have he : Ends a k * (cOf a - 1) = 2 * (y - 1) := by
      rw [hEk]; field_simp
    have hident : a * (Ends a (k + 2) + y - 4) = Ends a k + y := by
      rw [show k + 2 = k + 1 + 1 from rfl, hEk2, hEk1]
      apply mul_left_cancel₀ hc1.ne'
      linear_combination ((cOf a + 1) * y - 2) * hr + (a - 1) * he
    have hM4 : 4 ≤ Mx a x := by
      have h1 : 0 ≤ a * (Ends a (k + 2) + y - 4) := by rw [hident]; linarith
      have h2 : 0 ≤ Ends a (k + 2) + y - 4 := by
        by_contra hc; push Not at hc; nlinarith
      rw [hM]
      have : 0 ≤ 2 * δ / (1 - a) := div_nonneg (by linarith) h1a.le
      linarith
    have hMs : a * (Mx a x - 4) = Ends a k + y + s := by
      rw [hM, hs, show Ends a (k + 2) + y + 2 * δ / (1 - a) - 4 =
        (Ends a (k + 2) + y - 4) + 2 * δ / (1 - a) by ring, mul_add, hident]
      field_simp
    have hsle : s ≤ y + cOf a * y := by
      rw [hs, div_le_iff₀ h1a]
      have : δ ≤ (cOf a ^ 2 - 1) * y := by rw [hδ]; nlinarith
      have e : 2 * a * ((cOf a ^ 2 - 1) * y) = (1 - a) * ((cOf a + 1) * y) := by
        rw [show cOf a ^ 2 - 1 = (cOf a - 1) * (cOf a + 1) by ring]
        linear_combination ((cOf a + 1) * y) * hr'
      nlinarith
    have hP : Px a x = sg k * (y - s) := by
      unfold Px
      rw [Z_eq ha0 hM4, hMs]
      exact Y_seg ha0 ha k hs0 (by rw [hc1y, ← hy]; exact hsle)
    have hxs : x = sg k * X := hsgK.symm
    have hPx : |Px a x - x| = s + δ := by
      rw [hP, hxs, ← mul_sub, abs_mul, abs_sg, one_mul,
        show y - s - X = -(s + δ) by rw [hδ]; ring, abs_neg, abs_of_nonneg (by linarith)]
    have hMF : Mx a x - Fx a x = s + δ := by
      rw [hM, hF, hs, hδ]; field_simp; ring
    refine ⟨by linarith, by rw [hPx, hMF], ?_⟩
    rw [abs_sub_comm, hPx]
    -- `t_k ≤ B y`
    have htk : Ends a (k + 2) + y ≤ Bof a * y := by
      rw [show k + 2 = k + 1 + 1 from rfl, hEk2, hEk1, hEk, hBeq]
      rw [← sub_nonneg]
      have e : (cOf a + 1) * (2 * cOf a - 1) / (cOf a - 1) * y -
          (2 * (y - 1) / (cOf a - 1) + 2 * y + 2 * (cOf a * y) + y) = 2 / (cOf a - 1) := by
        field_simp; ring
      rw [e]; positivity
    have hrest : 2 * δ / (1 - a) + (s + δ) / a = Bof a * δ := by
      rw [hs]; unfold Bof; field_simp; ring
    rw [hM]
    have : Bof a * X = Bof a * y + Bof a * δ := by rw [hδ]; ring
    linarith

end target

/-! ## 5. The two robots -/

/-- The fast robot: the cow path until it finds the target, then to the meeting point (which it
reaches at the meeting time), then back to the target. -/
noncomputable def posR (a x : ℝ) : ℝ → ℝ := leg2 (Y a) (Fx a x) (Px a x) (Mx a x) x

/-- The slow robot, in its own clock `a t`: its walk until the meeting, then to the target. -/
noncomputable def posr (a x t : ℝ) : ℝ := follow (Yd a) (a * Mx a x) x (a * t)

/-- The time at which the slow robot reaches the target. -/
noncomputable def arrive (a x : ℝ) : ℝ := Mx a x + |x - Px a x| / a

section robots

variable {a x : ℝ} (ha0 : 0 < a) (ha : a ≤ 1 / 3) (hx : 1 ≤ |x|)
include ha0 ha hx

/-- The fast robot finds the target no later than the meeting time. -/
theorem F_le_M : Fx a x ≤ Mx a x := (meet_facts ha0 ha hx).1

/-- From the target, the fast robot can reach the meeting point `Px` within the time `Mx - Fx` between discovery and meeting. -/
theorem reach_P : |Px a x - Y a (Fx a x)| ≤ Mx a x - Fx a x := by
  rw [Y_F ha0 ha]; exact le_of_eq (meet_facts ha0 ha hx).2.1

/-- The fast robot starts at the origin. -/
theorem posR_origin : posR a x 0 = 0 := by
  have hF := F_nonneg ha0 ha hx
  unfold posR
  rw [leg2_le (hF.trans (F_le_M ha0 ha hx)), follow_le hF, Y_zero ha0 ha]

/-- The fast robot moves at most at unit speed. -/
theorem posR_lip : Lip1 (posR a x) :=
  leg2_lip (Y_lip ha0 ha) x (F_le_M ha0 ha hx) (reach_P ha0 ha hx)

/-- The fast robot is at the target at the discovery time. -/
theorem posR_found : posR a x (Fx a x) = x := by
  unfold posR
  rw [leg2_le (F_le_M ha0 ha hx), follow_le le_rfl, Y_F ha0 ha]

/-- The fast robot is at the meeting point at the meeting time. -/
theorem posR_meet : posR a x (Mx a x) = Px a x := by
  unfold posR
  rw [leg2_le le_rfl, follow_arrive (F_le_M ha0 ha hx) (reach_P ha0 ha hx)]

/-- If the fast robot is off the cow path at time `s`, then `s` is after the discovery time. -/
theorem posR_div {s : ℝ} (h : posR a x s ≠ Y a s) : Fx a x < s := by
  unfold posR at h
  rcases le_or_gt s (Mx a x) with hs | hs
  · rw [leg2_le hs] at h; exact follow_ne h
  · exact lt_of_le_of_lt (F_le_M ha0 ha hx) hs

/-- The slow robot starts at the origin. -/
theorem posr_origin : posr a x 0 = 0 := by
  have hM : 0 ≤ a * Mx a x :=
    mul_nonneg ha0.le ((F_nonneg ha0 ha hx).trans (F_le_M ha0 ha hx))
  unfold posr
  rw [mul_zero, follow_le hM]
  unfold Yd
  rw [zero_sub, max_eq_right (by linarith), Y_zero ha0 ha]

omit hx in
/-- For `0 ≤ s ≤ t`, the slow robot moves at most at speed `a`: `|posr t - posr s| ≤ a (t - s)`. -/
theorem posr_lip {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |posr a x t - posr a x s| ≤ a * (t - s) := by
  have := follow_lip (Yd_lip ha0 ha) (a * Mx a x) x (a * s) (a * t) (by positivity)
    (by nlinarith)
  unfold posr
  linarith [show a * t - a * s = a * (t - s) by ring]

omit ha0 ha hx in
/-- The slow robot is at the meeting point at the meeting time. -/
theorem posr_meet : posr a x (Mx a x) = Px a x := by
  unfold posr; rw [follow_le le_rfl]; rfl

omit ha hx in
/-- For `0 < a`, the slow robot is at the target at time `arrive a x`. -/
theorem posr_arrive : posr a x (arrive a x) = x := by
  unfold posr arrive
  apply follow_arrive
  · have : 0 ≤ |x - Px a x| / a := div_nonneg (abs_nonneg _) ha0.le
    nlinarith
  · rw [show Yd a (a * Mx a x) = Px a x from rfl, mul_add, mul_div_cancel₀ _ ha0.ne']
    linarith

omit ha hx in
/-- For `0 < a`, if the slow robot is off its reference walk at time `s`, then `s` is after the meeting time. -/
theorem posr_div {s : ℝ} (h : posr a x s ≠ Z a s) : Mx a x < s := by
  have := follow_ne h
  exact lt_of_mul_lt_mul_left this ha0.le

/-- The slow robot arrives at the target by `B(a) |x|` (the final claim of `meet_facts`). -/
theorem arrive_le : arrive a x ≤ Bof a * |x| := (meet_facts ha0 ha hx).2.2

omit ha hx in
/-- For `0 < a`, the meeting time is no later than the slow robot's arrival time. -/
theorem M_le_arrive : Mx a x ≤ arrive a x := by
  unfold arrive
  have : 0 ≤ |x - Px a x| / a := div_nonneg (abs_nonneg _) ha0.le
  linarith

end robots

/-! ## 6. The strategy over the generated model -/

/-- The position of robot `i` (`0` the fast one, `1` the slow one), for the slow speed `v` and
the target `x`. -/
noncomputable def pos (v x : ℝ) (i : Fin 2) : ℝ → ℝ :=
  if i.val = 0 then posR (aOf v) x else posr (aOf v) x

/-- **The algorithm `A*`**, claiming the ratio of Theorem 3.11 at every slow speed. -/
noncomputable def bampas : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => !₂[pos (w.speeds 1) (w.hidden 0) i t, 0]
  T := 9
  speedBound := fun sp => ratioOf (sp 1)
  reports := fun w i t =>
    if (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E) = w.hidden then some w.hidden else none

/-- For `0 < v`, the slow speed `a = min v (1/3)` is positive, at most `1/3`, and at most `v`. -/
theorem aOf_facts {v : ℝ} (hv0 : 0 < v) : 0 < aOf v ∧ aOf v ≤ 1 / 3 ∧ aOf v ≤ v :=
  ⟨lt_min hv0 (by norm_num), min_le_right _ _, min_le_left _ _⟩

/-- The speeds of a well-formed instance of a two-speed line variant.  (The generic lemmas of
this section, `speeds_of`, `bampas_admissible` and `bampas_reaches`, are stated over the parts of
the composed engine since task 90, 16 Nov 2026; each is checked equivalent to its reference
statement in `Assemble/Search/RestateCheckCleanup.lean`.) -/
theorem speeds_of {P : Parts} (hline : P.domain = Family.Domain.Line.meaning)
    (hsp : P.speeds = Model.Speeds.Distinct.meaning) {w : SearchInstance} (hw : WellFormed P w) :
    w.speeds 0 = 1 ∧ 0 < w.speeds 1 ∧ w.speeds 1 ≤ 1 := by
  have h := hw.speedProfile
  rw [hsp, hline] at h
  obtain ⟨hpos, h2⟩ := h
  exact ⟨h2.1, hpos 1, h2.2.1⟩

/-- **`A*` is admissible** in a fault-free face-to-face line variant with two robots of
distinct speeds. -/
theorem bampas_admissible (P : Parts) (hline : P.domain = Family.Domain.Line.meaning)
    (hsp : P.speeds = Model.Speeds.Distinct.meaning) (hfaults : P.faults = Model.Faults.None.meaning)
    (hc : P.communication = Model.Communication.F2f.meaning) (hrob : P.robots.ok 2)
    (hstart : P.goal.startOk = Goal.commonStart) (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P bampas := by
  have facts : ∀ w, WellFormed P w → 0 < aOf (w.speeds 1) ∧ aOf (w.speeds 1) ≤ 1 / 3 ∧
      aOf (w.speeds 1) ≤ w.speeds 1 ∧ 1 ≤ |w.hidden 0| := by
    intro w hw
    obtain ⟨-, hv0, -⟩ := speeds_of hline hsp hw
    exact ⟨(aOf_facts hv0).1, (aOf_facts hv0).2.1, (aOf_facts hv0).2.2, (line_facts hline hw).1⟩
  refine ⟨hrob, ?_, ?_, ?_, ?_, ?_, hcoins _ (fun _ _ _ _ _ => rfl), ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    obtain ⟨ha0, ha, -, hx⟩ := facts w hw
    have hd := domainOk_line hline hw
    rw [hd.2.2.2.1]
    change (!₂[pos (w.speeds 1) (w.hidden 0) i 0, 0] : E) = 0
    have : pos (w.speeds 1) (w.hidden 0) i 0 = 0 := by
      unfold pos
      split_ifs
      · exact posR_origin ha0 ha hx
      · exact posr_origin ha0 ha hx
    rw [this]
    exact zero_eq_linePoint.symm
  · intro w hw
    obtain ⟨ha0, ha, hav, hx⟩ := facts w hw
    obtain ⟨h0, hv0, -⟩ := speeds_of hline hsp hw
    rw [hsp]
    refine ⟨fun i => ?_, fun i s t hs hst => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h
      · show 0 < w.speeds 0; rw [h0]; norm_num
      · exact hv0
    · change dist (!₂[pos (w.speeds 1) (w.hidden 0) i s, 0] : E)
        !₂[pos (w.speeds 1) (w.hidden 0) i t, 0] ≤ w.speeds i.val * (t - s)
      rw [dist_line, abs_sub_comm]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h
      · show |posR _ _ t - posR _ _ s| ≤ w.speeds 0 * (t - s)
        rw [h0, one_mul]
        exact posR_lip ha0 ha hx s t hs hst
      · show |posr _ _ t - posr _ _ s| ≤ w.speeds 1 * (t - s)
        exact (posr_lip ha0 ha hs hst).trans (by nlinarith)
  · intro w hw r i t _
    have hd := domainOk_line hline hw
    rw [hd.2.2.1]
    change (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E) 1 = 0
    rfl
  · intro w w' hw hw'
    unfold Compose.CommOk
    rw [hfaults, hc]
    intro hshape r i s hne
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp'⟩ := hshape
    -- a robot off its reference motion was told, in its own run, by the fast robot
    have hdiv : ∀ v, WellFormed P v → ∀ i : Fin 2,
        pos (v.speeds 1) (v.hidden 0) i s ≠
          (if i.val = 0 then Y (aOf (v.speeds 1)) else Z (aOf (v.speeds 1))) s →
        ∃ (j : Fin bampas.k) (F : ℝ), 0 ≤ F ∧ F ≤ s ∧
          Learns .f2f bampas.senders (bampas.γ v r) j i F s ∧ Found bampas v j F := by
      intro v hv i h
      obtain ⟨ha0, ha, -, hx⟩ := facts v hv
      have hF0 := F_nonneg ha0 ha hx
      have found : Found bampas v ⟨0, by show 0 < 2; norm_num⟩ (Fx (aOf (v.speeds 1)) (v.hidden 0)) := by
        refine ⟨_, hF0, le_rfl, ?_⟩
        change (!₂[posR (aOf (v.speeds 1)) (v.hidden 0)
          (Fx (aOf (v.speeds 1)) (v.hidden 0)), 0] : E) = v.hidden
        rw [posR_found ha0 ha hx]
        exact (line_facts hline hv).2.2.1
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
      · have hlt := posR_div ha0 ha hx h
        exact ⟨⟨0, by show 0 < 2; norm_num⟩, _, hF0, hlt.le, Or.inl rfl, found⟩
      · have hlt := posr_div ha0 h
        refine ⟨⟨0, by show 0 < 2; norm_num⟩, _, hF0, (F_le_M ha0 ha hx).trans hlt.le, Or.inr
          ⟨Mx (aOf (v.speeds 1)) (v.hidden 0), F_le_M ha0 ha hx, hlt.le, ?_⟩, found⟩
        change (!₂[posR (aOf (v.speeds 1)) (v.hidden 0) (Mx (aOf (v.speeds 1)) (v.hidden 0)),
          0] : E) = !₂[posr (aOf (v.speeds 1)) (v.hidden 0) (Mx (aOf (v.speeds 1)) (v.hidden 0)),
          0]
        rw [posR_meet ha0 ha hx, posr_meet]
    by_cases h1 : pos (w.speeds 1) (w.hidden 0) i s =
        (if i.val = 0 then Y (aOf (w.speeds 1)) else Z (aOf (w.speeds 1))) s
    · by_cases h2 : pos (w'.speeds 1) (w'.hidden 0) i s =
          (if i.val = 0 then Y (aOf (w'.speeds 1)) else Z (aOf (w'.speeds 1))) s
      · exfalso
        apply hne
        change (!₂[pos (w.speeds 1) (w.hidden 0) i s, 0] : E) =
          !₂[pos (w'.speeds 1) (w'.hidden 0) i s, 0]
        rw [h1, h2, hsp']
      · obtain ⟨j, F, hF0, hFs, hl, hf⟩ := hdiv w' hw' i h2
        exact ⟨j, F, hF0, hFs, Or.inr ⟨hl, hf⟩⟩
    · obtain ⟨j, F, hF0, hFs, hl, hf⟩ := hdiv w hw i h1
      exact ⟨j, F, hF0, hFs, Or.inl ⟨hl, hf⟩⟩
  · intro w _
    rw [hfaults]
    change NoFaults (fun i t => (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E))
      w.hidden (bampas.reports w)
    intro i
    exact reports_reliable
      (γ := fun i t => (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E)) (fun _ _ => rfl) i
  · rw [hsp]
    intro h
    cases h

/-- **Both robots reach the target within the ratio**, normalised by the slow speed. -/
theorem bampas_reaches (P : Parts) (hline : P.domain = Family.Domain.Line.meaning)
    (hsp : P.speeds = Model.Speeds.Distinct.meaning) {w : SearchInstance} (hw : WellFormed P w)
    (i : Fin 2) :
    ∃ t, 0 ≤ t ∧ t ≤ ratioOf (w.speeds 1) / min (w.speeds 0) (w.speeds 1) *
        dist w.start w.hidden ∧
      (!₂[pos (w.speeds 1) (w.hidden 0) i t, 0] : E) = w.hidden := by
  obtain ⟨h0, hv0, hv1⟩ := speeds_of hline hsp hw
  obtain ⟨hx, hdist, hpt, -⟩ := line_facts hline hw
  obtain ⟨ha0, ha, -⟩ := aOf_facts hv0
  rw [h0, ratio_div hv0 hv1, hdist]
  have hF0 := F_nonneg ha0 ha hx
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
  · refine ⟨Fx (aOf (w.speeds 1)) (w.hidden 0), hF0,
      ((F_le_M ha0 ha hx).trans (M_le_arrive ha0)).trans (arrive_le ha0 ha hx), ?_⟩
    change (!₂[posR _ _ _, 0] : E) = _
    rw [posR_found ha0 ha hx, hpt]
  · refine ⟨arrive (aOf (w.speeds 1)) (w.hidden 0),
      hF0.trans ((F_le_M ha0 ha hx).trans (M_le_arrive ha0)), arrive_le ha0 ha hx, ?_⟩
    change (!₂[posr _ _ _, 0] : E) = _
    rw [posr_arrive ha0, hpt]

end MobilityMatters.Survey.LinearSearch.TwoSpeedsBampas
