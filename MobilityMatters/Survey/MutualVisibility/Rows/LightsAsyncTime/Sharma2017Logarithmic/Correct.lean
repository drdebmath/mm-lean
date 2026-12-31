module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2017Logarithmic.Protocol

@[expose] public section

/-!
# Our 15-colour ASYNC program is correct: no collision, mutual visibility after fifteen epochs

Hub task #1733.  This file proves every open statement of `Protocol.lean` about the program `prog`
(our own program, not the printed one of [Sharma2017Logarithmic]; see `Protocol.lean`).

All proofs use invariants of a single state `St` (position, light, destination, next light), so
that a stale *Look* is part of the state and no history is needed.

* **Line phase** (`LCore`), for starts on one line.  Robot `i` keeps its place `f i` on the line and
  has a height over it.  Only the at most two robots next to an end leave the line (`two_mov`).
  While one of them has a move to make, every robot sees a robot of level at most one
  (`LCore.sees_low`), so nobody passes the second level.  The two robots can hide from each other
  behind a third one if they leave on different sides; the end next to the slower one then keeps
  the level low.
* **Corner phase** (`MInv`), from a quiet configuration `c₀` on.  Every displacement is at most a
  three hundredth of the clearance in `c₀` (`Bd`).  So every triple of `c₀` that is not on one line
  keeps its orientation (`tri_sign`), a robot between two others was between them in `c₀`
  (`between_back`), and a moved corner sees every robot that is not a corner (`moved_sees`).
  This gives the certificate (`MInv.cert`).
* **Final phase** (`FInv`), from the first decision for `C4` on.  The corners stand in convex
  position (`corners_convex`), no move crosses a line of sight from a waiting robot to an anchor,
  and every move is at most a third of any distance.

| source | Lean name | status |
|---|---|---|
| `SafeStmt`: no two robots share a point | `safe` | PROVED |
| `ClassStmt` (I1) | `classStmt` | PROVED |
| `SplitStmt` (I2) | `split` | PROVED |
| `OrientStmt` (I3) | `orient` | PROVED |
| `CertStmt` (I4) | `certStmt` | PROVED |
| `SightStmt`, `TargetStmt` (I5) | `sight`, `target` | PROVED |
| `SettleStmt`, with 15 epochs (4 for the line, 11 after it) | `settle` | PROVED |
| `ProgressStmt` | `progress` | PROVED |
| the printed 25-colour algorithm of [Sharma2017Logarithmic] | none | NOT STATED |

The number of epochs comes from counting the levels of the program (`settle_past`, `line_ends`).
The program is not computable (its targets are chosen with the axiom of choice, `generic`), and it
sets no light that depends on the number of robots.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Correct

open MobilityMatters MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo
open Protocol

/-! ## Geometry: small displacements from a planar configuration -/

section Geometry
variable {k : ℕ} {c₀ c : Config k}

/-- `q` is a **small displacement** of robot `i` from the configuration `c₀`: a three hundredth of
the clearance that all triples of `c₀` leave to `i`. -/
def Bd (c₀ : Config k) (i : Fin k) (q : P) : Prop :=
  ∀ j m, cross (c₀ j - c₀ i) (c₀ m - c₀ i) ≠ 0 →
    300 * (‖q - c₀ i‖ * ‖c₀ j - c₀ i‖) ≤ |cross (c₀ j - c₀ i) (c₀ m - c₀ i)|

/-- `q` is off every line through `i` and a robot of `c₀` that is not a corner. -/
def Off (c₀ : Config k) (i : Fin k) (q : P) : Prop :=
  ∀ j, j ≠ i → ¬ ExtIn c₀ j → cross (q - c₀ i) (c₀ j - c₀ i) ≠ 0

theorem bd_self (i : Fin k) : Bd c₀ i (c₀ i) := by
  intro j m _
  rw [sub_self, norm_zero, zero_mul, mul_zero]
  exact abs_nonneg _

/-- A small displacement stays small on the way. -/
theorem bd_segment {i : Fin k} {x y q : P} (hx : Bd c₀ i x) (hy : Bd c₀ i y)
    (hq : q ∈ segment ℝ x y) : Bd c₀ i q := by
  intro j m h
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  have h1 := hx j m h
  have h2 := hy j m h
  have e : a • x + b • y - c₀ i = a • (x - c₀ i) + b • (y - c₀ i) := by
    have : c₀ i = (a + b) • c₀ i := by rw [hab, one_smul]
    nth_rewrite 1 [this]
    module
  have h3 : ‖a • x + b • y - c₀ i‖ ≤ a * ‖x - c₀ i‖ + b * ‖y - c₀ i‖ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (c₀ j - c₀ i))
  set N := |cross (c₀ j - c₀ i) (c₀ m - c₀ i)|
  have h5 := mul_le_mul_of_nonneg_left h1 ha
  have h6 := mul_le_mul_of_nonneg_left h2 hb
  have h7 : a * N + b * N = N := by rw [← add_mul, hab, one_mul]
  linarith

/-- **Every triple of robots nearly keeps its area.** -/
theorem tri (hB : ∀ i, Bd c₀ i (c i)) (i j m : Fin k)
    (h : cross (c₀ i - c₀ m) (c₀ j - c₀ m) ≠ 0) :
    |cross (c i - c m) (c j - c m) - cross (c₀ i - c₀ m) (c₀ j - c₀ m)| ≤
      |cross (c₀ i - c₀ m) (c₀ j - c₀ m)| / 30 := by
  set u := c₀ i - c₀ m with hu
  set v := c₀ j - c₀ m with hv
  set N := |cross u v| with hN
  set x := c i - c₀ i with hx
  set y := c j - c₀ j with hy
  set z := c m - c₀ m with hz
  have e1 : cross (c₀ m - c₀ i) (c₀ j - c₀ i) = -cross u v := by
    simp only [hu, hv, cross, PiLp.sub_apply]; ring
  have e2 : cross (c₀ j - c₀ i) (c₀ m - c₀ i) = cross u v := by
    simp only [hu, hv, cross, PiLp.sub_apply]; ring
  have e3 : cross (c₀ m - c₀ j) (c₀ i - c₀ j) = cross u v := by
    simp only [hu, hv, cross, PiLp.sub_apply]; ring
  have e4 : cross (c₀ i - c₀ j) (c₀ m - c₀ j) = -cross u v := by
    simp only [hu, hv, cross, PiLp.sub_apply]; ring
  have e5 : cross v u = -cross u v := by simp only [cross]; ring
  have a1 := hB i m j (by rw [e1]; exact neg_ne_zero.2 h)
  have a2 := hB i j m (by rw [e2]; exact h)
  have a3 := hB j m i (by rw [e3]; exact h)
  have a4 := hB j i m (by rw [e4]; exact neg_ne_zero.2 h)
  have a5 := hB m i j h
  have a6 := hB m j i (by rw [← hu, ← hv, e5]; exact neg_ne_zero.2 h)
  rw [e1, abs_neg, ← hx, norm_sub_rev (c₀ m), ← hu, ← hN] at a1
  rw [e2, ← hx, ← hN] at a2
  rw [e3, ← hy, norm_sub_rev (c₀ m), ← hv, ← hN] at a3
  rw [e4, abs_neg, ← hy, norm_sub_rev (c₀ i), ← hN] at a4
  rw [← hu, ← hv, ← hz, ← hN] at a5
  rw [← hu, ← hv, e5, abs_neg, ← hz, ← hN] at a6
  have hw1 : ‖u‖ ≤ ‖v‖ + ‖c₀ j - c₀ i‖ := by
    have : u = v - (c₀ j - c₀ i) := by rw [hu, hv]; abel
    rw [this]; exact norm_sub_le _ _
  have hw2 : ‖v‖ ≤ ‖u‖ + ‖c₀ j - c₀ i‖ := by
    have : v = u + (c₀ j - c₀ i) := by rw [hu, hv]; abel
    nth_rewrite 1 [this]; exact norm_add_le _ _
  have hNle : N ≤ ‖u‖ * ‖v‖ := abs_cross_le u v
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (ne_zero_of_cross_right h)
  have b1 : 300 * ‖y‖ ≤ ‖u‖ := le_of_mul_le_mul_right (by linarith) hv0
  have b2 : 300 * ‖z‖ ≤ ‖u‖ := le_of_mul_le_mul_right (by linarith) hv0
  have nx := norm_nonneg x
  have ny := norm_nonneg y
  have nz := norm_nonneg z
  have c1 := (abs_cross_le x v).trans (mul_le_mul_of_nonneg_left hw2 nx)
  have c2 := (abs_cross_le z v)
  have c3 := (abs_cross_le u y).trans (mul_le_mul_of_nonneg_right hw1 ny)
  have c4 := (abs_cross_le u z)
  have c5 := (abs_cross_le x y).trans
    (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖u‖ by linarith) nx)
  have c6 := (abs_cross_le x z).trans
    (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ ‖u‖ by linarith) nx)
  have c7 := (abs_cross_le z y).trans
    (mul_le_mul_of_nonneg_left (show ‖y‖ ≤ ‖u‖ by linarith) nz)
  have e : cross (c i - c m) (c j - c m) - cross u v =
      cross x v - cross z v + cross u y - cross u z + cross x y - cross x z - cross z y := by
    simp only [hu, hv, hx, hy, hz, cross, PiLp.sub_apply]; ring
  rw [e, abs_le]
  have d1 := abs_le.1 c1
  have d2 := abs_le.1 c2
  have d3 := abs_le.1 c3
  have d4 := abs_le.1 c4
  have d5 := abs_le.1 c5
  have d6 := abs_le.1 c6
  have d7 := abs_le.1 c7
  rw [mul_add] at d1
  rw [add_mul] at d3
  constructor <;>
    linarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2, d5.1, d5.2, d6.1, d6.2, d7.1, d7.2,
      mul_comm ‖y‖ ‖v‖, mul_comm ‖y‖ ‖c₀ j - c₀ i‖, mul_comm ‖z‖ ‖u‖]

theorem tri_sign (hB : ∀ i, Bd c₀ i (c i)) (i j m : Fin k)
    (h : cross (c₀ i - c₀ m) (c₀ j - c₀ m) ≠ 0) :
    0 < cross (c₀ i - c₀ m) (c₀ j - c₀ m) * cross (c i - c m) (c j - c m) := by
  have h1 := abs_le.1 (tri hB i j m h)
  rcases lt_or_gt_of_ne h with h2 | h2
  · rw [abs_of_neg h2] at h1
    exact mul_pos_of_neg_of_neg h2 (by linarith [h1.2])
  · rw [abs_of_pos h2] at h1
    exact mul_pos h2 (by linarith [h1.1])

theorem tri_ne (hB : ∀ i, Bd c₀ i (c i)) (i j m : Fin k)
    (h : cross (c₀ i - c₀ m) (c₀ j - c₀ m) ≠ 0) : cross (c i - c m) (c j - c m) ≠ 0 :=
  right_ne_zero_of_mul (tri_sign hB i j m h).ne'

/-- Two robots of a planar configuration are off a line with some third one. -/
theorem third (hc : Function.Injective c₀) (hP : PlanarC c₀) {i j : Fin k} (hij : j ≠ i) :
    ∃ m, cross (c₀ j - c₀ i) (c₀ m - c₀ i) ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨x, y, z, h⟩ := hP
  have hu : c₀ j - c₀ i ≠ 0 := sub_ne_zero.2 (hc.ne hij)
  obtain ⟨a, ha⟩ := parallel_of_cross hu (hn x)
  obtain ⟨b, hb⟩ := parallel_of_cross hu (hn y)
  obtain ⟨d, hd⟩ := parallel_of_cross hu (hn z)
  apply h
  have e1 : c₀ x - c₀ z = (a - d) • (c₀ j - c₀ i) := by
    rw [sub_smul, ← ha, ← hd]; abel
  have e2 : c₀ y - c₀ z = (b - d) • (c₀ j - c₀ i) := by
    rw [sub_smul, ← hb, ← hd]; abel
  rw [e1, e2, cross_smul]
  simp only [cross]
  ring

/-- A small displacement is small against every distance. -/
theorem bd_dist (hc : Function.Injective c₀) (hP : PlanarC c₀) {i j : Fin k} (hij : j ≠ i) {q : P}
    (h : Bd c₀ i q) : 300 * ‖q - c₀ i‖ ≤ ‖c₀ j - c₀ i‖ := by
  obtain ⟨m, hm⟩ := third hc hP hij
  have e : cross (c₀ m - c₀ i) (c₀ j - c₀ i) = -cross (c₀ j - c₀ i) (c₀ m - c₀ i) := by
    simp only [cross]; ring
  have h1 := h m j (by rw [e]; exact neg_ne_zero.2 hm)
  have h2 := abs_cross_le (c₀ m - c₀ i) (c₀ j - c₀ i)
  have h3 : 0 < ‖c₀ m - c₀ i‖ := norm_pos_iff.2 (ne_zero_of_cross_right hm)
  refine le_of_mul_le_mul_right ?_ h3
  linarith [mul_comm ‖c₀ m - c₀ i‖ ‖c₀ j - c₀ i‖]

theorem bd_inj (hc : Function.Injective c₀) (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i)) :
    Function.Injective c := by
  intro i j h
  by_contra hij
  have h1 := bd_dist hc hP (Ne.symm hij) (hB i)
  have h2 := bd_dist hc hP hij (hB j)
  have h3 : 0 < ‖c₀ j - c₀ i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hc.ne (Ne.symm hij)))
  have h4 : c₀ j - c₀ i = (c i - c₀ i) - (c j - c₀ j) := by rw [h]; abel
  have h5 := norm_sub_le (c i - c₀ i) (c j - c₀ j)
  rw [← h4] at h5
  rw [norm_sub_rev (c₀ i)] at h2
  linarith

theorem bd_planar (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i)) : PlanarC c := by
  obtain ⟨i, j, m, h⟩ := hP
  exact ⟨i, j, m, tri_ne hB i j m h⟩

theorem not_ext {c : Config k} {x i j : Fin k} (hi : x ≠ i) (hj : x ≠ j)
    (h : c x ∈ openSegment ℝ (c i) (c j)) : ¬ ExtIn c x := fun hx =>
  hx (segment_subset_convexHull (s := c '' {j | j ≠ x}) ⟨i, hi.symm, rfl⟩ ⟨j, hj.symm, rfl⟩
    (openSegment_subset_segment ℝ _ _ h))

theorem sees_symm {c : Config k} {i j : Fin k} (h : SeesOpaque c i j) : SeesOpaque c j i := by
  intro l h1 h2
  rw [openSegment_symm]
  exact h l h2 h1

/-- **A robot between two others was between them before**: small displacements hide nobody. -/
theorem between_back (hc : Function.Injective c₀) (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i))
    {i j x : Fin k} (hxj : x ≠ j) (hxi : x ≠ i) (hij : i ≠ j)
    (h : c x ∈ openSegment ℝ (c j) (c i)) : c₀ x ∈ openSegment ℝ (c₀ j) (c₀ i) := by
  have h0 : cross (c₀ j - c₀ x) (c₀ i - c₀ x) = 0 := by
    by_contra hn
    exact tri_ne hB j i x hn (cross_openSegment h)
  obtain ⟨s, hs0, hs1, hs⟩ := Shared.openSegment_sub_common h
  set w := c₀ i - c₀ j with hw
  have hw0 : w ≠ 0 := sub_ne_zero.2 (hc.ne hij)
  have h1 : cross w (c₀ x - c₀ j) = 0 := by
    rw [← h0, hw]; simp only [cross, PiLp.sub_apply]; ring
  obtain ⟨a, ha⟩ := parallel_of_cross hw0 h1
  have hW : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have dx1 := bd_dist hc hP hxj.symm (hB x)
  have dx2 := bd_dist hc hP hxi.symm (hB x)
  have dj1 := bd_dist hc hP hxj (hB j)
  have dj2 := bd_dist hc hP hij (hB j)
  have di1 := bd_dist hc hP hij.symm (hB i)
  have di2 := bd_dist hc hP hxi (hB i)
  have ei : c₀ x - c₀ i = (a - 1) • w := by rw [sub_smul, ← ha, one_smul, hw]; abel
  rw [norm_sub_rev (c₀ j), ha, norm_smul, Real.norm_eq_abs] at dx1
  rw [norm_sub_rev (c₀ i), ei, norm_smul, Real.norm_eq_abs] at dx2
  rw [ha, norm_smul, Real.norm_eq_abs] at dj1
  rw [norm_sub_rev (c₀ j), ← hw] at di1
  rw [ei, norm_smul, Real.norm_eq_abs] at di2
  rw [← hw] at dj2
  have key : (a - s) • w = -(c x - c₀ x) + (1 - s) • (c j - c₀ j) + s • (c i - c₀ i) := by
    have : c x - c₀ x = (c x - c j) + (c j - c₀ j) - (c₀ x - c₀ j) := by abel
    rw [this, hs, ha, hw]
    module
  have kn : |a - s| * ‖w‖ ≤ ‖c x - c₀ x‖ + (1 - s) * ‖c j - c₀ j‖ + s * ‖c i - c₀ i‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_neg]
    · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    · rw [norm_smul, Real.norm_of_nonneg hs0.le]
  have nj := norm_nonneg (c j - c₀ j)
  have ni := norm_nonneg (c i - c₀ i)
  have ha0 : 0 < a := by
    by_contra hn
    have hn := not_lt.1 hn
    rw [abs_of_nonpos hn] at dx1 dj1
    rw [abs_of_nonpos (by linarith)] at kn
    have m1 := mul_le_mul_of_nonneg_left dj1 (show 0 ≤ 1 - s by linarith)
    have m2 := mul_le_mul_of_nonneg_left di1 hs0.le
    have m3 : 0 < s * ‖w‖ := mul_pos hs0 hW
    have m4 : 0 ≤ -a * ‖w‖ := mul_nonneg (by linarith) hW.le
    have m5 : (1 - s) * (-a * ‖w‖) ≤ -a * ‖w‖ := by nlinarith
    nlinarith
  have ha1 : a < 1 := by
    by_contra hn
    have hn := not_lt.1 hn
    have hne : a ≠ 1 := fun h => hxi (hc (sub_eq_zero.1 (by rw [ei, h, sub_self, zero_smul])))
    have h1a : 0 < a - 1 := by
      rcases lt_or_eq_of_le hn with h | h
      · linarith
      · exact absurd h.symm hne
    rw [abs_of_pos h1a] at dx2 di2
    rw [abs_of_pos (by linarith)] at kn
    have m1 := mul_le_mul_of_nonneg_left dj2 (show 0 ≤ 1 - s by linarith)
    have m2 := mul_le_mul_of_nonneg_left di2 hs0.le
    have m4 : 0 < (a - 1) * ‖w‖ := mul_pos h1a hW
    have m5 : s * ((a - 1) * ‖w‖) ≤ (a - 1) * ‖w‖ := by nlinarith
    have m6 : 0 < (1 - s) * ‖w‖ := mul_pos (by linarith) hW
    nlinarith
  refine ⟨1 - a, a, by linarith, ha0, by ring, ?_⟩
  have : c₀ x = c₀ j + a • w := by rw [← ha]; abel
  rw [this, hw]
  module

theorem sees_mono (hc : Function.Injective c₀) (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i))
    {i j : Fin k} (hij : i ≠ j) (h : SeesOpaque c₀ i j) : SeesOpaque c i j := fun x hi hj hx =>
  h x hi hj (between_back hc hP hB hi hj hij.symm hx)

/-- **A corner that has moved off its old lines sees every robot that is not a corner.** -/
theorem moved_sees (hc : Function.Injective c₀) (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i))
    (hN : ∀ j, ¬ ExtIn c₀ j → c j = c₀ j) {i j : Fin k} (hj : ¬ ExtIn c₀ j) (hij : j ≠ i)
    (hO : Off c₀ i (c i)) : SeesOpaque c i j := by
  intro x hxi hxj hx
  have h1 := between_back hc hP hB hxi hxj hij hx
  have h2 := not_ext hxi hxj h1
  obtain ⟨s, hs0, hs1, hs⟩ := Shared.openSegment_sub_common hx
  obtain ⟨a, -, -, ha⟩ := Shared.openSegment_sub_common h1
  rw [hN x h2, hN j hj] at hs
  apply hO j hij hj
  have e : (1 - s) • (c i - c₀ i) = (a - s) • (c₀ j - c₀ i) := by
    have h3 : c₀ x = a • (c₀ j - c₀ i) + c₀ i := by rw [← ha]; abel
    have h4 : c₀ x = s • (c₀ j - c i) + c i := by rw [← hs]; abel
    have h5 : s • (c₀ j - c i) + c i - (a • (c₀ j - c₀ i) + c₀ i) = 0 := by rw [← h3, ← h4, sub_self]
    rw [← sub_eq_zero, ← h5]
    module
  have h6 : (1 - s) * cross (c i - c₀ i) (c₀ j - c₀ i) = 0 := by
    have := cross_smul (1 - s) 1 (c i - c₀ i) (c₀ j - c₀ i)
    rw [e, one_smul, mul_one] at this
    rw [← this]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]
    ring
  exact (mul_eq_zero.1 h6).resolve_left (by linarith)

/-- If two robots do not see each other, the second one sees a robot between them. -/
theorem last_before (hc : Function.Injective c) {i j : Fin k} (hij : i ≠ j)
    (h : ¬ SeesOpaque c i j) :
    ∃ b, b ≠ i ∧ b ≠ j ∧ c b ∈ openSegment ℝ (c i) (c j) ∧ SeesOpaque c j b := by
  obtain ⟨b, hb, hs, μ, h1, h2, h3⟩ := Shared.seen_first_common k c hc j i hij
  have hbi : b ≠ i := by
    rintro rfl
    exact h (sees_symm hs)
  have hμ : μ < 1 := by
    refine lt_of_le_of_ne h2 fun h4 => hbi (hc ?_)
    rw [h4, one_smul] at h3
    exact sub_left_injective h3
  refine ⟨b, hbi, hb, ⟨μ, 1 - μ, h1, by linarith, by ring, ?_⟩, hs⟩
  have : c b = c j + μ • (c i - c j) := by rw [← h3]; abel
  rw [this]
  module

/-- **Two robots that do not see each other both see a third one.** -/
theorem diam_two (hc : Function.Injective c) (hP : PlanarC c) {i j : Fin k} (hij : j ≠ i) :
    ∃ w, w ≠ i ∧ w ≠ j ∧ SeesOpaque c i w ∧ SeesOpaque c j w := by
  classical
  set D : Fin k → ℝ := fun w => cross (c j - c i) (c w - c i) with hD
  obtain ⟨m, hm⟩ := third hc hP hij
  obtain ⟨w, hw, hmin⟩ := (Finset.univ.filter fun w => D w ≠ 0).exists_min_image (fun w => |D w|)
    ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩⟩
  have hw0 : D w ≠ 0 := (Finset.mem_filter.1 hw).2
  have hi : D i = 0 := by simp [hD, cross]
  have hj : D j = 0 := by simp only [hD, cross]; ring
  have key : ∀ a, D a = 0 → SeesOpaque c a w := by
    intro a ha x _ _ hx
    obtain ⟨t, h0, h1, h2⟩ := Shared.openSegment_sub_common hx
    have e : D x = t * D w := by
      have e1 : c x = c a + t • (c w - c a) := by rw [← h2]; abel
      have e2 : D x = D a + t * (D w - D a) := by
        simp only [hD, e1, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [e2, ha]; ring
    have h3 := hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [e]; exact mul_ne_zero h0.ne' hw0⟩)
    simp only [e, abs_mul, abs_of_pos h0] at h3
    have := abs_pos.2 hw0
    nlinarith
  exact ⟨w, fun h => hw0 (h ▸ hi), fun h => hw0 (h ▸ hj), key i hi, key j hj⟩

/-- A robot is a corner of its view exactly if it is a corner of the configuration. -/
theorem corner_iff (hc : Function.Injective c) (l : Fin k → Fin 5) (i : Fin k) :
    IsCorner (c i) (pts (gview c l i)) ↔ ExtIn c i := by
  constructor
  · intro h hin
    obtain ⟨n0, n1, hn⟩ := sep_of_corner (Finset.finite_toSet _) h
    have hconv : Convex ℝ {z : P | 0 < n0 * (z - c i) 0 + n1 * (z - c i) 1} := by
      intro a ha b hb s t hs ht hst
      simp only [Set.mem_ofPred_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at ha hb ⊢
      have e : n0 * (s * a 0 + t * b 0 - c i 0) + n1 * (s * a 1 + t * b 1 - c i 1) =
          s * (n0 * (a 0 - c i 0) + n1 * (a 1 - c i 1)) +
            t * (n0 * (b 0 - c i 0) + n1 * (b 1 - c i 1)) := by
        linear_combination (n0 * c i 0 + n1 * c i 1) * hst
      rw [e]
      rcases hs.eq_or_lt with h0 | h0
      · have : t = 1 := by linarith
        rw [← h0, this]; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 ha) (mul_nonneg ht hb.le)
    have := convexHull_min (s := c '' {j | j ≠ i}) (t := {z : P | 0 < n0 * (z - c i) 0 +
      n1 * (z - c i) 1}) ?_ hconv hin
    · simp at this
    · rintro _ ⟨j, hj, rfl⟩
      obtain ⟨a, ha, hai, r, hr, e⟩ := seen_scaled (l := l) hc (show j ≠ i from hj)
      have h1 := hn a (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hai, ha⟩))
      show 0 < n0 * (c j - c i) 0 + n1 * (c j - c i) 1
      rw [e]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have : 0 < r * (n0 * (a - c i) 0 + n1 * (a - c i) 1) := mul_pos (by linarith) h1
      linarith
  · intro h hin
    refine h (convexHull_mono ?_ hin)
    intro y hy
    rw [Finset.mem_coe, Finset.mem_erase] at hy
    obtain ⟨j, -, rfl⟩ := mem_pts_gview.1 hy.2
    exact ⟨j, fun h => hy.1 (by rw [h]), rfl⟩

/-- A clearance bounds the area of every triple at the robot, hidden robots included. -/
theorem small_all (hc : Function.Injective c) {l : Fin k → Fin 5} {i : Fin k} {t : ℝ}
    (ht : Small (c i) (pts (gview c l i)) t) {j m : Fin k}
    (h : cross (c j - c i) (c m - c i) ≠ 0) :
    4 * t * ‖c j - c i‖ ≤ |cross (c j - c i) (c m - c i)| := by
  have hj : j ≠ i := by rintro rfl; simp [cross] at h
  have hm : m ≠ i := by rintro rfl; simp [cross] at h
  obtain ⟨a, ha, -, r, hr, ea⟩ := seen_scaled (l := l) hc hj
  obtain ⟨b, hb, -, q, hq, eb⟩ := seen_scaled (l := l) hc hm
  rw [ea, eb, cross_smul] at h ⊢
  have h1 := ht.2 a ha b hb (right_ne_zero_of_mul h)
  have h2 : 4 * t * ‖a - c i‖ ≤ |cross (a - c i) (b - c i)| :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht.1])).trans h1
  rw [norm_smul, Real.norm_of_nonneg (by linarith), abs_mul, abs_mul,
    abs_of_nonneg (show 0 ≤ r by linarith), abs_of_nonneg (show 0 ≤ q by linarith)]
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ r by linarith)
  have h4 : 0 ≤ r * |cross (a - c i) (b - c i)| := mul_nonneg (by linarith) (abs_nonneg _)
  have h5 := mul_le_mul_of_nonneg_left hq h4
  linarith

/-- **The move of a corner is a small displacement.** -/
theorem nudge_bd (hc : Function.Injective c₀) (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i))
    {l : Fin k → Fin 5} {i : Fin k} (hi : c i = c₀ i) {y : P}
    (h : Nudge (c i) (pts (gview c l i)) y) : Bd c₀ i y := by
  obtain ⟨-, t, ht, hy⟩ := h
  intro j m h0
  have hc' := bd_inj hc hP hB
  have hji : j ≠ i := by rintro rfl; simp [cross] at h0
  have h1 := tri hB j m i h0
  have h2 := small_all hc' ht (tri_ne hB j m i h0)
  have h3 := bd_dist hc hP hji.symm (hB j)
  rw [norm_sub_rev (c₀ i)] at h3
  have h4 : ‖c₀ j - c₀ i‖ ≤ ‖c j - c i‖ + ‖c j - c₀ j‖ := by
    have : c₀ j - c₀ i = (c j - c i) - (c j - c₀ j) := by rw [hi]; abel
    rw [this]; exact norm_sub_le _ _
  have h5 := abs_sub_abs_le_abs_sub (cross (c j - c i) (c m - c i))
    (cross (c₀ j - c₀ i) (c₀ m - c₀ i))
  rw [hi] at hy
  have n1 := norm_nonneg (y - c₀ i)
  have n2 := norm_nonneg (c j - c i)
  have h6 := mul_le_mul_of_nonneg_right hy.le n2
  have h7 : 299 * ‖c₀ j - c₀ i‖ ≤ 300 * ‖c j - c i‖ := by linarith
  have h8 := mul_le_mul_of_nonneg_left h7 n1
  have h9 := mul_nonneg n1 (norm_nonneg (c₀ j - c₀ i))
  linarith

theorem nudge_off {l : Fin k → Fin 5} (hc : Function.Injective c)
    (hN : ∀ j, ¬ ExtIn c₀ j → c j = c₀ j) {i : Fin k} (hi : c i = c₀ i) {y : P}
    (h : OffLines (c i) (pts (gview c l i)) y) : Off c₀ i y := by
  intro j hji hj
  obtain ⟨a, ha, hai, r, hr, e⟩ := seen_scaled (l := l) hc hji
  rw [← hi, ← hN j hj, e]
  have := cross_smul 1 r (y - c i) (a - c i)
  rw [one_smul, one_mul] at this
  rw [this]
  exact mul_ne_zero (by linarith) (h a ha hai)

/-- **The corners stay in convex position.** -/
theorem corners_convex (hc : Function.Injective c₀) (hP : PlanarC c₀) (hB : ∀ i, Bd c₀ i (c i))
    {A : Finset P} (hA : ∀ x, x ∈ A ↔ ∃ i, ExtIn c₀ i ∧ c i = x) : ConvexPos A := by
  classical
  have hc' := bd_inj hc hP hB
  have eA : A = (Finset.univ.filter fun i => ExtIn c₀ i).image c := by
    ext x; rw [hA]; simp
  have h3 := threeCorners k c₀ hc hP
  refine ⟨?_, ?_⟩
  · rw [eA, Finset.card_image_of_injective _ hc']
    convert h3
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (hA x).1 hx
    obtain ⟨n0, n1, hn⟩ := sep_of_corner (Set.toFinite _) hi
    set S := Finset.univ.filter fun j => ExtIn c₀ j ∧ j ≠ i with hS
    set f : Fin k → ℝ := fun j => n0 * (c₀ j - c₀ i) 0 + n1 * (c₀ j - c₀ i) 1 with hf
    set g : Fin k → ℝ := fun j => n0 * (c₀ j - c₀ i) 1 - n1 * (c₀ j - c₀ i) 0 with hg
    have hfp : ∀ j, j ≠ i → 0 < f j := fun j hj => hn _ ⟨j, hj, rfl⟩
    by_cases hSe : S.Nonempty
    swap
    · intro hin
      have : (A.erase (c i) : Finset P) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hy
        obtain ⟨j, hj, rfl⟩ := (hA y).1 h2
        exact hSe ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, fun h => h1 (by rw [h])⟩⟩
      rw [this] at hin
      simp at hin
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun j => g j / f j) hSe
    obtain ⟨-, haE, hai⟩ := Finset.mem_filter.1 ha
    have hnn : 0 < n0 * n0 + n1 * n1 := by
      by_contra hneg
      have h0 : n0 = 0 := by nlinarith [mul_self_nonneg n0, mul_self_nonneg n1]
      have h1 : n1 = 0 := by nlinarith [mul_self_nonneg n0, mul_self_nonneg n1]
      have := hfp a hai
      simp only [hf, h0, h1] at this
      linarith
    have pos : ∀ v, ExtIn c₀ v → v ≠ i → v ≠ a →
        0 < cross (c₀ a - c₀ i) (c₀ v - c₀ i) := by
      intro v hv hvi hva
      have h1 := hmin v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hvi⟩)
      rw [div_le_div_iff₀ (hfp a hai) (hfp v hvi)] at h1
      have e : (n0 * n0 + n1 * n1) * cross (c₀ a - c₀ i) (c₀ v - c₀ i) =
          g v * f a - g a * f v := by simp only [hf, hg, cross]; ring
      have h2 : 0 ≤ cross (c₀ a - c₀ i) (c₀ v - c₀ i) := by
        by_contra hneg
        have := mul_neg_of_pos_of_neg hnn (not_le.1 hneg)
        linarith
      refine lt_of_le_of_ne h2 fun h0 => ?_
      obtain ⟨r, hr⟩ := parallel_of_cross (sub_ne_zero.2 (hc.ne hai)) h0.symm
      have hfr : f v = r * f a := by
        simp only [hf, hr, PiLp.smul_apply, smul_eq_mul]; ring
      have hr0 : 0 < r := by
        by_contra hneg
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (hfp a hai).le
        linarith [hfp v hvi]
      have ev : c₀ v = c₀ i + r • (c₀ a - c₀ i) := by rw [← hr]; abel
      rcases lt_trichotomy r 1 with h | h | h
      · refine not_ext (c := c₀) hvi hva ⟨1 - r, r, by linarith, hr0, by ring, ?_⟩ hv
        rw [ev]; module
      · exact hva (hc (by rw [ev, h, one_smul]; abel))
      · refine not_ext (c := c₀) hai (Ne.symm hva) ⟨1 - r⁻¹, r⁻¹, ?_, inv_pos.2 hr0, by ring, ?_⟩ haE
        · linarith [inv_lt_one_of_one_lt₀ h]
        · rw [ev, smul_add, smul_smul, inv_mul_cancel₀ hr0.ne']; module
    have pos' : ∀ v, ExtIn c₀ v → v ≠ i → v ≠ a → 0 < cross (c a - c i) (c v - c i) :=
      fun v hv hvi hva => (mul_pos_iff_of_pos_left (pos v hv hvi hva)).1
        (tri_sign hB a v i (pos v hv hvi hva).ne')
    intro hin
    set T : Set P := {z | 0 < cross (c a - c i) (z - c i) ∨ z = c a} with hT
    have hconv : Convex ℝ T := by
      intro z hz w hw s t hs ht hst
      have e : cross (c a - c i) (s • z + t • w - c i) =
          s * cross (c a - c i) (z - c i) + t * cross (c a - c i) (w - c i) := by
        simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination ((c a 0 - c i 0) * c i 1 - (c a 1 - c i 1) * c i 0) * hst
      have ea : cross (c a - c i) (c a - c i) = 0 := by simp only [cross]; ring
      rcases hs.eq_or_lt with h0 | h0
      · have h1 : t = 1 := by linarith
        rw [← h0, h1, zero_smul, one_smul, zero_add]; exact hw
      rcases ht.eq_or_lt with h1 | h1
      · have h2 : s = 1 := by linarith
        rw [← h1, h2, zero_smul, one_smul, add_zero]; exact hz
      rcases hz with hz | hz <;> rcases hw with hw | hw
      · left; rw [e]; exact add_pos (mul_pos h0 hz) (mul_pos h1 hw)
      · left; rw [e, hw, ea, mul_zero, add_zero]; exact mul_pos h0 hz
      · left; rw [e, hz, ea, mul_zero, zero_add]; exact mul_pos h1 hw
      · right; rw [hz, hw, ← add_smul, hst, one_smul]
    have hsub : ((A.erase (c i) : Finset P) : Set P) ⊆ T := by
      intro y hy
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
      obtain ⟨j, hj, rfl⟩ := (hA y).1 h2
      by_cases hja : j = a
      · right; rw [hja]
      · left; exact pos' j hj (fun h => h1 (by rw [h])) hja
    rcases convexHull_min hsub hconv hin with h | h
    · rw [sub_self] at h
      simp [cross] at h
    · exact hai (hc' h).symm

end Geometry

/-! ## States: position, light, destination and next light -/

/-- The state of a run as the invariants read it. -/
structure St (k : ℕ) where
  /-- the positions -/
  pos : Fin k → P
  /-- the lights -/
  lt : Fin k → Fin 15
  /-- the destinations (the own place of a robot that is idle) -/
  dst : Fin k → P
  /-- the lights after the pending *Compute* (the present light if none is pending) -/
  nl : Fin k → Fin 15

/-- The light of robot `i` after its pending *Compute*. -/
def nlt {k : ℕ} (g : GS k) (i : Fin k) : Fin 15 :=
  match g.ph i with
  | .decided out => out.1
  | _ => g.lt i

/-- The state read from an abstract run. -/
def ab {k : ℕ} (g : GS k) : St k := ⟨g.pos, g.lt, dest g, nlt g⟩

/-- The events, on states. -/
inductive AStep (τ : Targets) {k : ℕ} (S : St k) : St k → Prop
  /-- nothing changes -/
  | stay : AStep τ S S
  /-- a *Look* -/
  | look (i : Fin k) (out : Fin 15 × P) (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i)
      (ha : Allowed τ (S.pos i) (S.lt i) (view S.pos S.lt i) out) :
      AStep τ S ⟨S.pos, S.lt, Function.update S.dst i out.2, Function.update S.nl i out.1⟩
  /-- a *Compute* -/
  | comp (i : Fin k) : AStep τ S ⟨S.pos, Function.update S.lt i (S.nl i), S.dst, S.nl⟩
  /-- a part of a move, or its end -/
  | move (i : Fin k) (q : P) (h1 : S.nl i = S.lt i) (hq : q ∈ segment ℝ (S.pos i) (S.dst i)) :
      AStep τ S ⟨Function.update S.pos i q, S.lt, S.dst, S.nl⟩

theorem upd_same {k : ℕ} {β : Type*} {f f' : Fin k → β} {i : Fin k} (h1 : f' i = f i)
    (h2 : ∀ j, j ≠ i → f' j = f j) : f' = f := by
  funext j
  by_cases hj : j = i
  · rw [hj, h1]
  · exact h2 j hj

theorem ab_step {τ : Targets} {k : ℕ} {g g' : GS k} (h : GStep τ g g') :
    AStep τ (ab g) (ab g') := by
  cases h with
  | stay => exact .stay
  | look i out h ha =>
    have e1 : dest (⟨g.pos, g.lt, Function.update g.ph i (.decided out)⟩ : GS k) =
        Function.update (dest g) i out.2 := eq_upd (by simp [dest])
          fun j hj => by simp [dest, Function.update_of_ne hj]
    have e2 : nlt (⟨g.pos, g.lt, Function.update g.ph i (.decided out)⟩ : GS k) =
        Function.update (nlt g) i out.1 := eq_upd (by simp [nlt])
          fun j hj => by simp [nlt, Function.update_of_ne hj]
    have := AStep.look (τ := τ) (S := ab g) i out (by simp [ab, nlt, h]) (by simp [ab, dest, h]) ha
    unfold ab at this ⊢
    rw [e1, e2]
    exact this
  | compute i out h =>
    have hn : nlt g i = out.1 := by simp [nlt, h]
    have e1 : dest (⟨g.pos, Function.update g.lt i out.1,
        Function.update g.ph i (.moving out.2)⟩ : GS k) = dest g :=
      upd_same (i := i) (by simp [dest, h]) fun j hj => by simp [dest, Function.update_of_ne hj]
    have e2 : nlt (⟨g.pos, Function.update g.lt i out.1,
        Function.update g.ph i (.moving out.2)⟩ : GS k) = nlt g :=
      upd_same (i := i) (by simp [nlt, h]) fun j hj => by simp [nlt, Function.update_of_ne hj]
    have := AStep.comp (τ := τ) (S := ab g) i
    unfold ab at this ⊢
    rw [e1, e2, ← hn]
    exact this
  | progress i y q h hq =>
    have hy : dest g i = y := by simp [dest, h]
    have e1 : dest (⟨Function.update g.pos i q, g.lt, g.ph⟩ : GS k) = dest g :=
      upd_same (i := i) (by simp [dest, h]) fun j hj => by simp [dest, Function.update_of_ne hj]
    have := AStep.move (τ := τ) (S := ab g) i q (by simp [ab, nlt, h]) (by
      show q ∈ segment ℝ (g.pos i) (dest g i)
      rw [hy]; exact hq)
    unfold ab at this ⊢
    rw [e1]
    exact this
  | arrive i y h =>
    have hy : dest g i = y := by simp [dest, h]
    have e1 : dest (⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩ : GS k) =
        dest g :=
      upd_same (i := i) (by simp [dest, h]) fun j hj => by simp [dest, Function.update_of_ne hj]
    have e2 : nlt (⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩ : GS k) =
        nlt g :=
      upd_same (i := i) (by simp [nlt, h]) fun j hj => by simp [nlt, Function.update_of_ne hj]
    have := AStep.move (τ := τ) (S := ab g) i y (by simp [ab, nlt, h]) (by
      show y ∈ segment ℝ (g.pos i) (dest g i)
      rw [hy]; exact right_mem_segment ℝ _ _)
    unfold ab at this ⊢
    rw [e1, e2]
    exact this

/-! ## The table of the colours -/

/-- `q'` may follow `q`. -/
def Nx (q q' : Fin 15) : Prop :=
  q' = q ∨ (q = Z ∧ (q' = E ∨ q' = L ∨ q' = S1)) ∨ (q = E ∧ q' = S1) ∨ (q = L ∧ q' = S1) ∨
    (q = S1 ∧ q' = S2) ∨ (q = S2 ∧ q' = S3) ∨ (q = S3 ∧ (q' = C1 ∨ q' = N1)) ∨
    (q = C1 ∧ q' = C2) ∨ (q = N1 ∧ q' = N2) ∨ (q = C2 ∧ q' = CM) ∨ (q = N2 ∧ q' = N3) ∨
    (q = CM ∧ q' = C3) ∨ (q = C3 ∧ q' = C4) ∨ (q = N3 ∧ q' = NF)

instance (q q' : Fin 15) : Decidable (Nx q q') := by unfold Nx; infer_instance
instance (q : Fin 15) : Decidable (IsC q) := by unfold IsC; infer_instance

theorem nx_self (q : Fin 15) : Nx q q := Or.inl rfl
theorem nx_rank : ∀ q q', Nx q q' → rank q ≤ rank q' := by decide
theorem nx_isC : ∀ q q', Nx q q' → 4 ≤ rank q → (IsC q' ↔ IsC q) := by decide
theorem nx_C4 : ∀ q', Nx C4 q' → q' = C4 := by decide
theorem nx_NF : ∀ q', Nx NF q' → q' = NF := by decide
theorem nx_CM : ∀ q', Nx CM q' → q' = CM ∨ q' = C3 := by decide
theorem nx_C3 : ∀ q', Nx C3 q' → q' = C3 ∨ q' = C4 := by decide
theorem nx_N3 : ∀ q', Nx N3 q' → q' = N3 ∨ q' = NF := by decide
theorem nx_to_C3 : ∀ q, Nx q C3 → q = CM ∨ q = C3 := by decide
theorem isC_high : ∀ q, IsC q → 4 ≤ rank q := by decide

section Next
variable {p : P} {q : Fin 15} {O : CView}

/-- The colours that let `N2` go on. -/
def Kn (r : Fin 15) : Prop := r = N1 ∨ r = N2 ∨ r = N3 ∨ r = NF ∨ r = C3 ∨ r = C4
/-- The colours that let `C3` go on. -/
def Kc (r : Fin 15) : Prop := r = C3 ∨ r = C4 ∨ r = N3 ∨ r = NF

theorem next_nx : Nx q (next p q O) := by
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> decide

theorem next_C4 (h : next p q O = C4) : q = C4 ∨ (q = C3 ∧ Only Kc O) := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl rfl |
      (rename_i h; exact fun _ => Or.inr ⟨rfl, h.2⟩)

theorem next_CM (h : next p q O = CM) : q = C2 ∧ Only (fun r => 5 ≤ rank r) O := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | (rename_i h; exact fun _ => ⟨rfl, h.2⟩)

theorem next_five (h : 5 ≤ rank (next p q O)) :
    5 ≤ rank q ∨ Only (fun r => 4 ≤ rank r) O := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl (by decide) |
      (rename_i h; exact fun _ => Or.inr h.2)

theorem next_four (h : 4 ≤ rank (next p q O)) : 4 ≤ rank q ∨
    (q = S3 ∧ Only (fun r => 3 ≤ rank r) O ∧ (IsC (next p q O) ↔ IsCorner p (cpts O))) := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl (by decide) |
      (rename_i h h'; exact fun _ => Or.inr ⟨rfl, h.2, iff_of_true (by decide) h'⟩) |
      (rename_i h h'; exact fun _ => Or.inr ⟨rfl, h.2, iff_of_false (by decide) h'⟩)

theorem next_three (h : 3 ≤ rank (next p q O)) :
    3 ≤ rank q ∨ Only (fun r => 2 ≤ rank r) O := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl (by decide) |
      (rename_i h; exact fun _ => Or.inr h.2)

theorem next_two (h : 2 ≤ rank (next p q O)) :
    2 ≤ rank q ∨ Only (fun r => 1 ≤ rank r) O := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl (by decide) |
      (rename_i h; exact fun _ => Or.inr h.2)

theorem next_N3 (h : next p q O = N3) : q = N3 ∨ Only Kn O := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl rfl |
      (rename_i h; exact fun _ => Or.inr h.2)

theorem next_planar (h : Planar p (cpts O)) :
    1 ≤ rank (next p q O) ∧ next p q O ≠ L ∧ next p q O ≠ E := by
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    decide

theorem next_up1 (h : Planar p (cpts O)) (hq : 1 ≤ rank q) (hO : Only (fun r => 1 ≤ rank r) O) :
    2 ≤ rank (next p q O) := by
  revert hq
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq <;>
    first | decide | exact absurd hq (by decide) | (rename_i h'; exact absurd ⟨h, hO⟩ h')

theorem next_up2 (h : Planar p (cpts O)) (hq : 2 ≤ rank q) (hO : Only (fun r => 2 ≤ rank r) O) :
    3 ≤ rank (next p q O) := by
  revert hq
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq <;>
    first | decide | exact absurd hq (by decide) | (rename_i h'; exact absurd ⟨h, hO⟩ h')

theorem next_up3 (h : Planar p (cpts O)) (hq : 3 ≤ rank q) (hO : Only (fun r => 3 ≤ rank r) O) :
    4 ≤ rank (next p q O) := by
  revert hq
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq <;>
    first | decide | exact absurd hq (by decide) | (rename_i h'; exact absurd ⟨h, hO⟩ h')

theorem next_up4 (h : Planar p (cpts O)) (hq : 4 ≤ rank q) (hO : Only (fun r => 4 ≤ rank r) O) :
    5 ≤ rank (next p q O) := by
  revert hq
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq <;>
    first | decide | exact absurd hq (by decide) | (rename_i h'; exact absurd ⟨h, hO⟩ h')

/-- The colours of a corner that has decided its move. -/
def Kd (r : Fin 15) : Prop := r = CM ∨ r = C3 ∨ r = C4

theorem next_up5 (h : Planar p (cpts O)) (hq : 5 ≤ rank q) (hc : IsC q)
    (hO : Only (fun r => 5 ≤ rank r) O) : Kd (next p q O) := by
  unfold Kd
  revert hq hc
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq hc <;>
    first | decide | exact absurd hq (by decide) | exact absurd hc (by decide) |
      (rename_i h'; exact absurd ⟨h, hO⟩ h')

theorem next_up6 (hq : Kd q) : next p q O = C3 ∨ next p q O = C4 := by
  rcases hq with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact nx_C3 _ next_nx
  · exact Or.inr rfl

theorem next_up7 (h : Planar p (cpts O)) (hq : 5 ≤ rank q) (hc : ¬ IsC q) (hO : Only Kn O) :
    next p q O = N3 ∨ next p q O = NF := by
  revert hq hc
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq hc <;>
    first | decide | exact absurd hq (by decide) | exact absurd (by decide) hc |
      (rename_i h'; exact absurd ⟨h, hO⟩ h')

theorem next_up8 (h : Planar p (cpts O)) (hq : q = C3 ∨ q = C4) (hO : Only Kc O) :
    next p q O = C4 := by
  rcases hq with rfl | rfl <;> dsimp only [next, C3, C4]
  exact ite_eq_left ⟨h, hO⟩

theorem next_up9 (h : Planar p (cpts O)) (hq : q = N3 ∨ q = NF) (hO : Shows C4 O) :
    next p q O = NF := by
  rcases hq with rfl | rfl <;> dsimp only [next, N3, NF]
  exact ite_eq_left ⟨h, hO⟩

theorem next_L (h : next p q O = L) : ¬ Planar p (cpts O) ∧ (q = L ∨ (q = Z ∧ Shows E O)) := by
  have h1 : ¬ Planar p (cpts O) := fun h2 => (next_planar h2).2.1 h
  refine ⟨h1, ?_⟩
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | (rename_i h; exact fun _ => Or.inr ⟨rfl, h.2⟩)

theorem next_E (h : next p q O = E) : q = E ∨ Lone p (cpts O) := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact fun _ => Or.inl rfl |
      (rename_i h; exact fun _ => Or.inr h)

theorem next_low (h : ¬ Planar p (cpts O)) (hq : rank q = 0) (hL : q ≠ L) :
    rank (next p q O) = 0 := by
  revert hq hL
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;> intro hq hL <;>
    first | decide | exact absurd hq (by decide) | exact absurd rfl hL

theorem next_Z_lone (h : Lone p (cpts O)) : next p Z O ≠ Z := by
  dsimp only [next, Z]
  split_ifs <;> decide

theorem next_Z_mid (h : Mid p (cpts O)) (hE : Shows E O) : next p Z O ≠ Z := by
  dsimp only [next, Z]
  split_ifs with h1 h2 h3
  · decide
  · decide
  · decide
  · exact absurd ⟨h, hE⟩ h3

end Next

/-! ## The view of a robot -/

section ViewFacts
variable {k : ℕ} {c : Config k} {l : Fin k → Fin 15} {i : Fin k}

theorem flat_view : flat (view c l i) = gview c (fun j => fl (l j)) i := by
  unfold flat view gview
  rw [Finset.image_image]
  rfl

theorem cpts_view : cpts (view c l i) = pts (gview c (fun j => fl (l j)) i) := by
  rw [← pts_flat, flat_view]

theorem only_view {K : Fin 15 → Prop} :
    Only K (view c l i) ↔ ∀ j, (j = i ∨ SeesOpaque c i j) → K (l j) := by
  unfold Only view
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact fun h j hj => h (c j, l j) ⟨j, hj, rfl⟩
  · rintro h _ ⟨j, hj, rfl⟩
    exact h j hj

theorem shows_view {q : Fin 15} :
    Shows q (view c l i) ↔ ∃ j, (j = i ∨ SeesOpaque c i j) ∧ l j = q := by
  unfold Shows view
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, h⟩
    exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h⟩

theorem planar_view (hc : Function.Injective c) :
    Planar (c i) (cpts (view c l i)) ↔ PlanarC c := by
  rw [cpts_view]; exact view_planar hc i

end ViewFacts

/-! ## The corner phase -/

section Corner
variable {τ : Targets} {k : ℕ} {c₀ : Config k} {S S' : St k}

/-- **The invariant of the corner phase**, from the quiet configuration `c₀` on until a robot
decides to turn `C4`. -/
structure MInv (c₀ : Config k) (S : St k) : Prop where
  /-- the pending light may follow the light shown -/
  tr : ∀ i, Nx (S.lt i) (S.nl i)
  /-- no certificate yet -/
  no : ∀ i, S.nl i ≠ C4 ∧ S.nl i ≠ NF
  /-- only a robot that shows `CM` or `C3` has moved -/
  home : ∀ i, S.lt i ≠ CM → S.lt i ≠ C3 → S.pos i = c₀ i
  /-- only a robot that turns `CM` has a move to make -/
  rs : ∀ i, S.nl i ≠ CM → S.dst i = S.pos i
  /-- displacements are small -/
  bp : ∀ i, Bd c₀ i (S.pos i)
  /-- displacements will be small -/
  bd : ∀ i, Bd c₀ i (S.dst i)
  /-- a corner leaves its lines to the other robots -/
  off : ∀ i, S.nl i = CM ∨ S.nl i = C3 → Off c₀ i (S.dst i)
  /-- the classes are right -/
  cls : ∀ i, 4 ≤ rank (S.nl i) → (IsC (S.nl i) ↔ ExtIn c₀ i)
  /-- on the fifth level a robot has seen only classified robots -/
  v5 : ∀ i, 5 ≤ rank (S.nl i) → ∀ j, SeesOpaque c₀ i j → 4 ≤ rank (S.lt j)
  /-- before the first corner moves all robots are classified -/
  late : (∃ i, S.nl i = CM ∨ S.nl i = C3) → ∀ j, 4 ≤ rank (S.lt j)
  /-- a robot turns `N3` only when the corners it saw at the beginning have ended their moves -/
  n3 : ∀ j, S.nl j = N3 → ∀ i, ExtIn c₀ i → SeesOpaque c₀ j i → S.lt i = C3

theorem MInv.nol (h : MInv c₀ S) (i : Fin k) : S.lt i ≠ C4 ∧ S.lt i ≠ NF :=
  ⟨fun e => (h.no i).1 (nx_C4 _ (e ▸ h.tr i)), fun e => (h.no i).2 (nx_NF _ (e ▸ h.tr i))⟩

theorem MInv.cl (h : MInv c₀ S) (i : Fin k) (hi : 4 ≤ rank (S.lt i)) :
    IsC (S.lt i) ↔ ExtIn c₀ i := by
  rw [← h.cls i (hi.trans (nx_rank _ _ (h.tr i))), nx_isC _ _ (h.tr i) hi]

theorem MInv.non (h : MInv c₀ S) (j : Fin k) (hj : ¬ ExtIn c₀ j) : S.pos j = c₀ j := by
  refine h.home j (fun e => hj ?_) (fun e => hj ?_) <;>
    exact (h.cl j (by rw [e]; decide)).1 (by rw [e]; decide)

/-- Before the classes are read nobody has moved. -/
theorem MInv.still (h : MInv c₀ S) (hl : ∃ j, rank (S.lt j) < 4) : S.pos = c₀ := by
  obtain ⟨j, hj⟩ := hl
  funext i
  refine h.home i (fun e => ?_) (fun e => ?_)
  · exact absurd (h.late ⟨i, nx_CM _ (e ▸ h.tr i)⟩ j) (not_le.2 hj)
  · exact absurd (h.late ⟨i, Or.inr ((nx_C3 _ (e ▸ h.tr i)).resolve_right (h.no i).1)⟩ j)
      (not_le.2 hj)

/-- **The certificate**: a robot that turns `C4` shows that all corners have ended their moves and
that all other robots wait. -/
theorem MInv.cert (hc : Function.Injective c₀) (hP : PlanarC c₀) (h : MInv c₀ S) {i : Fin k}
    (hi : S.lt i = C3) (hO : Only Kc (view S.pos S.lt i)) :
    (∀ j, ExtIn c₀ j → S.lt j = C3) ∧ ∀ j, ¬ ExtIn c₀ j → S.lt j = N3 := by
  rw [only_view] at hO
  have hn : S.nl i = C3 := (nx_C3 _ (hi ▸ h.tr i)).resolve_right (h.no i).1
  have hd : S.dst i = S.pos i := h.rs i (by rw [hn]; decide)
  have hof : Off c₀ i (S.pos i) := hd ▸ h.off i (Or.inr hn)
  have hiE : ExtIn c₀ i := (h.cl i (by rw [hi]; decide)).1 (by rw [hi]; decide)
  have seenC : ∀ j, ExtIn c₀ j → (j = i ∨ SeesOpaque S.pos i j) → S.lt j = C3 := by
    intro j hj hs
    rcases hO j hs with e | e | e | e
    · exact e
    · exact absurd e (h.nol j).1
    · exact absurd ((h.cl j (by rw [e]; decide)).2 hj) (by rw [e]; decide)
    · exact absurd e (h.nol j).2
  have hN : ∀ j, ¬ ExtIn c₀ j → S.lt j = N3 := by
    intro j hj
    have hji : j ≠ i := fun e => hj (e ▸ hiE)
    rcases hO j (Or.inr (moved_sees hc hP h.bp h.non hj hji hof)) with e | e | e | e
    · exact absurd ((h.cl j (by rw [e]; decide)).1 (by rw [e]; decide)) hj
    · exact absurd e (h.nol j).1
    · exact e
    · exact absurd e (h.nol j).2
  refine ⟨fun j hj => ?_, hN⟩
  by_cases hji : j = i
  · exact seenC j hj (Or.inl hji)
  by_cases hs : SeesOpaque c₀ i j
  · exact seenC j hj (Or.inr (sees_mono hc hP h.bp (Ne.symm hji) hs))
  obtain ⟨b, hbi, hbj, hb, hbs⟩ := last_before hc (Ne.symm hji) hs
  have hbN := hN b (not_ext hbi hbj hb)
  refine h.n3 b ?_ j hj (sees_symm hbs)
  exact (nx_N3 _ (hbN ▸ h.tr b)).resolve_right (h.no b).2

/-- A *Look* in the corner phase that is not the first certificate. -/
theorem MInv.look (hc : Function.Injective c₀) (hP : PlanarC c₀) (h : MInv c₀ S) {i : Fin k}
    {out : Fin 15 × P} (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i)
    (ha : Allowed τ (S.pos i) (S.lt i) (view S.pos S.lt i) out) (h4 : out.1 ≠ C4) :
    MInv c₀ ⟨S.pos, S.lt, Function.update S.dst i out.2, Function.update S.nl i out.1⟩ := by
  have hinj : Function.Injective S.pos := bd_inj hc hP h.bp
  have hpl : Planar (S.pos i) (cpts (view S.pos S.lt i)) :=
    (planar_view hinj).2 (bd_planar hP h.bp)
  have hcol := ha.colour
  have hnx : Nx (S.lt i) out.1 := by rw [hcol]; exact next_nx
  have hnL : out.1 ≠ L := by rw [hcol]; exact (next_planar hpl).2.1
  have hNF : out.1 ≠ NF := by
    intro e
    obtain ⟨-, -, hs⟩ := next_target (hcol ▸ e) (h.nol i).2
    obtain ⟨j, -, hj⟩ := shows_view.1 hs
    exact (h.nol j).1 hj
  have hstay : out.1 ≠ CM → out.2 = S.dst i := fun e => by
    rw [h2]; exact ha.stay hnL e fun e' => absurd e' hNF
  have hcls : 4 ≤ rank out.1 → (IsC out.1 ↔ ExtIn c₀ i) := by
    intro hr
    rw [hcol] at hr
    rcases next_four hr with hq | ⟨hq, -, hC⟩
    · rw [nx_isC _ _ hnx hq]; exact h.cl i hq
    · rw [hcol, hC, cpts_view, corner_iff hinj, h.still ⟨i, by rw [hq]; decide⟩]
  have hCM : out.1 = CM → S.pos i = c₀ i ∧ Only (fun r => 5 ≤ rank r) (view S.pos S.lt i) := by
    intro e
    obtain ⟨hq, hO⟩ := next_CM (hcol ▸ e)
    exact ⟨h.home i (by rw [hq]; decide) (by rw [hq]; decide), hO⟩
  have hC3 : out.1 = C3 → S.nl i = CM ∨ S.nl i = C3 := fun e => by
    rw [h1]; exact nx_to_C3 _ (e ▸ hnx)
  refine ⟨fun j => ?_, fun j => ?_, h.home, fun j => ?_, h.bp, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_, fun j => ?_⟩ <;>
    (try (by_cases hj : j = i)) <;>
    (try (subst hj; simp only [Function.update_self])) <;>
    (try (simp only [Function.update_of_ne hj]))
  · exact hnx
  · exact h.tr j
  · exact ⟨h4, hNF⟩
  · exact h.no j
  · intro e; rw [hstay e, h2]
  · exact h.rs j
  · by_cases e : out.1 = CM
    · refine nudge_bd (l := fun a => fl (S.lt a)) hc hP h.bp (hCM e).1 ?_
      rw [← cpts_view]; exact ha.corner e
    · rw [hstay e]; exact h.bd j
  · exact h.bd j
  · intro e
    by_cases e' : out.1 = CM
    · refine nudge_off (l := fun a => fl (S.lt a)) hinj h.non (hCM e').1 ?_
      rw [← cpts_view]; exact (ha.corner e').1
    · rw [hstay e']; exact h.off j (hC3 (e.resolve_left e'))
  · exact h.off j
  · exact hcls
  · exact h.cls j
  · intro hr a hs
    rw [hcol] at hr
    rcases next_five hr with hq | hO
    · exact h.v5 j (by rw [h1]; exact hq) a hs
    · by_cases haj : a = j
      · exact only_view.1 hO a (Or.inl haj)
      · exact only_view.1 hO a (Or.inr (sees_mono hc hP h.bp (Ne.symm haj) hs))
  · exact h.v5 j
  · rintro ⟨a, ha'⟩
    by_cases haj : a = i
    swap
    · simp only [Function.update_of_ne haj] at ha'
      exact h.late ⟨a, ha'⟩
    subst haj
    simp only [Function.update_self] at ha'
    by_cases e : out.1 = CM
    swap
    · exact h.late ⟨a, hC3 (ha'.resolve_left e)⟩
    have hO := only_view.1 (hCM e).2
    intro j
    show 4 ≤ rank (S.lt j)
    by_cases hja : j = a
    · have := hO j (Or.inl hja); omega
    by_cases hs : SeesOpaque c₀ a j
    · have := hO j (Or.inr (sees_mono hc hP h.bp (Ne.symm hja) hs)); omega
    obtain ⟨w, hwa, hwj, hw1, hw2⟩ := diam_two hc hP hja
    have h5 := hO w (Or.inr (sees_mono hc hP h.bp (Ne.symm hwa) hw1))
    exact h.v5 w (le_trans h5 (nx_rank _ _ (h.tr w))) j (sees_symm hw2)
  · intro e a hE hs
    have hjn : ¬ ExtIn c₀ j := fun hjE => by
      have := (hcls (by rw [e]; decide)).2 hjE
      rw [e] at this
      exact absurd this (by decide)
    rcases next_N3 (hcol ▸ e) with hq | hO
    · exact h.n3 j (by rw [h1]; exact hq) a hE hs
    · have haj : j ≠ a := fun e' => hjn (e' ▸ hE)
      have hK := only_view.1 hO a (Or.inr (sees_mono hc hP h.bp haj hs))
      have hr : 4 ≤ rank (S.lt a) := by
        rcases hK with e | e | e | e | e | e <;> rw [e] <;> decide
      have hCa := (h.cl a hr).2 hE
      rcases hK with e | e | e | e | e | e
      · rw [e] at hCa; exact absurd hCa (by decide)
      · rw [e] at hCa; exact absurd hCa (by decide)
      · rw [e] at hCa; exact absurd hCa (by decide)
      · rw [e] at hCa; exact absurd hCa (by decide)
      · exact e
      · exact absurd e (h.nol a).1
  · exact h.n3 j

theorem MInv.comp (h : MInv c₀ S) (i : Fin k) :
    MInv c₀ ⟨S.pos, Function.update S.lt i (S.nl i), S.dst, S.nl⟩ := by
  have hr : ∀ j, rank (S.lt j) ≤ rank (Function.update S.lt i (S.nl i) j) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact nx_rank _ _ (h.tr j)
    · rw [Function.update_of_ne hj]
  refine ⟨fun j => ?_, h.no, fun j => ?_, h.rs, h.bp, h.bd, h.off, h.cls,
    fun a ha j hs => (h.v5 a ha j hs).trans (hr j), fun hl j => (h.late hl j).trans (hr j),
    fun a ha j hE hs => ?_⟩
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact nx_self _
    · simp only [Function.update_of_ne hj]; exact h.tr j
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      intro h1 h2
      refine h.home j (fun e => ?_) (fun e => ?_)
      · exact (nx_CM _ (e ▸ h.tr j)).elim h1 h2
      · exact (nx_C3 _ (e ▸ h.tr j)).elim h2 (h.no j).1
    · simp only [Function.update_of_ne hj]; exact h.home j
  · have h3 := h.n3 a ha j hE hs
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      exact (nx_C3 _ (h3 ▸ h.tr j)).resolve_right (h.no j).1
    · simp only [Function.update_of_ne hj]; exact h3

theorem MInv.move (h : MInv c₀ S) (i : Fin k) (q : P) (h1 : S.nl i = S.lt i)
    (hq : q ∈ segment ℝ (S.pos i) (S.dst i)) :
    MInv c₀ ⟨Function.update S.pos i q, S.lt, S.dst, S.nl⟩ := by
  have hs : S.nl i ≠ CM → q = S.pos i := fun e => by
    rw [h.rs i e, segment_same] at hq; exact hq
  refine ⟨h.tr, h.no, fun j => ?_, fun j => ?_, fun j => ?_, h.bd, h.off, h.cls, h.v5, h.late,
    h.n3⟩ <;> by_cases hj : j = i <;>
    (try (subst hj; simp only [Function.update_self])) <;>
    (try (simp only [Function.update_of_ne hj]))
  · intro e1 e2; rw [hs (by rw [h1]; exact e1)]; exact h.home j e1 e2
  · exact h.home j
  · intro e; rw [hs e]; exact h.rs j e
  · exact h.rs j
  · exact bd_segment (h.bp j) (h.bd j) hq
  · exact h.bp j

end Corner

/-! ## The final phase -/

section Final
variable {τ : Targets} {k : ℕ} {c₀ c₁ : Config k} {S S' : St k}

open Classical in
/-- The points of the corners of `c₀` in the configuration `c₁`. -/
noncomputable def corA (c₀ c₁ : Config k) : Finset P :=
  (Finset.univ.filter fun i => ExtIn c₀ i).image c₁

theorem mem_corA {x : P} : x ∈ corA c₀ c₁ ↔ ∃ i, ExtIn c₀ i ∧ c₁ i = x := by
  unfold corA
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- What the final phase uses of the configuration `c₁` at the first certificate. -/
structure FBase (c₀ c₁ : Config k) : Prop where
  /-- distinct points -/
  inj : Function.Injective c₁
  /-- the anchors are in convex position -/
  conv : ConvexPos (corA c₀ c₁)
  /-- the other robots have not moved -/
  fix : ∀ j, ¬ ExtIn c₀ j → c₁ j = c₀ j
  /-- they see all anchors -/
  see : ∀ i j, ExtIn c₀ i → ¬ ExtIn c₀ j → SeesOpaque c₁ j i
  /-- the corners have made small moves -/
  bd : ∀ i, Bd c₀ i (c₁ i)

/-- **The invariant of the final phase**: the corners stand, the others are at their places in `c₁`
or on the way to a target. -/
structure FInv (τ : Targets) (c₀ c₁ : Config k) (S : St k) : Prop where
  /-- the pending light may follow the light shown -/
  tr : ∀ i, Nx (S.lt i) (S.nl i)
  /-- the corners are anchors -/
  cor : ∀ i, ExtIn c₀ i → (S.lt i = C3 ∨ S.lt i = C4) ∧ S.pos i = c₁ i ∧ S.dst i = c₁ i
  /-- the others wait or go to their targets -/
  non : ∀ j, ¬ ExtIn c₀ j → S.lt j = N3 ∨ S.lt j = NF
  /-- a waiting robot has not moved -/
  wp : ∀ j, ¬ ExtIn c₀ j → S.lt j = N3 → S.pos j = c₁ j
  /-- a waiting robot has no move to make -/
  wd : ∀ j, ¬ ExtIn c₀ j → S.nl j = N3 → S.dst j = c₁ j
  /-- the targets belong to the anchors -/
  tg : ∀ j, ¬ ExtIn c₀ j → S.nl j = NF → Tgt τ (corA c₀ c₁) (c₁ j) (S.dst j)
  /-- moves are at most a third of any distance -/
  clp : ∀ i j, j ≠ i → 3 * ‖S.pos i - c₁ i‖ ≤ ‖c₁ j - c₁ i‖
  /-- moves are at most a third of any distance -/
  cld : ∀ i j, j ≠ i → 3 * ‖S.dst i - c₁ i‖ ≤ ‖c₁ j - c₁ i‖
  /-- no move crosses a line of sight from a waiting robot to an anchor -/
  sg : ∀ j i m, ¬ ExtIn c₀ j → ExtIn c₀ i → S.lt j = N3 → m ≠ j → m ≠ i →
    ∀ z ∈ segment ℝ (S.pos m) (S.dst m), z ∉ openSegment ℝ (c₁ j) (c₁ i)

theorem FInv.nlc (h : FInv τ c₀ c₁ S) {i : Fin k} (hi : ExtIn c₀ i) :
    S.nl i = C3 ∨ S.nl i = C4 := by
  rcases (h.cor i hi).1 with e | e
  · exact nx_C3 _ (e ▸ h.tr i)
  · exact Or.inr (nx_C4 _ (e ▸ h.tr i))

theorem FInv.nln (h : FInv τ c₀ c₁ S) {i : Fin k} (hi : ¬ ExtIn c₀ i) :
    S.nl i = N3 ∨ S.nl i = NF := by
  rcases h.non i hi with e | e
  · exact nx_N3 _ (e ▸ h.tr i)
  · exact Or.inr (nx_NF _ (e ▸ h.tr i))

theorem FInv.inj (hb : FBase c₀ c₁) (h : FInv τ c₀ c₁ S) : Function.Injective S.pos := by
  intro i j e
  by_contra hij
  have h1 := h.clp i j (Ne.symm hij)
  have h2 := h.clp j i hij
  have h3 : 0 < ‖c₁ j - c₁ i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hb.inj.ne (Ne.symm hij)))
  have h4 : c₁ j - c₁ i = (S.pos i - c₁ i) - (S.pos j - c₁ j) := by rw [e]; abel
  have h5 := norm_sub_le (S.pos i - c₁ i) (S.pos j - c₁ j)
  rw [← h4] at h5
  rw [norm_sub_rev (c₁ i)] at h2
  linarith

theorem FInv.planar (hb : FBase c₀ c₁) (h : FInv τ c₀ c₁ S) : PlanarC S.pos := by
  obtain ⟨p, hp, a, ha, b, hb', h0⟩ := three_of_convexPos hb.conv
  obtain ⟨m, hm, rfl⟩ := mem_corA.1 hp
  obtain ⟨i, hi, rfl⟩ := mem_corA.1 ha
  obtain ⟨j, hj, rfl⟩ := mem_corA.1 hb'
  refine ⟨i, j, m, ?_⟩
  rw [(h.cor i hi).2.1, (h.cor j hj).2.1, (h.cor m hm).2.1]
  exact h0

/-- A waiting robot sees every anchor. -/
theorem FInv.sight (h : FInv τ c₀ c₁ S) {i j : Fin k} (hi : ExtIn c₀ i) (hj : ¬ ExtIn c₀ j)
    (hl : S.lt j = N3) : SeesOpaque S.pos j i := by
  intro m h1 h2
  rw [h.wp j hj hl, (h.cor i hi).2.1]
  exact h.sg j i m hj hi hl h1 h2 _ (left_mem_segment ℝ _ _)

theorem fl_anch : ∀ q : Fin 15, (fl q = cOne ∨ fl q = cTwo) ↔ q = C3 ∨ q = C4 := by
  unfold fl; decide

theorem FInv.anchors (h : FInv τ c₀ c₁ S) :
    anchP S.pos (fun j => fl (S.lt j)) = corA c₀ c₁ := by
  ext x
  rw [mem_corA]
  unfold anchP Anch
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, fl_anch]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hE : ExtIn c₀ i := by
      by_contra hn
      rcases h.non i hn with e | e <;> rw [e] at hi <;> exact absurd hi (by decide)
    exact ⟨i, hE, (h.cor i hE).2.1.symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, (h.cor i hi).1, (h.cor i hi).2.1⟩

theorem same_look {i : Fin k} {out : Fin 15 × P} (e1 : out.1 = S.nl i) (e2 : out.2 = S.dst i) :
    (⟨S.pos, S.lt, Function.update S.dst i out.2, Function.update S.nl i out.1⟩ : St k) = S := by
  rw [e1, e2, Function.update_eq_self, Function.update_eq_self]

/-- A *Look* in the final phase. -/
theorem FInv.look (hb : FBase c₀ c₁) (h : FInv τ c₀ c₁ S) {i : Fin k}
    {out : Fin 15 × P} (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i)
    (ha : Allowed τ (S.pos i) (S.lt i) (view S.pos S.lt i) out) :
    FInv τ c₀ c₁ ⟨S.pos, S.lt, Function.update S.dst i out.2, Function.update S.nl i out.1⟩ := by
  have hinj := h.inj hb
  have hP := h.planar hb
  have hcol := ha.colour
  have hnx : Nx (S.lt i) out.1 := by rw [hcol]; exact next_nx
  by_cases hE : ExtIn c₀ i
  · -- a corner stays
    have ho : out.1 = C3 ∨ out.1 = C4 := by
      rcases (h.cor i hE).1 with e | e
      · exact nx_C3 _ (e ▸ hnx)
      · exact Or.inr (nx_C4 _ (e ▸ hnx))
    have hs : out.2 = S.dst i := by
      rw [h2]
      refine ha.stay ?_ ?_ ?_ <;> rcases ho with e | e <;> rw [e] <;>
        first | decide | exact fun h => absurd h (by decide)
    rw [hs, Function.update_eq_self]
    refine ⟨fun j => ?_, h.cor, h.non, h.wp, fun j hj => ?_, fun j hj => ?_, h.clp, h.cld, h.sg⟩ <;>
      by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact hnx
    · simp only [Function.update_of_ne hji]; exact h.tr j
    · exact absurd (hji ▸ hE) hj
    · simp only [Function.update_of_ne hji]; exact h.wd j hj
    · exact absurd (hji ▸ hE) hj
    · simp only [Function.update_of_ne hji]; exact h.tg j hj
  by_cases hq : S.lt i = NF
  · -- a robot at its target stays
    have e1 : out.1 = NF := nx_NF _ (hq ▸ hnx)
    rw [same_look (by rw [e1, h1, hq]) ?_]
    · exact h
    · rw [h2]
      exact ha.stay (by rw [e1]; decide) (by rw [e1]; decide) fun _ => hq
  have hN : S.lt i = N3 := (h.non i hE).resolve_right hq
  rcases nx_N3 _ (hN ▸ hnx) with e1 | e1
  · rw [same_look (by rw [e1, h1, hN]) ?_]
    · exact h
    · rw [h2]
      exact ha.stay (by rw [e1]; decide) (by rw [e1]; decide) fun e => by
        rw [e1] at e; exact absurd e (by decide)
  -- a waiting robot decides to go to its target
  have hpi := h.wp i hE hN
  obtain ⟨⟨hoff, t, ht, hxt⟩, F, O', p', hO, hp, hx⟩ := ha.target e1 hq
  rw [cpts_view] at hoff ht
  have hPl := (next_target (hcol ▸ e1) hq).2.1
  have hT : Tgt τ (corA c₀ c₁) (c₁ i) out.2 := by
    refine ⟨F, O', p', ?_, ?_, by rw [hp, hpi], hx.symm⟩
    · rw [← planar_img F, ← pts_imgV, hO, hp, pts_flat]; exact hPl
    · rw [hO, flat_view, ← h.anchors]
      refine anch_gview fun a haA => ?_
      have hC : S.lt a = C3 ∨ S.lt a = C4 := (fl_anch _).1 haA
      have haE : ExtIn c₀ a := by
        by_contra hn
        rcases h.non a hn with e | e <;> rw [e] at hC <;> exact absurd hC (by decide)
      exact h.sight haE hE hN
  have hfar : ∀ j, j ≠ i → 3 * ‖out.2 - c₁ i‖ ≤ ‖c₁ j - c₁ i‖ := by
    intro j hj
    have g1 := small_dist hinj hP hj ht
    have g2 := h.clp j i (Ne.symm hj)
    rw [hpi] at g1 hxt
    rw [norm_sub_rev (c₁ i)] at g2
    have g3 : ‖S.pos j - c₁ i‖ ≤ ‖c₁ j - c₁ i‖ + ‖S.pos j - c₁ j‖ := by
      have : S.pos j - c₁ i = (c₁ j - c₁ i) + (S.pos j - c₁ j) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  refine ⟨fun j => ?_, fun j hj => ?_, h.non, h.wp, fun j hj => ?_, fun j hj => ?_, h.clp,
    fun j a haj => ?_, fun j a m hj ha' hl hmj hma => ?_⟩
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact hnx
    · simp only [Function.update_of_ne hji]; exact h.tr j
  · have hji : j ≠ i := fun e => hE (e ▸ hj)
    simp only [Function.update_of_ne hji]; exact h.cor j hj
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      intro e; rw [e1] at e; exact absurd e (by decide)
    · simp only [Function.update_of_ne hji]; exact h.wd j hj
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact fun _ => hT
    · simp only [Function.update_of_ne hji]; exact h.tg j hj
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; exact hfar a haj
    · simp only [Function.update_of_ne hji]; exact h.cld j a haj
  · by_cases hmi : m = i
    swap
    · simp only [Function.update_of_ne hmi]; exact h.sg j a m hj ha' hl hmj hma
    subst hmi
    simp only [Function.update_self]
    intro z hz hzo
    have hstart := h.sg j a m hj ha' hl hmj hma _ (left_mem_segment ℝ _ _)
    rw [segment_eq_image'] at hz
    obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
    rcases hs0.eq_or_lt with hs | hs
    · apply hstart
      rw [← hs] at hzo
      simpa using hzo
    have hjE : c₁ j = S.pos j := (h.wp j hj hl).symm
    have haE : c₁ a = S.pos a := (h.cor a ha').2.1.symm
    rw [hjE, haE] at hzo
    have hd : S.pos m + s • (out.2 - S.pos m) - S.pos m = s • (out.2 - S.pos m) := by abel
    refine clear_pair hinj (Ne.symm hmj) (Ne.symm hma) (fun e => hj (e ▸ ha')) ?_ ht ?_
      (cross_openSegment hzo)
    · intro b hb' hbm
      rw [hd]
      have := cross_smul s 1 (out.2 - S.pos m) (b - S.pos m)
      rw [one_smul, mul_one] at this
      rw [this]
      exact mul_ne_zero hs.ne' (hoff b hb' hbm)
    · rw [hd, norm_smul, Real.norm_of_nonneg hs0]
      have := mul_le_mul_of_nonneg_right hs1 (norm_nonneg (out.2 - S.pos m))
      linarith

theorem FInv.comp (h : FInv τ c₀ c₁ S) (i : Fin k) :
    FInv τ c₀ c₁ ⟨S.pos, Function.update S.lt i (S.nl i), S.dst, S.nl⟩ := by
  have back : ∀ j, ¬ ExtIn c₀ j → Function.update S.lt i (S.nl i) j = N3 → S.lt j = N3 := by
    intro j hj e
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at e
      refine (h.non j hj).resolve_right fun e' => ?_
      have h3 : Nx NF (S.nl j) := e' ▸ h.tr j
      rw [nx_NF _ h3] at e
      exact absurd e (by decide)
    · rwa [Function.update_of_ne hji] at e
  refine ⟨fun j => ?_, fun j hj => ⟨?_, (h.cor j hj).2⟩, fun j hj => ?_,
    fun j hj e => h.wp j hj (back j hj e), h.wd, h.tg, h.clp, h.cld,
    fun j a m hj ha hl => h.sg j a m hj ha (back j hj hl)⟩ <;> by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact nx_self _
  · simp only [Function.update_of_ne hji]; exact h.tr j
  · subst hji; simp only [Function.update_self]; exact h.nlc hj
  · simp only [Function.update_of_ne hji]; exact (h.cor j hj).1
  · subst hji; simp only [Function.update_self]; exact h.nln hj
  · simp only [Function.update_of_ne hji]; exact h.non j hj

theorem third_segment {x y q p : P} {D : ℝ} (hx : 3 * ‖x - p‖ ≤ D) (hy : 3 * ‖y - p‖ ≤ D)
    (hq : q ∈ segment ℝ x y) : 3 * ‖q - p‖ ≤ D := by
  have hc := convex_closedBall p (D / 3)
  have h1 : x ∈ Metric.closedBall p (D / 3) := by rw [mem_closedBall_iff_norm]; linarith
  have h2 : y ∈ Metric.closedBall p (D / 3) := by rw [mem_closedBall_iff_norm]; linarith
  have := hc.segment_subset h1 h2 hq
  rw [mem_closedBall_iff_norm] at this
  linarith

theorem FInv.move (h : FInv τ c₀ c₁ S) (i : Fin k) (q : P) (h1 : S.nl i = S.lt i)
    (hq : q ∈ segment ℝ (S.pos i) (S.dst i)) :
    FInv τ c₀ c₁ ⟨Function.update S.pos i q, S.lt, S.dst, S.nl⟩ := by
  refine ⟨h.tr, fun j hj => ⟨(h.cor j hj).1, ?_, (h.cor j hj).2.2⟩, h.non, fun j hj e => ?_, h.wd,
    h.tg, fun j a haj => ?_, h.cld, fun j a m hj ha hl hmj hma => ?_⟩
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      rw [(h.cor j hj).2.1, (h.cor j hj).2.2, segment_same] at hq
      exact hq
    · simp only [Function.update_of_ne hji]; exact (h.cor j hj).2.1
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      rw [h.wp j hj e, h.wd j hj (h1.trans e), segment_same] at hq
      exact hq
    · simp only [Function.update_of_ne hji]; exact h.wp j hj e
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]
      exact third_segment (h.clp j a haj) (h.cld j a haj) hq
    · simp only [Function.update_of_ne hji]; exact h.clp j a haj
  · by_cases hmi : m = i
    · subst hmi; simp only [Function.update_self]
      intro z hz
      exact h.sg j a m hj ha hl hmj hma z ((convex_segment _ _).segment_subset hq
        (right_mem_segment ℝ _ _) hz)
    · simp only [Function.update_of_ne hmi]; exact h.sg j a m hj ha hl hmj hma

theorem FInv.step (hb : FBase c₀ c₁) (h : FInv τ c₀ c₁ S) (hs : AStep τ S S') :
    FInv τ c₀ c₁ S' := by
  cases hs with
  | stay => exact h
  | look i out h1 h2 ha => exact h.look hb h1 h2 ha
  | comp i => exact h.comp i
  | move i q h1 hq => exact h.move i q h1 hq

/-- **The first certificate** opens the final phase. -/
theorem MInv.final (hc : Function.Injective c₀) (hP : PlanarC c₀) (h : MInv c₀ S) {i : Fin k}
    {out : Fin 15 × P} (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i)
    (ha : Allowed τ (S.pos i) (S.lt i) (view S.pos S.lt i) out) (h4 : out.1 = C4) :
    FBase c₀ S.pos ∧ FInv τ c₀ S.pos
      ⟨S.pos, S.lt, Function.update S.dst i out.2, Function.update S.nl i out.1⟩ := by
  have hinj := bd_inj hc hP h.bp
  have hcol := ha.colour
  obtain ⟨hq, hO⟩ := (next_C4 (hcol ▸ h4)).resolve_left (h.nol i).1
  obtain ⟨hcor, hnon⟩ := h.cert hc hP hq hO
  have hs : out.2 = S.dst i := by
    rw [h2]; exact ha.stay (by rw [h4]; decide) (by rw [h4]; decide) fun e => by
      rw [h4] at e; exact absurd e (by decide)
  have hC : ∀ j, ExtIn c₀ j → S.nl j = C3 := fun j hj =>
    (nx_C3 _ (hcor j hj ▸ h.tr j)).resolve_right (h.no j).1
  have hNl : ∀ j, ¬ ExtIn c₀ j → S.nl j = N3 := fun j hj =>
    (nx_N3 _ (hnon j hj ▸ h.tr j)).resolve_right (h.no j).2
  have hrs : ∀ j, S.dst j = S.pos j := fun j => h.rs j (by
    by_cases hj : ExtIn c₀ j
    · rw [hC j hj]; decide
    · rw [hNl j hj]; decide)
  have hiE : ExtIn c₀ i := by
    by_contra hn
    rw [hnon i hn] at hq; exact absurd hq (by decide)
  have hsee : ∀ i j, ExtIn c₀ i → ¬ ExtIn c₀ j → SeesOpaque S.pos j i := fun a j ha' hj =>
    sees_symm (moved_sees hc hP h.bp h.non hj (fun e => hj (e ▸ ha'))
      (hrs a ▸ h.off a (Or.inr (hC a ha'))))
  refine ⟨⟨hinj, corners_convex hc hP h.bp fun x => mem_corA, h.non, hsee, h.bp⟩, ?_⟩
  rw [hs, Function.update_eq_self]
  refine ⟨fun j => ?_, fun j hj => ⟨Or.inl (hcor j hj), rfl, hrs j⟩, fun j hj => Or.inl (hnon j hj),
    fun _ _ _ => rfl, fun j _ _ => hrs j, fun j hj e => ?_, fun j a _ => ?_, fun j a _ => ?_,
    fun j a m hj ha' _ hmj hma z hz => ?_⟩
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; rw [hcol]; exact next_nx
    · simp only [Function.update_of_ne hji]; exact h.tr j
  · have hji : j ≠ i := fun e => hj (e ▸ hiE)
    simp only [Function.update_of_ne hji] at e
    rw [hNl j hj] at e; exact absurd e (by decide)
  · rw [sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  · show 3 * ‖S.dst j - S.pos j‖ ≤ _
    rw [hrs j, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  · simp only [hrs m, segment_same, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hsee a j ha' hj m hmj hma

/-- A robot at its target stays there. -/
theorem FInv.rest_keep (_h : FInv τ c₀ c₁ S) (hs : AStep τ S S') {j : Fin k} (hl : S.lt j = NF)
    (hj : S.dst j = S.pos j) : S'.dst j = S'.pos j := by
  cases hs with
  | stay => exact hj
  | look i out h1 h2 ha =>
    show Function.update S.dst i out.2 j = S.pos j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have h3 : Nx NF out.1 := by rw [ha.colour, ← hl]; exact next_nx
      have e1 := nx_NF _ h3
      exact ha.stay (by rw [e1]; decide) (by rw [e1]; decide) fun _ => hl
    · rw [Function.update_of_ne hji]; exact hj
  | comp i => exact hj
  | move i r h1 hq =>
    show S.dst j = Function.update S.pos i r j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      rw [hj, segment_same] at hq
      rw [hj]; exact hq.symm
    · rw [Function.update_of_ne hji]; exact hj

/-- The two phases after a quiet time. -/
def PInv (τ : Targets) (c₀ : Config k) (S : St k) : Prop :=
  MInv c₀ S ∨ ∃ c₁, FBase c₀ c₁ ∧ FInv τ c₀ c₁ S

theorem PInv.step (hc : Function.Injective c₀) (hP : PlanarC c₀) (h : PInv τ c₀ S)
    (hs : AStep τ S S') : PInv τ c₀ S' := by
  rcases h with h | ⟨c₁, hb, h⟩
  · cases hs with
    | stay => exact Or.inl h
    | look i out h1 h2 ha =>
      by_cases h4 : out.1 = C4
      · exact Or.inr ⟨_, h.final hc hP h1 h2 ha h4⟩
      · exact Or.inl (h.look hc hP h1 h2 ha h4)
    | comp i => exact Or.inl (h.comp i)
    | move i q h1 hq => exact Or.inl (h.move i q h1 hq)
  · exact Or.inr ⟨c₁, hb, h.step hb hs⟩

theorem PInv.inj (hc : Function.Injective c₀) (hP : PlanarC c₀) (h : PInv τ c₀ S) :
    Function.Injective S.pos := by
  rcases h with h | ⟨c₁, hb, h⟩
  · exact bd_inj hc hP h.bp
  · exact h.inj hb

theorem PInv.planar (hP : PlanarC c₀) (h : PInv τ c₀ S) : PlanarC S.pos := by
  rcases h with h | ⟨c₁, hb, h⟩
  · exact bd_planar hP h.bp
  · exact h.planar hb

theorem PInv.cl (h : PInv τ c₀ S) (i : Fin k) (hi : 4 ≤ rank (S.lt i)) :
    IsC (S.lt i) ↔ ExtIn c₀ i := by
  rcases h with h | ⟨c₁, -, h⟩
  · exact h.cl i hi
  · by_cases hE : ExtIn c₀ i
    · refine iff_of_true ?_ hE
      rcases (h.cor i hE).1 with e | e <;> rw [e] <;> decide
    · refine iff_of_false ?_ hE
      rcases h.non i hE with e | e <;> rw [e] <;> decide

/-- **A quiet state opens the corner phase.** -/
theorem mInv_quiet (htr : ∀ i, Nx (S.lt i) (S.nl i)) (hr : ∀ i, rank (S.nl i) ≤ 3)
    (hd : ∀ i, S.dst i = S.pos i) : MInv S.pos S := by
  have hne : ∀ i q, 4 ≤ rank q → S.nl i ≠ q := fun i q hq e => by
    have := hr i; rw [e] at this; omega
  refine ⟨htr, fun i => ⟨hne i _ (by decide), hne i _ (by decide)⟩, fun _ _ _ => rfl,
    fun i _ => hd i, bd_self, fun i => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_, ?_,
    fun i h => absurd h (hne i _ (by decide))⟩
  · rw [hd i]; exact bd_self i
  · exact (h.elim (hne i _ (by decide)) (hne i _ (by decide))).elim
  · have := hr i; omega
  · have := hr i; omega
  · rintro ⟨i, h⟩
    exact (h.elim (hne i _ (by decide)) (hne i _ (by decide))).elim

end Final

/-! ## The line phase -/

section Line
variable {τ : Targets} {k : ℕ} {q d : P} {f : Fin k → ℝ} {h h' : Fin k → ℝ} {S S' : St k}

/-- The direction perpendicular to `d`. -/
noncomputable def up (d : P) : P := WithLp.toLp 2 ![-(d 1), d 0]

/-- The point at place `a` of the line and at height `b` over it. -/
noncomputable def pt (q d : P) (a b : ℝ) : P := q + (a • d + b • up d)

theorem up_coord (hd : d ≠ 0) {a b : ℝ} (e : a • d + b • up d = 0) : a = 0 ∧ b = 0 := by
  have e0 := congrArg (fun v : P => v 0) e
  have e1 := congrArg (fun v : P => v 1) e
  simp only [up, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul] at e0 e1
  have hn : d 0 * d 0 + d 1 * d 1 ≠ 0 := by
    intro h0
    apply hd
    have h1 : d 0 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
    have h2 : d 1 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
    ext n
    fin_cases n
    · exact h1
    · exact h2
  constructor
  · refine (mul_eq_zero.1 (?_ : a * (d 0 * d 0 + d 1 * d 1) = 0)).resolve_right hn
    linear_combination d 0 * e0 + d 1 * e1
  · refine (mul_eq_zero.1 (?_ : b * (d 0 * d 0 + d 1 * d 1) = 0)).resolve_right hn
    linear_combination d 0 * e1 - d 1 * e0

theorem pt_sub (a b a' b' : ℝ) : pt q d a b - pt q d a' b' = (a - a') • d + (b - b') • up d := by
  unfold pt; module

theorem pt_eq (hd : d ≠ 0) {a b a' b' : ℝ} (e : pt q d a b = pt q d a' b') : a = a' ∧ b = b' := by
  have h1 := pt_sub (q := q) (d := d) a b a' b'
  rw [e, sub_self] at h1
  obtain ⟨h2, h3⟩ := up_coord hd h1.symm
  exact ⟨sub_eq_zero.1 h2, sub_eq_zero.1 h3⟩

/-- Coordinates of a point between two others. -/
theorem pt_between (hd : d ≠ 0) {a b a1 b1 a2 b2 : ℝ}
    (e : pt q d a b ∈ openSegment ℝ (pt q d a1 b1) (pt q d a2 b2)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ a = a1 + t * (a2 - a1) ∧ b = b1 + t * (b2 - b1) := by
  obtain ⟨t, h0, h1, h2⟩ := Shared.openSegment_sub_common e
  rw [pt_sub, pt_sub] at h2
  have h3 : ((a - a1) - t * (a2 - a1)) • d + ((b - b1) - t * (b2 - b1)) • up d = 0 := by
    rw [← sub_self ((a - a1) • d + (b - b1) • up d)]
    nth_rewrite 2 [h2]
    module
  obtain ⟨h4, h5⟩ := up_coord hd h3
  exact ⟨t, h0, h1, by linarith, by linarith⟩

/-- `y` is an end of the line. -/
def End (f : Fin k → ℝ) (y : Fin k) : Prop := (∀ x, x ≠ y → f y < f x) ∨ ∀ x, x ≠ y → f x < f y

/-- No robot is between `y` and `m`. -/
def Adj (f : Fin k → ℝ) (y m : Fin k) : Prop :=
  ∀ x, ¬ (f y < f x ∧ f x < f m) ∧ ¬ (f m < f x ∧ f x < f y)

/-- `m` is next to an end and not an end: only these robots leave the line. -/
def Mov (f : Fin k → ℝ) (m : Fin k) : Prop := ¬ End f m ∧ ∃ e, e ≠ m ∧ End f e ∧ Adj f e m

theorem low_mov (hf : Function.Injective f) {a b e e' : Fin k} (he : ∀ x, x ≠ e → f e < f x)
    (he' : ∀ x, x ≠ e' → f e' < f x) (ha : e ≠ a) (hb : e' ≠ b) (h1 : Adj f e a)
    (h2 : Adj f e' b) : a = b := by
  have hee : e = e' := by
    by_contra hn
    exact lt_asymm (he e' (Ne.symm hn)) (he' e hn)
  subst hee
  by_contra hn
  rcases lt_or_gt_of_ne (hf.ne hn) with h | h
  · exact (h2 a).1 ⟨he a ha.symm, h⟩
  · exact (h1 b).1 ⟨he b hb.symm, h⟩

theorem high_mov (hf : Function.Injective f) {a b e e' : Fin k} (he : ∀ x, x ≠ e → f x < f e)
    (he' : ∀ x, x ≠ e' → f x < f e') (ha : e ≠ a) (hb : e' ≠ b) (h1 : Adj f e a)
    (h2 : Adj f e' b) : a = b := by
  have hee : e = e' := by
    by_contra hn
    exact lt_asymm (he e' (Ne.symm hn)) (he' e hn)
  subst hee
  by_contra hn
  rcases lt_or_gt_of_ne (hf.ne hn) with h | h
  · exact (h1 b).2 ⟨h, he b hb.symm⟩
  · exact (h2 a).2 ⟨h, he a ha.symm⟩

/-- **At most two robots leave the line.** -/
theorem two_mov (hf : Function.Injective f) {a b c : Fin k} (ha : Mov f a) (hb : Mov f b)
    (hc : Mov f c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨-, e1, n1, h1 | h1, j1⟩ := ha <;> obtain ⟨-, e2, n2, h2 | h2, j2⟩ := hb <;>
    obtain ⟨-, e3, n3, h3 | h3, j3⟩ := hc
  · exact Or.inl (low_mov hf h1 h2 n1 n2 j1 j2)
  · exact Or.inl (low_mov hf h1 h2 n1 n2 j1 j2)
  · exact Or.inr (Or.inl (low_mov hf h1 h3 n1 n3 j1 j3))
  · exact Or.inr (Or.inr (high_mov hf h2 h3 n2 n3 j2 j3))
  · exact Or.inr (Or.inr (low_mov hf h2 h3 n2 n3 j2 j3))
  · exact Or.inr (Or.inl (high_mov hf h1 h3 n1 n3 j1 j3))
  · exact Or.inl (high_mov hf h1 h2 n1 n2 j1 j2)
  · exact Or.inl (high_mov hf h1 h2 n1 n2 j1 j2)

theorem sides (hf : Function.Injective f) {m : Fin k} (hm : ¬ End f m) :
    ∃ a b, f a < f m ∧ f m < f b := by
  unfold End at hm
  push Not at hm
  obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hm
  exact ⟨a, b, lt_of_le_of_ne h1 (hf.ne ha), lt_of_le_of_ne h2 (hf.ne hb).symm⟩

theorem line_inj {c : Config k} (hd : d ≠ 0) (hf : Function.Injective f)
    (hps : ∀ i, c i = pt q d (f i) (h i)) : Function.Injective c := by
  intro i j e
  rw [hps, hps] at e
  exact hf (pt_eq hd e).1

/-- The robots are off the line exactly if one of them is. -/
theorem line_planar {c : Config k} (hd : d ≠ 0) (hf : Function.Injective f)
    (hps : ∀ i, c i = pt q d (f i) (h i)) (hmv : ∀ i, h i ≠ 0 → Mov f i) :
    PlanarC c ↔ ∃ i, h i ≠ 0 := by
  constructor
  · rintro ⟨x, y, w, h0⟩
    by_contra hn
    push Not at hn
    apply h0
    rw [hps, hps, hps, pt_sub, pt_sub, hn, hn, hn, sub_self, zero_smul, add_zero, add_zero]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]
    ring
  · rintro ⟨i, hi⟩
    have hM := hmv _ hi
    obtain ⟨a, b, ha, hb⟩ := sides hf hM.1
    by_contra hP
    have hinj := line_inj hd hf hps
    have hai : a ≠ i := fun e => by rw [e] at ha; exact lt_irrefl _ ha
    have hbi : b ≠ i := fun e => by rw [e] at hb; exact lt_irrefl _ hb
    obtain ⟨-, e, hei, he, -⟩ := hM
    have he0 : h e = 0 := by
      by_contra hn; exact (hmv _ hn).1 he
    -- the end `e`, the robot `i` and a robot on the other side of `i`
    have key : ∀ x, x ≠ i → x ≠ e → (f x - f e) * h i = (f i - f e) * h x → h x ≠ 0 := by
      intro x hx hxe e1 e2
      rw [e2, mul_zero] at e1
      rcases mul_eq_zero.1 e1 with e3 | e3
      · exact hxe (hf (by linarith))
      · exact hi e3
    have col : ∀ x, (f x - f e) * h i = (f i - f e) * h x := by
      intro x
      by_contra hn
      apply hP
      refine ⟨x, i, e, ?_⟩
      rw [hps, hps, hps, pt_sub, pt_sub, he0, sub_zero, sub_zero]
      have hN : 0 < d 0 * d 0 + d 1 * d 1 := by
        by_contra h9
        apply hd
        have h1 : d 0 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
        have h2 : d 1 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
        ext n
        fin_cases n
        · exact h1
        · exact h2
      have e4 : cross ((f x - f e) • d + h x • up d) ((f i - f e) • d + h i • up d) =
          (d 0 * d 0 + d 1 * d 1) * ((f x - f e) * h i - (f i - f e) * h x) := by
        simp only [cross, up, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul]
        ring
      rw [e4]
      exact mul_ne_zero hN.ne' (sub_ne_zero.2 hn)
    -- the farthest robot on the other side is an end, so it is on the line
    obtain ⟨u, hue, hu⟩ : ∃ u, u ≠ e ∧ End f u := by
      rcases he with he | he
      · obtain ⟨u, -, hu⟩ := Finset.univ.exists_max_image f ⟨i, Finset.mem_univ _⟩
        refine ⟨u, fun e9 => ?_, Or.inr fun x hx =>
          lt_of_le_of_ne (hu x (Finset.mem_univ _)) (hf.ne hx)⟩
        have := he i (Ne.symm hei); have := hu i (Finset.mem_univ _); rw [e9] at this; linarith
      · obtain ⟨u, -, hu⟩ := Finset.univ.exists_min_image f ⟨i, Finset.mem_univ _⟩
        refine ⟨u, fun e9 => ?_, Or.inl fun x hx =>
          lt_of_le_of_ne (hu x (Finset.mem_univ _)) (hf.ne hx).symm⟩
        have := he i (Ne.symm hei); have := hu i (Finset.mem_univ _); rw [e9] at this; linarith
    have hui : u ≠ i := fun e9 => (hmv _ hi).1 (e9 ▸ hu)
    exact (hmv _ (key u hui hue (col u))).1 hu

/-- **The invariant of the line phase**: robot `i` keeps its place `f i` on the line; it is at
height `h i` and goes to height `h' i`. -/
structure LCore (q d : P) (f h h' : Fin k → ℝ) (S : St k) : Prop where
  /-- the pending light may follow the light shown -/
  tr : ∀ i, Nx (S.lt i) (S.nl i)
  /-- the positions -/
  ps : ∀ i, S.pos i = pt q d (f i) (h i)
  /-- the destinations -/
  ds : ∀ i, S.dst i = pt q d (f i) (h' i)
  /-- only robots next to an end leave the line -/
  mov : ∀ i, h' i ≠ 0 → Mov f i
  /-- they go away from the line -/
  z : ∀ i, h' i = 0 → h i = 0
  /-- they stay on one side -/
  sg : ∀ i, 0 ≤ h i * h' i
  /-- a robot with a move to make shows or will show `L` -/
  rs : ∀ i, S.nl i ≠ L → h' i = h i
  /-- `L` means that the robot leaves the line -/
  nL : ∀ i, S.nl i = L → h' i ≠ 0
  /-- `E` is shown by ends only -/
  en : ∀ i, S.nl i = E → End f i
  /-- `E` is shown by ends only -/
  enl : ∀ i, S.lt i = E → End f i
  /-- on one line nobody waits -/
  pl : (∀ i, h i = 0) → ∀ i, rank (S.nl i) = 0
  /-- off the line some robot has a move to make -/
  act : (∃ i, h i ≠ 0) → ∃ m, h' m ≠ h m
  /-- a neighbour of a robot with a move to make stays on the first level -/
  c1 : ∀ m, h' m ≠ h m → ∀ y, y ≠ m → Adj f y m → rank (S.nl y) ≤ 1
  /-- the other robot that leaves the line too, if they are not on different sides -/
  c2 : ∀ m, h' m ≠ h m → ∀ y, Mov f y → y ≠ m → (h m = 0 ∨ 0 ≤ h' m * h y) → rank (S.nl y) ≤ 1
  /-- every robot stays on the second level -/
  c3 : ∀ m, h' m ≠ h m → ∀ y, rank (S.nl y) ≤ 2

namespace LCore

theorem mv (H : LCore q d f h h' S) {i : Fin k} (hi : h i ≠ 0) : Mov f i :=
  H.mov i fun e => hi (H.z i e)

theorem inj (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) :
    Function.Injective S.pos := line_inj hd hf H.ps

theorem planar_iff (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) :
    PlanarC S.pos ↔ ∃ i, h i ≠ 0 :=
  line_planar hd hf H.ps fun _ hi => H.mv hi

/-- What a robot that hides `m` from `y` satisfies. -/
theorem blk (H : LCore q d f h h' S) (hd : d ≠ 0) {x y m : Fin k}
    (hx : S.pos x ∈ openSegment ℝ (S.pos y) (S.pos m)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ f x = f y + t * (f m - f y) ∧ h x = h y + t * (h m - h y) := by
  rw [H.ps, H.ps, H.ps] at hx
  exact pt_between hd hx

theorem sees_adj (H : LCore q d f h h' S) (hd : d ≠ 0) {y m : Fin k}
    (hf : Function.Injective f) (hne : y ≠ m) (ha : Adj f y m) : SeesOpaque S.pos y m := by
  intro x _ _ hx
  obtain ⟨t, h0, h1, h2, -⟩ := H.blk hd hx
  rcases lt_or_gt_of_ne (hf.ne hne) with hl | hl
  · exact (ha x).1 ⟨by nlinarith, by nlinarith⟩
  · exact (ha x).2 ⟨by nlinarith, by nlinarith⟩

theorem pend_ne (H : LCore q d f h h' S) {m : Fin k} (hm : h' m ≠ h m) : h' m ≠ 0 := fun e =>
  hm (by rw [e, H.z m e])

/-- The two robots that leave the line see each other, unless they are on different sides. -/
theorem sees_mov (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i m : Fin k}
    (hP : ∃ a, h a ≠ 0) (hm : h' m ≠ h m) (hi : Mov f i) (him : i ≠ m)
    (hc : h m = 0 ∨ 0 ≤ h' m * h i) : SeesOpaque S.pos i m := by
  intro x hxi hxm hx
  obtain ⟨t, h0, h1, -, h3⟩ := H.blk hd hx
  have hMm := H.mov m (H.pend_ne hm)
  have hx0 : h x = 0 := by
    by_contra hn
    rcases two_mov hf (H.mv hn) hi hMm with e | e | e
    · exact hxi e
    · exact hxm e
    · exact him e
  by_cases hm0 : h m = 0
  · have hi0 : h i = 0 := by
      rw [hx0, hm0] at h3
      have : (1 - t) * h i = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    obtain ⟨a, ha⟩ := hP
    rcases two_mov hf (H.mv ha) hi hMm with e | e | e
    · exact ha (e ▸ hi0)
    · exact ha (e ▸ hm0)
    · exact him e
  · have h4 := hc.resolve_left hm0
    have h5 : 0 < h m * h' m := lt_of_le_of_ne (H.sg m) (mul_ne_zero hm0 (H.pend_ne hm)).symm
    have h6 : (1 - t) * (h' m * h i) + t * (h m * h' m) = 0 := by
      rw [hx0] at h3
      linear_combination (-h' m) * h3
    have h7 := mul_nonneg (show 0 ≤ 1 - t by linarith) h4
    have h8 := mul_pos h0 h5
    linarith

/-- **Every robot sees a robot on a low level** while some robot has a move to make. -/
theorem sees_low (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i m : Fin k}
    (hP : ∃ a, h a ≠ 0) (hm : h' m ≠ h m) (him : i ≠ m) :
    ∃ w, SeesOpaque S.pos i w ∧ rank (S.nl w) ≤ 1 := by
  have hMm := H.mov m (H.pend_ne hm)
  have hLm : S.nl m = L := by
    by_contra e; exact hm (H.rs m e)
  by_cases hs : SeesOpaque S.pos i m
  · exact ⟨m, hs, by rw [hLm]; decide⟩
  by_cases hi0 : h i = 0
  · by_cases hm0 : h m = 0
    · obtain ⟨a, ha⟩ := hP
      have ham : a ≠ m := fun e => ha (e ▸ hm0)
      refine ⟨a, fun x hxi hxa hx => ?_, H.c2 m hm a (H.mv ha) ham (Or.inl hm0)⟩
      obtain ⟨t, h0, h1, -, h3⟩ := H.blk hd hx
      have hx0 : h x ≠ 0 := by
        rw [h3, hi0]
        intro e
        have : t * h a = 0 := by linarith
        exact ha ((mul_eq_zero.1 this).resolve_left h0.ne')
      rcases two_mov hf (H.mv hx0) (H.mv ha) hMm with e | e | e
      · exact hxa e
      · exact hx0 (e ▸ hm0)
      · exact ham e
    · unfold SeesOpaque at hs
      push Not at hs
      obtain ⟨x, hxi, hxm, hx⟩ := hs
      obtain ⟨t, h0, h1, h2, h3⟩ := H.blk hd hx
      have hxv : h x = t * h m := by rw [h3, hi0]; ring
      have hx0 : h x ≠ 0 := by rw [hxv]; exact mul_ne_zero h0.ne' hm0
      refine ⟨x, fun y hyi hyx hy => ?_, H.c2 m hm x (H.mv hx0) hxm (Or.inr ?_)⟩
      · obtain ⟨t', h0', h1', h2', h3'⟩ := H.blk hd hy
        have hy0 : h y ≠ 0 := by
          have : h y = t' * h x := by rw [h3', hi0]; ring
          rw [this]; exact mul_ne_zero h0'.ne' hx0
        rcases two_mov hf (H.mv hy0) (H.mv hx0) hMm with e | e | e
        · exact hyx e
        · rw [e, h2] at h2'
          have h9 : (1 - t' * t) * (f m - f i) = 0 := by linear_combination h2'
          have h10 : t' * t < 1 := by nlinarith
          rcases mul_eq_zero.1 h9 with h11 | h11
          · linarith
          · exact him (hf (by linarith))
        · exact hxm e
      · rw [hxv]
        have := mul_nonneg h0.le (H.sg m)
        linarith
  · have hMi := H.mv hi0
    have hc : ¬ (h m = 0 ∨ 0 ≤ h' m * h i) := fun e => hs (H.sees_mov hd hf hP hm hMi him e)
    push Not at hc
    obtain ⟨-, e, hem, he, hadj⟩ := hMm
    have he0 : h e = 0 := by
      by_contra hn; exact (H.mv hn).1 he
    refine ⟨e, fun x hxi hxe hx => ?_, H.c1 m hm e hem hadj⟩
    obtain ⟨t, h0, h1, -, h3⟩ := H.blk hd hx
    have hxv : h x = (1 - t) * h i := by rw [h3, he0]; ring
    have hx0 : h x ≠ 0 := by rw [hxv]; exact mul_ne_zero (by linarith) hi0
    rcases two_mov hf (H.mv hx0) hMi (H.mov m (H.pend_ne hm)) with e | e | e
    · exact hxi e
    · have h5 := H.sg m
      rw [← e, hxv, e] at h5
      have h6 := mul_neg_of_pos_of_neg (show 0 < 1 - t by linarith) hc.2
      linarith
    · exact him e

theorem sees_side (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i a : Fin k}
    (h0 : ∀ j, h j = 0) (hai : a ≠ i) :
    ∃ b, SeesOpaque S.pos i b ∧ ∃ μ : ℝ, 0 < μ ∧ f b - f i = μ * (f a - f i) := by
  obtain ⟨b, hb, hs, μ, h1, h2, h3⟩ := Shared.seen_first_common k S.pos (H.inj hd hf) i a hai
  refine ⟨b, hs, μ, h1, ?_⟩
  rw [H.ps, H.ps, H.ps, pt_sub, pt_sub, h0, h0, h0, sub_self, zero_smul, add_zero, add_zero,
    smul_smul, ← sub_eq_zero, ← sub_smul] at h3
  have := (smul_eq_zero.1 h3).resolve_right hd
  linarith

/-- A robot on the line that sees one robot is an end. -/
theorem lone_end (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i : Fin k}
    (h0 : ∀ j, h j = 0) (hL : Lone (S.pos i) (cpts (view S.pos S.lt i))) : End f i := by
  by_contra hE
  obtain ⟨a, b, ha, hb⟩ := sides hf hE
  obtain ⟨a', sa, μ, h1, h2⟩ := H.sees_side hd hf (i := i) (a := a) h0
    (fun e => by rw [e] at ha; exact lt_irrefl _ ha)
  obtain ⟨b', sb, ν, h3, h4⟩ := H.sees_side hd hf (i := i) (a := b) h0
    (fun e => by rw [e] at hb; exact lt_irrefl _ hb)
  have ha' : f a' < f i := by nlinarith
  have hb' : f i < f b' := by nlinarith
  obtain ⟨p, -, -, hp⟩ := hL
  rw [cpts_view] at hp
  have hinj := H.inj hd hf
  have e1 := hp _ (mem_pts_gview.2 ⟨a', Or.inr sa, rfl⟩)
  have e2 := hp _ (mem_pts_gview.2 ⟨b', Or.inr sb, rfl⟩)
  rcases e1 with e1 | e1
  · rw [hinj e1] at ha'; exact lt_irrefl _ ha'
  rcases e2 with e2 | e2
  · rw [hinj e2] at hb'; exact lt_irrefl _ hb'
  rw [hinj (e1.trans e2.symm)] at ha'
  linarith

/-- An end of the line sees one robot. -/
theorem end_lone (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i a : Fin k}
    (h0 : ∀ j, h j = 0) (hai : a ≠ i) (hE : End f i) :
    Lone (S.pos i) (cpts (view S.pos S.lt i)) := by
  obtain ⟨b, sb, μ, h1, h2⟩ := H.sees_side hd hf h0 hai
  have hinj := H.inj hd hf
  have hbi : b ≠ i := by
    rintro rfl
    rw [sub_self] at h2
    exact hai (hf (by have := (mul_eq_zero.1 h2.symm).resolve_left h1.ne'; linarith))
  rw [cpts_view]
  refine ⟨S.pos b, mem_pts_gview.2 ⟨b, Or.inr sb, rfl⟩, hinj.ne hbi, ?_⟩
  intro x hx
  obtain ⟨c, hc | hc, rfl⟩ := mem_pts_gview.1 hx
  · left; rw [hc]
  by_cases hci : c = i
  · left; rw [hci]
  by_cases hcb : c = b
  · right; rw [hcb]
  exfalso
  have on : ∀ x, S.pos x = q + f x • d := fun x => by
    rw [H.ps, h0]; unfold pt; rw [zero_smul, add_zero]
  have mem : ∀ x y, (f i < f x ∧ f x < f y ∨ f y < f x ∧ f x < f i) →
      S.pos x ∈ openSegment ℝ (S.pos i) (S.pos y) := by
    rintro x y (⟨e1, e2⟩ | ⟨e1, e2⟩)
    · rw [on, on, on]; exact mem_openSegment_line e1 e2
    · rw [on, on, on, openSegment_symm]; exact mem_openSegment_line e1 e2
  rcases hE with hE | hE <;> have e1 := hE b hbi <;> have e2 := hE c hci <;>
    rcases lt_or_gt_of_ne (hf.ne hcb) with e3 | e3
  · exact sb c hci hcb (mem _ _ (Or.inl ⟨e2, e3⟩))
  · exact hc b hbi (Ne.symm hcb) (mem _ _ (Or.inl ⟨e1, e3⟩))
  · exact hc b hbi (Ne.symm hcb) (mem _ _ (Or.inr ⟨e3, e1⟩))
  · exact sb c hci hcb (mem _ _ (Or.inr ⟨e3, e2⟩))

theorem mid_of (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i : Fin k}
    (h0 : ∀ j, h j = 0) (hE : ¬ End f i) : Mid (S.pos i) (cpts (view S.pos S.lt i)) := by
  obtain ⟨a, b, ha, hb⟩ := sides hf hE
  obtain ⟨a', sa, μ, h1, h2⟩ := H.sees_side hd hf (i := i) (a := a) h0
    (fun e => by rw [e] at ha; exact lt_irrefl _ ha)
  obtain ⟨b', sb, ν, h3, h4⟩ := H.sees_side hd hf (i := i) (a := b) h0
    (fun e => by rw [e] at hb; exact lt_irrefl _ hb)
  have ha' : f a' < f i := by nlinarith
  have hb' : f i < f b' := by nlinarith
  rw [cpts_view]
  refine ⟨_, mem_pts_gview.2 ⟨a', Or.inr sa, rfl⟩, _, mem_pts_gview.2 ⟨b', Or.inr sb, rfl⟩,
    (H.inj hd hf).ne (fun e => by rw [e] at ha'; linarith), ?_⟩
  have on : ∀ x, S.pos x = q + f x • d := fun x => by
    rw [H.ps, h0]; unfold pt; rw [zero_smul, add_zero]
  rw [on, on, on]
  exact mem_openSegment_line ha' hb'

/-- On one line a robot that sees another one is next to it. -/
theorem adj_of_sees (H : LCore q d f h h' S) {i e : Fin k} (h0 : ∀ j, h j = 0)
    (hs : SeesOpaque S.pos i e) : Adj f e i := by
  have on : ∀ x, S.pos x = q + f x • d := fun x => by
    rw [H.ps, h0]; unfold pt; rw [zero_smul, add_zero]
  intro x
  constructor <;> rintro ⟨h1, h2⟩ <;>
    refine hs x (fun e => by rw [e] at h1 h2; linarith) (fun e => by rw [e] at h1 h2; linarith) ?_
  · rw [on, on, on, openSegment_symm]; exact mem_openSegment_line h1 h2
  · rw [on, on, on]; exact mem_openSegment_line h1 h2

/-- A *Look* off the line: the robot stays, and stays on the second level. -/
theorem look_off (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i : Fin k}
    {out : Fin 15 × P} (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i)
    (ha : Allowed τ (S.pos i) (S.lt i) (view S.pos S.lt i) out) (hP : ∃ a, h a ≠ 0) :
    out.1 ≠ L ∧ out.1 ≠ E ∧ rank out.1 ≤ 2 ∧ out.2 = S.dst i := by
  have hcol := ha.colour
  have hpl := next_planar (q := S.lt i) ((planar_view (l := S.lt) (i := i) (H.inj hd hf)).2
    ((H.planar_iff hd hf).2 hP))
  rw [← hcol] at hpl
  obtain ⟨m, hm⟩ := H.act hP
  have hii : h' i = h i := by
    rw [H.ps, H.ds] at h2; exact (pt_eq hd h2).2
  have him : i ≠ m := fun e => hm (e ▸ hii)
  have hr : rank out.1 ≤ 2 := by
    by_contra hn
    rw [hcol] at hn
    rcases next_three (not_le.1 hn) with h3 | h3
    · have := H.c3 m hm i; rw [h1] at this; omega
    · obtain ⟨w, hw, hw1⟩ := H.sees_low hd hf hP hm him
      have h4 := only_view.1 h3 w (Or.inr hw)
      have h5 := nx_rank _ _ (H.tr w)
      omega
  refine ⟨hpl.2.1, hpl.2.2, hr, ?_⟩
  rw [h2]
  refine ha.stay hpl.2.1 (fun e => ?_) (fun e => ?_) <;> rw [e] at hr <;>
    exact absurd hr (by decide)

/-- A *Look* in the line phase. -/
theorem look (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i : Fin k}
    {out : Fin 15 × P} (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i)
    (ha : Allowed τ (S.pos i) (S.lt i) (view S.pos S.lt i) out) :
    ∃ h₁, LCore q d f h h₁
      ⟨S.pos, S.lt, Function.update S.dst i out.2, Function.update S.nl i out.1⟩ := by
  have hcol := ha.colour
  have hnx : Nx (S.lt i) out.1 := by rw [hcol]; exact next_nx
  have hii : h' i = h i := by
    rw [H.ps, H.ds] at h2; exact (pt_eq hd h2).2
  have hinj := H.inj hd hf
  have htr : ∀ j, Nx (S.lt j) (Function.update S.nl i out.1 j) := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hnx
    · rw [Function.update_of_ne hj]; exact H.tr j
  by_cases hP : ∃ a, h a ≠ 0
  · -- off the line
    obtain ⟨hL, hE, hr, hs⟩ := H.look_off hd hf h1 h2 ha hP
    have hlow : ∀ m, h' m ≠ h m → SeesOpaque S.pos i m → rank (S.nl i) ≤ 1 → rank out.1 ≤ 1 := by
      intro m hm hsee hi1
      by_contra hn
      rw [hcol] at hn
      rcases next_two (not_le.1 hn) with h3 | h3
      · rw [h1] at hi1; omega
      · have h4 := only_view.1 h3 m (Or.inr hsee)
        have h5 := nx_rank _ _ (H.tr m)
        have hLm : S.nl m = L := by
          by_contra e; exact hm (H.rs m e)
        rw [hLm] at h5
        have : rank L = 0 := by decide
        omega
    refine ⟨h', ?_⟩
    rw [hs, Function.update_eq_self]
    refine ⟨htr, H.ps, H.ds, H.mov, H.z, H.sg, fun j => ?_, fun j => ?_, fun j => ?_, H.enl,
      fun h0 => ?_, H.act, fun m hm y hym hadj => ?_, fun m hm y hy hym hc => ?_,
      fun m hm y => ?_⟩
    · by_cases hj : j = i
      · subst hj; exact fun _ => hii
      · simp only [Function.update_of_ne hj]; exact H.rs j
    · by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact fun e => absurd e hL
      · simp only [Function.update_of_ne hj]; exact H.nL j
    · by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact fun e => absurd e hE
      · simp only [Function.update_of_ne hj]; exact H.en j
    · obtain ⟨a, ha0⟩ := hP; exact absurd (h0 a) ha0
    · by_cases hj : y = i
      · subst hj; simp only [Function.update_self]
        exact hlow m hm (H.sees_adj hd hf hym hadj) (H.c1 m hm y hym hadj)
      · simp only [Function.update_of_ne hj]; exact H.c1 m hm y hym hadj
    · by_cases hj : y = i
      · subst hj; simp only [Function.update_self]
        exact hlow m hm (H.sees_mov hd hf hP hm hy hym hc) (H.c2 m hm y hy hym hc)
      · simp only [Function.update_of_ne hj]; exact H.c2 m hm y hy hym hc
    · by_cases hj : y = i
      · subst hj; simp only [Function.update_self]; exact hr
      · simp only [Function.update_of_ne hj]; exact H.c3 m hm y
  -- on the line
  push Not at hP
  have hnP : ¬ Planar (S.pos i) (cpts (view S.pos S.lt i)) := by
    rw [planar_view hinj, H.planar_iff hd hf]
    push Not
    exact hP
  have hr0 := H.pl hP
  have hiL : S.lt i ≠ L := fun e => H.nL i (h1.trans e) (hii.trans (hP i))
  have hro : rank out.1 = 0 := by
    rw [hcol]; exact next_low hnP (by rw [← h1]; exact hr0 i) hiL
  have hrk : ∀ j, rank (Function.update S.nl i out.1 j) = 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact hro
    · rw [Function.update_of_ne hj]; exact hr0 j
  have hen : ∀ j, Function.update S.nl i out.1 j = E → End f j := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      intro e
      rcases next_E (hcol ▸ e) with e' | e'
      · exact H.enl j e'
      · exact H.lone_end hd hf hP e'
    · rw [Function.update_of_ne hj]; exact H.en j
  by_cases hL : out.1 = L
  swap
  · have hs : out.2 = S.dst i := by
      rw [h2]
      refine ha.stay hL (fun e => ?_) (fun e => ?_) <;> rw [e] at hro <;>
        exact absurd hro (by decide)
    refine ⟨h', ?_⟩
    rw [hs, Function.update_eq_self]
    refine ⟨htr, H.ps, H.ds, H.mov, H.z, H.sg, fun j => ?_, fun j => ?_, hen, H.enl,
      fun _ => hrk, H.act, fun m hm y _ _ => ?_, fun m hm y _ _ _ => ?_, fun m hm y => ?_⟩
    · by_cases hj : j = i
      · subst hj; exact fun _ => hii
      · simp only [Function.update_of_ne hj]; exact H.rs j
    · by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact fun e => absurd e hL
      · simp only [Function.update_of_ne hj]; exact H.nL j
    all_goals exact (hrk y).le.trans (by omega)
  -- the robot leaves the line
  obtain ⟨-, e | ⟨hZ, hsh⟩⟩ := next_L (hcol ▸ hL)
  · exact absurd e hiL
  obtain ⟨e, hse, hE⟩ := shows_view.1 hsh
  have hei : e ≠ i := by
    rintro rfl; rw [hZ] at hE; exact absurd hE (by decide)
  obtain ⟨a, ha', b, hb', hab, hmid, hxne, hperp⟩ := ha.line hL
  rw [cpts_view] at ha' hb'
  obtain ⟨a, -, rfl⟩ := mem_pts_gview.1 ha'
  obtain ⟨b, -, rfl⟩ := mem_pts_gview.1 hb'
  have hnE : ¬ End f i := by
    intro hEi
    obtain ⟨t, t0, t1, t2, -⟩ := H.blk hd hmid
    have hfab : f a ≠ f b := fun e => hab (by rw [hf e])
    rcases lt_or_gt_of_ne hfab with h3 | h3
    · have h4 : f a < f i := by nlinarith
      have h5 : f i < f b := by nlinarith
      rcases hEi with hEi | hEi
      · exact lt_asymm h4 (hEi a fun e => by rw [e] at h4; exact lt_irrefl _ h4)
      · exact lt_asymm h5 (hEi b fun e => by rw [e] at h5; exact lt_irrefl _ h5)
    · have h4 : f i < f a := by nlinarith
      have h5 : f b < f i := by nlinarith
      rcases hEi with hEi | hEi
      · exact lt_asymm h5 (hEi b fun e => by rw [e] at h5; exact lt_irrefl _ h5)
      · exact lt_asymm h4 (hEi a fun e => by rw [e] at h4; exact lt_irrefl _ h4)
  have hMi : Mov f i := ⟨hnE, e, hei, H.enl e hE, H.adj_of_sees hP (hse.resolve_left hei)⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, out.2 = pt q d (f i) x := by
    have hfab : f b - f a ≠ 0 := sub_ne_zero.2 fun e => hab (by rw [hf e])
    rw [H.ps b, H.ps a, pt_sub, hP, hP, sub_self, zero_smul, add_zero] at hperp
    set v := out.2 - S.pos i with hv
    have h3 : v 0 * d 0 + v 1 * d 1 = 0 := by
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        PiLp.smul_apply, smul_eq_mul] at hperp
      refine (mul_eq_zero.1 (?_ : (f b - f a) * (v 0 * d 0 + v 1 * d 1) = 0)).resolve_left hfab
      linarith
    have hup : up d ≠ 0 := fun e => by
      have := (up_coord hd (a := 0) (b := 1) (by rw [e]; simp)).2
      exact one_ne_zero this
    obtain ⟨x, hx⟩ := parallel_of_cross hup (v := v) (by
      simp only [cross, up, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith)
    refine ⟨x, ?_⟩
    have : out.2 = S.pos i + v := by rw [hv]; abel
    rw [this, hx, H.ps, hP]
    unfold pt
    module
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hxne
    rw [hx, H.ps, hP]
  refine ⟨Function.update h' i x, htr, H.ps, fun j => ?_, fun j => ?_, fun j _ => hP j, fun j => ?_,
    fun j => ?_, fun j => ?_, hen, H.enl, fun _ => hrk, fun hh => ?_, fun m hm y _ _ => ?_,
    fun m hm y _ _ _ => ?_, fun m hm y => ?_⟩
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact hx
    · simp only [Function.update_of_ne hj]; exact H.ds j
  · by_cases hj : j = i
    · subst hj; exact fun _ => hMi
    · simp only [Function.update_of_ne hj]; exact H.mov j
  · rw [hP j, zero_mul]
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact fun e => absurd hL e
    · simp only [Function.update_of_ne hj]; exact H.rs j
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact fun _ => hx0
    · simp only [Function.update_of_ne hj]; exact H.nL j
  · obtain ⟨a, ha0⟩ := hh; exact absurd (hP a) ha0
  all_goals exact (hrk y).le.trans (by omega)

theorem comp (H : LCore q d f h h' S) (i : Fin k) :
    LCore q d f h h' ⟨S.pos, Function.update S.lt i (S.nl i), S.dst, S.nl⟩ := by
  refine ⟨fun j => ?_, H.ps, H.ds, H.mov, H.z, H.sg, H.rs, H.nL, H.en, fun j => ?_, H.pl, H.act,
    H.c1, H.c2, H.c3⟩ <;> by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact nx_self _
  · simp only [Function.update_of_ne hj]; exact H.tr j
  · subst hj; simp only [Function.update_self]; exact H.en j
  · simp only [Function.update_of_ne hj]; exact H.enl j

/-- A part of a move in the line phase: either the phase goes on or a quiet state is reached. -/
theorem move (H : LCore q d f h h' S) (i : Fin k) (r : P)
    (hq : r ∈ segment ℝ (S.pos i) (S.dst i)) :
    ∃ h₁, (∀ j, h₁ j = 0 → h j = 0) ∧
      (LCore q d f h₁ h' ⟨Function.update S.pos i r, S.lt, S.dst, S.nl⟩ ∨
        ((∃ j, h₁ j ≠ 0) ∧ (∀ j, h' j = h₁ j) ∧ (∀ j, rank (S.nl j) ≤ 2) ∧
          ∀ j, Function.update S.pos i r j = pt q d (f j) (h₁ j))) := by
  rw [segment_eq_image'] at hq
  obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hq
  set y := h i + t * (h' i - h i) with hy
  have hr : S.pos i + t • (S.dst i - S.pos i) = pt q d (f i) y := by
    rw [H.ps, H.ds, pt_sub, hy]; unfold pt; module
  beta_reduce
  rw [hr]
  have hps : ∀ j, Function.update S.pos i (pt q d (f i) y) j =
      pt q d (f j) (Function.update h i y j) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
    · simp only [Function.update_of_ne hj]; exact H.ps j
  have hy0 : y = 0 → h i = 0 := by
    intro e
    by_contra hn
    have h3 : h' i ≠ 0 := fun e' => hn (H.z i e')
    have h4 : 0 < h i * h' i := lt_of_le_of_ne (H.sg i) (mul_ne_zero hn h3).symm
    have h5 : (1 - t) * (h i * h' i) + t * (h' i * h' i) = 0 := by
      linear_combination h' i * e
    have h6 : 0 < h' i * h' i := mul_self_pos.2 h3
    rcases t0.eq_or_lt with h7 | h7
    · rw [← h7] at h5; linarith
    · have := mul_pos h7 h6
      have := mul_nonneg (show 0 ≤ 1 - t by linarith) h4.le
      linarith
  have hz : ∀ j, Function.update h i y j = 0 → h j = 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact hy0
    · simp only [Function.update_of_ne hj]; exact fun e => e
  have heq : h' i = h i → y = h i := fun e => by rw [hy, e, sub_self, mul_zero, add_zero]
  have hpd : ∀ m, h' m ≠ Function.update h i y m → h' m ≠ h m := by
    intro m
    by_cases hm : m = i
    · subst hm; simp only [Function.update_self]
      exact fun e e' => e (by rw [heq e', e'])
    · simp only [Function.update_of_ne hm]; exact fun e => e
  refine ⟨Function.update h i y, hz, ?_⟩
  by_cases hact : (∃ j, Function.update h i y j ≠ 0) → ∃ m, h' m ≠ Function.update h i y m
  swap
  · right
    push Not at hact
    obtain ⟨⟨j, hj⟩, hall⟩ := hact
    obtain ⟨m, hm⟩ : ∃ m, h' m ≠ h m := by
      by_cases hji : h' i = h i
      · refine H.act ⟨j, fun e => hj ?_⟩
        by_cases hj' : j = i
        · subst hj'; rw [Function.update_self, heq hji, e]
        · rw [Function.update_of_ne hj', e]
      · exact ⟨i, hji⟩
    exact ⟨⟨j, hj⟩, hall, H.c3 m hm, hps⟩
  left
  refine ⟨H.tr, hps, H.ds, H.mov, fun j e => ?_, fun j => ?_, fun j e => ?_, H.nL, H.en, H.enl,
    fun h0 => H.pl fun j => hz j (h0 j), hact, fun m hm => H.c1 m (hpd m hm),
    fun m hm x hx hxm hc => ?_, fun m hm => H.c3 m (hpd m hm)⟩
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      rw [hy, e, H.z j e]; ring
    · simp only [Function.update_of_ne hj]; exact H.z j e
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      have e1 : y * h' j = (1 - t) * (h j * h' j) + t * (h' j * h' j) := by rw [hy]; ring
      rw [e1]
      exact add_nonneg (mul_nonneg (by linarith) (H.sg j)) (mul_nonneg t0 (mul_self_nonneg _))
    · simp only [Function.update_of_ne hj]; exact H.sg j
  · by_cases hj : j = i
    · subst hj; simp only [Function.update_self]
      rw [heq (H.rs j e)]; exact H.rs j e
    · simp only [Function.update_of_ne hj]; exact H.rs j e
  · by_cases hxi : x = i
    · subst hxi
      by_cases hL : S.nl x = L
      · show rank (S.nl x) ≤ 1
        rw [hL]; decide
      · simp only [Function.update_self, heq (H.rs x hL)] at hc
        rw [Function.update_of_ne (Ne.symm hxm)] at hc
        exact H.c2 m (hpd m hm) x hx hxm hc
    · simp only [Function.update_of_ne hxi] at hc
      exact H.c2 m (hpd m hm) x hx hxm (hc.imp_left (hz m))

/-- In the line phase all robots stay on the second level. -/
theorem low (H : LCore q d f h h' S) (i : Fin k) : rank (S.nl i) ≤ 2 := by
  by_cases hP : ∃ a, h a ≠ 0
  · obtain ⟨m, hm⟩ := H.act hP
    exact H.c3 m hm i
  · push Not at hP
    rw [H.pl hP i]; omega

/-- **One event of the line phase**: it goes on, or a quiet state is reached. -/
theorem step (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f)
    (hs : AStep τ S S') :
    (PlanarC S.pos → PlanarC S'.pos) ∧ ((∃ h₁ h₂, LCore q d f h₁ h₂ S') ∨
      (PlanarC S'.pos ∧ Function.Injective S'.pos ∧ (∀ i, S'.dst i = S'.pos i) ∧
        (∀ i, rank (S'.nl i) ≤ 2) ∧ ∀ i, Nx (S'.lt i) (S'.nl i))) := by
  cases hs with
  | stay => exact ⟨id, Or.inl ⟨h, h', H⟩⟩
  | look i out h1 h2 ha =>
    obtain ⟨h₁, H'⟩ := H.look hd hf h1 h2 ha
    exact ⟨id, Or.inl ⟨h, h₁, H'⟩⟩
  | comp i => exact ⟨id, Or.inl ⟨h, h', H.comp i⟩⟩
  | move i r h1 hq =>
    obtain ⟨h₁, hz, H' | ⟨hex, hall, hr, hps⟩⟩ := H.move i r hq
    · refine ⟨fun hP => (H'.planar_iff hd hf).2 ?_, Or.inl ⟨h₁, h', H'⟩⟩
      obtain ⟨a, ha⟩ := (H.planar_iff hd hf).1 hP
      exact ⟨a, fun e => ha (hz a e)⟩
    · have hP := (line_planar hd hf hps fun i hi => H.mov i (by rw [hall]; exact hi)).2 hex
      refine ⟨fun _ => hP, Or.inr ⟨hP, line_inj hd hf hps, fun j => ?_, hr, H.tr⟩⟩
      show S.dst j = Function.update S.pos i r j
      rw [hps, H.ds, hall]

/-- Off the line a robot without a move to make gets none. -/
theorem rest_keep (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f)
    (hs : AStep τ S S') (hP : PlanarC S.pos) {i : Fin k} (hi : S.dst i = S.pos i) :
    S'.dst i = S'.pos i := by
  cases hs with
  | stay => exact hi
  | look j out h1 h2 ha =>
    have := (H.look_off hd hf h1 h2 ha ((H.planar_iff hd hf).1 hP)).2.2.2
    show Function.update S.dst j out.2 i = S.pos i
    rw [this, Function.update_eq_self]; exact hi
  | comp j => exact hi
  | move j r h1 hq =>
    show S.dst i = Function.update S.pos j r i
    by_cases hj : i = j
    · subst hj
      rw [Function.update_self]
      rw [hi, segment_same] at hq
      rw [hi]; exact hq.symm
    · rw [Function.update_of_ne hj]; exact hi

theorem next_planar_ne (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f)
    {i : Fin k} (hP : PlanarC S.pos) : next (S.pos i) (S.lt i) (view S.pos S.lt i) ≠ Z := by
  have := (next_planar (q := S.lt i) ((planar_view (l := S.lt) (i := i) (H.inj hd hf)).2 hP)).1
  intro e
  rw [e] at this
  exact absurd this (by decide)

theorem nx_ne_Z : ∀ q q' : Fin 15, Nx q q' → q ≠ Z → q' ≠ Z := by decide

theorem rank_zero : ∀ q : Fin 15, rank q = 0 → q = Z ∨ q = E ∨ q = L := by decide

/-- An end leaves the colour `Z` at its first *Look*. -/
theorem end_look (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i a : Fin k}
    (hai : a ≠ i) (hE : End f i) : next (S.pos i) (S.lt i) (view S.pos S.lt i) ≠ Z := by
  by_cases hP : PlanarC S.pos
  · exact H.next_planar_ne hd hf hP
  by_cases hZ : S.lt i = Z
  · rw [H.planar_iff hd hf] at hP
    push Not at hP
    have := H.end_lone hd hf hP hai hE
    rw [hZ]
    exact next_Z_lone this
  · exact nx_ne_Z _ _ next_nx hZ

/-- A robot next to an end leaves the colour `Z` after the end has done so. -/
theorem mov_look (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i : Fin k}
    (hM : Mov f i) (hall : ∀ y, End f y → S.lt y ≠ Z) :
    next (S.pos i) (S.lt i) (view S.pos S.lt i) ≠ Z := by
  by_cases hP : PlanarC S.pos
  · exact H.next_planar_ne hd hf hP
  by_cases hZ : S.lt i = Z
  · rw [H.planar_iff hd hf] at hP
    push Not at hP
    obtain ⟨hnE, e, hei, he, hadj⟩ := hM
    have hsee : SeesOpaque S.pos i e := sees_symm (H.sees_adj hd hf hei hadj)
    have hr : rank (S.lt e) = 0 := Nat.le_zero.1 ((nx_rank _ _ (H.tr e)).trans (H.pl hP e).le)
    have heE : S.lt e = E := by
      rcases rank_zero _ hr with e1 | e1 | e1
      · exact absurd e1 (hall e he)
      · exact e1
      · exfalso
        have h3 := H.tr e
        rw [e1] at h3
        have h4 : S.nl e = L := by
          have h5 := H.pl hP e
          revert h3 h5
          generalize S.nl e = c
          revert c
          decide
        exact (H.mov e (H.nL e h4)).1 he
    have := next_Z_mid (H.mid_of hd hf hP hnE) (shows_view.2 ⟨e, Or.inr hsee, heE⟩)
    rw [hZ]
    exact this
  · exact nx_ne_Z _ _ next_nx hZ

/-- A robot next to an end that is idle and does not show `Z` has left the line. -/
theorem mov_done (H : LCore q d f h h' S) (hd : d ≠ 0) (hf : Function.Injective f) {i : Fin k}
    (hM : Mov f i) (hZ : S.lt i ≠ Z) (h1 : S.nl i = S.lt i) (h2 : S.dst i = S.pos i) :
    PlanarC S.pos := by
  rw [H.planar_iff hd hf]
  by_contra hP
  push Not at hP
  rcases rank_zero _ (h1 ▸ H.pl hP i) with e | e | e
  · exact hZ e
  · exact hM.1 (H.enl i e)
  · refine H.nL i (h1.trans e) ?_
    rw [H.ps, H.ds] at h2
    rw [(pt_eq hd h2).2, hP]

end LCore

/-- With three robots or more some robot is next to an end. -/
theorem exists_mov (hf : Function.Injective f) (hk : 3 ≤ k) : ∃ m, Mov f m := by
  classical
  obtain ⟨e, -, he⟩ := Finset.univ.exists_min_image f ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have he' : ∀ x, x ≠ e → f e < f x := fun x hx =>
    lt_of_le_of_ne (he x (Finset.mem_univ _)) (hf.ne hx).symm
  have hc : 2 ≤ (Finset.univ.erase e).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.erase e).exists_min_image f
    (Finset.card_pos.1 (by omega))
  have hme := Finset.ne_of_mem_erase hm
  obtain ⟨b, hb, hbm⟩ := Finset.exists_mem_ne (show 1 < (Finset.univ.erase e).card by omega) m
  have hbe := Finset.ne_of_mem_erase hb
  refine ⟨m, ?_, e, hme.symm, Or.inl he', fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rintro (h | h)
    · exact lt_asymm (h e hme.symm) (he' m hme)
    · exact absurd (hmin b hb) (not_le.2 (h b hbm))
  · have hxe : x ≠ e := fun h => by rw [h] at hx; exact lt_irrefl _ hx.1
    exact absurd (hmin x (Finset.mem_erase.2 ⟨hxe, Finset.mem_univ _⟩)) (not_le.2 hx.2)
  · exact lt_asymm (hx.1.trans hx.2) (he' m hme)

end Line

/-! ## Runs -/

section Runs
variable {τ : Targets} {k : ℕ} {start : Config k} {g : ℕ → GS k}

theorem step_ab (hg : IsRun τ start g) (t : ℕ) : AStep τ (ab (g t)) (ab (g (t + 1))) :=
  ab_step (hg.step t)

/-- At time `t` a quiet state has been reached. -/
def Past (τ : Targets) {k : ℕ} (g : ℕ → GS k) (t : ℕ) : Prop :=
  ∃ s ≤ t, Quiet (g s) ∧ Function.Injective (g s).pos ∧ PInv τ (g s).pos (ab (g t))

theorem Past.succ (hg : IsRun τ start g) {t : ℕ} (h : Past τ g t) : Past τ g (t + 1) := by
  obtain ⟨s, hs, hq, hi, hp⟩ := h
  exact ⟨s, by omega, hq, hi, hp.step hi hq.planar (step_ab hg t)⟩

theorem Past.mono (hg : IsRun τ start g) {t t' : ℕ} (h : Past τ g t) (ht : t ≤ t') :
    Past τ g t' := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact ih.succ hg

theorem past_of_quiet {t : ℕ} (hP : PlanarC (g t).pos) (hi : Function.Injective (g t).pos)
    (hd : ∀ i, dest (g t) i = (g t).pos i) (hr : ∀ i, rank (nlt (g t) i) ≤ 3)
    (htr : ∀ i, Nx ((g t).lt i) (nlt (g t) i)) : Past τ g t :=
  ⟨t, le_rfl, ⟨hP, fun j => (nx_rank _ _ (htr j)).trans (hr j), hd⟩, hi,
    Or.inl (mInv_quiet (S := ab (g t)) htr hr hd)⟩

theorem past_zero (hg : IsRun τ start g) (hinj : Function.Injective start)
    (hP : PlanarC start) : Past τ g 0 := by
  apply past_of_quiet <;> rw [hg.init]
  · exact hP
  · exact hinj
  · exact fun i => rfl
  · exact fun i => by show rank Z ≤ 3; decide
  · exact fun i => nx_self _

/-- The state at time `t` is in the line phase. -/
def OnLine (q d : P) {k : ℕ} (f : Fin k → ℝ) (S : St k) : Prop := ∃ h h', LCore q d f h h' S

/-- **Every state is in the line phase or after a quiet state.** -/
theorem line_or_past (hg : IsRun τ start g) (hk : 2 ≤ k) (hinj : Function.Injective start)
    (hP : ¬ PlanarC start) : ∃ (q d : P) (f : Fin k → ℝ), d ≠ 0 ∧ Function.Injective f ∧
      ∀ t, OnLine q d f (ab (g t)) ∨ Past τ g t := by
  obtain ⟨d, f, hd, hf, hs⟩ := line_coord hinj hP (i₀ := ⟨0, by omega⟩) (j₀ := ⟨1, by omega⟩)
    (by simp)
  refine ⟨start ⟨0, by omega⟩, d, f, hd, hf, fun t => ?_⟩
  induction t with
  | zero =>
    left
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    have hpt : ∀ i, start i = pt (start ⟨0, by omega⟩) d (f i) 0 := fun i => by
      unfold pt; rw [zero_smul, add_zero]; exact hs i
    rw [hg.init]
    refine ⟨fun i => nx_self _, hpt, hpt, fun i h => absurd rfl h, fun _ _ => rfl,
      fun i => by simp, fun _ _ => rfl, fun i h => ?_, fun i h => ?_, fun i h => ?_, fun _ i => rfl,
      fun ⟨i, h⟩ => absurd rfl h, fun m h => absurd rfl h, fun m h => absurd rfl h,
      fun m h => absurd rfl h⟩
    · exact absurd (show Z = L from h) (by decide)
    · exact absurd (show Z = E from h) (by decide)
    · exact absurd (show Z = E from h) (by decide)
  | succ t ih =>
    rcases ih with ⟨h, h', H⟩ | ih
    · rcases (H.step hd hf (step_ab hg t)).2 with H' | ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inl H'
      · exact Or.inr (past_of_quiet h1 h2 h3 (fun i => (h4 i).trans (by omega)) h5)
    · exact Or.inr (ih.succ hg)

/-- **`SafeStmt` is proved**: no two robots share a point at any time. -/
theorem safe : SafeStmt := by
  intro τ _ k start hk hinj g hg t
  have hp : Past τ g t → Function.Injective (g t).pos := fun ⟨s, _, hq, hi, hp⟩ =>
    hp.inj hi hq.planar
  by_cases hP : PlanarC start
  · exact hp ((past_zero hg hinj hP).mono hg (Nat.zero_le t))
  · obtain ⟨q, d, f, hd, hf, hall⟩ := line_or_past hg hk hinj hP
    rcases hall t with ⟨h, h', H⟩ | h
    · exact H.inj hd hf
    · exact hp h

/-- **`ClassStmt` is proved** (I1): before a robot shows a class, all line moves are over. -/
theorem classStmt : ClassStmt := by
  intro τ _ k start hk hinj g hg t ⟨i, hi⟩
  have hp : Past τ g t → ∃ s ≤ t, Quiet (g s) := fun ⟨s, hs, hq, _⟩ => ⟨s, hs, hq⟩
  by_cases hP : PlanarC start
  · exact hp ((past_zero hg hinj hP).mono hg (Nat.zero_le t))
  · obtain ⟨q, d, f, hd, hf, hall⟩ := line_or_past hg hk hinj hP
    rcases hall t with ⟨h, h', H⟩ | h
    · have h1 := H.low i
      have h2 : rank ((g t).lt i) ≤ rank (nlt (g t) i) := nx_rank _ _ (H.tr i)
      have h3 : rank (nlt (g t) i) ≤ 2 := h1
      omega
    · exact hp h

/-- After any quiet time the invariants hold with respect to it. -/
theorem after_quiet (hg : IsRun τ start g) (hk : 2 ≤ k) (hinj : Function.Injective start)
    {s t : ℕ} (hst : s ≤ t) (hq : Quiet (g s)) :
    Function.Injective (g s).pos ∧ PInv τ (g s).pos (ab (g t)) := by
  have hp : Past τ g s := by
    by_cases hP : PlanarC start
    · exact (past_zero hg hinj hP).mono hg (Nat.zero_le s)
    · obtain ⟨q, d, f, hd, hf, hall⟩ := line_or_past hg hk hinj hP
      refine (hall s).resolve_left ?_
      rintro ⟨h, h', H⟩
      obtain ⟨m, hm⟩ := H.act ((H.planar_iff hd hf).1 hq.planar)
      apply hm
      have h1 : (ab (g s)).dst m = (ab (g s)).pos m := hq.rest m
      rw [H.ps, H.ds] at h1
      exact (pt_eq hd h1).2
  obtain ⟨s', hs', hq', hi', hp'⟩ := hp
  have e : (g s).pos = (g s').pos := by
    have hlow := hq.low ⟨0, by omega⟩
    rcases hp' with h | ⟨c₁, hb, h⟩
    · exact h.still ⟨⟨0, by omega⟩, by
        show rank ((g s).lt _) < 4
        omega⟩
    · exfalso
      have : 4 ≤ rank ((ab (g s)).lt ⟨0, by omega⟩) := by
        by_cases hE : ExtIn (g s').pos ⟨0, by omega⟩
        · rcases (h.cor _ hE).1 with e | e <;> rw [e] <;> decide
        · rcases h.non _ hE with e | e <;> rw [e] <;> decide
      exact absurd (this.trans hlow) (by omega)
  rw [e]
  refine ⟨hi', ?_⟩
  clear e
  induction t, hst using Nat.le_induction with
  | base => exact hp'
  | succ n _ ih => exact ih.step hi' hq'.planar (step_ab hg n)

/-- The final phase has begun when `C4` or `NF` is shown. -/
theorem final_of {c₀ : Config k} {S : St k} (h : PInv τ c₀ S)
    (hC : ∃ i, S.lt i = C4 ∨ S.lt i = NF) : ∃ c₁, FBase c₀ c₁ ∧ FInv τ c₀ c₁ S := by
  refine h.resolve_left fun h => ?_
  obtain ⟨i, e | e⟩ := hC
  · exact (h.nol i).1 e
  · exact (h.nol i).2 e

/-- **`SplitStmt` is proved** (I2). -/
theorem split : SplitStmt := by
  intro τ _ k start hk hinj g hg s t hst hq
  obtain ⟨-, h⟩ := after_quiet hg hk hinj hst hq
  refine ⟨h.cl, ?_⟩
  rintro ⟨i, hi⟩ j
  rcases h with h | ⟨c₁, hb, h⟩
  · have hi' : Late ((ab (g t)).lt i) := hi
    rcases hi' with e | e | e | e
    · exact h.late ⟨i, nx_CM _ (e ▸ h.tr i)⟩ j
    · exact h.late ⟨i, Or.inr ((nx_C3 _ (e ▸ h.tr i)).resolve_right (h.no i).1)⟩ j
    · exact absurd e (h.nol i).1
    · exact absurd e (h.nol i).2
  · show 4 ≤ rank ((ab (g t)).lt j)
    by_cases hE : ExtIn (g s).pos j
    · rcases (h.cor _ hE).1 with e | e <;> rw [e] <;> decide
    · rcases h.non _ hE with e | e <;> rw [e] <;> decide

/-- **`OrientStmt` is proved** (I3). -/
theorem orient : OrientStmt := by
  intro τ _ k start hk hinj g hg s t hst hq hNF
  obtain ⟨-, h⟩ := after_quiet hg hk hinj hst hq
  rcases h with h | ⟨c₁, hb, h⟩
  · exact ⟨h.non, fun i j m h0 => tri_sign h.bp i j m h0⟩
  · have e : (g t).pos = c₁ := by
      funext j
      by_cases hE : ExtIn (g s).pos j
      · exact (h.cor j hE).2.1
      · exact h.wp j hE ((h.non j hE).resolve_right (hNF j))
    rw [e]
    exact ⟨hb.fix, fun i j m h0 => tri_sign hb.bd i j m h0⟩

/-- **`CertStmt` is proved** (I4): `C4` shows that every corner has ended its move. -/
theorem certStmt : CertStmt := by
  intro τ _ k start hk hinj g hg s t hst hq hC j hj
  obtain ⟨-, h⟩ := after_quiet hg hk hinj hst hq
  obtain ⟨c₁, -, h⟩ := final_of h (hC.imp fun i => Or.inl)
  obtain ⟨h1, h2, h3⟩ := h.cor j hj
  exact ⟨h1, h3.trans h2.symm⟩

/-- **`SightStmt` is proved** (I5). -/
theorem sight : SightStmt := by
  intro τ _ k start hk hinj g hg s t hst hq hC i j hj hi
  obtain ⟨-, h⟩ := after_quiet hg hk hinj hst hq
  have hcl := h.cl
  obtain ⟨c₁, -, h⟩ := final_of h (hC.imp fun i => Or.inl)
  have hi' : (ab (g t)).lt i = C3 ∨ (ab (g t)).lt i = C4 := hi
  have hj' : (ab (g t)).lt j = N3 := hj
  refine h.sight ((hcl i ?_).1 ?_) (fun hE => ?_) hj'
  · rcases hi' with e | e <;> rw [e] <;> decide
  · rcases hi' with e | e <;> rw [e] <;> decide
  · have := (hcl j (by rw [hj']; decide)).2 hE
    rw [hj'] at this
    exact absurd this (by decide)

/-- **`TargetStmt` is proved** (I5). -/
theorem target : TargetStmt := by
  intro τ _ k start hk hinj g hg s t hst hq hC
  obtain ⟨-, h⟩ := after_quiet hg hk hinj hst hq
  obtain ⟨c₁, hb, h⟩ := final_of h hC
  have eA : anchors (g t) = corA (g s).pos c₁ := h.anchors
  rw [eA]
  refine ⟨hb.conv, fun j hj => ?_⟩
  have hj' : (ab (g t)).lt j = NF := hj
  have hE : ¬ ExtIn (g s).pos j := fun hE => by
    rcases (h.cor j hE).1 with e | e <;> rw [e] at hj' <;> exact absurd hj' (by decide)
  rw [← hb.fix j hE]
  exact h.tg j hE (nx_NF _ (hj' ▸ h.tr j))

/-! ## Epochs -/

theorem tr_all (hg : IsRun τ start g) (t : ℕ) (i : Fin k) : Nx ((g t).lt i) (nlt (g t) i) := by
  suffices h : ∀ t, ∀ i, Nx ((ab (g t)).lt i) ((ab (g t)).nl i) from h t i
  intro t
  induction t with
  | zero => rw [hg.init]; exact fun i => nx_self _
  | succ t ih =>
    generalize ab (g (t + 1)) = S', step_ab hg t = hs
    cases hs with
    | stay => exact ih
    | look i out h1 h2 ha =>
      intro j
      show Nx ((ab (g t)).lt j) (Function.update (ab (g t)).nl i out.1 j)
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, ha.colour]; exact next_nx
      · rw [Function.update_of_ne hj]; exact ih j
    | comp i =>
      intro j
      show Nx (Function.update (ab (g t)).lt i ((ab (g t)).nl i) j) ((ab (g t)).nl j)
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact nx_self _
      · rw [Function.update_of_ne hj]; exact ih j
    | move i q h1 hq => exact ih

/-- A set of colours that the table does not leave. -/
def Closed (K : Fin 15 → Prop) : Prop := ∀ q q', Nx q q' → K q → K q'

theorem keep (hg : IsRun τ start g) {K : Fin 15 → Prop} (hK : Closed K) {i : Fin k} {t t' : ℕ}
    (ht : t ≤ t') (h : K ((g t).lt i)) : K ((g t').lt i) := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have htr := tr_all hg n i
    have ih' : K ((ab (g n)).lt i) := ih
    show K ((ab (g (n + 1))).lt i)
    generalize ab (g (n + 1)) = S', step_ab hg n = hs
    cases hs with
    | stay => exact ih
    | look j out h1 h2 ha => exact ih
    | comp j =>
      show K (Function.update (ab (g n)).lt j ((ab (g n)).nl j) i)
      by_cases hj : i = j
      · subst hj; rw [Function.update_self]; exact hK _ _ htr ih'
      · rw [Function.update_of_ne hj]; exact ih'
    | move j q h1 hq => exact ih

theorem keepn (hg : IsRun τ start g) {K : Fin 15 → Prop} (hK : Closed K) {i : Fin k} {t t' : ℕ}
    (ht : t ≤ t') (h : K (nlt (g t) i)) : K (nlt (g t') i) := by
  induction t', ht using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have ih' : K ((ab (g n)).nl i) := ih
    show K ((ab (g (n + 1))).nl i)
    generalize ab (g (n + 1)) = S', step_ab hg n = hs
    cases hs with
    | stay => exact ih
    | look j out h1 h2 ha =>
      show K (Function.update (ab (g n)).nl j out.1 i)
      by_cases hj : i = j
      · subst hj
        rw [Function.update_self, ha.colour]
        exact hK _ _ next_nx (h1 ▸ ih')
      · rw [Function.update_of_ne hj]; exact ih'
    | comp j => exact ih
    | move j q h1 hq => exact ih

/-- What a *Look* of an idle robot is. -/
theorem look_of {G G' : GS k} (h : GStep τ G G') {i : Fin k} (hi : G.ph i = .idle)
    {out : Fin 15 × P} (ho : G'.ph i = .decided out) :
    Allowed τ (G.pos i) (G.lt i) (view G.pos G.lt i) out := by
  cases h with
  | stay => rw [hi] at ho; exact absurd ho (by simp)
  | look j out' h1 ha =>
    by_cases hj : i = j
    · subst hj
      simp only [Function.update_self, Ph.decided.injEq] at ho
      exact ho ▸ ha
    · simp only [Function.update_of_ne hj, hi] at ho; exact absurd ho (by simp)
  | compute j out' h1 =>
    by_cases hj : i = j
    · subst hj; rw [hi] at h1; exact absurd h1 (by simp)
    · simp only [Function.update_of_ne hj, hi] at ho; exact absurd ho (by simp)
  | progress j y q h1 hq => simp only [hi] at ho; exact absurd ho (by simp)
  | arrive j y h1 =>
    by_cases hj : i = j
    · subst hj; rw [hi] at h1; exact absurd h1 (by simp)
    · simp only [Function.update_of_ne hj, hi] at ho; exact absurd ho (by simp)

/-- In an epoch every robot looks while it is idle. -/
theorem epoch_look (hg : IsRun τ start g) {s u : ℕ} (he : GEpoch g s u) (i : Fin k) :
    ∃ a, s ≤ a ∧ a < u ∧ nlt (g a) i = (g a).lt i ∧ dest (g a) i = (g a).pos i ∧
      ∃ out, Allowed τ ((g a).pos i) ((g a).lt i) (view (g a).pos (g a).lt i) out ∧
        nlt (g (a + 1)) i = out.1 ∧
        ∃ b, a < b ∧ b < u ∧ nlt (g b) i = (g b).lt i := by
  obtain ⟨a, b, h1, h2, h3, ⟨h4, out, h5⟩, ⟨y, h6⟩, -⟩ := he.2 i
  have hab : a ≠ b := by rintro rfl; rw [h4] at h6; exact absurd h6 (by simp)
  exact ⟨a, h1, by omega, by simp [nlt, h4], by simp [dest, h4], out,
    look_of (hg.step a) h4 h5, by simp [nlt, h5], b, by omega, h3, by simp [nlt, h6]⟩

/-- **One epoch brings every robot into `K`**, if every *Look* of the epoch does. -/
theorem gain (hg : IsRun τ start g) {K : Fin 15 → Prop} (hK : Closed K) {s u : ℕ}
    (he : GEpoch g s u) (i : Fin k)
    (H : ∀ a, s ≤ a → K (next ((g a).pos i) ((g a).lt i) (view (g a).pos (g a).lt i))) :
    K ((g u).lt i) := by
  obtain ⟨a, h1, h2, -, -, out, ha, h5, b, h6, h7, h8⟩ := epoch_look hg he i
  have h9 : K (nlt (g (a + 1)) i) := by rw [h5, ha.colour]; exact H a h1
  have h10 := keepn hg hK (show a + 1 ≤ b by omega) h9
  rw [h8] at h10
  exact keep hg hK h7.le h10

theorem closed_rank (n : ℕ) : Closed fun q => n ≤ rank q := fun q q' h h' =>
  h'.trans (nx_rank q q' h)

/-- **After a quiet time eleven epochs suffice.** -/
theorem settle_past (hg : IsRun τ start g) {c₀ : Config k} (hc : Function.Injective c₀)
    (hP : PlanarC c₀) {u T : ℕ} (H : ∀ t, u ≤ t → PInv τ c₀ (ab (g t)))
    (he : GEpochs g 11 u T) :
    (∀ i, Rest (g T) i) ∧ ∀ i, (g T).lt i = C4 ∨ (g T).lt i = NF := by
  obtain ⟨u1, e1, u2, e2, u3, e3, u4, e4, u5, e5, u6, e6, u7, e7, u8, e8, u9, e9, u10, e10, u11, e11,
    hT⟩ := he
  have l1 := e1.1
  have l2 := e2.1
  have l3 := e3.1
  have l4 := e4.1
  have l5 := e5.1
  have l6 := e6.1
  have l7 := e7.1
  have l8 := e8.1
  have l9 := e9.1
  have l10 := e10.1
  have l11 := e11.1
  have lT : u11 ≤ T := hT
  have pl : ∀ a, u ≤ a → ∀ i, Planar ((g a).pos i) (cpts (view (g a).pos (g a).lt i)) :=
    fun a ha i => (planar_view ((H a ha).inj hc hP)).2 ((H a ha).planar hP)
  have r1 : ∀ i, 1 ≤ rank ((g u1).lt i) := fun i =>
    gain hg (closed_rank 1) e1 i fun a ha => (next_planar (pl a ha i)).1
  have r2 : ∀ i, 2 ≤ rank ((g u2).lt i) := fun i =>
    gain hg (closed_rank 2) e2 i fun a ha =>
      have h : ∀ j, 1 ≤ rank ((g a).lt j) := fun j => keep hg (closed_rank 1) ha (r1 j)
      next_up1 (pl a (by omega) i) (h i) (only_view.2 fun j _ => h j)
  have r3 : ∀ i, 3 ≤ rank ((g u3).lt i) := fun i =>
    gain hg (closed_rank 3) e3 i fun a ha =>
      have h : ∀ j, 2 ≤ rank ((g a).lt j) := fun j => keep hg (closed_rank 2) ha (r2 j)
      next_up2 (pl a (by omega) i) (h i) (only_view.2 fun j _ => h j)
  have r4 : ∀ i, 4 ≤ rank ((g u4).lt i) := fun i =>
    gain hg (closed_rank 4) e4 i fun a ha =>
      have h : ∀ j, 3 ≤ rank ((g a).lt j) := fun j => keep hg (closed_rank 3) ha (r3 j)
      next_up3 (pl a (by omega) i) (h i) (only_view.2 fun j _ => h j)
  have r5 : ∀ i, 5 ≤ rank ((g u5).lt i) := fun i =>
    gain hg (closed_rank 5) e5 i fun a ha =>
      have h : ∀ j, 4 ≤ rank ((g a).lt j) := fun j => keep hg (closed_rank 4) ha (r4 j)
      next_up4 (pl a (by omega) i) (h i) (only_view.2 fun j _ => h j)
  have k5 : ∀ a, u5 ≤ a → ∀ j, 5 ≤ rank ((g a).lt j) := fun a ha j =>
    keep hg (closed_rank 5) ha (r5 j)
  have cl : ∀ a, u5 ≤ a → ∀ j, IsC ((g a).lt j) ↔ ExtIn c₀ j := fun a ha j =>
    (H a (by omega)).cl j (le_trans (by omega) (k5 a ha j))
  have cKd : Closed Kd := by unfold Closed Kd; decide
  have r6 : ∀ i, ExtIn c₀ i → Kd ((g u6).lt i) := fun i hi =>
    gain hg cKd e6 i fun a ha => next_up5 (pl a (by omega) i) (k5 a ha i) ((cl a ha i).2 hi)
      (only_view.2 fun j _ => k5 a ha j)
  have cK7 : Closed fun q => q = C3 ∨ q = C4 := by unfold Closed; decide
  have r7 : ∀ i, ExtIn c₀ i → (g u7).lt i = C3 ∨ (g u7).lt i = C4 := fun i hi =>
    gain hg cK7 e7 i fun a ha => next_up6 (keep hg cKd ha (r6 i hi))
  have k7 : ∀ a, u7 ≤ a → ∀ i, ExtIn c₀ i → (g a).lt i = C3 ∨ (g a).lt i = C4 := fun a ha i hi =>
    keep hg cK7 ha (r7 i hi)
  have cK8 : Closed fun q => q = N3 ∨ q = NF := by unfold Closed; decide
  have dKn : ∀ q, 5 ≤ rank q → ¬ IsC q → Kn q := by unfold Kn; decide
  have r8 : ∀ i, ¬ ExtIn c₀ i → (g u8).lt i = N3 ∨ (g u8).lt i = NF := fun i hi =>
    gain hg cK8 e8 i fun a ha => next_up7 (pl a (by omega) i) (k5 a (by omega) i)
      (fun h => hi ((cl a (by omega) i).1 h)) (only_view.2 fun j _ => by
        by_cases hj : ExtIn c₀ j
        · rcases k7 a ha j hj with e | e <;> rw [e] <;> unfold Kn <;> decide
        · exact dKn _ (k5 a (by omega) j) fun h => hj ((cl a (by omega) j).1 h))
  have k8 : ∀ a, u8 ≤ a → ∀ i, ¬ ExtIn c₀ i → (g a).lt i = N3 ∨ (g a).lt i = NF :=
    fun a ha i hi => keep hg cK8 ha (r8 i hi)
  have cK9 : Closed fun q => q = C4 := by unfold Closed; decide
  have r9 : ∀ i, ExtIn c₀ i → (g u9).lt i = C4 := fun i hi =>
    gain hg cK9 e9 i fun a ha => next_up8 (pl a (by omega) i) (k7 a (by omega) i hi)
      (only_view.2 fun j _ => by
        by_cases hj : ExtIn c₀ j
        · rcases k7 a (by omega) j hj with e | e <;> rw [e] <;> unfold Kc <;> decide
        · rcases k8 a ha j hj with e | e <;> rw [e] <;> unfold Kc <;> decide)
  have k9 : ∀ a, u9 ≤ a → ∀ i, ExtIn c₀ i → (g a).lt i = C4 := fun a ha i hi =>
    keep hg cK9 ha (r9 i hi)
  obtain ⟨z, hz⟩ : ∃ z, ExtIn c₀ z := by
    have h3 := (corners_convex hc hP bd_self (A := corA c₀ c₀) fun x => mem_corA).1
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < (corA c₀ c₀).card by omega)
    obtain ⟨z, hz, -⟩ := mem_corA.1 hx
    exact ⟨z, hz⟩
  have fin : ∀ a, u9 ≤ a → ∃ c₁, FBase c₀ c₁ ∧ FInv τ c₀ c₁ (ab (g a)) := fun a ha =>
    final_of (H a (by omega)) ⟨z, Or.inl (k9 a ha z hz)⟩
  have cK10 : Closed fun q => q = NF := by unfold Closed; decide
  have r10 : ∀ i, ¬ ExtIn c₀ i → (g u10).lt i = NF := fun i hi =>
    gain hg cK10 e10 i fun a ha => by
      rcases k8 a (by omega) i hi with e | e
      · obtain ⟨c₁, -, hF⟩ := fin a ha
        exact next_up9 (pl a (by omega) i) (Or.inl e)
          (shows_view.2 ⟨z, Or.inr (hF.sight hz hi e), k9 a ha z hz⟩)
      · exact nx_NF _ (e ▸ next_nx)
  have k10 : ∀ a, u10 ≤ a → ∀ i, ¬ ExtIn c₀ i → (g a).lt i = NF := fun a ha i hi =>
    keep hg cK10 ha (r10 i hi)
  constructor
  · intro i
    obtain ⟨c₁, -, hF⟩ := fin T (by omega)
    by_cases hi : ExtIn c₀ i
    · exact (hF.cor i hi).2.2.trans (hF.cor i hi).2.1.symm
    obtain ⟨a, h1, h2, -, h4, -⟩ := epoch_look hg e11 i
    have : ∀ t, a ≤ t → dest (g t) i = (g t).pos i := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact h4
      | succ n hn ih =>
        obtain ⟨c₂, -, hF'⟩ := fin n (by omega)
        exact hF'.rest_keep (step_ab hg n) (k10 n (by omega) i hi) ih
    exact this T (by omega)
  · intro i
    by_cases hi : ExtIn c₀ i
    · exact Or.inl (k9 T (by omega) i hi)
    · exact Or.inr (k10 T (by omega) i hi)

/-- **Four epochs end the line phase** of three robots or more. -/
theorem line_ends (hg : IsRun τ start g) (hk : 3 ≤ k) (hinj : Function.Injective start)
    {u : ℕ} (he : ∃ u1, GEpoch g 0 u1 ∧ ∃ u2, GEpoch g u1 u2 ∧ ∃ u3, GEpoch g u2 u3 ∧
      GEpoch g u3 u) : Past τ g u := by
  by_cases hP : PlanarC start
  · exact (past_zero hg hinj hP).mono hg (Nat.zero_le u)
  obtain ⟨q, d, f, hd, hf, hall⟩ := line_or_past hg (by omega) hinj hP
  obtain ⟨u1, e1, u2, e2, u3, e3, e4⟩ := he
  by_contra hn
  have hline : ∀ t, t ≤ u → OnLine q d f (ab (g t)) := fun t ht =>
    (hall t).resolve_right fun h => hn (h.mono hg ht)
  have l1 := e1.1
  have l2 := e2.1
  have l3 := e3.1
  have l4 := e4.1
  have pastZ : ∀ a, Past τ g a → ∀ i,
      next ((g a).pos i) ((g a).lt i) (view (g a).pos (g a).lt i) ≠ Z := by
    rintro a ⟨s, -, hq, hi, hp⟩ i e
    have : 1 ≤ rank (next ((g a).pos i) ((g a).lt i) (view (g a).pos (g a).lt i)) :=
      (next_planar (q := (g a).lt i) ((planar_view (l := (g a).lt) (i := i)
        (hp.inj hi hq.planar)).2 (hp.planar hq.planar))).1
    rw [e] at this
    exact absurd this (by decide)
  have cZ : Closed fun q => q ≠ Z := fun q q' h h' => LCore.nx_ne_Z q q' h h'
  have other : ∀ i : Fin k, ∃ a, a ≠ i := fun i => by
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
  have z1 : ∀ y, End f y → (g u1).lt y ≠ Z := fun y hy =>
    gain hg cZ e1 y fun a _ => by
      rcases hall a with ⟨h, h', H⟩ | h
      · obtain ⟨b, hb⟩ := other y
        exact H.end_look hd hf hb hy
      · exact pastZ a h y
  obtain ⟨m, hm⟩ := exists_mov hf hk
  have z2 : (g u2).lt m ≠ Z :=
    gain hg cZ e2 m fun a ha => by
      rcases hall a with ⟨h, h', H⟩ | h
      · exact H.mov_look hd hf hm fun y hy => keep hg cZ ha (z1 y hy)
      · exact pastZ a h m
  obtain ⟨a, a1, a2, a3, a4, -⟩ := epoch_look hg e3 m
  have hPa : PlanarC (g a).pos := by
    obtain ⟨h, h', H⟩ := hline a (by omega)
    exact H.mov_done hd hf hm (keep hg cZ a1 z2) a3 a4
  have hPt : ∀ t, a ≤ t → t ≤ u → PlanarC (g t).pos := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hPa
    | succ n hn ih =>
      intro hnu
      obtain ⟨h, h', H⟩ := hline n (by omega)
      exact (H.step hd hf (step_ab hg n)).1 (ih (by omega))
  obtain ⟨h, h', H⟩ := hline u le_rfl
  obtain ⟨p, hp⟩ := H.act ((H.planar_iff hd hf).1 (hPt u (by omega) le_rfl))
  obtain ⟨b, b1, b2, -, b4, -⟩ := epoch_look hg e4 p
  have hr : ∀ t, b ≤ t → t ≤ u → dest (g t) p = (g t).pos p := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => b4
    | succ n hn ih =>
      intro hnu
      obtain ⟨h, h', H⟩ := hline n (by omega)
      exact H.rest_keep hd hf (step_ab hg n) (hPt n (by omega) (by omega)) (ih (by omega))
  have h1 : (ab (g u)).dst p = (ab (g u)).pos p := hr u b2.le le_rfl
  rw [H.ps, H.ds] at h1
  exact hp (pt_eq hd h1).2

/-- **`SettleStmt` is proved**, with fifteen epochs: four for the line, eleven after it. -/
theorem settle : SettleStmt := by
  refine ⟨15, fun τ _ k start hk hinj g hg T he => ?_⟩
  by_cases hk3 : 3 ≤ k
  · obtain ⟨u1, e1, u2, e2, u3, e3, u4, e4, he⟩ := he
    obtain ⟨s, hs, hq, hi, -⟩ := line_ends hg hk3 hinj ⟨u1, e1, u2, e2, u3, e3, e4⟩
    obtain ⟨h1, h2⟩ := settle_past hg hi hq.planar
      (fun t ht => (after_quiet hg hk hinj (hs.trans ht) hq).2) he
    exact ⟨h1, Or.inr h2⟩
  · have hk2 : k = 2 := by omega
    subst hk2
    refine ⟨fun i => ?_, Or.inl rfl⟩
    have np : ∀ c : Config 2, ¬ PlanarC c := by
      rintro c ⟨i, j, m, h⟩
      apply h
      have : i = j ∨ i = m ∨ j = m := by omega
      rcases this with rfl | rfl | rfl <;> simp only [cross, PiLp.sub_apply] <;> ring
    obtain ⟨q, d, f, hd, hf, hall⟩ := line_or_past hg hk hinj (np _)
    rcases hall T with ⟨h, h', H⟩ | ⟨s, -, hq, -⟩
    · have h0 : h' i = 0 := by
        by_contra hn
        obtain ⟨a, b, ha, hb⟩ := sides hf (H.mov i hn).1
        have h1 : a ≠ i := fun e => by rw [e] at ha; exact lt_irrefl _ ha
        have h2 : b ≠ i := fun e => by rw [e] at hb; exact lt_irrefl _ hb
        have h3 : a ≠ b := fun e => by rw [e] at ha; exact lt_asymm ha hb
        omega
      show (ab (g T)).dst i = (ab (g T)).pos i
      rw [H.ps, H.ds, h0, H.z i h0]
    · exact absurd hq.planar (np _)

/-- **Progress**: after fifteen epochs the robots stand still and see each other. -/
theorem progress : ProgressStmt := progress_of safe classStmt target settle

end Runs

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Correct
