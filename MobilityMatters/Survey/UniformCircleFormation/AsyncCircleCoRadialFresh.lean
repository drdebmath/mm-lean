module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleCoRadialInvariant
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CftSegmentSub
public import MobilityMatters.Survey.UniformCircleFormation.Shared.CoRadialTurn
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

/-!
# preservation under a fresh Co-radial Look

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.3.5, new Look | `coRadial_fresh_invariant` | PROVED |

The table records the initial stub status. The fresh-Look update is **PROVED** for
Flocchini et al.'s Co-radial procedure (arXiv p. 36, Lemma 5.3.5 pp. 59–61).
It covers staying put, radial moves and turns, with no fairness or liveness assumptions.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- `CoRadialRay` is transitive through a middle point `b` away from the centre:
if `a` and `b` lie on the same ray from `center S`, and so do `b` and `d`,
then `a` and `d` lie on the same ray from `center S`. The hypothesis `hb` excludes
the degenerate case `b = center S`, where the ray through `b` is not determined. -/
private theorem fresh_ray_trans {S : Finset P} {a b d : P} (hb : b ≠ center S)
    (hab : CoRadialRay S a b) (hbd : CoRadialRay S b d) : CoRadialRay S a d :=
  hab.trans hbd (fun h => (hb (sub_eq_zero.mp h)).elim)

/-- Replacing the first point by a co-radial point does not change `theta`:
if `a` and `b` are both away from `center S` and `CoRadialRay S a b` holds,
then the angle from `b` to any `d` around `center S` equals the angle from `a` to `d`. -/
private theorem fresh_theta_congr {S : Finset P} {a b d : P}
    (ha : a ≠ center S) (hb : b ≠ center S) (h : CoRadialRay S a b) :
    theta S b d = theta S a d :=
  crt_theta_congr ha hb h

/-- For points `a` and `b` away from `center S`, the angle `theta S a b` is zero
exactly when `a` and `b` lie on the same ray from `center S` (`CoRadialRay S a b`). -/
private theorem fresh_theta_zero {S : Finset P} {a b : P}
    (ha : a ≠ center S) (hb : b ≠ center S) :
    theta S a b = 0 ↔ CoRadialRay S a b := by
  change InnerProductGeometry.angle (a - center S) (b - center S) = 0 ↔ _
  rw [InnerProductGeometry.angle_eq_zero_iff]
  constructor
  · rintro ⟨_, k, hk, he⟩
    rw [show CoRadialRay S a b = SameRay ℝ (a - center S) (b - center S) from rfl, he]
    exact SameRay.sameRay_nonneg_smul_right _ hk.le
  · intro h
    obtain ⟨k, hk, he⟩ := h.exists_pos_left (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
    exact ⟨sub_ne_zero.mpr ha, k, hk, he.symm⟩

/-- For points `a` and `b` away from `center S`, failure of `CoRadialRay S a b`
forces the angle `theta S a b` to be strictly positive. -/
private theorem fresh_theta_pos {S : Finset P} {a b : P}
    (ha : a ≠ center S) (hb : b ≠ center S) (h : ¬ CoRadialRay S a b) :
    0 < theta S a b :=
  lt_of_le_of_ne (EuclideanGeometry.angle_nonneg _ _ _)
    (fun he => h ((fresh_theta_zero ha hb).mp he.symm))

def freshGaps (S : Finset P) : Finset ℝ :=
  ((S ×ˢ S).image fun q : P × P => theta S q.1 q.2).filter fun a => 0 < a

/-- Membership in `freshGaps S`, the set of positive angles `theta S a b` over
pairs `a, b` in `S`: `g` is a gap exactly when some pair of points of `S` has
`theta S a b = g` and `g` is positive. -/
private theorem fresh_mem_gaps {S : Finset P} {g : ℝ} :
    g ∈ freshGaps S ↔ (∃ a ∈ S, ∃ b ∈ S, theta S a b = g) ∧ 0 < g := by
  simp only [freshGaps, Finset.mem_filter, Finset.mem_image, Prod.exists, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b, ⟨ha, hb⟩, he⟩, hg⟩
    exact ⟨⟨a, ha, b, hb, he⟩, hg⟩
  · rintro ⟨⟨a, ha, b, hb, he⟩, hg⟩
    exact ⟨⟨a, b, ⟨ha, hb⟩, he⟩, hg⟩

/-- When `freshGaps S` is nonempty, `minGap S` is itself one of its elements:
it is the minimum positive angle between points of `S`. -/
private theorem fresh_gap_min {S : Finset P} (h : (freshGaps S).Nonempty) :
    minGap S ∈ freshGaps S := by
  change (if h : (freshGaps S).Nonempty then (freshGaps S).min' h else 0) ∈ freshGaps S
  rw [dite_eq_left h]
  exact Finset.min'_mem _ _

/-- Every gap `g ∈ freshGaps S` is at least `minGap S`, the minimum positive
angle between points of `S`. -/
private theorem fresh_gap_le {S : Finset P} {g : ℝ} (hg : g ∈ freshGaps S) :
    minGap S ≤ g := by
  change (if h : (freshGaps S).Nonempty then (freshGaps S).min' h else 0) ≤ g
  rw [dite_eq_left ⟨g, hg⟩]
  exact Finset.min'_le _ _ hg

/-- A nonempty configuration with a point `a ∈ S`, every point of `S` away from
`center S`, and positive `radius S` has a positive angle between two of its points,
so `freshGaps S` is nonempty. -/
private theorem fresh_gap_nonempty {S : Finset P} {a : P} (ha : a ∈ S)
    (haway : ∀ b ∈ S, b ≠ center S) (hR : 0 < radius S) : (freshGaps S).Nonempty := by
  classical
  by_contra hempty
  have hsed := isSED_center (S := S) ⟨a, ha⟩
  let c := center S
  let u := a - c
  have hu : 0 < ‖u‖ := by simpa [u, c, ← dist_eq_norm] using dist_pos.mpr (haway a ha)
  let t := (radius S / 2) / ‖u‖
  have ht : t * ‖u‖ = radius S / 2 := div_mul_cancel₀ _ hu.ne'
  have hsmall := hsed.2 (c + t • u) (radius S / 2) (by
    intro b hb
    have hab : CoRadialRay S a b := by
      by_contra hn
      exact hempty ⟨_, fresh_mem_gaps.mpr
        ⟨⟨a, ha, b, hb, rfl⟩, fresh_theta_pos (haway a ha) (haway b hb) hn⟩⟩
    obtain ⟨k, hk, he⟩ := hab.exists_pos_left (sub_ne_zero.mpr (haway a ha))
      (sub_ne_zero.mpr (haway b hb))
    have hbmax := hsed.1 b hb
    change k • u = b - c at he
    have hbsub : b - (c + t • u) = (k - t) • u := by rw [sub_add_eq_sub_sub, ← he, sub_smul]
    rw [dist_eq_norm, hbsub, norm_smul, Real.norm_eq_abs, ← abs_of_pos hu, ← abs_mul,
      sub_mul, ht, abs_le]
    rw [dist_eq_norm, show center S = c from rfl, ← he, norm_smul, Real.norm_eq_abs,
      abs_of_pos hk] at hbmax
    constructor <;> linarith [mul_nonneg hk.le hu.le])
  linarith

/-- Relative to any point `c`, a point `q = s • a + t • b` with `s + t = 1`
decomposes as `q - c = s • (a - c) + t • (b - c)`. No bounds on `s` and `t`
are assumed; only their sum being `1` is used. -/
private theorem fresh_segment_sub {c a b q : P} {s t : ℝ} (hst : s + t = 1)
    (hq : s • a + t • b = q) :
    q - c = s • (a - c) + t • (b - c) := by
  exact ucf_segment_sub hst hq

/-- A point `q` on the segment from `a` (away from `center S`) to `antiFoot S a`,
the point on the same ray at distance `radius S / 3` from the centre, stays away
from the centre and on the ray of `a`; its distance from `center S` lies between
`min (dist a (center S)) (radius S / 3)` and `max (dist a (center S)) (radius S / 3)`. -/
private theorem fresh_radial_segment {S : Finset P} {a q : P} (ha : a ≠ center S)
    (hR : 0 < radius S) (hq : q ∈ segment ℝ a (antiFoot S a)) :
    q ≠ center S ∧ CoRadialRay S a q ∧
      min (dist a (center S)) (radius S / 3) ≤ dist q (center S) ∧
      dist q (center S) ≤ max (dist a (center S)) (radius S / 3) := by
  obtain ⟨s, t, hs, ht, hst, hq⟩ := hq
  let u := a - center S
  let k := (radius S / 3) / dist a (center S)
  have had := dist_pos.mpr ha
  have hk : 0 < k := div_pos (by linarith) had
  have he : antiFoot S a - center S = k • u := add_sub_cancel_left _ _
  have hq' : q - center S = (s + t * k) • u := by
    rw [fresh_segment_sub hst hq, he, smul_smul, add_smul]
  have hp : 0 < s + t * k := by
    rcases hs.eq_or_lt with hs0 | hs'
    · rw [← hs0, zero_add]
      exact mul_pos (by linarith) hk
    · exact add_pos_of_pos_of_nonneg hs' (mul_nonneg ht hk.le)
  have hdist : dist q (center S) = s * dist a (center S) + t * (radius S / 3) := by
    rw [dist_eq_norm q, hq', norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    change (s + t * k) * ‖a - center S‖ = _
    rw [← dist_eq_norm, add_mul, mul_assoc, div_mul_cancel₀ _ had.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sub_ne_zero.mp (hq' ▸ smul_ne_zero hp.ne' (sub_ne_zero.mpr ha))
  · change SameRay ℝ u (q - center S)
    rw [hq']
    exact SameRay.sameRay_nonneg_smul_right _ hp.le
  · rw [hdist, ← one_mul (min _ _), ← hst, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hs)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  · rw [hdist, ← one_mul (max _ _), ← hst, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

/-- A point `q` on the segment from `a` (in `SED/3 S`, by `ha3`) to `d` on `SEC/3 S`
(by `hd3`), with the angle `theta S a d` strictly between `0` and `π / 2`, stays
away from `center S`, lies in `SED/3 S`, and does not increase the angle from `a`;
if it is co-radial with `a`, then it is `a` itself. -/
private theorem fresh_turn_segment {S : Finset P} {a d q : P}
    (ha : a ≠ center S) (hq : q ∈ segment ℝ a d)
    (hpos : 0 < theta S a d) (hlt : theta S a d < Real.pi / 2)
    (ha3 : InSED3 S a) (hd3 : OnSEC3 S d) :
    q ≠ center S ∧ InSED3 S q ∧ theta S a q ≤ theta S a d ∧
      (CoRadialRay S a q → q = a) :=
  crt_turn_segment ha hq hpos hlt ha3 hd3

/-- Updating one path of a `CoRadialPathInvariant` preserves it. Given the
invariant `h` for `p`, replacing `p i` by `A` keeps the invariant for
`Function.update p i A` provided the new path satisfies, at index `i`, the same
conditions the invariant imposes at every index: `haway` (away from `center S`),
`hb` (within `radius S`), `he` (exterior points keep a singleton path),
`ha` (anchor rays), `hang` (angle bound by `minGap S / 3`), `hover` (overlap
with other paths), `horder` (radial order on shared original rays),
`hroot` (root endpoint) and `hturn` (turn closest), together with `hactive`
for the `active` field. All other indices are unchanged from `h`. -/
private theorem fresh_replace {n : ℕ} {S : Finset P} {x₀ x : Fin n → P} {p : Fin n → Set P}
    (h : CoRadialPathInvariant S x₀ x p) (i : Fin n) (A : Set P)
    (haway : ∀ q ∈ A, q ≠ center S)
    (hb : ∀ q ∈ A, dist q (center S) ≤ radius S)
    (he : OnSEC S (x₀ i) → A = {x₀ i})
    (ha : CoRadialRayAnchor S x₀ i → ∀ q ∈ A, CoRadialRay S (x₀ i) q)
    (hang : ∀ q ∈ A, theta S (x₀ i) q ≤ minGap S / 3)
    (hover : ∀ j, j ≠ i → ∀ q ∈ A, ∀ z ∈ p j, CoRadialRay S q z →
      CoRadialRay S (x₀ i) q ∧ CoRadialRay S (x₀ j) z)
    (horder : ∀ j, CoRadialRay S (x₀ i) (x₀ j) →
      ∀ q ∈ A, CoRadialRay S (x₀ i) q → ∀ z ∈ p j, CoRadialRay S (x₀ j) z →
      (dist (x₀ i) (center S) < dist (x₀ j) (center S) → dist q (center S) < dist z (center S)) ∧
      (dist (x₀ j) (center S) < dist (x₀ i) (center S) → dist z (center S) < dist q (center S)))
    (hroot : ∀ q ∈ A, ¬ CoRadialRay S (x₀ i) q →
      ∀ z ∈ A, CoRadialRay S (x₀ i) z → z = x i)
    (hturn : ∀ q ∈ A, ¬ CoRadialRay S (x₀ i) q → CoRadialRay S (x₀ i) (x i) →
      ∀ j, j ≠ i → CoRadialRay S (x i) (x j) → dist (x i) (center S) < dist (x j) (center S))
    (hactive : A = {x i} ∨
      ((InInt3 S (x i) ∨ (CoRadialRay S (x₀ i) (x i) ∧ ¬ CoRadialRayAnchor S x₀ i)) ∧
        A ⊆ {q | InSED3 S q}) ∨
      (¬ CoRadialRayAnchor S x₀ i ∧
        ∀ q ∈ A, CoRadialRay S (x₀ i) q ∧ radius S / 3 ≤ dist q (center S))) :
    CoRadialPathInvariant S x₀ x (Function.update p i A) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j; simpa using haway
    · simpa [Function.update_of_ne hj] using h.away j
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hb
    · simpa [Function.update_of_ne hj] using h.bounds j
  · intro j
    by_cases hj : j = i
    · subst j; simpa using he
    · simpa [Function.update_of_ne hj] using h.exterior j
  · intro j
    by_cases hj : j = i
    · subst j; simpa using ha
    · simpa [Function.update_of_ne hj] using h.anchors j
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hang
    · simpa [Function.update_of_ne hj] using h.angle_bound j
  · intro j k hjk q hq z hz hr
    by_cases hj : j = i
    · subst j
      rw [Function.update_self] at hq
      rw [Function.update_of_ne hjk.symm] at hz
      exact hover k hjk.symm q hq z hz hr
    · rw [Function.update_of_ne hj] at hq
      by_cases hk : k = i
      · subst k
        rw [Function.update_self] at hz
        exact (hover j hj z hz q hq hr.symm).symm
      · rw [Function.update_of_ne hk] at hz
        exact h.overlap j k hjk q hq z hz hr
  · intro j k hr hlt q hq hqr z hz hzr
    by_cases hj : j = i
    · subst j
      have hk : k ≠ i := fun he => (lt_irrefl _ (he ▸ hlt)).elim
      rw [Function.update_self] at hq
      rw [Function.update_of_ne hk] at hz
      exact (horder k hr q hq hqr z hz hzr).1 hlt
    · rw [Function.update_of_ne hj] at hq
      by_cases hk : k = i
      · subst k
        rw [Function.update_self] at hz
        exact (horder j hr.symm z hz hzr q hq hqr).2 hlt
      · rw [Function.update_of_ne hk] at hz
        exact h.order j k hr hlt q hq hqr z hz hzr
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hroot
    · simpa [Function.update_of_ne hj] using h.root_endpoint j
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hturn
    · simpa [Function.update_of_ne hj] using h.turn_closest j
  · intro j
    by_cases hj : j = i
    · subst j; simpa using hactive
    · simpa [Function.update_of_ne hj] using h.active j

/-- A new Co-radial Look preserves the path invariant with only the observer's path updated. -/
theorem coRadial_fresh_invariant {n : ℕ} {x₀ x : Fin n → P} {p : Fin n → Set P}
    (h : CoRadialPathInvariant (Finset.univ.image x₀) x₀ x p)
    (h₀ : Function.Injective x₀) (h₀away : ∀ j, x₀ j ≠ center (Finset.univ.image x₀))
    (hm : ∀ j, x j ∈ p j)
    (hc : IsCoRadial (Finset.univ.image x))
    (hc' : center (Finset.univ.image x) = center (Finset.univ.image x₀))
    (hr : radius (Finset.univ.image x) = radius (Finset.univ.image x₀))
    (hR : 0 < radius (Finset.univ.image x₀))
    (i : Fin n) (hi : p i = {x i}) {A : Set P} (hA : x i ∈ A)
    (hf : ∃ d ∈ orStay (coRadialDest (Finset.univ.image x) (x i)) (x i),
      A ⊆ segment ℝ (x i) d) :
    CoRadialPathInvariant (Finset.univ.image x₀) x₀ x (Function.update p i A) := by
  classical
  let S := Finset.univ.image x₀
  let T := Finset.univ.image x
  change CoRadialPathInvariant S x₀ x p at h
  change center T = center S at hc'
  change radius T = radius S at hr
  change 0 < radius S at hR
  change ∃ d ∈ orStay (coRadialDest T (x i)) (x i), A ⊆ segment ℝ (x i) d at hf
  have memT (j : Fin n) : x j ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have away (j : Fin n) : x j ≠ center S := h.away j _ (hm j)
  have root_current (j : Fin n) {z : P} (hz : z ∈ p j) (hzr : CoRadialRay S (x₀ j) z) :
      CoRadialRay S (x₀ j) (x j) := by
    by_contra hn
    exact hn (h.root_endpoint j _ (hm j) hn _ hz hzr ▸ hzr)
  have radii_ne {j k : Fin n} (hjk : j ≠ k) (hray : CoRadialRay S (x₀ j) (x₀ k)) :
      dist (x₀ j) (center S) ≠ dist (x₀ k) (center S) := by
    intro he
    apply hjk
    apply h₀
    have hv := hray.eq_of_norm_eq (by simpa only [dist_eq_norm] using he)
    simpa only [sub_add_cancel] using congrArg (fun u : P => u + center S) hv
  have original_rays {j k : Fin n} (hjk : j ≠ k) (hray : CoRadialRay S (x j) (x k)) :
      CoRadialRay S (x₀ j) (x j) ∧ CoRadialRay S (x₀ k) (x k) ∧
        CoRadialRay S (x₀ j) (x₀ k) := by
    obtain ⟨hj, hk⟩ := h.overlap j k hjk _ (hm j) _ (hm k) hray
    exact ⟨hj, hk, fresh_ray_trans (away k) (fresh_ray_trans (away j) hj hray) hk.symm⟩
  have hinj : Function.Injective x := by
    intro j k he
    by_contra hn
    have hray : CoRadialRay S (x j) (x k) := by rw [he]
    obtain ⟨hj, hk, hsame⟩ := original_rays hn hray
    rcases lt_or_gt_of_ne (radii_ne hn hsame) with hlt | hlt
    · exact (h.order j k hsame hlt _ (hm j) hj _ (hm k) hk).ne
        (congrArg (fun q => dist q (center S)) he)
    · exact (h.order k j hsame.symm hlt _ (hm k) hk _ (hm j) hj).ne
        (congrArg (fun q => dist q (center S)) he.symm)
  have shared (j : Fin n) (hji : j ≠ i) (hray : CoRadialRay S (x i) (x j)) :
      CoRadialWith T (x i) (x j) :=
    ⟨fun he => hji (hinj he.symm), hc' ▸ hray⟩
  have closest (hcl : ClosestCoRadial T (x i)) :
      CoRadialRay S (x₀ i) (x i) ∧ ¬ CoRadialRayAnchor S x₀ i ∧ ¬ OnSEC S (x₀ i) ∧
        ∀ j, j ≠ i → CoRadialRay S (x i) (x j) → dist (x i) (center S) < dist (x j) (center S) := by
    have hlt (j : Fin n) (hji : j ≠ i) (hj : CoRadialRay S (x i) (x j)) :
        dist (x i) (center S) < dist (x j) (center S) := by
      rw [← hc']
      exact hcl.2 _ (memT j) (shared j hji hj)
    obtain ⟨y, hy, hn, hra⟩ := hcl.1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have hji : j ≠ i := fun e => hn (congrArg x e.symm)
    rw [hc'] at hra
    obtain ⟨hir, hjr, hij⟩ := original_rays hji.symm hra
    have hij' := hlt j hji hra
    refine ⟨hir, ?_, ?_, hlt⟩
    · intro ha
      have hle := ha j hij
      have hlt' := lt_of_le_of_ne hle (Ne.symm (radii_ne hji.symm hij))
      exact hij'.not_gt (h.order j i hij.symm hlt' _ (hm j) hjr _ (hm i) hir)
    · intro he
      have hxi : x i = x₀ i := by simpa only [h.exterior i he, Set.mem_singleton_iff] using hm i
      have hbound := h.bounds j _ (hm j)
      change dist (x₀ i) (center S) = radius S at he
      rw [hxi, he] at hij'
      exact hij'.not_ge hbound
  have radial (hd : A ⊆ segment ℝ (x i) (antiFoot T (x i)))
      (hcase : (¬ IsCoRadialPt T (x i) ∧ InInt3 S (x i)) ∨
        (ClosestCoRadial T (x i) ∧ ¬ InSED3 S (x i))) :
      CoRadialPathInvariant S x₀ x (Function.update p i A) := by
    have seg {q : P} (hq : q ∈ A) := fresh_radial_segment (away i) hR (by
      have hqd := hd hq
      rwa [antiFoot, hc', hr] at hqd)
    have as_current {q : P} (hq : q ∈ A) :
        CoRadialRay S (x₀ i) q ↔ CoRadialRay S (x₀ i) (x i) :=
      ⟨fun hq' => fresh_ray_trans (seg hq).1 hq' (seg hq).2.1.symm,
        fun hi' => fresh_ray_trans (away i) hi' (seg hq).2.1⟩
    have hbq {q : P} (hq : q ∈ A) := (seg hq).2.2.2
    apply fresh_replace h i A (fun _ hq => (seg hq).1)
    · intro q hq
      exact (hbq hq).trans (max_le (h.bounds i _ (hm i)) (by linarith))
    · intro he
      rcases hcase with ho | hin
      · have e : x i = x₀ i := by simpa only [h.exterior i he, Set.mem_singleton_iff] using hm i
        have hh := ho.2
        change dist (x i) (center S) < radius S / 3 at hh
        rw [e, show dist (x₀ i) (center S) = radius S from he] at hh
        linarith
      · exact ((closest hin.1).2.2.1 he).elim
    · intro ha q hq
      exact (as_current hq).2 (h.anchors i ha _ (hm i))
    · intro q hq
      have he := fresh_theta_congr (away i) (seg hq).1 (seg hq).2.1 (d := x₀ i)
      have hh := h.angle_bound i _ (hm i)
      change EuclideanGeometry.angle (x₀ i) (center S) q ≤ minGap S / 3
      rw [EuclideanGeometry.angle_comm]
      change theta S q (x₀ i) ≤ _
      rw [he]
      simpa only [theta, EuclideanGeometry.angle_comm] using hh
    · intro j hj q hq z hz hqz
      have hix := fresh_ray_trans (seg hq).1 (seg hq).2.1 hqz
      have hh := h.overlap i j hj.symm _ (hm i) _ hz hix
      exact ⟨(as_current hq).2 hh.1, hh.2⟩
    · intro j hij q hq hqr z hz hzr
      have hir := (as_current hq).1 hqr
      have hjr := root_current j hz hzr
      have hray := fresh_ray_trans (h₀away i) hir.symm
        (fresh_ray_trans (h₀away j) hij hjr)
      have hqmin := (seg hq).2.2.1
      have hqmax := hbq hq
      rcases hcase with ho | hin
      · have hi3 := ho.2
        change dist (x i) (center S) < radius S / 3 at hi3
        rw [min_eq_left hi3.le] at hqmin
        refine ⟨fun hlt => ?_, fun hlt => ?_⟩
        · have hji : j ≠ i := fun e => (lt_irrefl _ (e ▸ hlt)).elim
          exact (ho.1 ⟨_, memT j, shared j hji hray⟩).elim
        · exact (h.order j i hij.symm hlt z hz hzr _ (hm i) hir).trans_le hqmin
      · have hi3 : radius S / 3 < dist (x i) (center S) := lt_of_not_ge hin.2
        rw [max_eq_left hi3.le] at hqmax
        refine ⟨fun hlt => ?_, fun hlt => ?_⟩
        · exact hqmax.trans_lt (h.order i j hij hlt _ (hm i) hir z hz hzr)
        · have hji : j ≠ i := fun e => (lt_irrefl _ (e ▸ hlt)).elim
          have hh := h.order j i hij.symm hlt _ (hm j) hjr _ (hm i) hir
          exact (hh.not_gt ((closest hin.1).2.2.2 j hji hray)).elim
    · intro q hq hn z hz hzr
      exact (hn ((as_current hq).2 ((as_current hz).1 hzr))).elim
    · intro q hq hn hir
      exact (hn ((as_current hq).2 hir)).elim
    · rcases hcase with ho | hin
      · right; left
        refine ⟨Or.inl ho.2, fun q hq => ?_⟩
        have hh := hbq hq
        exact hh.trans (max_le (le_of_lt ho.2) le_rfl)
      · right; right
        obtain ⟨hir, ha, _, _⟩ := closest hin.1
        refine ⟨ha, fun q hq => ⟨(as_current hq).2 hir, ?_⟩⟩
        exact (le_min (lt_of_not_ge hin.2).le le_rfl).trans (seg hq).2.2.1
  have turn {d : P} (hd : A ⊆ segment ℝ (x i) d) (hd3 : OnSEC3 T d)
      (hdangle : theta T (x i) d = minGap T / 3)
      (hcl : ClosestCoRadial T (x i))
      (hout : ¬ ∃ y ∈ T, ¬ IsCoRadialPt T y ∧ InInt3 T y)
      (hin : ¬ ∃ y ∈ T, ClosestCoRadial T y ∧ ¬ InSED3 T y) :
      CoRadialPathInvariant S x₀ x (Function.update p i A) := by
    obtain ⟨hir, hna, hext, hclosest⟩ := closest hcl
    have hi3 : InSED3 S (x i) := by
      by_contra hh
      apply hin
      exact ⟨_, memT i, hcl, by simpa only [InSED3, hc', hr] using hh⟩
    have hd3' : OnSEC3 S d := by simpa only [OnSEC3, hc', hr] using hd3
    have hangle : theta S (x i) d = minGap T / 3 := by simpa only [theta, hc'] using hdangle
    have hTaway : ∀ q ∈ T, q ≠ center T := by
      intro q hq
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      simpa only [hc'] using away j
    obtain ⟨w, hw, _⟩ := hc
    have hgap := fresh_gap_nonempty hw hTaway (show 0 < radius T by rwa [hr])
    obtain ⟨⟨a, ha, b, hb, hab⟩, hgapPos⟩ := fresh_mem_gaps.mp (fresh_gap_min hgap)
    have hgapPi : minGap T ≤ Real.pi := hab ▸ EuclideanGeometry.angle_le_pi a (center T) b
    have sg {q : P} (hq : q ∈ A) :=
      fresh_turn_segment (away i) (hd hq) (by rw [hangle]; linarith)
        (by rw [hangle]; linarith [Real.pi_pos]) hi3 hd3'
    have root {q : P} (hq : q ∈ A) (hqr : CoRadialRay S (x₀ i) q) : q = x i :=
      (sg hq).2.2.2 (fresh_ray_trans (h₀away i) hir.symm hqr)
    have bound {q : P} (hq : q ∈ A) : theta S (x i) q ≤ minGap T / 3 :=
      (sg hq).2.2.1.trans_eq hangle
    have anch (k : Fin n) : ∃ j, CoRadialRay S (x₀ k) (x j) := by
      let F := (Finset.univ : Finset (Fin n)).filter (fun j => CoRadialRay S (x₀ k) (x₀ j))
      have hk : k ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameRay.rfl⟩
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image F (fun j => dist (x₀ j) (center S)) ⟨k, hk⟩
      have hkj := (Finset.mem_filter.mp hj).2
      have ha' : CoRadialRayAnchor S x₀ j := fun l hjl =>
        hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fresh_ray_trans (h₀away j) hkj hjl⟩)
      exact ⟨j, fresh_ray_trans (h₀away j) hkj (h.anchors j ha' _ (hm j))⟩
    have old_gap (j k : Fin n) (hn : ¬ CoRadialRay S (x₀ j) (x₀ k)) :
        minGap T ≤ theta S (x₀ j) (x₀ k) := by
      obtain ⟨l, hl⟩ := anch j
      obtain ⟨m, hm'⟩ := anch k
      have he : theta T (x l) (x m) = theta S (x₀ j) (x₀ k) := by
        rw [show theta T (x l) (x m) = theta S (x l) (x m) by simp only [theta, hc'],
          fresh_theta_congr (h₀away j) (away l) hl]
        unfold theta
        rw [EuclideanGeometry.angle_comm (x₀ j) (center S) (x m),
            EuclideanGeometry.angle_comm (x₀ j) (center S) (x₀ k)]
        exact fresh_theta_congr (h₀away k) (away m) hm'
      exact fresh_gap_le (fresh_mem_gaps.mpr
        ⟨⟨_, memT l, _, memT m, he⟩, fresh_theta_pos (h₀away j) (h₀away k) hn⟩)
    have hgapLe : minGap T ≤ minGap S := by
      by_cases hs : (freshGaps S).Nonempty
      · obtain ⟨⟨u, hu, v, hv, huv⟩, hpos⟩ := fresh_mem_gaps.mp (fresh_gap_min hs)
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
        rw [← huv]
        exact old_gap j k (fun hray => hpos.ne' (huv.symm.trans
          ((fresh_theta_zero (h₀away j) (h₀away k)).mpr hray)))
      · exact (hs (fresh_gap_nonempty (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          (by
            intro q hq
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
            exact h₀away j) hR)).elim
    apply fresh_replace h i A (fun _ hq => (sg hq).1)
    · intro q hq
      exact ((sg hq).2.1 : dist q (center S) ≤ radius S / 3).trans (by linarith)
    · exact fun he => (hext he).elim
    · exact fun ha => (hna ha).elim
    · intro q hq
      rw [← fresh_theta_congr (h₀away i) (away i) hir]
      exact (bound hq).trans (by linarith)
    · intro j hj q hq z hz hqz
      by_cases hray : CoRadialRay S (x₀ i) (x₀ j)
      · by_cases hxj : CoRadialRay S (x i) (x j)
        · have hjr := (original_rays hj.symm hxj).2.1
          have radial_z : CoRadialRay S (x₀ j) z := by
            by_contra hnot
            exact (hclosest j hj hxj).not_gt
              (h.turn_closest j z hz hnot hjr i hj.symm hxj.symm)
          exact ⟨fresh_ray_trans (h₀away j) hray
            (fresh_ray_trans (h.away j z hz) radial_z hqz.symm), radial_z⟩
        · have off : ¬ CoRadialRay S (x₀ j) (x j) := fun hroot =>
            hxj (fresh_ray_trans (h₀away i) hir.symm (fresh_ray_trans (h₀away j) hray hroot))
          have hnon : ¬ IsCoRadialPt T (x j) := by
            rintro ⟨w, hw, hne, hwr⟩
            obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hw
            rw [hc'] at hwr
            exact off (original_rays (fun e => hne (congrArg x e)) hwr).1
          have hsing : p j = {x j} := by
            rcases h.active j with hs | ⟨hh, _⟩ | ⟨_, hh⟩
            · exact hs
            · rcases hh with h3 | ⟨hh, _⟩
              · exact (hout ⟨_, memT j, hnon, by simpa only [InInt3, hc', hr] using h3⟩).elim
              · exact (off hh).elim
            · exact (off (hh _ (hm j)).1).elim
          have hz' : z = x j := by simpa only [hsing, Set.mem_singleton_iff] using hz
          subst z
          have hstrong := fresh_theta_pos (away i) (away j) hxj
          have hg := fresh_gap_le (S := T) (fresh_mem_gaps.mpr
            ⟨⟨_, memT i, _, memT j, by simp only [theta, hc']⟩, hstrong⟩)
          have hangle' := fresh_theta_congr (away j) (sg hq).1 hqz.symm (d := x i)
          unfold theta at hangle' hg
          rw [EuclideanGeometry.angle_comm q, EuclideanGeometry.angle_comm (x j)] at hangle'
          have hbound := bound hq
          unfold theta at hbound
          exfalso
          linarith
      · have hangle' := fresh_theta_congr (sg hq).1 (h.away j z hz) hqz (d := x₀ j)
        have hbtw := EuclideanGeometry.angle_le_angle_add_angle (center S) (x₀ i) q (x₀ j)
        have hbi := bound hq
        rw [fresh_theta_congr (h₀away i) (away i) hir] at hbi
        have hbj := h.angle_bound j z hz
        unfold theta at hangle' hbi hbj
        rw [EuclideanGeometry.angle_comm (x₀ j)] at hbj
        -- Use the original gap itself for the two initial-ray cones.
        have hlow' : minGap S ≤ theta S (x₀ i) (x₀ j) :=
          fresh_gap_le (fresh_mem_gaps.mpr ⟨⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i),
            _, Finset.mem_image_of_mem _ (Finset.mem_univ j), rfl⟩,
            fresh_theta_pos (h₀away i) (h₀away j) hray⟩)
        unfold theta at hlow'
        exfalso
        linarith
    · intro j hij q hq hqr z hz hzr
      rw [root hq hqr]
      exact ⟨fun hlt => h.order i j hij hlt _ (hm i) hir z hz hzr,
        fun hlt => h.order j i hij.symm hlt z hz hzr _ (hm i) hir⟩
    · exact fun _ _ _ z hz hzr => root hz hzr
    · exact fun _ _ _ _ => hclosest
    · exact Or.inr (Or.inl ⟨Or.inr ⟨hir, hna⟩, fun _ hq => (sg hq).2.1⟩)
  obtain ⟨d, hd, hseg⟩ := hf
  have stay (hd : d = x i) : CoRadialPathInvariant S x₀ x (Function.update p i A) := by
    have hsub : A ⊆ {x i} := by simpa only [hd, segment_same] using hseg
    have hEq : A = p i := by rw [hi]; exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hA)
    simpa only [hEq, Function.update_eq_self] using h
  by_cases hN : (coRadialDest T (x i)).Nonempty
  swap
  · exact stay (by simpa only [orStay, ite_eq_right hN, Set.mem_singleton_iff] using hd)
  rw [orStay, ite_eq_left hN] at hd
  unfold coRadialDest at hd
  split at hd
  · split at hd
    · rename_i ho
      rw [Set.mem_singleton_iff] at hd
      apply radial (hd ▸ hseg)
      exact Or.inl ⟨ho.1, by simpa only [InInt3, hc', hr] using ho.2⟩
    · exact stay hd
  · rename_i hout
    split at hd
    · split at hd
      · rename_i hin
        rw [Set.mem_singleton_iff] at hd
        apply radial (hd ▸ hseg)
        exact Or.inr ⟨hin.1, by simpa only [InSED3, hc', hr] using hin.2⟩
      · exact stay hd
    · rename_i hin
      split at hd
      · rename_i hcl
        exact turn hseg hd.1 hd.2 hcl hout hin
      · exact stay hd

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
