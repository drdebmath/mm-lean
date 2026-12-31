module

public import MobilityMatters.Variants.Gathering.TwoColourProgram
public import Mathlib.Analysis.Normed.Affine.AddTorsor

@[expose] public section

/-!
# Longest-distance pairs of points on a segment

Shared geometry for the onLDS phases of Terai2023Gathering, Algorithm 1
(Lemmas 9--13, PDF pp. 17--19). If the occupied set contains both endpoints
of a nondegenerate segment and lies inside it, then every longest pair is the
two endpoints, in some order. So the analytical choices `longestPair`,
`endpointSet` and `ldsMidpoint` are determined by the segment, whatever order
the classical choice picks: `endpointSet s = {p, q}` and
`ldsMidpoint s = Plane.midpoint p q`. The nearest endpoint is `p` or `q`.

No phase or convergence lemma is proved here.
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane AffineMap

/-- On a segment, the distance of two points is at most the length, and only
the endpoints attain it. -/
theorem segment_dist_le {p q x y : P} (hx : x ∈ segment ℝ p q) (hy : y ∈ segment ℝ p q) :
    dist x y ≤ dist p q ∧ (dist x y = dist p q → p ≠ q → (x = p ∧ y = q) ∨ (x = q ∧ y = p)) := by
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨a, ⟨ha0, ha1⟩, rfl⟩ := hx
  obtain ⟨b, ⟨hb0, hb1⟩, rfl⟩ := hy
  rw [dist_lineMap_lineMap, Real.dist_eq]
  have hab : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨by simpa using mul_le_mul_of_nonneg_right hab dist_nonneg, fun he hpq => ?_⟩
  have hd : 0 < dist p q := dist_pos.mpr hpq
  have h1 : |a - b| = 1 := by
    have := he
    field_simp at this
    linarith
  rcases abs_eq (zero_le_one) |>.mp h1 with h | h
  · right
    have ha : a = 1 := by linarith
    have hb : b = 0 := by linarith
    subst ha hb
    simp
  · left
    have ha : a = 0 := by linarith
    have hb : b = 1 := by linarith
    subst ha hb
    simp

/-- Every longest pair of an onLDS set is its two segment endpoints. -/
theorem isLongestPair_endpoints {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) {l : P × P}
    (hl : IsLongestPair s l) : (l.1 = p ∧ l.2 = q) ∨ (l.1 = q ∧ l.2 = p) := by
  obtain ⟨h1, h2, hmax⟩ := hl
  have hseg := segment_dist_le (hs _ h1) (hs _ h2)
  exact hseg.2 (le_antisymm hseg.1 (hmax p hp q hq)) hpq

/-- If `s` contains the distinct points `p` and `q` and lies in the segment between them, then the
chosen pair `longestPair s` is `(p, q)` or `(q, p)`. Used in all the lemmas below and in
`TwoColourCounterexample`. -/
theorem longestPair_endpoints {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) :
    ((longestPair s).1 = p ∧ (longestPair s).2 = q) ∨
      ((longestPair s).1 = q ∧ (longestPair s).2 = p) :=
  isLongestPair_endpoints hp hq hpq hs (longestPair_spec s ⟨p, hp⟩)

/-- If `s` contains the distinct points `p` and `q` and lies in the segment between them, then
`endpointSet s` is `{p, q}`, whichever order was chosen. Used in `TwoColourCounterexample`. -/
theorem endpointSet_eq {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) : endpointSet s = {p, q} := by
  unfold endpointSet
  rcases longestPair_endpoints hp hq hpq hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Finset.pair_comm]

/-- If `s` contains the distinct points `p` and `q` and lies in the segment between them, then
`ldsMidpoint s` is the midpoint of `p` and `q`, whichever order was chosen. Used in
`TwoColourCounterexample`. -/
theorem ldsMidpoint_eq {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) : ldsMidpoint s = Plane.midpoint p q := by
  unfold ldsMidpoint
  rcases longestPair_endpoints hp hq hpq hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, Plane.midpoint_comm]

/-- If `s` contains the distinct points `p` and `q` and lies in the segment between them, then for
every point `own`, in `s` or not, `nearestEndpoint s own` is `p` or `q`. -/
theorem nearestEndpoint_mem {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) (own : P) :
    nearestEndpoint s own = p ∨ nearestEndpoint s own = q := by
  unfold nearestEndpoint
  rcases longestPair_endpoints hp hq hpq hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2] <;> split_ifs <;> simp

/-- The nearest endpoint is at least as near as the other endpoint. -/
theorem dist_nearestEndpoint_le {s : Finset P} {p q : P} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) (hs : ∀ x ∈ s, x ∈ segment ℝ p q) (own : P) :
    dist own (nearestEndpoint s own) ≤ dist own p ∧
      dist own (nearestEndpoint s own) ≤ dist own q := by
  unfold nearestEndpoint
  rcases longestPair_endpoints hp hq hpq hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [h1, h2] <;> split_ifs with h <;> constructor <;> linarith

end MobilityMatters.Variants.Gathering.TwoColourProgram
