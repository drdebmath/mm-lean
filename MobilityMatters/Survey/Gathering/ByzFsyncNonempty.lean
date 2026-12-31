module

public import MobilityMatters.Survey.Gathering.ByzFsyncTarget
public import Mathlib.Analysis.Convex.Radon

@[expose] public section

/-!
# Byzantine FSYNC gathering: the safe set is nonempty

Subtask of hub task #444 (`gathering/byzantine_fsync`).  The definitions are in
`ByzFsyncTarget.lean`.

| statement | Lean name | status |
|---|---|---|
| three robots: some point sees every pair at a non-acute angle | `thalesSet_nonempty` | PROVED |
| four robots or more: the convex hulls with one robot removed meet (Helly) | `robustHull_nonempty` | PROVED |

Proof of `thalesSet_nonempty`: a vertex with a non-acute angle (coincident or collinear robots
included), otherwise the orthocenter of the acute triangle, in coordinates (`exists_acute_point`).
Proof of `robustHull_nonempty`: `Convex.helly_theorem'` in dimension 2; any three hulls contain a
robot of `m` minus those three, which exists since `4 ≤ card m`.
-/

namespace MobilityMatters.Survey.Gathering.ByzFsyncTarget

open MobilityMatters.Plane

noncomputable section

lemma inner_coords (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- A point that sees the three pairs of a three-robot multiset at non-acute angles is in its
Thales set (coincident robots are covered, since a repeated value is one of the three). -/
lemma mem_thalesSet_three (a b c g : P) (hab : inner ℝ (a - g) (b - g) ≤ 0)
    (hac : inner ℝ (a - g) (c - g) ≤ 0) (hbc : inner ℝ (b - g) (c - g) ≤ 0) :
    g ∈ thalesSet ({a, b, c} : Multiset P) := by
  classical
  have hba : inner ℝ (b - g) (a - g) ≤ 0 := by rw [real_inner_comm]; exact hab
  have hca : inner ℝ (c - g) (a - g) ≤ 0 := by rw [real_inner_comm]; exact hac
  have hcb : inner ℝ (c - g) (b - g) ≤ 0 := by rw [real_inner_comm]; exact hbc
  intro x hx y hy
  change x ∈ a ::ₘ b ::ₘ c ::ₘ 0 at hx
  change y ∈ (a ::ₘ b ::ₘ c ::ₘ 0).erase x at hy
  by_cases hxa : a = x
  · subst hxa
    rw [Multiset.erase_cons_head] at hy
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
    rcases hy with rfl | rfl <;> assumption
  · rw [Multiset.erase_cons_tail (h := hxa)] at hy
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | hx
    · exact absurd rfl hxa
    rw [Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · rcases hx with rfl | rfl <;> assumption
    by_cases hxb : b = x
    · subst hxb
      rw [Multiset.erase_cons_head] at hy
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
      subst hy; assumption
    · rw [Multiset.erase_cons_tail (h := hxb)] at hy
      rcases hx with rfl | rfl
      · exact absurd rfl hxb
      · rw [Multiset.erase_cons_head] at hy
        simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
        subst hy; assumption

/-- The orthocenter case: an acute triangle has a point seeing every pair at a non-acute angle. -/
lemma exists_acute_point (a b c : P) (h1 : 0 < inner ℝ (b - a) (c - a))
    (h2 : 0 < inner ℝ (a - b) (c - b)) (h3 : 0 < inner ℝ (a - c) (b - c)) :
    ∃ g : P, inner ℝ (a - g) (b - g) ≤ 0 ∧ inner ℝ (a - g) (c - g) ≤ 0 ∧
      inner ℝ (b - g) (c - g) ≤ 0 := by
  simp only [inner_coords, PiLp.sub_apply] at h1 h2 h3
  set p0 := a 0 - c 0 with hp0
  set p1 := a 1 - c 1 with hp1
  set q0 := b 0 - c 0 with hq0
  set q1 := b 1 - c 1 with hq1
  set α := p0 * q0 + p1 * q1 with hα
  set D := p0 * q1 - p1 * q0 with hD
  have hX : 0 < (p0 * p0 + p1 * p1) - α := by
    have : (p0 * p0 + p1 * p1) - α = (b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1) := by
      simp only [hp0, hp1, hq0, hq1, hα]; ring
    rw [this]; exact h1
  have hY : 0 < (q0 * q0 + q1 * q1) - α := by
    have : (q0 * q0 + q1 * q1) - α = (a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1) := by
      simp only [hp0, hp1, hq0, hq1, hα]; ring
    rw [this]; exact h2
  have hαpos : 0 < α := by
    have : α = (a 0 - c 0) * (b 0 - c 0) + (a 1 - c 1) * (b 1 - c 1) := by
      simp only [hp0, hp1, hq0, hq1, hα]
    rw [this]; exact h3
  have hlag : D * D = (p0 * p0 + p1 * p1) * (q0 * q0 + q1 * q1) - α * α := by
    simp only [hD, hα]; ring
  have hDsq : 0 < D * D := by
    rw [hlag]; nlinarith [mul_pos hX hY]
  have hDne : D ≠ 0 := by
    intro h; rw [h] at hDsq; simp at hDsq
  set h0 := α * (q1 - p1) / D with hh0
  set h1' := α * (p0 - q0) / D with hh1
  refine ⟨c + !₂[h0, h1'], ?_⟩
  -- every product equals |h|^2 - α
  have key : (h0 * h0 + h1' * h1') - α ≤ 0 := by
    have e : (h0 * h0 + h1' * h1') - α
        = -(α * ((p0 * p0 + p1 * p1) - α) * ((q0 * q0 + q1 * q1) - α)) / (D * D) := by
      rw [hh0, hh1]
      field_simp
      rw [show D ^ 2 = D * D by ring, hlag]
      ring
    rw [e]
    apply div_nonpos_of_nonpos_of_nonneg
    · have := mul_pos (mul_pos hαpos hX) hY
      linarith
    · exact le_of_lt hDsq
  have hp : h0 * p0 + h1' * p1 = α := by
    rw [hh0, hh1]; field_simp; rw [hD]; ring
  have hq : h0 * q0 + h1' * q1 = α := by
    rw [hh0, hh1]; field_simp; rw [hD]; ring
  simp only [inner_coords, PiLp.sub_apply, PiLp.add_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_⟩
  · have : (a 0 - (c 0 + h0)) * (b 0 - (c 0 + h0)) + (a 1 - (c 1 + h1')) * (b 1 - (c 1 + h1'))
        = (h0 * h0 + h1' * h1') - α + (α - (h0 * p0 + h1' * p1)) + (α - (h0 * q0 + h1' * q1)) := by
      simp only [hp0, hp1, hq0, hq1, hα]; ring
    rw [this, hp, hq]; linarith
  · have : (a 0 - (c 0 + h0)) * (c 0 - (c 0 + h0)) + (a 1 - (c 1 + h1')) * (c 1 - (c 1 + h1'))
        = (h0 * h0 + h1' * h1') - α + (α - (h0 * p0 + h1' * p1)) := by
      simp only [hp0, hp1]; ring
    rw [this, hp]; linarith
  · have : (b 0 - (c 0 + h0)) * (c 0 - (c 0 + h0)) + (b 1 - (c 1 + h1')) * (c 1 - (c 1 + h1'))
        = (h0 * h0 + h1' * h1') - α + (α - (h0 * q0 + h1' * q1)) := by
      simp only [hq0, hq1]; ring
    rw [this, hq]; linarith

/-- **Three robots**: the Thales set is nonempty.  If a robot `v` sees the other two at a
non-acute angle (this covers two robots at one point and three collinear robots, where the
middle one works), `v` is in the set; otherwise the triangle is acute and its orthocenter is. -/
theorem thalesSet_nonempty (m : Multiset P) (hm : m.card = 3) : (thalesSet m).Nonempty := by
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hm
  by_cases h1 : inner ℝ (b - a) (c - a) ≤ 0
  · refine ⟨a, mem_thalesSet_three a b c a ?_ ?_ h1⟩ <;> simp
  by_cases h2 : inner ℝ (a - b) (c - b) ≤ 0
  · refine ⟨b, mem_thalesSet_three a b c b ?_ h2 ?_⟩ <;> simp
  by_cases h3 : inner ℝ (a - c) (b - c) ≤ 0
  · refine ⟨c, mem_thalesSet_three a b c c h3 ?_ ?_⟩ <;> simp
  push Not at h1 h2 h3
  obtain ⟨g, hab, hac, hbc⟩ := exists_acute_point a b c h1 h2 h3
  exact ⟨g, mem_thalesSet_three a b c g hab hac hbc⟩

/-- **Four robots or more**: the robust hull is nonempty, by Helly's theorem in the plane
(`Convex.helly_theorem'` of `Mathlib.Analysis.Convex.Radon`): any three of the hulls contain a
fourth robot. -/
theorem robustHull_nonempty (m : Multiset P) (hm : 4 ≤ m.card) : (robustHull m).Nonempty := by
  classical
  have hR : robustHull m = ⋂ a ∈ m.toFinset, convexHull ℝ {x | x ∈ m.erase a} := by
    ext x; simp [robustHull]
  rw [hR]
  apply Convex.helly_theorem' (fun i _ => convex_convexHull ℝ _)
  intro I hI hcard
  have hfin : Module.finrank ℝ P = 2 := finrank_euclideanSpace_fin
  rw [hfin] at hcard
  have hle : I.val ≤ m := by
    rw [Multiset.le_iff_subset I.nodup]
    intro x hx
    exact Multiset.mem_toFinset.1 (hI hx)
  have hpos : 0 < (m - I.val).card := by
    rw [Multiset.card_sub hle]
    have : I.val.card = I.card := rfl
    omega
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 hpos
  refine ⟨x, Set.mem_iInter₂.2 fun a ha => subset_convexHull ℝ _ ?_⟩
  show x ∈ m.erase a
  rw [← Multiset.sub_singleton]
  have hsub : m - I.val ≤ m - {a} :=
    tsub_le_tsub_left (Multiset.singleton_le.2 (by simpa using ha)) m
  exact Multiset.mem_of_le hsub hx

end

end MobilityMatters.Survey.Gathering.ByzFsyncTarget
