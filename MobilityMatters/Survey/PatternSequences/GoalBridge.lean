module

public import MobilityMatters.Survey.PatternSequences.Goal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The multiset goal implies the set goal (hub task 92, bridge)

A direct similarity of the plane in the sense of `PatternFormation.IsDirectSimilarity` (distances
scaled by `r > 0`, signed areas by `r²`) is a map `x ↦ b + r R_θ x` (`Symmetricity.dirSim`), so a
configuration that forms the multiset pattern `F` up to a direct similarity occupies the set
`F.toFinset` up to a direct similarity.

Proof of the first item (elementary, no isometry theory): with `b = σ 0` and `u = σ e₁ - b`
(`|u| = r`), polarisation of the two distance identities gives `u · (σ x - b) = r² x₀`, and the
signed area of `σ 0, σ e₁, σ x` gives `u × (σ x - b) = r² x₁`; solving with `u = r (cos θ, sin θ)`
yields `σ x = dirSim r θ b x` for every `x`.

| source | Lean name | status |
|---|---|---|
| distance by coordinates (helper) | `dist_sq_coord` | PROVED |
| unit circle point is `(cos θ, sin θ)` (helper) | `exists_cos_sin_eq` | PROVED |
| a direct similarity is `dirSim r θ b` (helper) | `eq_dirSim_of_isDirectSimilarity` | PROVED |
| direct similarities of the plane | `directSim_of_isDirectSimilarity` | PROVED |
| multiset goal → set goal | `goalDirect_imp_goalSetDirect` | PROVED |
-/

namespace MobilityMatters.Survey.PatternSequences

open MobilityMatters.Plane

/-- Squared distance in the plane, by coordinates. -/
theorem dist_sq_coord (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.PatternSequences.sq_dist_coord x y

/-- Every point of the unit circle is `(cos θ, sin θ)`. -/
theorem exists_cos_sin_eq (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = c ∧ Real.sin θ = s := by
  have h1 : -1 ≤ c := by nlinarith [sq_nonneg (c + 1), sq_nonneg s]
  have h2 : c ≤ 1 := by nlinarith [sq_nonneg (c - 1), sq_nonneg s]
  have hs : Real.sqrt (1 - c ^ 2) = |s| := by
    rw [show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases h0 : 0 ≤ s
  · exact ⟨Real.arccos c, Real.cos_arccos h1 h2, by rw [Real.sin_arccos, hs, abs_of_nonneg h0]⟩
  · refine ⟨-Real.arccos c, by rw [Real.cos_neg, Real.cos_arccos h1 h2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_neg (lt_of_not_ge h0), neg_neg]

/-- **A direct similarity of the plane is a map `x ↦ b + r R_θ x`** (hub task 92).

From the geometric definition `PatternFormation.IsDirectSimilarity σ` -- every distance is
multiplied by one and the same `r > 0` and every signed area by `r²` -- extract the ratio `r`,
an angle `θ` and a translation vector `b` such that `σ = dirSim r θ b`
(`dirSim` of `MobilityMatters/Formalization/Framework/Symmetricity.lean`, `x ↦ b + r R_θ x`).

The second hypothesis (signed areas multiplied by `+r²`, not `-r²`) is exactly what rules out a
**reflection**: the definition admits only the orientation-preserving similarities, so the normal
form carries a rotation and no reflection.  The theorem is the geometric-to-algebraic bridge of
this file: it feeds `directSim_of_isDirectSimilarity` (the set-level corollary) and hence
`goalDirect_imp_goalSetDirect`.

The proof is elementary and uses no isometry theory.  With `b = σ 0` and `u = σ e₁ - b` (of length
`r`), polarisation of the two distance identities gives `u · (σ x - b) = r² x₀`, and the signed area
of the triangle `σ 0, σ e₁, σ x` gives `u × (σ x - b) = r² x₁`; writing `u = r (cos θ, sin θ)`
(`exists_cos_sin_eq`) and solving the resulting `2 × 2` system for `σ x - b` yields
`σ x = dirSim r θ b x` for every `x`. -/
theorem eq_dirSim_of_isDirectSimilarity {σ : P → P}
    (hσ : PatternFormation.IsDirectSimilarity σ) :
    ∃ r > 0, ∃ θ : ℝ, ∃ b : P, σ = Formalization.Symmetricity.dirSim r θ b := by
  obtain ⟨r, hr, hd, ha⟩ := hσ
  have hsq : ∀ x y, (σ x 0 - σ y 0) ^ 2 + (σ x 1 - σ y 1) ^ 2
      = r ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
    intro x y
    rw [← dist_sq_coord, ← dist_sq_coord, hd, mul_pow]
  let e : P := !₂[1, 0]
  have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = 0 := by simp [e]
  have hz0 : (0 : P) 0 = 0 := by simp
  have hz1 : (0 : P) 1 = 0 := by simp
  set u0 := σ e 0 - σ 0 0 with hu0
  set u1 := σ e 1 - σ 0 1 with hu1
  have hu : u0 ^ 2 + u1 ^ 2 = r ^ 2 := by
    have := hsq e 0
    rw [he0, he1, hz0, hz1] at this
    rw [hu0, hu1, this]; ring
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨θ, hc, hs⟩ := exists_cos_sin_eq (u0 / r) (u1 / r) (by
    rw [div_pow, div_pow, ← add_div, hu, div_self (pow_ne_zero 2 hr0)])
  refine ⟨r, hr, θ, σ 0, ?_⟩
  funext x
  have h1 := hsq x 0
  have h2 := hsq x e
  have h3 := ha 0 e x
  rw [hz0, hz1] at h1
  rw [he0, he1] at h2
  simp only [PatternFormation.signedArea, he0, he1, hz0, hz1] at h3
  have hdot : u0 * (σ x 0 - σ 0 0) + u1 * (σ x 1 - σ 0 1) = r ^ 2 * x 0 := by
    rw [hu0, hu1]; linear_combination (h1 - h2 + hu) / 2
  have hcr : u0 * (σ x 1 - σ 0 1) - u1 * (σ x 0 - σ 0 0) = r ^ 2 * x 1 := by
    rw [hu0, hu1]; linear_combination h3
  have k0 : r ^ 2 * ((σ x 0 - σ 0 0) - (u0 * x 0 - u1 * x 1)) = 0 := by
    linear_combination (-(σ x 0 - σ 0 0)) * hu + u0 * hdot - u1 * hcr
  have k1 : r ^ 2 * ((σ x 1 - σ 0 1) - (u1 * x 0 + u0 * x 1)) = 0 := by
    linear_combination (-(σ x 1 - σ 0 1)) * hu + u1 * hdot + u0 * hcr
  have k0' := (mul_eq_zero.mp k0).resolve_left (pow_ne_zero 2 hr0)
  have k1' := (mul_eq_zero.mp k1).resolve_left (pow_ne_zero 2 hr0)
  ext i
  fin_cases i
  · simp only [Formalization.Symmetricity.dirSim, hc, hs]
    simp
    field_simp
    linear_combination k0'
  · simp only [Formalization.Symmetricity.dirSim, hc, hs]
    simp
    field_simp
    linear_combination k1'

/-- **The image of a finite set of points under a direct similarity is a direct similarity of
sets** (hub task 92): for every finite set `V` of points, a direct similarity `σ` relates `V` to
its image, `Formalization.Symmetricity.DirectSim V (V.image σ)`.

`DirectSim V W` is the *set-level* relation of [Das2020Luminous] p. 90581 (`V ≡ W`): `W` is the
image of `V` by some `dirSim r θ b` with `r > 0`, i.e. a translation, a positive scaling and a
rotation, with no reflection.  A `PatternFormation.IsDirectSimilarity` is such a map on the whole
plane (`eq_dirSim_of_isDirectSimilarity`), so its restriction to any finite `V` is a `DirectSim`
between `V` and its image: the proof extracts the ratio `r`, the angle `θ` and the translation `b`
from the normal form and rewrites the image with the same `dirSim r θ b` (the hypothesis `hσ` is
what supplies `r > 0` and the absence of a reflection).

Role: this is the step that turns the family's **multiset** reading -- a `strongSnapshot` equal to
`F.map σ` up to a direct similarity (`GoalDirect`) -- into the **set** reading `GoalSetDirect`,
which compares `points (c t)` with a pattern set up to `DirectSim` and is what the variant engines
read (`Assemble/Plane/Sequence.lean`, `seqModel`).  It is the direct-similarity counterpart, for a
finite set of points, of the map `Finset.image` that `goalDirect_imp_goalSetDirect` applies to the
pattern. -/
theorem directSim_of_isDirectSimilarity {σ : P → P}
    (hσ : PatternFormation.IsDirectSimilarity σ) (V : Finset P) :
    Formalization.Symmetricity.DirectSim V (V.image σ) := by
  obtain ⟨r, hr, θ, b, rfl⟩ := eq_dirSim_of_isDirectSimilarity hσ
  exact ⟨r, hr, θ, b, rfl⟩

/-- **The multiset goal implies the set goal** (hub task 92): a run that forms the patterns
`F 0, …, F (m-1)` in order, repeatedly, up to a direct similarity in the *multiset* sense
(`GoalDirect`, i.e. `strongSnapshot (c (τ i))` equals `F ⟨i % m, _⟩` mapped by a direct
similarity), also forms the sequence of their **sets of distinct points** `(F i).toFinset` in the
*set* sense (`GoalSetDirect`).

The hypothesis `hm : 0 < m` only makes the index `i % m` total; `h` is the multiset reading, and
its witness `τ` (strictly monotone) is reused unchanged.  At every step `τ i` the multiset
`strongSnapshot (c (τ i))` is the pattern `F ⟨i % m, _⟩` mapped by a direct similarity `σ`, so the
**set of occupied points** `points (c (τ i))` is `(F ⟨i % m, _⟩).toFinset` mapped by `σ`
(`Multiset.toFinset_map`, after `← he`), and `directSim_of_isDirectSimilarity` turns that set-level
equality into `DirectSim ((F …).toFinset) (points (c (τ i)))`.

Role: the **contraction** bridge of the family, from this family's multiset goals (`Goal`,
`GoalDirect`) to the set goals the variant engines read (`GoalSetDirect`, `GoalSet`).  Passing to
`toFinset` forgets that a pattern may repeat a point, so the set side admits a pattern with fewer
points than there are robots (`goalSetDirect_satisfiable`), whereas on the multiset side every
pattern has as many points as robots (`goal_card`). -/
theorem goalDirect_imp_goalSetDirect {n m : ℕ} (hm : 0 < m) {c : ℕ → Config n}
    {F : Fin m → Multiset P} (h : GoalDirect hm c F) :
    GoalSetDirect hm c (fun i => (F i).toFinset) := by
  obtain ⟨τ, hτ, hs⟩ := h
  refine ⟨τ, hτ, fun i => ?_⟩
  obtain ⟨σ, hσ, he⟩ := hs i
  have hp : points (c (τ i)) = (F ⟨i % m, Nat.mod_lt i hm⟩).toFinset.image σ := by
    rw [← Multiset.toFinset_map, ← he]
    rfl
  rw [hp]
  exact directSim_of_isDirectSimilarity hσ _

end MobilityMatters.Survey.PatternSequences
