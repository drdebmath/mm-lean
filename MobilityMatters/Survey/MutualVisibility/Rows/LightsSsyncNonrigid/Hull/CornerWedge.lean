module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Shared.Inner2
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

/-!
# hullProg (hub task #1844, piece of #1923): the two supporting lines at a corner

Status: PROVED (`corner_wedge : CornerWedgeStmt`; hub task #1926). New program (#1844), no paper
attribution, no row credit. Proof: a Hahn-Banach functional (vector `d`) separates the extreme
robot `c i` from the hull of the others, so `⟪c j - c i, d⟫ < 0` for `j ≠ i`. With `d⊥` the
rotation of `d`, the slope `t j = ⟪c j - c i, d⊥⟫ / -⟪c j - c i, d⟫` has a maximum at `j₁` and a
minimum at `j₂`. If they agree, every robot lies on the ray `t • d⊥ - d` (first disjunct; also when
`c i` is alone). Otherwise `d⊥ + t j₁ • d` and `-(d⊥ + t j₂ • d)`, normalised, are the two normals,
since `⟪c j - c i, d⊥ + τ • d⟫ = -⟪c j - c i, d⟫ * (t j - τ)`.

| source | Lean name | status |
|---|---|---|
| two supporting lines at a corner (new program #1844, piece of #1923) | `corner_wedge` | PROVED |
-/


namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.CornerWedge

open MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

/-- **The two edges at a corner**: the robots at an extreme point `c i` either all lie on one ray
from it (collinear configuration, `c i` an end), or there are two supporting lines through `c i`
with unit outward normals `n₁`, `n₂`, each holding a robot `c j₁`, `c j₂` strictly inside the
other one. -/
def CornerWedgeStmt : Prop :=
  ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ i, ExtIn c i →
    (∃ e : P, e ≠ 0 ∧ ∀ j, ∃ s : ℝ, 0 ≤ s ∧ c j - c i = s • e) ∨
    ∃ (j₁ j₂ : Fin k) (n₁ n₂ : P), ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧
      (∀ j, inner ℝ (c j - c i) n₁ ≤ 0) ∧ (∀ j, inner ℝ (c j - c i) n₂ ≤ 0) ∧
      inner ℝ (c j₁ - c i) n₁ = 0 ∧ inner ℝ (c j₂ - c i) n₂ = 0 ∧
      inner ℝ (c j₁ - c i) n₂ < 0 ∧ inner ℝ (c j₂ - c i) n₁ < 0

/-- The Euclidean inner product on the plane in coordinates: `⟪x, y⟫ = x 0 * y 0 + x 1 * y 1`
(the proof is the shared `Shared.Inner2.inner_coord2`). -/
theorem inner_coord (x y : P) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 :=
  MobilityMatters.Survey.MutualVisibility.Shared.Inner2.inner_coord2 x y

/-- The rotation of `d` by a quarter turn, `(-d 1, d 0)`; it is orthogonal to `d` and has the same length. -/
def perpVec (d : P) : P := !₂[-d 1, d 0]

/-- The coordinates of `perpVec d`: `-d 1` in position 0 and `d 0` in position 1. -/
theorem perpVec_coord (d : P) : perpVec d 0 = - d 1 ∧ perpVec d 1 = d 0 := by simp [perpVec]

/-- A nonzero vector `m` gives a unit vector `n` and a positive scalar `a` with `⟪v, n⟫ = a * ⟪v, m⟫` for every `v` (normalisation of `m`). -/
theorem unit_of_ne {m : P} (hm : m ≠ 0) :
    ∃ n : P, ‖n‖ = 1 ∧ ∃ a : ℝ, 0 < a ∧ ∀ v, inner ℝ v n = a * inner ℝ v m :=
  ⟨(‖m‖⁻¹ : ℝ) • m, norm_smul_inv_norm hm, ‖m‖⁻¹, inv_pos.2 (norm_pos_iff.2 hm),
    fun v => by rw [real_inner_smul_right]⟩

/-- If `d` is not the zero vector (`0 < d 0 ^ 2 + d 1 ^ 2`), then `perpVec d + τ • d` is nonzero for every `τ`. -/
theorem perp_add_ne {d : P} (hN : 0 < d 0 ^ 2 + d 1 ^ 2) (τ : ℝ) : perpVec d + τ • d ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  simp [perpVec] at h0 h1
  have : d 0 ^ 2 + d 1 ^ 2 = 0 := by linear_combination d 0 * h1 - d 1 * h0
  linarith

/-- The statement of `CornerWedgeStmt`, proved. A Hahn-Banach vector `d` separates the extreme robot `c i` from the others; the slopes `t j` of the other robots relative to `d` have a maximum at `j₁` and a minimum at `j₂`. Equal extremes give the single-ray case; otherwise the normalised `perpVec d + t j₁ • d` and `-(perpVec d + t j₂ • d)` are the two supporting normals. -/
theorem corner_wedge_aux : ∀ (k : ℕ) (c : Config k), Function.Injective c → ∀ i, ExtIn c i →
    (∃ e : P, e ≠ 0 ∧ ∀ j, ∃ s : ℝ, 0 ≤ s ∧ c j - c i = s • e) ∨
    ∃ (j₁ j₂ : Fin k) (n₁ n₂ : P), ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧
      (∀ j, inner ℝ (c j - c i) n₁ ≤ 0) ∧ (∀ j, inner ℝ (c j - c i) n₂ ≤ 0) ∧
      inner ℝ (c j₁ - c i) n₁ = 0 ∧ inner ℝ (c j₂ - c i) n₂ = 0 ∧
      inner ℝ (c j₁ - c i) n₂ < 0 ∧ inner ℝ (c j₂ - c i) n₁ < 0 := by
  classical
  intro k c _hc i hi
  have hS : (c '' {j | j ≠ i}).Finite := Set.toFinite _
  obtain ⟨f, r, hfr, hrf⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (hS.isCompact_convexHull (𝕜 := ℝ)).isClosed hi
  set d : P := (InnerProductSpace.toDual ℝ P).symm f with hdd
  have hd : ∀ j, j ≠ i → inner ℝ (c j - c i) d < 0 := by
    intro j hj
    rw [real_inner_comm, hdd, InnerProductSpace.toDual_symm_apply, map_sub]
    have := hfr (c j) (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
    linarith
  set T := Finset.univ.filter (fun j : Fin k => j ≠ i) with hTdef
  by_cases hT : T.Nonempty
  swap
  · left
    refine ⟨EuclideanSpace.single 0 1, ?_, fun j => ⟨0, le_rfl, ?_⟩⟩
    · intro h
      have := congrArg (fun x : P => x 0) h
      simp at this
    · have : j = i := by
        by_contra hj
        exact hT ⟨j, by simp [T, hj]⟩
      subst this
      simp
  obtain ⟨j₀, hj₀T⟩ := hT
  have hj₀i : j₀ ≠ i := (Finset.mem_filter.1 hj₀T).2
  have hN : 0 < d 0 ^ 2 + d 1 ^ 2 := by
    by_contra hN
    have h0 : d 0 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have h1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
    have := hd j₀ hj₀i
    rw [inner_coord, h0, h1] at this
    simp at this
  set dp : P := perpVec d with hdp
  set t : Fin k → ℝ := fun j => inner ℝ (c j - c i) dp / (-(inner ℝ (c j - c i) d)) with ht
  obtain ⟨j₁, hj₁T, hj₁⟩ := T.exists_max_image t ⟨j₀, hj₀T⟩
  obtain ⟨j₂, hj₂T, hj₂⟩ := T.exists_min_image t ⟨j₀, hj₀T⟩
  have hj₁i : j₁ ≠ i := (Finset.mem_filter.1 hj₁T).2
  have hj₂i : j₂ ≠ i := (Finset.mem_filter.1 hj₂T).2
  have hmemT : ∀ j, j ≠ i → j ∈ T := fun j hj => by simp [T, hj]
  have key : ∀ j, j ≠ i → ∀ τ : ℝ,
      inner ℝ (c j - c i) (dp + τ • d) = (-(inner ℝ (c j - c i) d)) * (t j - τ) := by
    intro j hj τ
    have h := (hd j hj).ne
    simp only [t, inner_add_right, real_inner_smul_right]
    field_simp
    ring
  by_cases heq : t j₁ ≤ t j₂
  · left
    set τ := t j₁ with hτ
    clear_value τ
    refine ⟨τ • dp - d, ?_, fun j => ?_⟩
    · intro h
      have h0 := congrArg (fun x : P => x 0) h
      have h1 := congrArg (fun x : P => x 1) h
      simp [dp, perpVec] at h0 h1
      have : d 0 ^ 2 + d 1 ^ 2 = 0 := by linear_combination -(d 0) * h0 - d 1 * h1
      linarith
    · by_cases hj : j = i
      · subst hj
        exact ⟨0, le_rfl, by simp⟩
      have htj : t j = τ := le_antisymm (hj₁ j (hmemT j hj)) (le_trans heq (hj₂ j (hmemT j hj)))
      have hk := key j hj τ
      rw [htj, sub_self, mul_zero] at hk
      have hdj := hd j hj
      refine ⟨-(inner ℝ (c j - c i) d) / (d 0 ^ 2 + d 1 ^ 2), div_nonneg (by linarith) hN.le, ?_⟩
      rw [inner_coord] at hk hdj ⊢
      simp [dp, perpVec] at hk
      ext m
      fin_cases m
      · simp [dp, perpVec]
        field_simp
        linear_combination (-(d 1)) * hk
      · simp [dp, perpVec]
        field_simp
        linear_combination (d 0) * hk
  · right
    push Not at heq
    obtain ⟨n₁, hn₁, a₁, ha₁, hin₁⟩ := unit_of_ne (perp_add_ne hN (t j₁))
    obtain ⟨n₂, hn₂, a₂, ha₂, hin₂⟩ := unit_of_ne (neg_ne_zero.2 (perp_add_ne hN (t j₂)))
    have e₁ : ∀ j, j ≠ i → inner ℝ (c j - c i) n₁ =
        a₁ * ((-(inner ℝ (c j - c i) d)) * (t j - t j₁)) := by
      intro j hj
      rw [hin₁, key j hj]
    have e₂ : ∀ j, j ≠ i → inner ℝ (c j - c i) n₂ =
        a₂ * ((-(inner ℝ (c j - c i) d)) * (t j₂ - t j)) := by
      intro j hj
      rw [hin₂, inner_neg_right, key j hj]
      ring
    refine ⟨j₁, j₂, n₁, n₂, hn₁, hn₂, fun j => ?_, fun j => ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; simp
      rw [e₁ j hj]
      have := hd j hj
      have := hj₁ j (hmemT j hj)
      exact mul_nonpos_of_nonneg_of_nonpos ha₁.le
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · by_cases hj : j = i
      · subst hj; simp
      rw [e₂ j hj]
      have := hd j hj
      have := hj₂ j (hmemT j hj)
      exact mul_nonpos_of_nonneg_of_nonpos ha₂.le
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    · rw [e₁ j₁ hj₁i]; simp
    · rw [e₂ j₂ hj₂i]; simp
    · rw [e₂ j₁ hj₁i]
      have := hd j₁ hj₁i
      exact mul_neg_of_pos_of_neg ha₂ (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    · rw [e₁ j₂ hj₂i]
      have := hd j₂ hj₂i
      exact mul_neg_of_pos_of_neg ha₁ (mul_neg_of_pos_of_neg (by linarith) (by linarith))

/-- **Two supporting lines at a corner** (hub task #1926): every extreme point of an injective configuration is either the end of a single ray holding all robots, or has two supporting lines as in `CornerWedgeStmt`. -/
theorem corner_wedge : CornerWedgeStmt := corner_wedge_aux

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.CornerWedge
