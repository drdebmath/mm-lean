module

public import MobilityMatters.Formalization.Framework.Symmetricity
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Sanity of the symmetricity: the regular `k`-gon (hub task 92, item 2a)

[Das2020Luminous] §II-B p. 90580: a regular `k`-gon has symmetricity `k` and one class; with
its centre added, the centre is a degenerate `1`-gon and `q` divides `size(V) = k + 1`, so the
symmetricity is `1` and every one of the `k + 1` points is its own class (coordinator ruling
of 9 Dec 2026 16:2x on task 92: an occupied centre forces `q(V) = 1`).

| source | Lean name | status |
|---|---|---|
| §II-B, regular `k`-gon | `symQ_regularPolygon`, `alpha_regularPolygon` | PROVED |
| §II-B, centre as `1`-gon | `symQ_regularPolygon_centre`, `alpha_regularPolygon_centre` | PROVED |
| helpers: vertices distinct, centroid `c`, rotation invariance | `card_regularPolygon`, `centroid_regularPolygon`, `image_rot_regularPolygon`, `centroid_regularPolygon_centre` | PROVED |
| direct similarity `x ↦ b + r R_θ x`, ratio `r > 0` | `pgC_dirSim`, `dirSim_inj` | PROVED (hub task #6912; shared, formerly `Shared/DirsimInj.lean`) |

Proof (hub task 3297): the plane is read in `ℂ` (`pgC`, injective, `ℝ`-linear); the vertex `j`
is `c + ρ ζ^j` with `ζ = exp(2πi/k)` a primitive `k`-th root of unity, so the vertices are
distinct, their centroid is `c` (`∑ ζ^j = 0`), the rotation by `2π/k` about `c` permutes them,
and each orbit is the whole polygon. With the centre added, the centroid is `c`, a point of
the set, so `symQ_of_centroid_mem` and `alpha_of_centroid_mem` give `q = 1`, `α = k + 1`.
-/

namespace MobilityMatters.Formalization.Symmetricity

open MobilityMatters.Plane

/-- Helper: the point of the plane read as a complex number. -/
def pgC (x : P) : ℂ := ⟨x 0, x 1⟩

/-- Helper: `pgC` as an `ℝ`-linear map. -/
noncomputable def pgCL : P →ₗ[ℝ] ℂ where
  toFun := pgC
  map_add' x y := by apply Complex.ext <;> simp [pgC]
  map_smul' a x := by apply Complex.ext <;> simp [pgC]

theorem pgC_injective : Function.Injective pgC := by
  intro x y h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [pgC] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Reading a point as a complex number, a direct similarity is `b + r * exp(θ * I) * x`. -/
protected theorem pgC_dirSim (r θ : ℝ) (b x : P) :
    pgC (dirSim r θ b x) = pgC b + r * Complex.exp (θ * Complex.I) * pgC x := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp [pgC, dirSim, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring

/-- A direct similarity with positive ratio is injective.  Shared lemma (hub task #6912): the three
copies in `Das2015`, `Das2015.OnlyIf` and `Lights.SymmetricPlan` each used a different local
encoding of the points; all reduce to `pgC_dirSim`.
Both are `protected`, since the copies keep their short names. -/
protected theorem dirSim_inj {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    Function.Injective (dirSim r θ b) := by
  intro x y h
  have h' := congrArg pgC h
  rw [Symmetricity.pgC_dirSim, Symmetricity.pgC_dirSim] at h'
  have hk : (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  exact pgC_injective (mul_left_cancel₀ hk (add_left_cancel h'))

theorem pgC_rotAbout (c : P) (θ : ℝ) (x : P) :
    pgC (rotAbout c θ x) = pgC c + Complex.exp (θ * Complex.I) * (pgC x - pgC c) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;> simp [pgC, rotAbout, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  ring

/-- Helper: the primitive `k`-th root of unity `exp(2πi/k)`. -/
noncomputable def pgZ (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)

theorem pgZ_prim {k : ℕ} (hk : k ≠ 0) : IsPrimitiveRoot (pgZ k) k :=
  Complex.isPrimitiveRoot_exp k hk

theorem pgZ_ne_zero (k : ℕ) : pgZ k ≠ 0 := Complex.exp_ne_zero _

theorem pgC_rot_j (c x : P) (k j : ℕ) :
    pgC (rotAbout c (2 * Real.pi * j / k) x) = pgC c + pgZ k ^ j * (pgC x - pgC c) := by
  rw [pgC_rotAbout, pgZ, ← Complex.exp_nat_mul]
  congr 3
  push_cast
  ring

theorem pgC_rot_one (c x : P) (k : ℕ) :
    pgC (rotAbout c (2 * Real.pi / k) x) = pgC c + pgZ k * (pgC x - pgC c) := by
  rw [pgC_rotAbout, pgZ]
  congr 3
  push_cast
  ring

theorem rotAbout_self (c : P) (θ : ℝ) : rotAbout c θ c = c :=
  pgC_injective (by rw [pgC_rotAbout]; ring)

theorem pgC_centroid (V : Finset P) :
    pgC (centroid V) = ((V.card : ℂ))⁻¹ * ∑ x ∈ V, pgC x := by
  have h : pgC (centroid V) = pgCL (centroid V) := rfl
  rw [h, centroid, map_smul, map_sum, Complex.real_smul]
  push_cast
  rfl

theorem centroid_eq_of_sum {V : Finset P} {c : P} (hV : V.card ≠ 0)
    (hs : ∑ x ∈ V, pgC x = (V.card : ℂ) * pgC c) : centroid V = c := by
  apply pgC_injective
  rw [pgC_centroid, hs, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hV), one_mul]

theorem pgC_vertex (c : P) (ρ : ℝ) (k j : ℕ) :
    pgC (rotAbout c (2 * Real.pi * j / k) (c + !₂[ρ, 0])) = pgC c + ρ * pgZ k ^ j := by
  rw [pgC_rot_j]
  have : pgC (c + !₂[ρ, 0]) - pgC c = ρ := by
    apply Complex.ext <;> simp [pgC]
  rw [this]
  ring

theorem pgZ_pow_mod {k : ℕ} (hk : k ≠ 0) (n : ℕ) : pgZ k ^ n = pgZ k ^ (n % k) := by
  conv_lhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul, (pgZ_prim hk).pow_eq_one, one_pow,
    one_mul]

theorem mem_regularPolygon {k : ℕ} (hk : k ≠ 0) (c : P) (ρ : ℝ) (x : P) :
    x ∈ regularPolygon k c ρ ↔ ∃ n : ℕ, pgC x = pgC c + ρ * pgZ k ^ n := by
  constructor
  · intro hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j, pgC_vertex c ρ k j⟩
  · rintro ⟨n, hn⟩
    refine Finset.mem_image.mpr ⟨n % k, Finset.mem_range.mpr (Nat.mod_lt n (Nat.pos_of_ne_zero hk)), ?_⟩
    apply pgC_injective
    rw [pgC_vertex, hn, ← pgZ_pow_mod hk]

theorem card_regularPolygon {k : ℕ} (hk : k ≠ 0) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (regularPolygon k c ρ).card = k := by
  unfold regularPolygon
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have h := congrArg pgC hij
  simp only [pgC_vertex, add_right_inj] at h
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
  exact (pgZ_prim hk).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (mul_left_cancel₀ hρ' h)

theorem sum_regularPolygon {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ∑ x ∈ regularPolygon k c ρ, pgC x = (k : ℂ) * pgC c := by
  have hk0 : k ≠ 0 := by omega
  unfold regularPolygon
  rw [Finset.sum_image]
  · simp only [pgC_vertex, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      ← Finset.mul_sum, (pgZ_prim hk0).geom_sum_eq_zero (by omega), mul_zero, add_zero,
      nsmul_eq_mul]
  · intro i hi j hj hij
    have h := congrArg pgC hij
    simp only [pgC_vertex, add_right_inj] at h
    have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ
    exact (pgZ_prim hk0).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_left_cancel₀ hρ' h)

theorem centroid_regularPolygon {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) :
    centroid (regularPolygon k c ρ) = c := by
  have hk0 : k ≠ 0 := by omega
  apply centroid_eq_of_sum (by rw [card_regularPolygon hk0 c hρ]; exact hk0)
  rw [sum_regularPolygon hk c hρ, card_regularPolygon hk0 c hρ]

theorem centre_not_mem_regularPolygon {k : ℕ} (hk : k ≠ 0) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) :
    c ∉ regularPolygon k c ρ := by
  rw [mem_regularPolygon hk]
  rintro ⟨n, hn⟩
  have h : (ρ : ℂ) * pgZ k ^ n = 0 := by linear_combination -hn
  rcases mul_eq_zero.mp h with h | h
  · exact hρ (by exact_mod_cast h)
  · exact pow_ne_zero n (pgZ_ne_zero k) h

/-- Rotating a vertex by `2πj/k` about the centre gives a vertex. -/
theorem rot_mem_regularPolygon {k : ℕ} (hk : k ≠ 0) (c : P) (ρ : ℝ) {x : P}
    (hx : x ∈ regularPolygon k c ρ) (j : ℕ) :
    rotAbout c (2 * Real.pi * j / k) x ∈ regularPolygon k c ρ := by
  obtain ⟨n, hn⟩ := (mem_regularPolygon hk c ρ x).mp hx
  refine (mem_regularPolygon hk c ρ _).mpr ⟨n + j, ?_⟩
  rw [pgC_rot_j, hn, pow_add]
  ring

theorem image_rot_regularPolygon {k : ℕ} (hk : k ≠ 0) (c : P) (ρ : ℝ) :
    (regularPolygon k c ρ).image (rotAbout c (2 * Real.pi / k)) = regularPolygon k c ρ := by
  have hr : rotAbout c (2 * Real.pi / k) = rotAbout c (2 * Real.pi * ((1 : ℕ) : ℝ) / k) := by
    rw [Nat.cast_one, mul_one]
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hr]
    exact rot_mem_regularPolygon hk c ρ hy 1
  · intro hx
    obtain ⟨n, hn⟩ := (mem_regularPolygon hk c ρ x).mp hx
    refine Finset.mem_image.mpr ⟨rotAbout c (2 * Real.pi * ((k - 1 : ℕ) : ℝ) / k) x,
      rot_mem_regularPolygon hk c ρ hx (k - 1), ?_⟩
    apply pgC_injective
    rw [pgC_rot_one, pgC_rot_j, hn]
    have hpow : pgZ k * pgZ k ^ (k - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), (pgZ_prim hk).pow_eq_one]
    linear_combination (↑ρ * pgZ k ^ n) * hpow

/-- Helper: the orbit of `x` under the rotations by `2πj/k` about `c`, `j < k`. -/
noncomputable def pgOrb (c : P) (k : ℕ) (x : P) : Finset P :=
  (Finset.range k).image (fun j : ℕ => rotAbout c (2 * Real.pi * j / k) x)

theorem orbit_eq_pgOrb (V : Finset P) : orbit V = pgOrb (centroid V) (symQ V) := rfl

theorem pgOrb_centre {k : ℕ} (hk : k ≠ 0) (c : P) : pgOrb c k c = {c} := by
  have hf : (fun j : ℕ => rotAbout c (2 * Real.pi * j / k) c) = fun _ => c :=
    funext fun j => rotAbout_self c _
  rw [pgOrb, hf, Finset.image_const (Finset.nonempty_range_iff.mpr hk)]

theorem pgOrb_vertex {k : ℕ} (hk : k ≠ 0) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) {x : P}
    (hx : x ∈ regularPolygon k c ρ) : pgOrb c k x = regularPolygon k c ρ := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact rot_mem_regularPolygon hk c ρ hx j
  · rw [card_regularPolygon hk c hρ, pgOrb, Finset.card_image_of_injOn, Finset.card_range]
    obtain ⟨n, hn⟩ := (mem_regularPolygon hk c ρ x).mp hx
    intro i hi j hj hij
    have h := congrArg pgC hij
    simp only [pgC_rot_j, hn, add_sub_cancel_left, add_right_inj] at h
    have hne : (ρ : ℂ) * pgZ k ^ n ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hρ) (pow_ne_zero n (pgZ_ne_zero k))
    exact (pgZ_prim hk).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      (mul_right_cancel₀ hne h)

theorem vertex0_mem {k : ℕ} (hk : k ≠ 0) (c : P) (ρ : ℝ) :
    c + !₂[ρ, 0] ∈ regularPolygon k c ρ := by
  rw [mem_regularPolygon hk]
  refine ⟨0, ?_⟩
  rw [pow_zero, mul_one]
  apply Complex.ext <;> simp [pgC]

theorem image_pgOrb_regularPolygon {k : ℕ} (hk : k ≠ 0) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) :
    (regularPolygon k c ρ).image (pgOrb c k) = {regularPolygon k c ρ} := by
  have hx0 := vertex0_mem hk c ρ
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨Finset.mem_image.mpr ⟨_, hx0, pgOrb_vertex hk c hρ hx0⟩, ?_⟩
  intro s hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  exact pgOrb_vertex hk c hρ hx

theorem symQ_regularPolygon {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : 0 < ρ) :
    symQ (regularPolygon k c ρ) = k := by
  have hk0 : k ≠ 0 := by omega
  have hcard := card_regularPolygon hk0 c hρ.ne'
  refine le_antisymm ((symQ_le_card _).trans hcard.le) (le_symQ (by omega) hcard.ge ?_ ?_)
  · rw [centroid_regularPolygon hk c hρ.ne']
    exact centre_not_mem_regularPolygon hk0 c hρ.ne'
  unfold IsRotSym
  rw [centroid_regularPolygon hk c hρ.ne']
  exact image_rot_regularPolygon hk0 c ρ

theorem alpha_regularPolygon {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : 0 < ρ) :
    alpha (regularPolygon k c ρ) = 1 := by
  have hk0 : k ≠ 0 := by omega
  unfold alpha
  rw [orbit_eq_pgOrb, centroid_regularPolygon hk c hρ.ne', symQ_regularPolygon hk c hρ,
    image_pgOrb_regularPolygon hk0 c hρ.ne', Finset.card_singleton]

theorem centroid_regularPolygon_centre {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : ρ ≠ 0) :
    centroid (insert c (regularPolygon k c ρ)) = c := by
  have hk0 : k ≠ 0 := by omega
  have hn := centre_not_mem_regularPolygon hk0 c hρ
  apply centroid_eq_of_sum (by rw [Finset.card_insert_of_notMem hn]; omega)
  rw [Finset.sum_insert hn, sum_regularPolygon hk c hρ, Finset.card_insert_of_notMem hn,
    card_regularPolygon hk0 c hρ]
  push_cast
  ring

theorem symQ_regularPolygon_centre {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : 0 < ρ) :
    symQ (insert c (regularPolygon k c ρ)) = 1 := by
  apply symQ_of_centroid_mem
  rw [centroid_regularPolygon_centre hk c hρ.ne']
  exact Finset.mem_insert_self _ _

theorem alpha_regularPolygon_centre {k : ℕ} (hk : 2 ≤ k) (c : P) {ρ : ℝ} (hρ : 0 < ρ) :
    alpha (insert c (regularPolygon k c ρ)) = k + 1 := by
  have hk0 : k ≠ 0 := by omega
  have hn := centre_not_mem_regularPolygon hk0 c hρ.ne'
  rw [alpha_of_symQ_one (symQ_regularPolygon_centre hk c hρ), Finset.card_insert_of_notMem hn,
    card_regularPolygon hk0 c hρ.ne']

end MobilityMatters.Formalization.Symmetricity
