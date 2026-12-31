module

public import MobilityMatters.Formalization.Framework.Symmetricity

@[expose] public section

/-!
# The number of symmetricity classes (hub task 92, item 2a)

[Das2020Luminous] §II-B p. 90580: the classes are regular `q(V)`-gons, the centre being its own
`1`-gon class, so `α(V) = (size V - [centre ∈ V]) / q(V) + [centre ∈ V]`.

Proof (hub task 3298): `V` is invariant under the rotation by `2π/q(V)` about its centroid
(`isRotSym_symQ`), hence under the rotations by `2πj/q(V)`; the class of `x ∈ V` lies in `V`,
classes are equal or disjoint, the class of a point `x ≠ centre` has exactly `q(V)` points
(a rotation by `2πk/q`, `0 < k < q`, fixes only the centre) and the class of the centre is
`{centre}`; so `size V = q(V) · #(non-centre classes) + [centre ∈ V]`.

| source | Lean name | status |
|---|---|---|
| §II-B, classes | `alpha_formula` | PROVED |
| rotations compose, `2π`-periodic | `rotAbout_rotAbout`, `rotAbout_add_nat_mul_two_pi`, `rotAbout_mod` | PROVED (helper) |
| a non-centre point has a `q`-gon class | `rot_index_inj`, `card_orbit` | PROVED (helper) |
| classes lie in `V`, are equal or disjoint | `orbit_subset`, `orbit_eq_of_mem`, `orbit_centroid` | PROVED (helper) |
-/

namespace MobilityMatters.Formalization.Symmetricity

open MobilityMatters.Plane

theorem rotAbout_apply_zero (c : P) (θ : ℝ) (x : P) :
    rotAbout c θ x 0 = c 0 + (Real.cos θ * (x 0 - c 0) - Real.sin θ * (x 1 - c 1)) := by
  simp [rotAbout]

theorem rotAbout_apply_one (c : P) (θ : ℝ) (x : P) :
    rotAbout c θ x 1 = c 1 + (Real.sin θ * (x 0 - c 0) + Real.cos θ * (x 1 - c 1)) := by
  simp [rotAbout]

theorem P_ext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem rotAbout_rotAbout (c : P) (α β : ℝ) (x : P) :
    rotAbout c α (rotAbout c β x) = rotAbout c (α + β) x := by
  apply P_ext <;>
  · simp only [rotAbout_apply_zero, rotAbout_apply_one, Real.cos_add, Real.sin_add]
    ring

theorem rotAbout_zero_apply (c x : P) : rotAbout c 0 x = x := by
  apply P_ext <;> simp [rotAbout_apply_zero, rotAbout_apply_one]

theorem rotAbout_self (c : P) (θ : ℝ) : rotAbout c θ c = c := by
  apply P_ext <;> simp [rotAbout_apply_zero, rotAbout_apply_one]

theorem rotAbout_add_nat_mul_two_pi (c : P) (θ : ℝ) (n : ℕ) (x : P) :
    rotAbout c (θ + n * (2 * Real.pi)) x = rotAbout c θ x := by
  apply P_ext <;>
  simp only [rotAbout_apply_zero, rotAbout_apply_one, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi]

/-- Two rotations about `c` agreeing on a point `x ≠ c` have angles differing by a multiple
of `2π`. -/
theorem cos_sub_eq_one_of_rotAbout_eq {c x : P} {α β : ℝ} (hx : x ≠ c)
    (h : rotAbout c α x = rotAbout c β x) : Real.cos (α - β) = 1 := by
  have h0 := congrArg (fun y : P => y 0) h
  have h1 := congrArg (fun y : P => y 1) h
  simp only [rotAbout_apply_zero, rotAbout_apply_one] at h0 h1
  have e1 : (Real.cos α - Real.cos β) * (x 0 - c 0) - (Real.sin α - Real.sin β) * (x 1 - c 1)
      = 0 := by linear_combination h0
  have e2 : (Real.sin α - Real.sin β) * (x 0 - c 0) + (Real.cos α - Real.cos β) * (x 1 - c 1)
      = 0 := by linear_combination h1
  have hab : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 = 0 := by
    by_contra hne
    apply hx
    have hu : x 0 - c 0 = 0 := by
      have : ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) * (x 0 - c 0)
          = 0 := by
        linear_combination (Real.cos α - Real.cos β) * e1 + (Real.sin α - Real.sin β) * e2
      exact (mul_eq_zero.mp this).resolve_left hne
    have hv : x 1 - c 1 = 0 := by
      have : ((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) * (x 1 - c 1)
          = 0 := by
        linear_combination -(Real.sin α - Real.sin β) * e1 + (Real.cos α - Real.cos β) * e2
      exact (mul_eq_zero.mp this).resolve_left hne
    exact P_ext (by linarith) (by linarith)
  have ha : Real.cos α = Real.cos β := by
    nlinarith [sq_nonneg (Real.cos α - Real.cos β), sq_nonneg (Real.sin α - Real.sin β)]
  have hb : Real.sin α = Real.sin β := by
    nlinarith [sq_nonneg (Real.cos α - Real.cos β), sq_nonneg (Real.sin α - Real.sin β)]
  rw [Real.cos_sub, ha, hb]
  linear_combination Real.sin_sq_add_cos_sq β

/-- The rotations by `2πi/q` and `2πj/q`, `i, j < q`, differ on every point `x ≠ c`
unless `i = j`. -/
theorem rot_index_inj {c x : P} (hx : x ≠ c) {q i j : ℕ} (hi : i < q) (hj : j < q)
    (h : rotAbout c (2 * Real.pi * i / q) x = rotAbout c (2 * Real.pi * j / q) x) :
    i = j := by
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (cos_sub_eq_one_of_rotAbout_eq hx h)
  have hq : (0 : ℝ) < q := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hi)
  have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq
  have hn' : (n : ℝ) * (2 * Real.pi) * q = 2 * Real.pi * i - 2 * Real.pi * j := by
    rw [hn]
    field_simp
  have key : ((n * q : ℤ) : ℝ) = ((i - j : ℤ) : ℝ) := by
    push_cast
    apply mul_left_cancel₀ (show (2 * Real.pi) ≠ 0 by positivity)
    linear_combination hn'
  have key' : n * (q : ℤ) = (i : ℤ) - j := by exact_mod_cast key
  have hjq : (j : ℤ) < q := by exact_mod_cast hj
  have hiq : (i : ℤ) < q := by exact_mod_cast hi
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · have := mul_le_mul_of_nonneg_right (show n ≤ -1 by omega)
        (show (0 : ℤ) ≤ q by positivity)
      have : (0 : ℤ) ≤ i := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ n by omega)
        (show (0 : ℤ) ≤ q by positivity)
      have : (0 : ℤ) ≤ j := by positivity
      linarith
  rw [hn0, zero_mul] at key'
  omega

theorem rotAbout_mod {c : P} {q : ℕ} (hq : 0 < q) (j : ℕ) (x : P) :
    rotAbout c (2 * Real.pi * j / q) x = rotAbout c (2 * Real.pi * (j % q : ℕ) / q) x := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hj : (j : ℝ) = ((j % q : ℕ) : ℝ) + q * ((j / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div j q).symm
  have e : 2 * Real.pi * j / q =
      2 * Real.pi * (j % q : ℕ) / q + ((j / q : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hj]
    field_simp
  rw [e, rotAbout_add_nat_mul_two_pi]

theorem rotAbout_comp_index (c : P) (q a b : ℕ) (x : P) :
    rotAbout c (2 * Real.pi * a / q) (rotAbout c (2 * Real.pi * b / q) x) =
      rotAbout c (2 * Real.pi * (a + b : ℕ) / q) x := by
  have e : 2 * Real.pi * a / q + 2 * Real.pi * b / q = 2 * Real.pi * (a + b : ℕ) / q := by
    push_cast
    ring
  rw [rotAbout_rotAbout, e]

theorem mem_orbit {V : Finset P} {x y : P} :
    y ∈ orbit V x ↔ ∃ j < symQ V, rotAbout (centroid V) (2 * Real.pi * j / symQ V) x = y := by
  simp only [orbit, Finset.mem_image, Finset.mem_range]

theorem rot_mem_orbit {V : Finset P} (hV : V.Nonempty) (j : ℕ) (x : P) :
    rotAbout (centroid V) (2 * Real.pi * j / symQ V) x ∈ orbit V x := by
  rw [rotAbout_mod (one_le_symQ hV) j x, mem_orbit]
  exact ⟨j % symQ V, Nat.mod_lt _ (one_le_symQ hV), rfl⟩

theorem self_mem_orbit {V : Finset P} (hV : V.Nonempty) (x : P) : x ∈ orbit V x := by
  simpa [rotAbout_zero_apply] using rot_mem_orbit hV 0 x

/-- `V` is invariant under the rotations by `2πj/q(V)` about its centroid. -/
theorem rot_mem {V : Finset P} (hV : V.Nonempty) (j : ℕ) {x : P} (hx : x ∈ V) :
    rotAbout (centroid V) (2 * Real.pi * j / symQ V) x ∈ V := by
  have h : V.image (rotAbout (centroid V) (2 * Real.pi / symQ V)) = V := isRotSym_symQ hV
  induction j with
  | zero => simpa [rotAbout_zero_apply] using hx
  | succ k ih =>
    have ang : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / symQ V =
        2 * Real.pi / symQ V + 2 * Real.pi * k / symQ V := by
      push_cast
      ring
    rw [ang, ← rotAbout_rotAbout]
    have hm := Finset.mem_image_of_mem (rotAbout (centroid V) (2 * Real.pi / symQ V)) ih
    rwa [h] at hm

theorem orbit_subset {V : Finset P} (hV : V.Nonempty) {x : P} (hx : x ∈ V) :
    orbit V x ⊆ V := by
  intro y hy
  obtain ⟨j, -, rfl⟩ := mem_orbit.mp hy
  exact rot_mem hV j hx

/-- Classes are equal or disjoint: the class of a point of the class of `x` is that of `x`. -/
theorem orbit_eq_of_mem {V : Finset P} (hV : V.Nonempty) {x y : P} (hy : y ∈ orbit V x) :
    orbit V y = orbit V x := by
  obtain ⟨j, hj, rfl⟩ := mem_orbit.mp hy
  apply Finset.Subset.antisymm
  · intro z hz
    obtain ⟨i, -, rfl⟩ := mem_orbit.mp hz
    rw [rotAbout_comp_index]
    exact rot_mem_orbit hV _ x
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_orbit.mp hz
    have e : rotAbout (centroid V) (2 * Real.pi * i / symQ V) x =
        rotAbout (centroid V) (2 * Real.pi * (i + symQ V - j : ℕ) / symQ V)
          (rotAbout (centroid V) (2 * Real.pi * j / symQ V) x) := by
      rw [rotAbout_comp_index, rotAbout_mod (one_le_symQ hV) (i + symQ V - j + j)]
      have : (i + symQ V - j + j) % symQ V = i := by
        rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [this]
    rw [e]
    exact rot_mem_orbit hV _ _

/-- The class of a point other than the centre is a regular `q(V)`-gon: `q(V)` points. -/
theorem card_orbit {V : Finset P} {x : P} (hx : x ≠ centroid V) :
    (orbit V x).card = symQ V := by
  unfold orbit
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  exact rot_index_inj hx (by simpa using hi) (by simpa using hj) hij

/-- The centre is its own `1`-gon class. -/
theorem orbit_centroid {V : Finset P} (hV : V.Nonempty) :
    orbit V (centroid V) = {centroid V} := by
  ext y
  rw [mem_orbit, Finset.mem_singleton]
  constructor
  · rintro ⟨j, -, rfl⟩
    exact rotAbout_self _ _
  · rintro rfl
    exact ⟨0, one_le_symQ hV, rotAbout_self _ _⟩

open Classical in
theorem alpha_formula {V : Finset P} (hV : V.Nonempty) :
    alpha V = (V.card - (if centroid V ∈ V then 1 else 0)) / symQ V +
      (if centroid V ∈ V then 1 else 0) := by
  have hq : 0 < symQ V := one_le_symQ hV
  have hcls : ∀ o ∈ V.image (orbit V), o.card = if o = {centroid V} then 1 else symQ V := by
    intro o ho
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ho
    by_cases hxc : x = centroid V
    · rw [hxc, orbit_centroid hV]
      simp
    · have hne : orbit V x ≠ {centroid V} := by
        intro h
        have hm := self_mem_orbit hV x
        rw [h, Finset.mem_singleton] at hm
        exact hxc hm
      rw [card_orbit hxc]
      simp [hne]
  have hcard : V.card = ∑ o ∈ V.image (orbit V), o.card := by
    rw [Finset.card_eq_sum_card_image (orbit V) V]
    refine Finset.sum_congr rfl fun o ho => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    congr 1
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, ha⟩
      rw [← ha]
      exact self_mem_orbit hV a
    · intro ha
      exact ⟨orbit_subset hV hx ha, orbit_eq_of_mem hV ha⟩
  have hsum : ∑ o ∈ V.image (orbit V), o.card =
      ((V.image (orbit V)).filter (fun o => o = {centroid V})).card +
      ((V.image (orbit V)).filter (fun o => ¬ o = {centroid V})).card * symQ V := by
    rw [Finset.sum_congr rfl hcls, Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
  have he : ((V.image (orbit V)).filter (fun o => o = {centroid V})).card =
      if centroid V ∈ V then 1 else 0 := by
    rw [Finset.filter_eq']
    by_cases hc : centroid V ∈ V
    · have hm : {centroid V} ∈ V.image (orbit V) :=
        Finset.mem_image.mpr ⟨_, hc, orbit_centroid hV⟩
      simp [hm, hc]
    · have hm : {centroid V} ∉ V.image (orbit V) := by
        intro h
        obtain ⟨x, hx, hxo⟩ := Finset.mem_image.mp h
        have hxm := self_mem_orbit hV x
        rw [hxo, Finset.mem_singleton] at hxm
        exact hc (by rw [← hxm]; exact hx)
      simp [hm, hc]
  have hal : alpha V = ((V.image (orbit V)).filter (fun o => o = {centroid V})).card +
      ((V.image (orbit V)).filter (fun o => ¬ o = {centroid V})).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hal, hcard, hsum, he, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hq]
  exact Nat.add_comm _ _

end MobilityMatters.Formalization.Symmetricity
