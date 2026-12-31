module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Symmetricity of a set of points in the plane ([Das2020Luminous] §II-B, pp. 90580-81)

Hub task 92 (contract notes 1-5 of 9 Dec 2026, coordinator ruling 9 Dec 2026 14:3x).
Pure plane geometry: the direct similarities, the symmetricity `q(V)` and the number of
symmetricity classes `α(V)` of a finite **set** `V` of points (the paper reads patterns
and configurations as sets of distinct points; a multiset enters the paper only through a
centre point of multiplicity `k`, which this file does not need).

**Reading of the paper.**  [Das2020Luminous] §II-B p. 90580: the points of `V` lie on
concentric circles about the centre of the smallest enclosing circle `SEC(V)`; `q(V)` is the
largest `q` such that every circle is a union of regular `q`-gons, a point at the centre
being a degenerate `1`-gon; a *class* is one `q(V)`-gon and `α(V)` is the number of classes.

* **Centre.**  The centre is read as the **centroid** of `V` (approved, ruling Q5).  For
  `q(V) ≥ 2`, `V` is invariant under the rotation by `2π/q(V)` about the SEC centre, so the
  SEC (unique) is invariant too, and its centre is the unique fixed point of that rotation;
  the centroid of a rotation-invariant set is a fixed point of the rotation too, so the two
  centres coincide.  For `q(V) = 1` both readings give `q = 1`.  No SEC is formalised.
* **`q(V)`** (`symQ`), coordinator ruling of 9 Dec 2026 16:2x: [Das2020Luminous] §II-B
  p. 90580 takes `q ≥ 1` a **divisor of `size(V)`** such that every circle `Cir_i` is a union
  of regular `q`-gons, a point at the centre of `SEC(V)` being by definition a degenerate
  `1`-gon, and `q(V)` the largest such `q`.  So an **occupied centre forces `q(V) = 1`**
  (`|V| = qk + 1`, and no `q > 1` divides it): `symQ V = 1` when `centroid V ∈ V`
  (`symQ_of_centroid_mem`), and then every point is its own class (`alpha_of_centroid_mem`:
  a regular pentagon with its centre has `q = 1`, `α = 6`).  When the centre is not a point
  of `V`, `symQ V` is the largest `q ∈ [1, size V]` such that the rotation by `2π/q` about the
  centroid maps `V` onto `V` (`IsRotSym`); rotation invariance by `2π/q` is the same as
  "every circle is a union of regular `q`-gons", and then every class has `q` points, so `q`
  divides `size(V)` as the paper says.
* **Multisets** (NOT FORMALISED, not used by Theorem 18): the paper extends `q` to multisets
  through a centre point of multiplicity `k`, a degenerate `k`-gon (p. 90580); this file acts
  on sets of distinct points only, as the patterns `S_i` and `L(Γ(t))` of the family are sets.
* **Convention** (not in the paper): for a single point the largest `q` is unbounded; here
  `q({p}) = 1` and `α({p}) = 1` (`symQ_singleton`, `alpha_singleton`); `q(∅) = 0`.
* **Classes** (`orbit`, `alpha`): the orbit of a point under the rotations by `2πj/q(V)`,
  `j < q(V)`; the centre is its own `1`-gon class.
* **Direct similarity** (`DirectSim V W`): `W` is the image of `V` by `x ↦ b + r R_θ x` with
  `r > 0` (translation, rotation, positive scaling, no reflection: [Das2020Luminous] p. 90581,
  robots with chirality).  `SetSimilar` also allows the reflection (`reflectX` first).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| §II-B: direct similarity `≡` | `DirectSim`, `directSim_refl` | DEFINED, PROVED |
| §II-B: similarity (with reflection) | `SetSimilar` | DEFINED |
| §II-B: symmetricity `q(V)` | `symQ`, `isRotSym_symQ`, `le_symQ`, `symQ_le_card`, `one_le_symQ` | DEFINED, PROVED |
| p. 90580: an occupied centre is a `1`-gon, `q` divides `size(V)` | `symQ_of_centroid_mem`, `alpha_of_centroid_mem`, `orbit_of_symQ_one`, `alpha_of_symQ_one` | PROVED |
| multiset centre of multiplicity `k` (a `k`-gon) | — | NOT FORMALISED (not used by Thm 18) |
| §II-B: classes and `α(V)` | `orbit`, `alpha`, `alpha_pos`, `alpha_le_card` | DEFINED, PROVED |
| convention `q({p}) = α({p}) = 1` | `symQ_singleton`, `alpha_singleton` | PROVED (convention) |
| regular `k`-gon | `regularPolygon` | DEFINED (sanity lemmas: `SymmetricityPolygon.lean`, hub task 3297) |
-/

namespace MobilityMatters.Formalization.Symmetricity

open MobilityMatters.Plane
open Classical

noncomputable section

/-- The **direct similarity** `x ↦ b + r R_θ x` (ratio `r`, angle `θ`, translation `b`). -/
def dirSim (r θ : ℝ) (b : P) (x : P) : P :=
  !₂[b 0 + r * (Real.cos θ * x 0 - Real.sin θ * x 1),
     b 1 + r * (Real.sin θ * x 0 + Real.cos θ * x 1)]

/-- The reflection in the first axis. -/
def reflectX (x : P) : P := !₂[x 0, -x 1]

/-- `W` is the image of `V` by a **direct similarity** (`r > 0`, no reflection):
`V ≡ W` of [Das2020Luminous] p. 90581. -/
def DirectSim (V W : Finset P) : Prop :=
  ∃ r > 0, ∃ θ : ℝ, ∃ b : P, W = V.image (dirSim r θ b)

/-- `W` is the image of `V` by a similarity, possibly with a reflection. -/
def SetSimilar (V W : Finset P) : Prop :=
  DirectSim V W ∨ DirectSim (V.image reflectX) W

theorem dirSim_one_zero_zero : dirSim 1 0 0 = id := by
  funext x
  ext i
  fin_cases i <;> simp [dirSim]

theorem directSim_refl (V : Finset P) : DirectSim V V :=
  ⟨1, one_pos, 0, 0, by rw [dirSim_one_zero_zero, Finset.image_id]⟩

theorem DirectSim.setSimilar {V W : Finset P} (h : DirectSim V W) : SetSimilar V W :=
  Or.inl h

/-- The rotation by the angle `θ` about the point `c`. -/
def rotAbout (c : P) (θ : ℝ) (x : P) : P :=
  !₂[c 0 + (Real.cos θ * (x 0 - c 0) - Real.sin θ * (x 1 - c 1)),
     c 1 + (Real.sin θ * (x 0 - c 0) + Real.cos θ * (x 1 - c 1))]

theorem rotAbout_two_pi (c : P) : rotAbout c (2 * Real.pi) = id := by
  funext x
  ext i
  fin_cases i <;> simp [rotAbout]

/-- The **centroid** of a finite set of points: the centre of the symmetricity (ruling Q5). -/
def centroid (V : Finset P) : P := (V.card : ℝ)⁻¹ • ∑ x ∈ V, x

/-- `V` is invariant under the rotation by `2π/q` about its centroid. -/
def IsRotSym (V : Finset P) (q : ℕ) : Prop :=
  V.image (rotAbout (centroid V) (2 * Real.pi / q)) = V

/-- The **symmetricity** `q(V)` ([Das2020Luminous] §II-B p. 90580): `1` when the centre is a
point of `V` (a degenerate `1`-gon, and `q` divides `size(V)`); otherwise the largest
`q ∈ [1, size V]` with `IsRotSym V q` (`0` for the empty set). -/
def symQ (V : Finset P) : ℕ :=
  if centroid V ∈ V then 1 else ((Finset.Icc 1 V.card).filter (IsRotSym V)).sup id

/-- The **class** of `x` in `V`: its orbit under the rotations by `2πj/q(V)`, `j < q(V)`. -/
def orbit (V : Finset P) (x : P) : Finset P :=
  (Finset.range (symQ V)).image
    (fun j : ℕ => rotAbout (centroid V) (2 * Real.pi * j / symQ V) x)

/-- `α(V)`: the **number of symmetricity classes** of `V`. -/
def alpha (V : Finset P) : ℕ := (V.image (orbit V)).card

/-- The **regular `k`-gon** of centre `c` and radius `ρ`: the images of `c + (ρ, 0)` under the
rotations by `2πj/k` about `c`, `j < k`. -/
def regularPolygon (k : ℕ) (c : P) (ρ : ℝ) : Finset P :=
  (Finset.range k).image (fun j : ℕ => rotAbout c (2 * Real.pi * j / k) (c + !₂[ρ, 0]))

theorem isRotSym_one (V : Finset P) : IsRotSym V 1 := by
  unfold IsRotSym
  rw [Nat.cast_one, div_one, rotAbout_two_pi, Finset.image_id]

theorem symQ_of_centroid_mem {V : Finset P} (h : centroid V ∈ V) : symQ V = 1 := by
  simp [symQ, h]

theorem symQ_le_card (V : Finset P) : symQ V ≤ V.card := by
  unfold symQ
  split_ifs with hc
  · exact Finset.card_pos.mpr ⟨_, hc⟩
  refine Finset.sup_le fun q hq => ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hq
  exact hq.1.2

theorem one_le_symQ {V : Finset P} (hV : V.Nonempty) : 1 ≤ symQ V := by
  unfold symQ
  split_ifs
  · exact le_rfl
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 V.card).filter (IsRotSym V) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Finset.card_pos.mpr hV⟩, isRotSym_one V⟩
  exact Finset.le_sup (f := id) h1

theorem isRotSym_symQ {V : Finset P} (hV : V.Nonempty) : IsRotSym V (symQ V) := by
  by_cases hc : centroid V ∈ V
  · rw [symQ_of_centroid_mem hc]
    exact isRotSym_one V
  have hne : ((Finset.Icc 1 V.card).filter (IsRotSym V)).Nonempty :=
    ⟨1, by simp only [Finset.mem_filter, Finset.mem_Icc]
           exact ⟨⟨le_rfl, Finset.card_pos.mpr hV⟩, isRotSym_one V⟩⟩
  obtain ⟨q, hq, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold symQ
  split_ifs
  rw [hsup]
  exact (Finset.mem_filter.mp hq).2

/-- Off the centre case, `q(V)` is at least every `q ∈ [1, size V]` of rotation invariance. -/
theorem le_symQ {V : Finset P} {q : ℕ} (h1 : 1 ≤ q) (hq : q ≤ V.card) (hc : centroid V ∉ V)
    (hs : IsRotSym V q) : q ≤ symQ V := by
  unfold symQ
  split_ifs
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hq⟩, hs⟩)

theorem symQ_singleton (p : P) : symQ {p} = 1 :=
  le_antisymm (by simpa using symQ_le_card {p}) (one_le_symQ (Finset.singleton_nonempty p))

theorem alpha_singleton (p : P) : alpha {p} = 1 := by
  simp [alpha]

theorem alpha_pos {V : Finset P} (hV : V.Nonempty) : 0 < alpha V := by
  unfold alpha
  exact Finset.card_pos.mpr (hV.image _)

theorem alpha_le_card (V : Finset P) : alpha V ≤ V.card := Finset.card_image_le

theorem rotAbout_angle_zero (c x : P) : rotAbout c 0 x = x := by
  ext i
  fin_cases i <;> simp [rotAbout]

/-- With `q(V) = 1` every class is a single point. -/
theorem orbit_of_symQ_one {V : Finset P} (h : symQ V = 1) (x : P) : orbit V x = {x} := by
  unfold orbit
  rw [h]
  simp [rotAbout_angle_zero]

theorem alpha_of_symQ_one {V : Finset P} (h : symQ V = 1) : alpha V = V.card := by
  unfold alpha
  rw [show orbit V = fun x => ({x} : Finset P) from funext (orbit_of_symQ_one h)]
  exact Finset.card_image_of_injective _ Finset.singleton_injective

/-- **An occupied centre**: every point is its own class ([Das2020Luminous] p. 90580). -/
theorem alpha_of_centroid_mem {V : Finset P} (h : centroid V ∈ V) : alpha V = V.card :=
  alpha_of_symQ_one (symQ_of_centroid_mem h)

end

end MobilityMatters.Formalization.Symmetricity
