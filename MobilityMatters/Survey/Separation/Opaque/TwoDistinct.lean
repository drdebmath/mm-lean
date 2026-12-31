module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.House
public import MobilityMatters.Survey.Separation.Opaque.RevisedTwo
public import MobilityMatters.Survey.Separation.Opaque.StageGrid

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: the second revision can still bring two robots to one point

Hub task #6977.  `Stages.KeepsDistinct` for `RevisedTwo.revStep2`, the step of the second revision of our
revised program (`Opaque/RevisedTwo.lean`), is **false**.  Source of the algorithm: [Pyati2026Separation],
Theorem 1, arXiv version 2510.22434 (the journal version was not read).  This is a finding about our
revised program, never about the algorithm as printed.  It does not refute the paper's Theorem 1, and no
survey row is booked.

| source | Lean name | status |
|---|---|---|
| "without collision", p. 23, for the second revision | `not_keepsDistinct_revStep2` | `KeepsDistinct revStep2` is FALSE; the refutation is PROVED, without hypotheses |
| the round of the collision, robots `2` and `3` active | `collision` | PROVED, hypothesis: `Start w` |
| a start as in `collision` exists | `exists_start` | PROVED, without hypotheses |
| the statements about all stages together | `not_stageProps2_revStep2` | `StageProps2 revStep2 c` is FALSE for every `c`, PROVED |
| two short moves; a short and a long move | none | NOT PROVED here, and not needed for the refutation |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | STATED ONLY |

A result that takes `KeepsDistinct revStep2` or `StageProps2 revStep2 c` as a hypothesis is true but
cannot be used.

## The collision

Ten robots, five colours (`tenCol`), each on two robots; all signs `1`.

* `0`, `1` at `(-1, 0)`, `(1, 0)`, the same colour.
* `2`, `3`, `4` on the lower semicircle: `2` (`pI`) at the code point of mark `1` of its own view, close to
  the right end; `3` (`pJ`) at `9π/160` right of the lowest point; `4` (`pO`) left of it.
* `5` on the segment from `3` to `2` and `6` on the segment from `4` to `3`, both inside: `2` and `3` do not
  see each other, and `3` does not see `4`.
* `7`, `8`, `9` inside, in general position.

Robot `2` sees nine robots and robot `3` sees eight, itself included.  Both views are legal.  Robot `2` acts
as the leader, robot `3` reads its slot as a marked one, and both go to the same inner point `pT 1`, at
distance `1/5` from the centre.

**Cause**: the marks of the semicircle depend on the number of robots in sight, the inner points do not.
A robot with a hidden robot has a wrong count, and nothing in its view shows this.

General position is exact: the places on the semicircle are roots of unity, a sum of fewer than five roots of
unity that is divisible by `5` is zero (`sum_eq_zero`), so no two chords in question meet at a distance
`k/5` (`Hard`); the free robots avoid countably many places (`exists_gen`).

## Scratch simulation (no proof), `ownscratch/lane3/t6977`

* `ce.py`: the collision above with 1500 bits, for all signs of the two robots.  Lean has the signs `1` only.
* `ce2.py`: two SHORT moves in one column.  A robot at 18 degrees on the semicircle shifts, a robot `1/200`
  above it rises, and the two regions of destinations overlap in a point that is good for both.  So a proof
  for two short moves cannot rest on the specification of the generic choice alone.  Whether the chosen points
  coincide is NOT SETTLED.
-/

namespace MobilityMatters.Survey.Separation.Opaque.TwoDistinct

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.Distinct
open MobilityMatters.Survey.Separation.Opaque.Stages
open MobilityMatters.Survey.Separation.Opaque.Revised (View viewAt turn stepOf destOf)
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo

noncomputable section

open Classical

/-! ## Sums of few roots of unity are not divisible by 5 -/

section Arithmetic

/-- An algebraic integer of a cyclotomic field that is a sum of fewer than `k` roots of unity divided by `k`
is zero: all its conjugates are smaller than `1`. -/
theorem cyclo_zero {ι K : Type} [Fintype ι] [Field K] [NumberField K] {ζ : K} {N : ℕ} (hN : N ≠ 0)
    (hζ : IsPrimitiveRoot ζ N) (e : ι → ℕ) {k : ℕ} (hk : Fintype.card ι < k)
    (hi : IsIntegral ℤ ((∑ i, ζ ^ e i) / (k : K))) : (∑ i, ζ ^ e i) / (k : K) = 0 := by
  by_contra h0
  have h1 := NumberField.one_le_house_of_isIntegral hi h0
  have h2 : NumberField.house ((∑ i, ζ ^ e i) / (k : K)) < 1 := by
    rw [NumberField.house_eq_sup', ← NNReal.coe_one, NNReal.coe_lt_coe, Finset.sup'_lt_iff]
    intro σ _
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h3 : ‖∑ i, σ ζ ^ e i‖ ≤ Fintype.card ι := by
      refine (norm_sum_le _ _).trans ?_
      have : ‖σ ζ‖ = 1 := (hζ.map_of_injective σ.injective).norm'_eq_one hN
      simp [this]
    rw [map_div₀, map_sum, map_natCast, norm_div, Complex.norm_natCast, NNReal.coe_one, div_lt_one hkp]
    simp only [map_pow]
    exact h3.trans_lt (by exact_mod_cast hk)
  linarith

/-- **A sum of fewer than `k` roots of unity that is divisible by `k` is zero.** -/
theorem sum_eq_zero {ι : Type} [Fintype ι] {z : ι → ℂ} (hz : ∀ i, IsOfFinOrder (z i)) {k : ℕ}
    (hk : Fintype.card ι < k) {c : ℂ} (hc : IsIntegral ℤ c) (h : ∑ i, z i = k * c) : ∑ i, z i = 0 := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  obtain ⟨N, hN, hzN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ i, z i ^ N = 1 :=
    ⟨∏ i, orderOf (z i), Finset.prod_pos fun i _ => (hz i).orderOf_pos, fun i =>
      orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N : ℚ) := ⟨by exact_mod_cast hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension N ℚ).exists_isPrimitiveRoot
    (Set.mem_singleton N) hN.ne'
  obtain ⟨φ⟩ : Nonempty (CyclotomicField N ℚ →+* ℂ) := inferInstance
  have hφ := hζ.map_of_injective φ.injective
  choose e _ he using fun i => hφ.eq_pow_of_pow_eq_one (hzN i)
  have hα : φ ((∑ i, ζ ^ e i) /
      (k : CyclotomicField N ℚ)) = c := by
    rw [map_div₀, map_sum, map_natCast]
    simp only [map_pow, he]
    rw [h]; field_simp
  have h0 := cyclo_zero hN.ne' hζ e hk
    ((isIntegral_algHom_iff φ.toIntAlgHom φ.injective).1 (by
      show IsIntegral ℤ (φ _); rwa [hα]))
  rw [h, ← hα, h0, map_zero, mul_zero]

/-- The inverse of a root of unity. -/
theorem root_inv {z : ℂ} (h : IsOfFinOrder z) : IsOfFinOrder z⁻¹ := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [inv_pow, h, inv_one]⟩

theorem root_int {z : ℂ} (h : IsOfFinOrder z) : IsIntegral ℤ z := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact IsIntegral.of_pow hn (by rw [h]; exact isIntegral_one)

theorem root_neg {z : ℂ} (h : IsOfFinOrder z) : IsOfFinOrder (-z) := by
  rw [← neg_one_mul]
  exact (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by norm_num⟩ : IsOfFinOrder (-1 : ℂ)).mul h

theorem int_num (k : ℤ) : IsIntegral ℤ (k : ℂ) := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := k)

/-- The square of the distance, `1` or `16`, is prime to `5`. -/
theorem cancel {t w c : ℂ} (ht : t = 1 ∨ t = 16) (hw : IsIntegral ℤ w) (hc : IsIntegral ℤ c)
    (h : t * w = 5 * c) : ∃ c', IsIntegral ℤ c' ∧ w = 5 * c' := by
  rcases ht with rfl | rfl
  · exact ⟨c, hc, by rw [← h, one_mul]⟩
  · exact ⟨c - 3 * w, hc.sub ((by simpa using int_num 3 : IsIntegral ℤ (3 : ℂ)).mul hw), by
      linear_combination h⟩

/-- **A place `x` inside with the constant `E`**: `y = 5 x` and its conjugate `y'` are algebraic integers,
`y y' = t`, and `y ^ 2` is `-t E` up to a multiple of `5`.  This holds for `x` on the chord `A B` with `E = A B`,
and for `x` on the ray of the root `ω` with `E = - ω ^ 2`. -/
structure Hard (x x' E t : ℂ) : Prop where
  int : IsIntegral ℤ (5 * x)
  int' : IsIntegral ℤ (5 * x')
  root : IsOfFinOrder E
  nrm : (5 * x) * (5 * x') = t
  ok : t = 1 ∨ t = 16
  sq : ∃ c, IsIntegral ℤ c ∧ (5 * x) ^ 2 = 5 * c - t * E

variable {x x' E t : ℂ}

theorem Hard.sq' (H : Hard x x' E t) : ∃ c, IsIntegral ℤ c ∧ (5 * x') ^ 2 = 5 * c - t * E⁻¹ := by
  obtain ⟨c, hc, h⟩ := H.sq
  have hE : E ≠ 0 := fun h => by
    have := H.root; rw [h] at this
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 this
    simp [hn.ne'] at h
  have ht : IsIntegral ℤ t := by
    rcases H.ok with e | e <;> rw [e]
    · exact isIntegral_one
    · simpa using int_num 16
  -- `t (t + E y' ^ 2) = 5 E ...`
  have h1 : t * (t * E⁻¹ + (5 * x') ^ 2) = 5 * (E⁻¹ * (c * (5 * x') ^ 2)) := by
    have e1 : (5 * x) ^ 2 * (5 * x') ^ 2 = t ^ 2 := by rw [← H.nrm]; ring
    rw [h] at e1
    field_simp
    linear_combination (-1 : ℂ) * e1
  obtain ⟨c', hc', h2⟩ := cancel H.ok ((ht.mul (root_int (root_inv H.root))).add (H.int'.pow 2))
    ((root_int (root_inv H.root)).mul (hc.mul (H.int'.pow 2))) h1
  exact ⟨c', hc', by linear_combination h2⟩

/-- **A chord between roots of unity through `x` has the product `E`.** -/
theorem Hard.chord (H : Hard x x' E t) {p q : ℂ} (hp : IsOfFinOrder p) (hq : IsOfFinOrder q)
    (h : x + p * q * x' = p + q) : p * q = E := by
  obtain ⟨c, hc, h1⟩ := H.sq
  have h2 : t * (p * q - E) = 5 * ((p + q) * (5 * x) - c) := by
    linear_combination 25 * x * h - h1 - p * q * H.nrm
  obtain ⟨c', hc', h3⟩ := cancel H.ok ((root_int (hp.mul hq)).sub (root_int H.root))
    ((((root_int hp).add (root_int hq)).mul H.int).sub hc) h2
  have := sum_eq_zero (z := ![p * q, -E]) (k := 5)
    (by intro i; fin_cases i; exacts [hp.mul hq, root_neg H.root]) (by simp) hc'
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; linear_combination h3)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  linear_combination this

/-- **Two places inside on a line with a root of unity have one constant.** -/
theorem Hard.pair (H : Hard x x' E t) {u u' F r : ℂ} (H' : Hard u u' F r) {p : ℂ} (hp : IsOfFinOrder p)
    (h : (x - p) * (u' - p⁻¹) = (x' - p⁻¹) * (u - p)) : E = F := by
  have ne : ∀ {z : ℂ}, IsOfFinOrder z → z ≠ 0 := fun {z} hz h => by
    rw [h] at hz
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
    simp [hn.ne'] at h
  have hp0 := ne hp
  have hE := ne H.root
  have hF := ne H'.root
  obtain ⟨a, ha, a1⟩ := H.sq
  obtain ⟨a', ha', a2⟩ := H.sq'
  obtain ⟨b, hb, b1⟩ := H'.sq
  obtain ⟨b', hb', b2⟩ := H'.sq'
  have ht : IsIntegral ℤ t := by rw [← H.nrm]; exact H.int.mul H.int'
  have hr : IsIntegral ℤ r := by rw [← H'.nrm]; exact H'.int.mul H'.int'
  have iE := root_int H.root
  have iE' := root_int (root_inv H.root)
  have iF := root_int H'.root
  have iF' := root_int (root_inv H'.root)
  have i5 : IsIntegral ℤ (5 : ℂ) := by simpa using int_num 5
  set d := (5 * x) * p⁻¹ - (5 * x') * p + p * (5 * u') - p⁻¹ * (5 * u) with hd
  have hdi : IsIntegral ℤ d := (((H.int.mul (root_int (root_inv hp))).sub (H.int'.mul (root_int hp))).add
    ((root_int hp).mul H'.int')).sub ((root_int (root_inv hp)).mul H'.int)
  have h1 : (5 * x) * (5 * u') - (5 * x') * (5 * u) = 5 * d := by
    rw [hd]; linear_combination 25 * h
  -- both squares
  have h2 : t * (r * (E * F⁻¹ + E⁻¹ * F - 2)) = 5 * (5 * d ^ 2 -
      (5 * a * b' - a * (r * F⁻¹) - b' * (t * E)) - (5 * a' * b - a' * (r * F) - b * (t * E⁻¹))) := by
    have e1 : ((5 * x) * (5 * u') - (5 * x') * (5 * u)) ^ 2 = (5 * x) ^ 2 * (5 * u') ^ 2 +
        (5 * x') ^ 2 * (5 * u) ^ 2 - 2 * (((5 * x) * (5 * x')) * ((5 * u) * (5 * u'))) := by ring
    rw [h1, a1, a2, b1, b2, H.nrm, H'.nrm] at e1
    linear_combination -e1
  have i2 : IsIntegral ℤ (E * F⁻¹ + E⁻¹ * F - 2) :=
    ((iE.mul iF').add (iE'.mul iF)).sub (by simpa using int_num 2)
  obtain ⟨c, hc, h3⟩ := cancel H.ok (hr.mul i2)
    (((i5.mul (hdi.pow 2)).sub (((i5.mul ha).mul hb').sub (ha.mul (hr.mul iF')) |>.sub (hb'.mul (ht.mul iE)))).sub
      ((((i5.mul ha').mul hb).sub (ha'.mul (hr.mul iF))).sub (hb.mul (ht.mul iE')))) h2
  obtain ⟨c', hc', h4⟩ := cancel H'.ok i2 hc h3
  have one : IsOfFinOrder (-1 : ℂ) := root_neg IsOfFinOrder.one
  have := sum_eq_zero (z := ![E * F⁻¹, E⁻¹ * F, -1, -1]) (k := 5)
    (by intro i; fin_cases i; exacts [H.root.mul (root_inv H'.root), (root_inv H.root).mul H'.root, one, one]) (by simp) hc'
    (by simp only [Fin.sum_univ_four, Matrix.cons_val]; push_cast; linear_combination h4)
  simp only [Fin.sum_univ_four, Matrix.cons_val] at this
  have h5 : (E - F) ^ 2 = 0 := by
    field_simp at this
    linear_combination this
  exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h5)

end Arithmetic

/-! ## Places of the unit disc as complex numbers -/

section Places

/-- The place as a complex number. -/
def cx (q : ℝ × ℝ) : ℂ := ⟨q.1, q.2⟩
/-- Its conjugate. -/
def cx' (q : ℝ × ℝ) : ℂ := ⟨q.1, -q.2⟩

/-- A place of the unit circle at a root of unity. -/
def Ro (q : ℝ × ℝ) : Prop := OnC q ∧ IsOfFinOrder (cx q)

theorem cx_mul {q : ℝ × ℝ} (h : OnC q) : cx q * cx' q = 1 := by
  unfold OnC at h
  refine Complex.ext ?_ ?_ <;> simp [cx, cx']
  · linarith
  · ring

theorem cx_inv {q : ℝ × ℝ} (h : OnC q) : (cx q)⁻¹ = cx' q := inv_eq_of_mul_eq_one_right (cx_mul h)

theorem cx_injective : Function.Injective cx := fun _ _ h =>
  Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem polar_cx (s a : ℝ) (hs : s = 1 ∨ s = -1) :
    cx (polar s a 1) = s * Complex.exp (((-(s * a) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hs with rfl | rfl <;> refine Complex.ext ?_ ?_ <;> simp [cx, polar] <;>
    first | exact (Complex.cos_ofReal_re a).symm | exact (Complex.sin_ofReal_re a).symm

/-- A place of the lower semicircle at a rational multiple of `π`. -/
theorem polar_ro {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℚ) : Ro (polar s (Real.pi * q) 1) := by
  refine ⟨by have := InnerPoint.polar_sq hs (Real.pi * q) 1; rw [one_pow] at this; exact this, ?_⟩
  rw [polar_cx s _ hs]
  have h1 : IsOfFinOrder (s : ℂ) := by
    rcases hs with rfl | rfl
    · simp
    · simpa using root_neg IsOfFinOrder.one
  refine h1.mul ?_
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, (σ : ℝ) = -s := by
    rcases hs with rfl | rfl
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by have := q.den_pos; omega, ?_⟩
  rw [← Complex.exp_nat_mul]
  refine Complex.exp_eq_one_iff.2 ⟨σ * q.num, ?_⟩
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hq : (q : ℂ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hs' : (σ : ℂ) = -s := by exact_mod_cast hσ
  push_cast
  rw [hq, hs']
  field_simp

theorem ro_countable : {q | Ro q}.Countable := by
  have h : {z : ℂ | IsOfFinOrder z}.Countable := by
    have : {z : ℂ | IsOfFinOrder z} ⊆ ⋃ n : ℕ, {z : ℂ | z ∈ Polynomial.nthRoots (n + 1) (1 : ℂ)} := by
      intro z hz
      obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hz
      refine Set.mem_iUnion.2 ⟨n - 1, ?_⟩
      have : n - 1 + 1 = n := by omega
      show z ∈ Polynomial.nthRoots (n - 1 + 1) (1 : ℂ)
      rw [this]; exact (Polynomial.mem_nthRoots hn).2 h
    refine Set.Countable.mono this (Set.countable_iUnion fun n => ?_)
    exact (Set.Finite.subset (Polynomial.nthRoots (n + 1) (1 : ℂ)).toFinset.finite_toSet
      fun z hz => by simpa using hz).countable
  exact (h.preimage cx_injective).mono fun q hq => hq.2

/-- The line through two places of the circle, in complex numbers. -/
theorem chord_cx {x p q : ℝ × ℝ} (hp : OnC p) (hq : OnC q) (hne : p ≠ q) (h : Coll x p q) :
    cx x + cx p * cx q * cx' x = cx p + cx q := by
  have hp' := cx_mul hp
  have hq' := cx_mul hq
  have h1 : (cx p - cx x) * (cx' q - cx' x) = (cx' p - cx' x) * (cx q - cx x) := by
    unfold Coll at h
    refine Complex.ext ?_ ?_ <;> simp [cx, cx'] <;> linarith
  have h2 : (cx p - cx q) * (cx p + cx q - (cx x + cx p * cx q * cx' x)) = 0 := by
    linear_combination cx p * cx q * h1 + (cx q ^ 2 - cx q * cx x) * hp' + (cx p * cx x - cx p ^ 2) * hq'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (cx_injective (sub_eq_zero.1 h3)) hne
  · linear_combination -h3

theorem line_cx {x u p : ℝ × ℝ} (hp : OnC p) (h : Coll p x u) :
    (cx x - cx p) * (cx' u - (cx p)⁻¹) = (cx' x - (cx p)⁻¹) * (cx u - cx p) := by
  rw [cx_inv hp]
  unfold Coll at h
  refine Complex.ext ?_ ?_ <;> simp [cx, cx'] <;> linarith

theorem coll_rot {p q r : ℝ × ℝ} (h : Coll p q r) : Coll q r p := by unfold Coll at *; linarith
theorem coll_swap {p q r : ℝ × ℝ} (h : Coll p q r) : Coll p r q := by unfold Coll at *; linarith

/-- `x` is in the column and on the level of no place of `Q`, and on no line through two of them. -/
def Gen (Q : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
  ∀ q ∈ Q, x.1 ≠ q.1 ∧ x.2 ≠ q.2 ∧ ∀ q' ∈ Q, q ≠ q' → ¬ Coll x q q'

/-- **On every circle around the middle there is a place in general position to countably many places.** -/
theorem exists_gen {Q : Set (ℝ × ℝ)} (hQ : Q.Countable) {r : ℝ} (hr : 0 < r) :
    ∃ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = r ^ 2 ∧ x.2 < 0 ∧ Gen Q x := by
  let g : ℝ → ℝ × ℝ := fun u => (r * (1 - u ^ 2) / (1 + u ^ 2), -(2 * r * u / (1 + u ^ 2)))
  have key : ∀ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) → {u | A * (g u).1 + B * (g u).2 = C}.Countable := by
    intro A B C hAB
    by_cases h : A * r + C ≠ 0 ∨ 2 * B * r ≠ 0
    · refine (quad_countable (a := A * r + C) (b := 2 * B * r) (C - A * r) h).mono fun u hu => ?_
      have hu : A * (r * (1 - u ^ 2) / (1 + u ^ 2)) + B * -(2 * r * u / (1 + u ^ 2)) = C := hu
      have h1 : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp at hu
      show (A * r + C) * u ^ 2 + 2 * B * r * u + (C - A * r) = 0
      linarith
    · push Not at h
      have hB : B = 0 := by
        rcases mul_eq_zero.1 h.2 with h | h
        · linarith
        · exact absurd h hr.ne'
      have hA := hAB.resolve_right fun h => h hB
      refine Set.countable_empty.mono fun u hu => ?_
      have hu : A * (r * (1 - u ^ 2) / (1 + u ^ 2)) + B * -(2 * r * u / (1 + u ^ 2)) = C := hu
      have h1 : 1 + u ^ 2 ≠ 0 := by positivity
      rw [hB] at hu
      field_simp at hu
      have : A * r = 0 := by nlinarith [h.1]
      exact (mul_ne_zero hA hr.ne') this
  let B1 : Set ℝ := ⋃ q ∈ Q, {u | 1 * (g u).1 + 0 * (g u).2 = q.1}
  let B2 : Set ℝ := ⋃ q ∈ Q, {u | 0 * (g u).1 + 1 * (g u).2 = q.2}
  let B3 : Set ℝ := ⋃ q ∈ Q, ⋃ q' ∈ Q, ⋃ (_ : q ≠ q'),
    {u | (q.2 - q'.2) * (g u).1 + (q'.1 - q.1) * (g u).2 = q'.1 * q.2 - q.1 * q'.2}
  have h1 : B1.Countable := hQ.biUnion fun q _ => key _ _ _ (Or.inl one_ne_zero)
  have h2 : B2.Countable := hQ.biUnion fun q _ => key _ _ _ (Or.inr one_ne_zero)
  have h3 : B3.Countable := hQ.biUnion fun q _ => hQ.biUnion fun q' _ => Set.countable_iUnion fun hne =>
    key _ _ _ (by
      by_contra h; push Not at h
      exact hne (Prod.ext (by linarith [h.2]) (by linarith [h.1])))
  obtain ⟨u, hu, hn⟩ : ∃ u ∈ Set.Ioo (0 : ℝ) 1, u ∉ B1 ∪ B2 ∪ B3 := by
    by_contra h
    push Not at h
    have hc : (Set.Ioo (0 : ℝ) 1).Countable := ((h1.union h2).union h3).mono h
    exact not_le_of_gt Cardinal.aleph0_lt_continuum
      ((Cardinal.mk_Ioo_real zero_lt_one).symm.le.trans hc.le_aleph0)
  simp only [Set.mem_union, not_or] at hn
  obtain ⟨⟨n1, n2⟩, n3⟩ := hn
  have hu0 := hu.1
  refine ⟨g u, ?_, ?_, fun q hq => ⟨fun h => n1 ?_, fun h => n2 ?_, fun q' hq' hne h => n3 ?_⟩⟩
  · show (r * (1 - u ^ 2) / (1 + u ^ 2)) ^ 2 + (-(2 * r * u / (1 + u ^ 2))) ^ 2 = r ^ 2
    have h1 : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · show -(2 * r * u / (1 + u ^ 2)) < 0
    have : 0 < 2 * r * u / (1 + u ^ 2) := by positivity
    linarith
  · exact Set.mem_biUnion hq (by show 1 * (g u).1 + 0 * (g u).2 = q.1; rw [h]; ring)
  · exact Set.mem_biUnion hq (by show 0 * (g u).1 + 1 * (g u).2 = q.2; rw [h]; ring)
  · refine Set.mem_biUnion hq (Set.mem_biUnion hq' (Set.mem_iUnion.2 ⟨hne, ?_⟩))
    unfold Coll at h
    show (q.2 - q'.2) * (g u).1 + (q'.1 - q.1) * (g u).2 = q'.1 * q.2 - q.1 * q'.2
    linarith

/-- A place at distance `4 / 5` on a chord. -/
theorem hard_chord {x a b : ℝ × ℝ} (ha : Ro a) (hb : Ro b) (hne : a ≠ b) (h : Coll x a b)
    (hx : x.1 ^ 2 + x.2 ^ 2 = (4 / 5) ^ 2) : Hard (cx x) (cx' x) (cx a * cx b) 16 := by
  have h1 := chord_cx ha.1 hb.1 hne h
  have hn : (5 * cx x) * (5 * cx' x) = 16 := by
    refine Complex.ext ?_ ?_ <;> simp [cx, cx'] <;> nlinarith
  have hs : (5 * cx x) ^ 2 = 5 * ((cx a + cx b) * (5 * cx x)) - 16 * (cx a * cx b) := by
    linear_combination 25 * cx x * h1 - cx a * cx b * hn
  have i5 : IsIntegral ℤ (5 : ℂ) := by simpa using int_num 5
  have i16 : IsIntegral ℤ (16 : ℂ) := by simpa using int_num 16
  have hab := (root_int ha.2).add (root_int hb.2)
  have hm := root_int (ha.2.mul hb.2)
  have hi : IsIntegral ℤ (5 * cx x) := by
    have hq : (5 * cx x - 5 * (cx a + cx b)) * (5 * cx x) = -(16 * (cx a * cx b)) := by linear_combination hs
    -- a root of a monic quadratic with integral coefficients
    refine isIntegral_trans (R := ℤ) (A := integralClosure ℤ ℂ) (5 * cx x) ?_
    let u : integralClosure ℤ ℂ := ⟨5 * (cx a + cx b), i5.mul hab⟩
    let v : integralClosure ℤ ℂ := ⟨16 * (cx a * cx b), i16.mul hm⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v, ?_, ?_⟩
    · have : (Polynomial.X ^ 2 - Polynomial.C u * Polynomial.X + Polynomial.C v) =
          Polynomial.X ^ 2 + Polynomial.C (-u) * Polynomial.X + Polynomial.C v := by
        rw [Polynomial.C_neg]; ring
      rw [this]; monicity!
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      show (5 * cx x) ^ 2 - 5 * (cx a + cx b) * (5 * cx x) + 16 * (cx a * cx b) = 0
      linear_combination hs
  have hc : cx' x = (starRingEnd ℂ) (cx x) := Complex.ext (by simp [cx, cx']) (by simp [cx, cx'])
  refine ⟨hi, ?_, ha.2.mul hb.2, hn, Or.inr rfl, _, hab.mul hi, hs⟩
  have := hi.map (starRingEnd ℂ).toIntAlgHom
  have e : (starRingEnd ℂ).toIntAlgHom (5 * cx x) = 5 * cx' x := by
    show (starRingEnd ℂ) (5 * cx x) = _
    rw [map_mul, hc]; congr 1; exact Complex.conj_ofNat 5
  rwa [e] at this

/-- A place at distance `1 / 5` on the ray of a root of unity. -/
theorem hard_ray {x w : ℝ × ℝ} (hw : Ro w) (h0 : x.1 = w.1 / 5) (h1 : x.2 = w.2 / 5) :
    Hard (cx x) (cx' x) (-(cx w) ^ 2) 1 := by
  have e : 5 * cx x = cx w := by
    refine Complex.ext ?_ ?_ <;> simp [cx, h0, h1] <;> ring
  have e' : 5 * cx' x = cx' w := by
    refine Complex.ext ?_ ?_ <;> simp [cx', h0, h1] <;> ring
  have i := root_int (root_inv hw.2)
  rw [cx_inv hw.1] at i
  refine ⟨by rw [e]; exact root_int hw.2, by rw [e']; exact i, root_neg (hw.2.pow), ?_, Or.inl rfl, 0,
    isIntegral_zero, by rw [e]; ring⟩
  rw [e, e']; exact cx_mul hw.1

/-- **The lines, columns and levels through a place inside.** -/
theorem Hard.lines {x : ℝ × ℝ} {E t : ℂ} (H : Hard (cx x) (cx' x) E t) {q : ℝ × ℝ} (hq : Ro q) :
    (x.1 = q.1 → E = 1) ∧ (x.2 = q.2 → E = -1) ∧
      ∀ q', Ro q' → q ≠ q' → Coll x q q' → cx q * cx q' = E := by
  have hq0 : cx q ≠ 0 := left_ne_zero_of_mul (a := cx q) (b := cx' q) (by rw [cx_mul hq.1]; exact one_ne_zero)
  refine ⟨fun h => ?_, fun h => ?_, fun q' hq' hne h => H.chord hq.2 hq'.2 (chord_cx hq.1 hq'.1 hne h)⟩
  · rw [← H.chord hq.2 (root_inv hq.2), mul_inv_cancel₀ hq0]
    rw [mul_inv_cancel₀ hq0, cx_inv hq.1]
    refine Complex.ext ?_ ?_ <;> simp [cx, cx', h]
  · rw [← H.chord hq.2 (root_neg (root_inv hq.2)), mul_neg, mul_inv_cancel₀ hq0]
    rw [mul_neg, mul_inv_cancel₀ hq0, cx_inv hq.1]
    refine Complex.ext ?_ ?_ <;> simp [cx, cx', h]

end Places
/-! ## The start -/

section Start

/-- The places of robot `2`, a quiet leader, of robot `3`, in the first sector, and of robot `4`. -/
def pI : ℝ × ℝ := polar 1 (Real.pi * ((1 / 2 - 1 / 754020 : ℚ) : ℝ)) 1
/-- Robot `3`. -/
def pJ : ℝ × ℝ := polar 1 (Real.pi * ((9 / 160 : ℚ) : ℝ)) 1
/-- Robot `4`. -/
def pO : ℝ × ℝ := polar (-1) (Real.pi * ((46 / 180 : ℚ) : ℝ)) 1
/-- The direction of the common destination, on the side `s`. -/
def pW (s : ℝ) : ℝ × ℝ := polar s (Real.pi * ((1 / 40 : ℚ) : ℝ)) 1
/-- **The common destination** (`s = 1`), and its mirror image. -/
def pT (s : ℝ) : ℝ × ℝ := polar s (Real.pi / 40) (1 / 5)

/-- The places of the lower semicircle at roots of unity, the ends included. -/
def Lo : Set (ℝ × ℝ) := {q | Ro q ∧ q.2 ≤ 0}

theorem polar_lo {s : ℝ} (hs : s = 1 ∨ s = -1) (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    polar s (Real.pi * q) 1 ∈ Lo := by
  refine ⟨polar_ro hs q, ?_⟩
  have h0' : (0 : ℝ) ≤ q := by exact_mod_cast h0
  have h1' : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0')
    (by nlinarith [Real.pi_pos])
  show -(1 * Real.sin (Real.pi * q)) ≤ 0
  linarith

theorem pI_bounds : 0 < pI.1 ∧ pI.1 < 1 / 1000 ∧ -1 ≤ pI.2 ∧ pI.2 < -(9 / 10) ∧ pI.1 ^ 2 + pI.2 ^ 2 = 1 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  have e : Real.pi * ((1 / 2 - 1 / 754020 : ℚ) : ℝ) = Real.pi / 2 - Real.pi / 754020 := by push_cast; ring
  have e1 : pI.1 = Real.sin (Real.pi / 754020) := by
    show 1 * 1 * Real.cos _ = _; rw [e, Real.cos_pi_div_two_sub]; ring
  have e2 : pI.2 = -Real.cos (Real.pi / 754020) := by
    show -(1 * Real.sin _) = _; rw [e, Real.sin_pi_div_two_sub]; ring
  have h1 := Real.sin_lt (x := Real.pi / 754020) (by positivity)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 754020) (by positivity) (by linarith)
  have h3 := Real.sin_sq_add_cos_sq (Real.pi / 754020)
  have h4 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 754020)
  have h5 := Real.cos_le_one (Real.pi / 754020)
  have h6 : (Real.pi / 754020) ^ 2 ≤ (1 / 1000) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  rw [e1, e2]
  refine ⟨h2, by linarith, by linarith, by linarith, by linarith⟩

theorem pJ_bounds : 98 / 100 < pJ.1 ∧ pJ.1 < 1 ∧ -(178 / 1000) < pJ.2 ∧ pJ.2 < -(11 / 100) ∧
    pJ.1 ^ 2 + pJ.2 ^ 2 = 1 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have e1 : pJ.1 = Real.cos (Real.pi * 9 / 160) := by
    show 1 * 1 * Real.cos _ = _; push_cast; rw [← mul_div_assoc]; ring
  have e2 : pJ.2 = -Real.sin (Real.pi * 9 / 160) := by
    show -(1 * Real.sin _) = _; push_cast; rw [← mul_div_assoc]; ring
  have h1 := Real.sin_lt (x := Real.pi * 9 / 160) (by positivity)
  have h2 := Real.mul_le_sin (x := Real.pi * 9 / 160) (by positivity) (by linarith)
  have h7 : 2 / Real.pi * (Real.pi * 9 / 160) = 9 / 80 := by field_simp; norm_num
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * 9 / 160)
  have h4 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * 9 / 160)
  have h6 : (Real.pi * 9 / 160) ^ 2 ≤ (178 / 1000) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  rw [h7] at h2
  rw [e1, e2]
  refine ⟨by linarith, by nlinarith, by linarith, by linarith, by linarith⟩

theorem pO_bounds : -1 < pO.1 ∧ pO.1 < -(6 / 10) ∧ -1 ≤ pO.2 ∧ pO.2 < -(1 / 2) ∧
    pO.1 ^ 2 + pO.2 ^ 2 = 1 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have e1 : pO.1 = -Real.cos (Real.pi * 46 / 180) := by
    show -1 * 1 * Real.cos _ = _; push_cast; rw [← mul_div_assoc]; ring
  have e2 : pO.2 = -Real.sin (Real.pi * 46 / 180) := by
    show -(1 * Real.sin _) = _; push_cast; rw [← mul_div_assoc]; ring
  have h2 := Real.mul_le_sin (x := Real.pi * 46 / 180) (by positivity) (by linarith)
  have h7 : 2 / Real.pi * (Real.pi * 46 / 180) = 46 / 90 := by field_simp; norm_num
  have h3 := Real.sin_sq_add_cos_sq (Real.pi * 46 / 180)
  have h4 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * 46 / 180)
  have h5 := Real.sin_le_one (Real.pi * 46 / 180)
  have h6 : (Real.pi * 46 / 180) ^ 2 ≤ (81 / 100) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  rw [h7] at h2
  rw [e1, e2]
  refine ⟨by nlinarith, by linarith, by linarith, by linarith, by linarith⟩

theorem pW_bounds {s : ℝ} (hs : s = 1 ∨ s = -1) : |(pW s).1| ≤ 1 ∧ -(8 / 100) < (pW s).2 ∧ (pW s).2 < 0 ∧
    (pW s).1 ^ 2 + (pW s).2 ^ 2 = 1 := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have e2 : (pW s).2 = -Real.sin (Real.pi / 40) := by
    show -(1 * Real.sin _) = _; push_cast; rw [one_mul]; congr 2; ring
  have h1 := Real.sin_lt (x := Real.pi / 40) (by positivity)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi / 40) (by positivity) (by linarith)
  have h3 : (pW s).1 ^ 2 + (pW s).2 ^ 2 = 1 := by
    have := InnerPoint.polar_sq hs (Real.pi * ((1 / 40 : ℚ) : ℝ)) 1; rw [one_pow] at this; exact this
  refine ⟨?_, by rw [e2]; linarith, by rw [e2]; linarith, h3⟩
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (pW s).2])

theorem pT_eq (s : ℝ) : (pT s).1 = (pW s).1 / 5 ∧ (pT s).2 = (pW s).2 / 5 := by
  have e : Real.pi * ((1 / 40 : ℚ) : ℝ) = Real.pi / 40 := by push_cast; ring
  constructor <;> simp only [pT, pW, polar, e] <;> ring

/-- A place at distance `4 / 5` on a chord `A B` of the unit circle, in the first part `[0, τ]` of it. -/
theorem exists_cut {a b : ℝ × ℝ} (ha : a.1 ^ 2 + a.2 ^ 2 = 1) (hb : b.1 ^ 2 + b.2 ^ 2 = 1) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : 1 - 2 * τ * (1 - τ) * (1 - (a.1 * b.1 + a.2 * b.2)) ≤ (4 / 5) ^ 2) :
    ∃ t : ℝ, 0 < t ∧ t ≤ τ ∧
      (a.1 + t * (b.1 - a.1)) ^ 2 + (a.2 + t * (b.2 - a.2)) ^ 2 = (4 / 5) ^ 2 := by
  let f : ℝ → ℝ := fun t => 1 - 2 * t * (1 - t) * (1 - (a.1 * b.1 + a.2 * b.2))
  have hc : ContinuousOn f (Set.Icc 0 τ) := by fun_prop
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc' h0 hc ⟨hτ, by norm_num [f]⟩
  have h' : 1 - 2 * t * (1 - t) * (1 - (a.1 * b.1 + a.2 * b.2)) = (4 / 5) ^ 2 := h
  refine ⟨t, lt_of_le_of_ne ht.1 fun e => ?_, ht.2, ?_⟩
  · rw [← e] at h'; norm_num at h'
  · linear_combination h' + (1 - t) ^ 2 * ha + t ^ 2 * hb

/-- The three places are on the semicircle, or they are a blocker and the two robots that it hides. -/
def Exc (B C : ℝ × ℝ) (s : Set (ℝ × ℝ)) : Prop := s ⊆ Lo ∨ s = {B, pI, pJ} ∨ s = {C, pO, pJ}

/-- No three places of `Q` are on a line, but for the exceptions `Exc`. -/
def Spread (B C : ℝ × ℝ) (Q : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, p ≠ q → p ≠ r → q ≠ r → Coll p q r → Exc B C {p, q, r}

theorem Spread.ins {B C x : ℝ × ℝ} {Q : Set (ℝ × ℝ)} (H : Spread B C Q)
    (h : ∀ q ∈ Q, ∀ r ∈ Q, x ≠ q → x ≠ r → q ≠ r → Coll x q r → Exc B C {x, q, r}) :
    Spread B C (insert x Q) := by
  intro p hp q hq r hr h1 h2 h3 hc
  rcases Set.mem_insert_iff.1 hp with e | hp'
  · subst e
    exact h q ((Set.mem_insert_iff.1 hq).resolve_left h1.symm) r
      ((Set.mem_insert_iff.1 hr).resolve_left h2.symm) h1 h2 h3 hc
  rcases Set.mem_insert_iff.1 hq with e | hq'
  · subst e
    have := h r ((Set.mem_insert_iff.1 hr).resolve_left h3.symm) p hp' h3 h1.symm h2.symm (coll_rot hc)
    rwa [show ({p, q, r} : Set (ℝ × ℝ)) = {q, r, p} by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  rcases Set.mem_insert_iff.1 hr with e | hr'
  · subst e
    have := h p hp' q hq' h2.symm h3.symm h1 (coll_rot (coll_rot hc))
    rwa [show ({p, q, r} : Set (ℝ × ℝ)) = {r, p, q} by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto]
  · exact H p hp' q hq' r hr' h1 h2 h3 hc

theorem Spread.gen {B C x : ℝ × ℝ} {Q : Set (ℝ × ℝ)} (H : Spread B C Q) (h : Gen Q x) :
    Spread B C (insert x Q) :=
  H.ins fun q hq r hr _ _ h3 hc => absurd hc ((h q hq).2.2 r hr h3)

/-- What is used of a place inside that is not free: its constant, which is that of no place on the axes,
and its distance. -/
structure Inn (x : ℝ × ℝ) (E : ℂ) : Prop where
  hard : ∃ t, Hard (cx x) (cx' x) E t
  one : E ≠ 1
  neg : E ≠ -1

theorem Inn.pair {x y p : ℝ × ℝ} {E F : ℂ} (hx : Inn x E) (hy : Inn y F) (hne : E ≠ F) (hp : p ∈ Lo) :
    ¬ Coll p x y := fun h => by
  obtain ⟨t, h1⟩ := hx.hard
  obtain ⟨r, h2⟩ := hy.hard
  exact hne (h1.pair h2 hp.1.2 (line_cx hp.1.1 h))

/-- The chord through a blocker is unique. -/
theorem chord_unique {x a b q r : ℝ × ℝ} {E : ℂ} (hx : Inn x E) (ha : Ro a) (hb : Ro b) (hab : a ≠ b)
    (hE : cx a * cx b = E) (h : Coll x a b) (hq : Ro q) (hr : Ro r) (hqr : q ≠ r) (h' : Coll x q r) :
    ({x, q, r} : Set (ℝ × ℝ)) = {x, a, b} := by
  obtain ⟨t, H⟩ := hx.hard
  have e1 := (H.lines hq).2.2 r hr hqr h'
  have e2 := chord_cx hq.1 hr.1 hqr h'
  have e3 := chord_cx ha.1 hb.1 hab h
  rw [e1] at e2; rw [hE] at e3
  have h1 : (cx q - cx a) * (cx q - cx b) = 0 := by
    linear_combination -e1 + hE - cx q * (e2 - e3)
  have h2 : cx q + cx r = cx a + cx b := by rw [← e2, ← e3]
  rcases mul_eq_zero.1 h1 with h3 | h3
  · have q1 : q = a := cx_injective (sub_eq_zero.1 h3)
    have r1 : r = b := cx_injective (by rw [q1] at h2; exact add_left_cancel h2)
    rw [q1, r1]
  · have q1 : q = b := cx_injective (sub_eq_zero.1 h3)
    have r1 : r = a := cx_injective (by rw [q1, add_comm] at h2; exact add_right_cancel h2)
    rw [q1, r1, Set.pair_comm]

theorem ne_of_im {a b : ℂ} {c : ℝ} (h1 : a.im < c) (h2 : c < b.im) : a ≠ b := fun h => by
  rw [h] at h1; linarith

theorem pT_inn {s : ℝ} (hs : s = 1 ∨ s = -1) : Inn (pT s) (-(cx (pW s)) ^ 2) := by
  obtain ⟨b1, b2, b3, b4⟩ := pW_bounds hs
  refine ⟨⟨1, hard_ray (polar_ro hs _) (pT_eq s).1 (pT_eq s).2⟩, fun h => ?_, fun h => ?_⟩
  · have := congrArg Complex.re h
    simp [cx, pow_two] at this
    nlinarith
  · have := congrArg Complex.re h
    simp [cx, pow_two] at this
    nlinarith

theorem pW_im {s : ℝ} (hs : s = 1 ∨ s = -1) : -(17 / 100) < (-(cx (pW s)) ^ 2).im := by
  obtain ⟨b1, b2, b3, b4⟩ := pW_bounds hs
  have := abs_le.1 b1
  simp only [cx, pow_two, Complex.neg_im, Complex.mul_im]
  nlinarith

/-- The three robots and the ends are places of `Lo`. -/
theorem robots_lo : pI ∈ Lo ∧ pJ ∈ Lo ∧ pO ∈ Lo :=
  ⟨polar_lo (Or.inl rfl) _ (by norm_num) (by norm_num), polar_lo (Or.inl rfl) _ (by norm_num) (by norm_num),
    polar_lo (Or.inr rfl) _ (by norm_num) (by norm_num)⟩

theorem im_B : (cx pJ * cx pI).im < -(17 / 100) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := pI_bounds
  obtain ⟨j1, j2, j3, j4, j5⟩ := pJ_bounds
  have h1 : 0 ≤ (pJ.1 - 98 / 100) * (-pI.2 - 9 / 10) := mul_nonneg (by linarith) (by linarith)
  have h2 : pJ.2 * pI.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) i1.le
  simp only [cx, Complex.mul_im]
  linarith

theorem im_C : (cx pO * cx pJ).im < -(17 / 100) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := pO_bounds
  obtain ⟨j1, j2, j3, j4, j5⟩ := pJ_bounds
  have h1 : 0 ≤ (pJ.1 - 98 / 100) * (-pO.2 - 1 / 2) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 + pO.1) * -pJ.2 := mul_nonneg (by linarith) (by linarith)
  simp only [cx, Complex.mul_im]
  linarith

/-- A constant with a negative imaginary part is not `1` or `-1`. -/
theorem inn_of_im {x : ℝ × ℝ} {E t : ℂ} (H : Hard (cx x) (cx' x) E t) (h : E.im < -(17 / 100)) :
    Inn x E := by
  refine ⟨⟨t, H⟩, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h <;> norm_num at h

/-- **The first blocker** hides `pI` and `pJ` from each other. -/
theorem exists_B : ∃ B : ℝ × ℝ, B.1 ^ 2 + B.2 ^ 2 = (4 / 5) ^ 2 ∧
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ B.1 = pJ.1 + t * (pI.1 - pJ.1) ∧ B.2 = pJ.2 + t * (pI.2 - pJ.2)) ∧
    (2 / 5 < B.1 ∧ B.2 < -(1 / 20)) ∧ Inn B (cx pJ * cx pI) := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := pI_bounds
  obtain ⟨j1, j2, j3, j4, j5⟩ := pJ_bounds
  obtain ⟨hI, hJ, hO⟩ := robots_lo
  have p1 : 0 ≤ (1 - pJ.1) * pI.1 := mul_nonneg (by linarith) i1.le
  have p2 : 0 ≤ (1 + pI.2) * -pJ.2 := mul_nonneg (by linarith) (by linarith)
  obtain ⟨t, t0, t1, ht⟩ := exists_cut (a := pJ) (b := pI) j5 i5 (τ := 1 / 2) (by norm_num) (by linarith)
  have q1 : 0 ≤ (1 / 2 - t) * (pJ.1 - pI.1) := mul_nonneg (by linarith) (by linarith)
  have q2 : 0 < t * (pJ.2 - pI.2) := mul_pos t0 (by linarith)
  have cB : Coll (pJ.1 + t * (pI.1 - pJ.1), pJ.2 + t * (pI.2 - pJ.2)) pJ pI := by unfold Coll; simp only; ring
  exact ⟨_, ht, ⟨t, t0, by linarith, rfl, rfl⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
    inn_of_im (hard_chord hJ.1 hI.1 (fun h => by rw [h] at j1; linarith) cB ht) im_B⟩

/-- **The second blocker** hides `pO` and `pJ` from each other. -/
theorem exists_C : ∃ C : ℝ × ℝ, C.1 ^ 2 + C.2 ^ 2 = (4 / 5) ^ 2 ∧
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ C.1 = pO.1 + t * (pJ.1 - pO.1) ∧ C.2 = pO.2 + t * (pJ.2 - pO.2)) ∧
    (C.1 < -(1 / 5) ∧ C.2 < -(1 / 20)) ∧ Inn C (cx pO * cx pJ) := by
  obtain ⟨o1, o2, o3, o4, o5⟩ := pO_bounds
  obtain ⟨j1, j2, j3, j4, j5⟩ := pJ_bounds
  obtain ⟨hI, hJ, hO⟩ := robots_lo
  have p1 : 0 ≤ (-pO.1 - 6 / 10) * (pJ.1 - 98 / 100) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (1 + pO.2) * -pJ.2 := mul_nonneg (by linarith) (by linarith)
  obtain ⟨t, t0, t1, ht⟩ := exists_cut (a := pO) (b := pJ) o5 j5 (τ := 1 / 4) (by norm_num) (by linarith)
  have q1 : 0 ≤ (1 / 4 - t) * (pJ.1 - pO.1) := mul_nonneg (by linarith) (by linarith)
  have q2 : 0 ≤ (1 / 4 - t) * (pJ.2 - pO.2) := mul_nonneg (by linarith) (by linarith)
  have cC : Coll (pO.1 + t * (pJ.1 - pO.1), pO.2 + t * (pJ.2 - pO.2)) pO pJ := by unfold Coll; simp only; ring
  exact ⟨_, ht, ⟨t, t0, by linarith, rfl, rfl⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
    inn_of_im (hard_chord hO.1 hJ.1 (fun h => by rw [h] at o2; linarith) cC ht) im_C⟩

/-- The colours: `4` for the ends. -/
def tenCol : Fin 10 → Fin 5 := ![4, 4, 1, 0, 2, 3, 3, 0, 1, 2]

theorem tenCol_le : ∀ l : Fin 10, 5 ≤ l → (tenCol l : ℕ) + 1 ≤ 4 := by decide
theorem tenCol_inj : ∀ i j : Fin 10, 5 ≤ i → i < j → tenCol i = tenCol j → i = 5 ∧ j = 6 := by decide

/-- The columns of the robots on the semicircle are different. -/
theorem cols_ne {g : Fin 10 → ℝ} (h0 : g 0 = -1) (h1 : g 1 = 1) (h2 : 0 < g 2) (h2' : g 2 < 1 / 1000)
    (h3 : 98 / 100 < g 3) (h3' : g 3 < 1) (h4 : -1 < g 4) (h4' : g 4 < -(6 / 10)) :
    ∀ i j : Fin 10, i < j → ¬ 5 ≤ j → g i ≠ g j := by
  intro i j hij hj h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;>
    first | exact absurd hij (by decide) | linarith

/-- The places robots or special places can have: the semicircle at roots of unity, and the robots inside. -/
def Pl (w : Fin 10 → ℝ × ℝ) : Set (ℝ × ℝ) := {q | q ∈ Lo ∨ ∃ l, 5 ≤ l ∧ q = w l}

/-- **The start of the collision**: the ends `0`, `1`; the leader `2`, the robot `3` of the first sector and
the robot `4` on the semicircle; the blockers `5` and `6`, and `7`, `8`, `9` in general position. -/
structure Start (w : Fin 10 → ℝ × ℝ) : Prop where
  e0 : w 0 = (-1, 0)
  e1 : w 1 = (1, 0)
  e2 : w 2 = pI
  e3 : w 3 = pJ
  e4 : w 4 = pO
  nrm : ∀ l, 5 ≤ l → (w l).1 ^ 2 + (w l).2 ^ 2 = ((((tenCol l : ℕ) + 1 : ℕ) : ℝ) / 5) ^ 2
  neg : ∀ l, 5 ≤ l → (w l).2 < 0
  inj : Function.Injective w
  hid : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (w 5).1 = pJ.1 + t * (pI.1 - pJ.1) ∧ (w 5).2 = pJ.2 + t * (pI.2 - pJ.2)
  hid' : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (w 6).1 = pO.1 + t * (pJ.1 - pO.1) ∧ (w 6).2 = pO.2 + t * (pJ.2 - pO.2)
  colm : ∀ l, 5 ≤ l → ∀ q ∈ Pl w, q ≠ w l → (w l).1 ≠ q.1
  tri : ∀ l, 5 ≤ l → ∀ q ∈ Pl w, ∀ r ∈ Pl w, w l ≠ q → w l ≠ r → q ≠ r → Coll (w l) q r →
    (q = pJ ∨ r = pJ) ∧ (q = pI ∨ q = pO ∨ r = pI ∨ r = pO)
  dest : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ q ∈ Pl w, (pT s).1 ≠ q.1 ∧ (pT s).2 ≠ q.2 ∧
    ∀ r ∈ Pl w, q ≠ r → ¬ Coll (pT s) q r

set_option maxHeartbeats 800000 in
theorem exists_start : ∃ w, Start w := by
  obtain ⟨i1, i2, i3, i4, i5⟩ := pI_bounds
  obtain ⟨j1, j2, j3, j4, j5⟩ := pJ_bounds
  obtain ⟨o1, o2, o3, o4, o5⟩ := pO_bounds
  obtain ⟨hI, hJ, hO⟩ := robots_lo
  obtain ⟨B, nB, hB, ⟨B1, B2⟩, IB⟩ := exists_B
  obtain ⟨C, nC, hC, ⟨C1, C2⟩, IC⟩ := exists_C
  have hIJ : pJ ≠ pI := fun h => by rw [h] at j1; linarith
  have hOJ : pO ≠ pJ := fun h => by rw [h] at o2; linarith
  have cB : Coll B pJ pI := by obtain ⟨t, -, -, h0, h1⟩ := hB; unfold Coll; rw [h0, h1]; ring
  have cC : Coll C pO pJ := by obtain ⟨t, -, -, h0, h1⟩ := hC; unfold Coll; rw [h0, h1]; ring
  have iB := im_B
  have iC := im_C
  have hBC : cx pJ * cx pI ≠ cx pO * cx pJ := fun h => by
    have hj : cx pJ ≠ 0 := left_ne_zero_of_mul (b := cx' pJ) (by rw [cx_mul hJ.1.1]; exact one_ne_zero)
    rw [mul_comm (cx pO)] at h
    have := cx_injective (mul_left_cancel₀ hj h)
    rw [this] at i1; linarith
  have tb : ∀ s : ℝ, s = 1 ∨ s = -1 → |(pT s).1| ≤ 1 / 5 ∧ -(2 / 100) < (pT s).2 ∧ (pT s).2 < 0 := by
    intro s hs
    obtain ⟨b1, b2, b3, -⟩ := pW_bounds hs
    rw [(pT_eq s).1, (pT_eq s).2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    exact ⟨by linarith, by linarith, by linarith⟩
  have loC : Lo.Countable := ro_countable.mono fun q hq => hq.1
  let Q0 : Set (ℝ × ℝ) := insert (pT 1) (insert (pT (-1)) (insert C (insert B Lo)))
  have c0 : Q0.Countable := (((loC.insert _).insert _).insert _).insert _
  obtain ⟨x, nx, x0, gx⟩ := exists_gen c0 (r := 1 / 5) (by norm_num)
  obtain ⟨y, ny, y0, gy⟩ := exists_gen (c0.insert x) (r := 2 / 5) (by norm_num)
  obtain ⟨v, nv, v0, gv⟩ := exists_gen ((c0.insert x).insert y) (r := 3 / 5) (by norm_num)
  have loN : ∀ q ∈ Lo, q.1 ^ 2 + q.2 ^ 2 = 1 := fun q hq => hq.1.1
  let w : Fin 10 → ℝ × ℝ := ![(-1, 0), (1, 0), pI, pJ, pO, B, C, x, y, v]
  have w5 : ∀ l : Fin 10, 5 ≤ l → w l = B ∨ w l = C ∨ w l = x ∨ w l = y ∨ w l = v := by
    intro l hl
    fin_cases l <;> first | exact absurd hl (by decide) | simp [w]
  -- the places that occur are in one spread set, together with one of the two destinations
  let U : ℝ → Set (ℝ × ℝ) := fun s =>
    insert v (insert y (insert x (insert (pT s) (insert C (insert B Lo)))))
  have plU : ∀ s, ∀ q ∈ Pl w, q ∈ U s := by
    rintro s q (hq | ⟨l, hl, rfl⟩)
    · simp only [U, Set.mem_insert_iff]; tauto
    · simp only [U, Set.mem_insert_iff]; have := w5 l hl; tauto
  have sB : Spread B C (insert B Lo) := by
    refine Spread.ins (fun p hp q hq r hr _ _ _ _ => Or.inl ?_) fun q hq r hr _ _ h hc => ?_
    · rintro _ (rfl | rfl | rfl) <;> assumption
    · right; left
      rw [chord_unique IB hJ.1 hI.1 hIJ rfl cB hq.1 hr.1 h hc, Set.pair_comm]
  have sC : Spread B C (insert C (insert B Lo)) := by
    refine Spread.ins sB fun q hq r hr h1 h2 h hc => ?_
    rcases hq with rfl | hq <;> rcases hr with rfl | hr
    · exact absurd rfl h
    · exact absurd (coll_rot (coll_rot hc)) (IC.pair IB hBC.symm hr)
    · exact absurd (coll_swap (coll_rot hc)) (IC.pair IB hBC.symm hq)
    · exact Or.inr (Or.inr (chord_unique IC hO.1 hJ.1 hOJ rfl cC hq.1 hr.1 h hc))
  have low : ∀ s : ℝ, s = 1 ∨ s = -1 → ¬ Coll (pT s) B C := by
    intro s hs hc
    obtain ⟨t1, t2, t3⟩ := tb s hs
    have := abs_le.1 t1
    unfold Coll at hc
    have a1 : (B.1 - (pT s).1) * (C.2 - (pT s).2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have a2 : 0 ≤ (C.1 - (pT s).1) * (B.2 - (pT s).2) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    linarith
  have sT : ∀ s : ℝ, s = 1 ∨ s = -1 → Spread B C (insert (pT s) (insert C (insert B Lo))) := by
    intro s hs
    have IT := pT_inn hs
    have n1 := ne_of_im iB (pW_im hs)
    have n2 := ne_of_im iC (pW_im hs)
    refine Spread.ins sC fun q hq r hr h1 h2 h hc => ?_
    rcases hq with rfl | rfl | hq <;> rcases hr with rfl | rfl | hr
    · exact absurd rfl h
    · exact absurd (coll_swap hc) (low s hs)
    · exact absurd (coll_rot (coll_rot hc)) (IT.pair IC n2.symm hr)
    · exact absurd hc (low s hs)
    · exact absurd rfl h
    · exact absurd (coll_rot (coll_rot hc)) (IT.pair IB n1.symm hr)
    · exact absurd (coll_swap (coll_rot hc)) (IT.pair IC n2.symm hq)
    · exact absurd (coll_swap (coll_rot hc)) (IT.pair IB n1.symm hq)
    · -- a diameter has only one end below the middle, or its ends are those of the semicircle
      exfalso
      obtain ⟨t, H⟩ := IT.hard
      have e1 := (H.lines hq.1).2.2 r hr.1 h hc
      have e2 := chord_cx hq.1.1 hr.1.1 h hc
      rw [e1] at e2
      have hw := cx_mul (polar_ro hs (1 / 40)).1
      have t5 : cx (pT s) = cx (pW s) / 5 ∧ cx' (pT s) = cx' (pW s) / 5 := by
        constructor <;> refine Complex.ext ?_ ?_ <;> simp [cx, cx', pT_eq s, neg_div]
      rw [t5.1, t5.2] at e2
      have e3 : cx r = -cx q := by
        have : cx (pW s) * cx' (pW s) = 1 := hw
        linear_combination -e2 - cx (pW s) / 5 * this
      have e4 : (cx q - cx (pW s)) * (cx q + cx (pW s)) = 0 := by
        rw [e3] at e1; linear_combination -e1
      have b := pW_bounds hs
      have r2 : r.2 = -q.2 := by have := congrArg Complex.im e3; simpa [cx] using this
      have q0 := hq.2
      have r0 := hr.2
      rcases mul_eq_zero.1 e4 with h3 | h3
      · have := congrArg Complex.im h3; simp [cx] at this; linarith
      · have := congrArg Complex.im h3; simp [cx] at this; linarith
  have gx' : ∀ s : ℝ, s = 1 ∨ s = -1 → insert (pT s) (insert C (insert B Lo)) ⊆ Q0 := by
    rintro s (rfl | rfl) q hq <;> simp only [Q0, Set.mem_insert_iff] at hq ⊢ <;> tauto
  have mono : ∀ {Q Q' : Set (ℝ × ℝ)} {z}, Q ⊆ Q' → Gen Q' z → Gen Q z := fun h g q hq =>
    ⟨(g q (h hq)).1, (g q (h hq)).2.1, fun q' hq' => (g q (h hq)).2.2 q' (h hq')⟩
  have sU : ∀ s : ℝ, s = 1 ∨ s = -1 → Spread B C (U s) := fun s hs =>
    (((sT s hs).gen (mono (gx' s hs) gx)).gen (mono (Set.insert_subset_insert (gx' s hs)) gy)).gen
      (mono (Set.insert_subset_insert (Set.insert_subset_insert (gx' s hs))) gv)
  -- the columns
  have mB : B ∈ Q0 := by simp [Q0]
  have mC : C ∈ Q0 := by simp [Q0]
  have mL : ∀ q ∈ Lo, q ∈ Q0 := fun q hq => by simp only [Q0, Set.mem_insert_iff]; tauto
  have mT : ∀ s : ℝ, s = 1 ∨ s = -1 → pT s ∈ Q0 := by rintro s (rfl | rfl) <;> simp [Q0]
  have mx : ∀ {q}, q ∈ Q0 → q ∈ insert x Q0 := fun h => Or.inr h
  have mxy : ∀ {q}, q ∈ Q0 → q ∈ insert y (insert x Q0) := fun h => Or.inr (Or.inr h)
  have xy := (gy x (Or.inl rfl)).1
  have xv := (gv x (Or.inr (Or.inl rfl))).1
  have yv := (gv y (Or.inl rfl)).1
  have loB : ∀ q ∈ Lo, B.1 ≠ q.1 := fun q hq h => by
    obtain ⟨t, H⟩ := IB.hard; exact IB.one ((H.lines hq.1).1 h)
  have loC' : ∀ q ∈ Lo, C.1 ≠ q.1 := fun q hq h => by
    obtain ⟨t, H⟩ := IC.hard; exact IC.one ((H.lines hq.1).1 h)
  have dBC : B.1 ≠ C.1 := by intro h; linarith
  have colm : ∀ l, 5 ≤ l → ∀ q ∈ Pl w, q ≠ w l → (w l).1 ≠ q.1 := by
    intro l hl q hq hne
    have key : ∀ z, (z = B ∨ z = C ∨ z = x ∨ z = y ∨ z = v) →
        ∀ q, (q ∈ Lo ∨ q = B ∨ q = C ∨ q = x ∨ q = y ∨ q = v) → q ≠ z → z.1 ≠ q.1 := by
      rintro z (rfl | rfl | rfl | rfl | rfl) q (hq | rfl | rfl | rfl | rfl | rfl) hn <;> first
        | exact absurd rfl hn
        | exact loB q hq
        | exact loC' q hq
        | exact dBC
        | exact dBC.symm
        | exact xy
        | exact xy.symm
        | exact xv
        | exact xv.symm
        | exact yv
        | exact yv.symm
        | exact (gx _ mB).1
        | exact (gx _ mB).1.symm
        | exact (gx _ mC).1
        | exact (gx _ mC).1.symm
        | exact (gy _ (mx mB)).1
        | exact (gy _ (mx mB)).1.symm
        | exact (gy _ (mx mC)).1
        | exact (gy _ (mx mC)).1.symm
        | exact (gv _ (mxy mB)).1
        | exact (gv _ (mxy mB)).1.symm
        | exact (gv _ (mxy mC)).1
        | exact (gv _ (mxy mC)).1.symm
        | exact (gx _ (mL _ hq)).1
        | exact (gy _ (mx (mL _ hq))).1
        | exact (gv _ (mxy (mL _ hq))).1
    refine key _ (w5 l hl) q ?_ hne
    rcases hq with hq | ⟨k, hk, rfl⟩
    · exact Or.inl hq
    · exact Or.inr (w5 k hk)
  have nrm : ∀ l, 5 ≤ l → (w l).1 ^ 2 + (w l).2 ^ 2 = ((((tenCol l : ℕ) + 1 : ℕ) : ℝ) / 5) ^ 2 := by
    intro l hl
    fin_cases l <;> first | exact absurd hl (by decide) | skip
    · refine nB.trans ?_; norm_num [tenCol]
    · refine nC.trans ?_; norm_num [tenCol]
    · refine nx.trans ?_; norm_num [tenCol]
    · refine ny.trans ?_; norm_num [tenCol]
    · refine nv.trans ?_; norm_num [tenCol]
  have small : ∀ l, 5 ≤ l → w l ∉ Lo := by
    intro l hl h
    have h1 := loN _ h
    rw [nrm l hl] at h1
    have h2 := tenCol_le l hl
    have h3 : (((tenCol l : ℕ) + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ (((tenCol l : ℕ) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  refine ⟨w, rfl, rfl, rfl, rfl, rfl, nrm, ?_, ?_, hB, hC, colm, ?_, ?_⟩
  · intro l hl
    rcases w5 l hl with h | h | h | h | h <;> rw [h] <;> first | assumption | linarith
  · -- different columns
    have h1 : ∀ i j : Fin 10, i < j → w i ≠ w j := by
      intro i j hij h
      by_cases hj : 5 ≤ j
      · by_cases hi : 5 ≤ i
        · have e := nrm i hi
          rw [h, nrm j hj] at e
          have e2 : (((tenCol j : ℕ) + 1 : ℕ) : ℝ) = (((tenCol i : ℕ) + 1 : ℕ) : ℝ) := by
            have := (sq_eq_sq₀ (by positivity) (by positivity)).1 e
            linarith
          have e3 : tenCol i = tenCol j := by
            have : (tenCol j : ℕ) + 1 = (tenCol i : ℕ) + 1 := by exact_mod_cast e2
            exact Fin.ext (by omega)
          obtain ⟨rfl, rfl⟩ := tenCol_inj i j hi hij e3
          exact dBC (congrArg Prod.fst h)
        · refine small j hj (h ▸ ?_)
          have e0 : ((-1 : ℝ), (0 : ℝ)) ∈ Lo := by
            have := polar_lo (s := -1) (Or.inr rfl) 0 le_rfl (by norm_num)
            simpa [polar] using this
          have e1 : ((1 : ℝ), (0 : ℝ)) ∈ Lo := by
            have := polar_lo (s := 1) (Or.inl rfl) 0 le_rfl (by norm_num)
            simpa [polar] using this
          clear h hij hj
          fin_cases i <;> first | exact absurd (by decide) hi | assumption
      · exact cols_ne (g := fun l => (w l).1) rfl rfl i1 i2 j1 j2 o1 o2 i j hij hj (congrArg Prod.fst h)
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (h1 i j h')
    · exact h'
    · exact absurd h.symm (h1 j i h')
  · intro l hl q hq r hr h1 h2 h3 hc
    have hs := small l hl
    have m : ∀ z ∈ Lo, z ≠ w l := fun z hz h => hs (h ▸ hz)
    rcases sU 1 (Or.inl rfl) (w l) (plU 1 _ (Or.inr ⟨l, hl, rfl⟩)) q (plU 1 q hq) r (plU 1 r hr) h1 h2 h3 hc
      with h | h | h
    · exact absurd (h (Or.inl rfl)) hs
    · have a1 : pJ ∈ ({w l, q, r} : Set (ℝ × ℝ)) := h ▸ (by simp)
      have a2 : pI ∈ ({w l, q, r} : Set (ℝ × ℝ)) := h ▸ (by simp)
      have b1 := m _ hJ
      have b2 := m _ hI
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at a1 a2
      have a1 := a1.resolve_left b1
      have a2 := a2.resolve_left b2
      exact ⟨a1.imp Eq.symm Eq.symm, a2.elim (fun h => Or.inl h.symm) fun h => Or.inr (Or.inr (Or.inl h.symm))⟩
    · have a1 : pJ ∈ ({w l, q, r} : Set (ℝ × ℝ)) := h ▸ (by simp)
      have a2 : pO ∈ ({w l, q, r} : Set (ℝ × ℝ)) := h ▸ (by simp)
      have b1 := m _ hJ
      have b2 := m _ hO
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at a1 a2
      have a1 := a1.resolve_left b1
      have a2 := a2.resolve_left b2
      exact ⟨a1.imp Eq.symm Eq.symm,
        a2.elim (fun h => Or.inr (Or.inl h.symm)) fun h => Or.inr (Or.inr (Or.inr h.symm))⟩
  · intro s hs q hq
    obtain ⟨t1, t2, t3⟩ := tb s hs
    have t4 := abs_le.1 t1
    obtain ⟨t, H⟩ := (pT_inn hs).hard
    have cl : (pT s).1 ≠ q.1 ∧ (pT s).2 ≠ q.2 := by
      rcases hq with hq | ⟨l, hl, rfl⟩
      · exact ⟨fun h => (pT_inn hs).one ((H.lines hq.1).1 h), fun h => (pT_inn hs).neg ((H.lines hq.1).2.1 h)⟩
      · rcases w5 l hl with h | h | h | h | h <;> rw [h]
        · exact ⟨by intro h; linarith, by intro h; linarith⟩
        · exact ⟨by intro h; linarith, by intro h; linarith⟩
        · exact ⟨(gx _ (mT s hs)).1.symm, (gx _ (mT s hs)).2.1.symm⟩
        · exact ⟨(gy _ (mx (mT s hs))).1.symm, (gy _ (mx (mT s hs))).2.1.symm⟩
        · exact ⟨(gv _ (mxy (mT s hs))).1.symm, (gv _ (mxy (mT s hs))).2.1.symm⟩
    refine ⟨cl.1, cl.2, fun r hr hqr hc => ?_⟩
    have n1 : pT s ≠ q := fun h => cl.1 (by rw [h])
    have mr : pT s ≠ r := by
      intro h
      -- the destination is no place that occurs
      rcases hr with hr | ⟨l, hl, rfl⟩
      · exact (pT_inn hs).one ((H.lines hr.1).1 (by rw [h]))
      · rcases w5 l hl with h' | h' | h' | h' | h' <;> rw [h'] at h
        · rw [h] at t4; linarith [t4.2]
        · rw [h] at t4; linarith [t4.1]
        · exact (gx _ (mT s hs)).1 (by rw [h])
        · exact (gy _ (mx (mT s hs))).1 (by rw [h])
        · exact (gv _ (mxy (mT s hs))).1 (by rw [h])
    have nT : pT s ∉ Lo := fun h => (pT_inn hs).one ((H.lines h.1).1 rfl)
    have mU : pT s ∈ U s := by simp [U]
    rcases sU s hs (pT s) mU q (plU s q hq) r (plU s r hr) n1 mr hqr hc with h | h | h
    · exact nT (h (Or.inl rfl))
    · have a : pT s ∈ ({B, pI, pJ} : Set (ℝ × ℝ)) := h ▸ Or.inl rfl
      rcases a with a | a | a
      · rw [a] at t4; linarith [t4.2]
      · exact nT (a ▸ hI)
      · exact nT ((a : pT s = pJ) ▸ hJ)
    · have a : pT s ∈ ({C, pO, pJ} : Set (ℝ × ℝ)) := h ▸ Or.inl rfl
      rcases a with a | a | a
      · rw [a] at t4; linarith [t4.1]
      · exact nT (a ▸ hO)
      · exact nT ((a : pT s = pJ) ▸ hJ)

end Start
/-! ## Sight -/

section Sights

/-- The places as a configuration. -/
def cfg (w : Fin 10 → ℝ × ℝ) : Config 10 := fun l => !₂[(w l).1, (w l).2]
@[simp] theorem cfg_zero (w : Fin 10 → ℝ × ℝ) (l : Fin 10) : cfg w l 0 = (w l).1 := by simp [cfg]
@[simp] theorem cfg_one (w : Fin 10 → ℝ × ℝ) (l : Fin 10) : cfg w l 1 = (w l).2 := by simp [cfg]

variable {w : Fin 10 → ℝ × ℝ} (H : Start w)
include H

theorem Start.lo {l : Fin 10} (hl : ¬ 5 ≤ l) : w l ∈ Lo := by
  obtain ⟨hI, hJ, hO⟩ := robots_lo
  have h : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [H.e0]
    have := polar_lo (s := -1) (Or.inr rfl) 0 le_rfl (by norm_num)
    simpa [polar] using this
  · rw [H.e1]
    have := polar_lo (s := 1) (Or.inl rfl) 0 le_rfl (by norm_num)
    simpa [polar] using this
  · rw [H.e2]; exact hI
  · rw [H.e3]; exact hJ
  · rw [H.e4]; exact hO

theorem Start.pl (l : Fin 10) : w l ∈ Pl w := by
  by_cases h : 5 ≤ l
  · exact Or.inr ⟨l, h, rfl⟩
  · exact Or.inl (H.lo h)

theorem Start.circ {l : Fin 10} (hl : ¬ 5 ≤ l) : (w l).1 ^ 2 + (w l).2 ^ 2 = 1 := (H.lo hl).1.1

theorem Start.inside {l : Fin 10} (hl : 5 ≤ l) : (w l).1 ^ 2 + (w l).2 ^ 2 < 1 := by
  rw [H.nrm l hl]
  have h3 : (((tenCol l : ℕ) + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast tenCol_le l hl
  have h4 : (0 : ℝ) ≤ (((tenCol l : ℕ) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem Start.disc (l : Fin 10) : (w l).1 ^ 2 + (w l).2 ^ 2 ≤ 1 := by
  by_cases h : 5 ≤ l
  · exact (H.inside h).le
  · exact (H.circ h).le

theorem Start.low {l : Fin 10} (h0 : l ≠ 0) (h1 : l ≠ 1) : (w l).2 < 0 := by
  by_cases h : 5 ≤ l
  · exact H.neg l h
  have h : l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases h with rfl | rfl | rfl
  · rw [H.e2]; linarith [pI_bounds.2.2.2.1]
  · rw [H.e3]; linarith [pJ_bounds.2.2.2.1]
  · rw [H.e4]; linarith [pO_bounds.2.2.2.1]

theorem Start.wide {l : Fin 10} (h0 : l ≠ 0) (h1 : l ≠ 1) : -1 < (w l).1 ∧ (w l).1 < 1 := by
  have h2 := H.low h0 h1
  have h3 := H.disc l
  have h4 : (w l).1 ^ 2 < 1 := by nlinarith
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h4)

theorem Start.sees {i j : Fin 10} (hij : i ≠ j)
    (h : ¬ ((i = 3 ∨ j = 3) ∧ (i = 2 ∨ i = 4 ∨ j = 2 ∨ j = 4))) : SeesOpaque (cfg w) i j := by
  refine sees_of fun l hl hl' b b0 b1 h0 h1 => ?_
  simp only [cfg_zero, cfg_one] at h0 h1
  by_cases h5 : 5 ≤ l
  · have hc : Coll (w l) (w i) (w j) := by unfold Coll; rw [← h0, ← h1]; ring
    obtain ⟨a1, a2⟩ := H.tri l h5 _ (H.pl i) _ (H.pl j) (fun e => hl (H.inj e)) (fun e => hl' (H.inj e))
      (fun e => hij (H.inj e)) hc
    rw [← H.e2, ← H.e3, ← H.e4] at *
    refine h ⟨a1.imp (fun e => H.inj e) fun e => H.inj e, ?_⟩
    rcases a2 with e | e | e | e
    · exact Or.inl (H.inj e)
    · exact Or.inr (Or.inl (H.inj e))
    · exact Or.inr (Or.inr (Or.inl (H.inj e)))
    · exact Or.inr (Or.inr (Or.inr (H.inj e)))
  · have hc := H.circ h5
    rw [← h0, ← h1] at hc
    have d1 := H.disc i
    have d2 := H.disc j
    have hne : 0 < ((w i).1 - (w j).1) ^ 2 + ((w i).2 - (w j).2) ^ 2 := by
      by_contra h
      have e1 : (w i).1 - (w j).1 = 0 := by nlinarith [sq_nonneg ((w i).1 - (w j).1), sq_nonneg ((w i).2 - (w j).2)]
      have e2 : (w i).2 - (w j).2 = 0 := by nlinarith [sq_nonneg ((w i).1 - (w j).1), sq_nonneg ((w i).2 - (w j).2)]
      exact hij (H.inj (Prod.ext (by linarith) (by linarith)))
    have k1 : 0 ≤ (1 - b) * (1 - ((w i).1 ^ 2 + (w i).2 ^ 2)) := mul_nonneg (by linarith) (by linarith)
    have k2 : 0 ≤ b * (1 - ((w j).1 ^ 2 + (w j).2 ^ 2)) := mul_nonneg b0.le (by linarith)
    have k3 := mul_pos (mul_pos b0 (sub_pos.2 b1)) hne
    nlinarith

omit H in
/-- A robot between two others hides them from each other. -/
theorem hides {i j l : Fin 10} (hi : l ≠ i) (hj : l ≠ j) {t : ℝ} (t0 : 0 < t) (t1 : t < 1)
    (h0 : (w l).1 = (w i).1 + t * ((w j).1 - (w i).1)) (h1 : (w l).2 = (w i).2 + t * ((w j).2 - (w i).2)) :
    ¬ SeesOpaque (cfg w) i j ∧ ¬ SeesOpaque (cfg w) j i := by
  constructor
  · intro h
    refine h l hi hj ⟨1 - t, t, by linarith, t0, by ring, P_ext ?_ ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cfg_zero, cfg_one, h0, h1] <;> ring
  · intro h
    refine h l hj hi ⟨t, 1 - t, t0, by linarith, by ring, P_ext ?_ ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cfg_zero, cfg_one, h0, h1] <;> ring

theorem Start.hidden : (¬ SeesOpaque (cfg w) 3 2 ∧ ¬ SeesOpaque (cfg w) 2 3) ∧
    ¬ SeesOpaque (cfg w) 4 3 ∧ ¬ SeesOpaque (cfg w) 3 4 := by
  obtain ⟨t, t0, t1, h0, h1⟩ := H.hid
  obtain ⟨u, u0, u1, g0, g1⟩ := H.hid'
  exact ⟨hides (w := w) (l := 5) (by decide) (by decide) t0 t1 (by rw [H.e2, H.e3]; exact h0)
      (by rw [H.e2, H.e3]; exact h1),
    hides (w := w) (l := 6) (by decide) (by decide) u0 u1 (by rw [H.e3, H.e4]; exact g0)
      (by rw [H.e3, H.e4]; exact g1)⟩

end Sights

/-! ## The views -/

section Views

/-- What the robot `i` sees if it sees the robots of `J`, in unit coordinates. -/
def vw (w : Fin 10 → ℝ × ℝ) (J : Finset (Fin 10)) (i : Fin 10) : View 5 :=
  ⟨w i, J.image fun j => (w j, tenCol j)⟩

/-- `J` is what the robot `i` sees; the ends are in it, and all colours. -/
structure Sees (w : Fin 10 → ℝ × ℝ) (J : Finset (Fin 10)) (i : Fin 10) : Prop where
  iff : ∀ j, (j ≠ i ∧ SeesOpaque (cfg w) i j) ↔ j ∈ J
  zero : 0 ∈ J
  one : 1 ∈ J
  col : J.image tenCol = Finset.univ

variable {w : Fin 10 → ℝ × ℝ} (H : Start w) {J : Finset (Fin 10)} {i : Fin 10}

theorem mem_vw {o : (ℝ × ℝ) × Fin 5} : o ∈ (vw w J i).seen ↔ ∃ j ∈ J, (w j, tenCol j) = o :=
  Finset.mem_image

theorem vw_eq (hJ : Sees w J i) :
    viewAt eL eR (flip 1 (cfg w i)) (localView tenCol 1 (cfg w) i) = vw w J i := by
  unfold Revised.viewAt vw
  congr 1
  · rw [unit_e]; simp
  · ext o
    simp only [localView, globalView, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, unit_e]
    constructor
    · rintro ⟨_, ⟨_, ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
      exact ⟨j, (hJ.iff j).1 hj, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨_, ⟨_, ⟨j, (hJ.iff j).2 hj, rfl⟩, rfl⟩, by simp⟩

include H

/-- **A robot of the semicircle with a legal view carries out `act2`.** -/
theorem dest_eq (hJ : Sees w J i) (hi : i = 2 ∨ i = 3) (hL : (vw w J i).Legit) {u : ℝ × ℝ}
    (hu : act2 (vw w J i) = .go u) :
    destOf revisedTwo tenCol 1 (cfg w) i = !₂[u.1, u.2] := by
  have hi5 : ¬ 5 ≤ i := by rcases hi with rfl | rfl <;> decide
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hi1 : i ≠ 1 := by rcases hi with rfl | rfl <;> decide
  set S := (localView tenCol 1 (cfg w) i).image Prod.fst with hS
  have mS : ∀ {q : P}, q ∈ S ↔ ∃ j ∈ J, cfg w j = q := by
    intro q
    rw [hS, mem_localPos]
    constructor
    · rintro ⟨j, h, h', e⟩; exact ⟨j, (hJ.iff j).1 ⟨h, h'⟩, by rwa [flip_id] at e⟩
    · rintro ⟨j, h, e⟩; exact ⟨j, ((hJ.iff j).2 h).1, ((hJ.iff j).2 h).2, by rwa [flip_id]⟩
  have c0 : cfg w 0 = eL := P_ext (by simp [H.e0, eL]) (by simp [H.e0, eL])
  have c1 : cfg w 1 = eR := P_ext (by simp [H.e1, eR]) (by simp [H.e1, eR])
  have L0 : eL 0 = -1 := by simp [eL]
  have L1 : eL 1 = 0 := by simp [eL]
  have R0 : eR 0 = 1 := by simp [eR]
  have R1 : eR 1 = 0 := by simp [eR]
  have hLS : eL ∈ S := mS.2 ⟨0, hJ.zero, c0⟩
  have hRS : eR ∈ S := mS.2 ⟨1, hJ.one, c1⟩
  have all : ∀ q ∈ S, q = eL ∨ q = eR ∨ (-1 < q 0 ∧ q 0 < 1 ∧ q 1 < 0 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1) := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := mS.1 hq
    by_cases h0 : j = 0
    · exact Or.inl (by rw [h0, c0])
    by_cases h1 : j = 1
    · exact Or.inr (Or.inl (by rw [h1, c1]))
    simp only [cfg_zero, cfg_one]
    exact Or.inr (Or.inr ⟨(H.wide h0 h1).1, (H.wide h0 h1).2, H.low h0 h1, H.disc j⟩)
  have eA : leftEnd S = eL := leftEnd_eq hLS fun q hq => by
    rcases all q hq with rfl | rfl | h
    · exact Or.inr ⟨rfl, le_rfl⟩
    · left; rw [L0, R0]; norm_num
    · left; rw [L0]; exact h.1
  have eB : rightEnd S = eR := rightEnd_eq hRS fun q hq => by
    rcases all q hq with rfl | rfl | h
    · left; rw [L0, R0]; norm_num
    · exact Or.inr ⟨rfl, le_rfl⟩
    · left; rw [R0]; exact h.2.1
  obtain ⟨z0, z1⟩ := H.wide hi0 hi1
  have z2 := H.low hi0 hi1
  have hT : ¬ (LeftTerm (cfg w i) S ∨ RightTerm (cfg w i) S) := by
    rintro (h | h)
    · rcases h _ hLS with h | ⟨h, -⟩ <;> rw [L0, cfg_zero] at h <;> linarith
    · rcases h _ hRS with h | ⟨h, -⟩ <;> rw [R0, cfg_zero] at h <;> linarith
  have hv := vw_eq (w := w) hJ
  rw [flip_id] at hv
  have hC : OnCirc eL eR (cfg w i) := by
    unfold OnCirc
    rw [midX_e, radius_e, L1, cfg_zero, cfg_one]
    linarith [H.circ hi5]
  have hA : ∀ q, ¬ Above eL eR S q := by
    rintro q ⟨hq, h1, h2, h3⟩
    rcases all q hq with h | h | h
    · exact h1 h
    · exact h2 h
    · rw [L1] at h3; linarith [h.2.2.1]
  have hD : ∀ q, Loose eL eR S q → InDisc eL eR q := by
    rintro q ⟨hq, h1, h2, -⟩
    rcases all q hq with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · unfold InDisc; rw [midX_e, radius_e, L1]; linarith [h.2.2.2]
  show flip 1 (rule2 (flip 1 (cfg w i)) (localView tenCol 1 (cfg w) i)) = _
  rw [flip_id, flip_id]
  unfold rule2
  simp only
  rw [← hS, ite_eq_right hT, eA, eB]
  unfold midRule
  rw [ite_eq_right (not_not.2 ⟨by rw [L1, R1], by rw [L0, R0]; norm_num⟩),
    ite_eq_right (by rw [L1, cfg_one]; exact z2.ne), ite_eq_right (by rw [L1, cfg_one]; exact not_lt.2 z2.le),
    ite_eq_left hC]
  unfold circleRule
  rw [hv, ite_eq_left ⟨hA, Or.inr ⟨⟨hA, hD⟩, hL⟩⟩, hu]
  refine P_ext ?_ ?_ <;> simp [perform2, Program.perform, midX_e, radius_e, L1]

/-! ### Numbers of the view -/

theorem vw_n : (vw w J i).n = J.card + 1 := by
  unfold View.n vw
  rw [Finset.card_image_of_injective _ fun a b h => H.inj (congrArg Prod.fst h)]

omit H in
theorem vw_cols (hJ : Sees w J i) : (vw w J i).seen.image Prod.snd = Finset.univ := by
  rw [← hJ.col]; unfold vw; rw [Finset.image_image]; rfl

omit H in
theorem vw_k (hJ : Sees w J i) : (vw w J i).k = 5 := by
  unfold View.k; rw [vw_cols hJ]; rfl

theorem end_col (hJ : Sees w J i) (c : Fin 5) : (endL, c) ∈ (vw w J i).seen ↔ c = 4 := by
  rw [mem_vw]
  constructor
  · rintro ⟨j, -, h⟩
    have h0 : w j = w 0 := by rw [H.e0]; exact congrArg Prod.fst h
    rw [H.inj h0] at h
    exact (congrArg Prod.snd h).symm
  · rintro rfl; exact ⟨0, hJ.zero, by rw [H.e0]; rfl⟩

theorem vw_rank (hJ : Sees w J i) (c : Fin 5) : (vw w J i).rank c = c + 1 := by
  unfold View.rank
  simp only [end_col H hJ, vw_cols hJ, vw_k hJ]
  revert c; decide

theorem vw_same (hJ : Sees w J i) : (vw w J i).SameEnds :=
  ⟨4, mem_vw.2 ⟨0, hJ.zero, by rw [H.e0]; rfl⟩, mem_vw.2 ⟨1, hJ.one, by rw [H.e1]; rfl⟩⟩

theorem vw_others {o : (ℝ × ℝ) × Fin 5} :
    o ∈ (vw w J i).others ↔ ∃ j ∈ J, (j ≠ 0 ∧ j ≠ 1) ∧ (w j, tenCol j) = o := by
  unfold View.others
  rw [Finset.mem_filter, mem_vw]
  have e0 : endL = w 0 := H.e0.symm
  have e1 : endR = w 1 := H.e1.symm
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h0, h1⟩
    exact ⟨j, hj, ⟨fun h => h0 (by rw [h, e0]), fun h => h1 (by rw [h, e1])⟩, rfl⟩
  · rintro ⟨j, hj, ⟨h0, h1⟩, rfl⟩
    exact ⟨⟨j, hj, rfl⟩, fun h => h0 (H.inj (h.trans e0)), fun h => h1 (H.inj (h.trans e1))⟩

theorem onC_iff (j : Fin 10) : OnC (w j) ↔ ¬ 5 ≤ j :=
  ⟨fun h h5 => (H.inside h5).ne h, fun h => H.circ h⟩

omit H in
/-- Angles with rational multiples of `π` in the first quadrant are read from the height. -/
theorem sin_rat {r r' : ℚ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) (h0' : 0 ≤ r') (h1' : r' ≤ 1 / 2)
    (h : Real.sin (Real.pi * r) = Real.sin (Real.pi * r')) : r = r' := by
  have hp := Real.pi_pos
  have a0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
  have a0' : (0 : ℝ) ≤ r' := by exact_mod_cast h0'
  have a1 : (r : ℝ) ≤ 1 / 2 := by
    have : ((r : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1
    push_cast at this; exact this
  have a1' : (r' : ℝ) ≤ 1 / 2 := by
    have : ((r' : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast h1'
    push_cast at this; exact this
  have := InnerPoint.sin_inj (by positivity) (by nlinarith) (by positivity) (by nlinarith) h
  exact_mod_cast mul_left_cancel₀ hp.ne' this

omit H in
/-- **The special places** are places of `Lo`, at these heights. -/
theorem special_at (D : View 5) {q : ℝ × ℝ} (hq : q ∈ D.special) : q ∈ Lo ∧
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 / 2 ∧ q.2 = -Real.sin (Real.pi * r) ∧
      ((∃ a : ℕ, r = a / (2 * D.I)) ∨ ∃ g : ℕ, g < 7 ∧ r = 1 / 2 - (g + 1) / (2 * D.I * (D.G + 1))) := by
  have hI := StageGrid.I_pos (D := D) (by norm_num : 0 < 5)
  have hIq : (0 : ℚ) < D.I := by exact_mod_cast hI
  have hI1 : (1 : ℚ) ≤ D.I := by exact_mod_cast hI
  have at' : ∀ {s : ℝ} (_ : s = 1 ∨ s = -1) (r : ℚ), 0 ≤ r → r ≤ 1 / 2 →
      polar s (Real.pi * r) 1 ∈ Lo ∧ (polar s (Real.pi * r) 1).2 = -Real.sin (Real.pi * r) := fun hs r h0 h1 =>
    ⟨polar_lo hs r h0 (h1.trans (by norm_num)), by simp [polar]⟩
  have gr : ∀ {s : ℝ} (_ : s = 1 ∨ s = -1) (a : ℕ), a ≤ D.I → q = D.grid s a → q ∈ Lo ∧
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 / 2 ∧ q.2 = -Real.sin (Real.pi * r) ∧
      ((∃ a : ℕ, r = a / (2 * D.I)) ∨ ∃ g : ℕ, g < 7 ∧ r = 1 / 2 - (g + 1) / (2 * D.I * (D.G + 1))) := by
    intro s hs a ha h
    have haq : (a : ℚ) ≤ D.I := by exact_mod_cast ha
    have e : D.grid s a = polar s (Real.pi * ((a / (2 * D.I) : ℚ) : ℝ)) 1 := by
      unfold View.grid View.alpha; congr 1; push_cast; ring
    have b0 : (0 : ℚ) ≤ a / (2 * D.I) := by positivity
    have b1 : (a : ℚ) / (2 * D.I) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [h, e]
    exact ⟨(at' hs _ b0 b1).1, _, b0, b1, (at' hs _ b0 b1).2, Or.inl ⟨a, rfl⟩⟩
  have cd : ∀ {s : ℝ} (_ : s = 1 ∨ s = -1) (g : ℕ), g < 7 → q = D.codePt s g → q ∈ Lo ∧
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 / 2 ∧ q.2 = -Real.sin (Real.pi * r) ∧
      ((∃ a : ℕ, r = a / (2 * D.I)) ∨ ∃ g : ℕ, g < 7 ∧ r = 1 / 2 - (g + 1) / (2 * D.I * (D.G + 1))) := by
    intro s hs g hg h
    have hG : g + 1 ≤ D.G + 1 := by unfold View.G; omega
    have hGq : (g : ℚ) + 1 ≤ D.G + 1 := by exact_mod_cast hG
    have hG0 : (0 : ℚ) < (D.G : ℚ) + 1 := by positivity
    have e : D.codePt s g = polar s (Real.pi * ((1 / 2 - (g + 1) / (2 * D.I * (D.G + 1)) : ℚ) : ℝ)) 1 := by
      have : (D.I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
      have : (D.G : ℝ) + 1 ≠ 0 := by positivity
      unfold View.codePt View.alpha; congr 1; push_cast; field_simp
    have b1 : (0 : ℚ) ≤ (g + 1) / (2 * D.I * (D.G + 1)) := by positivity
    have b0 : ((g : ℚ) + 1) / (2 * D.I * (D.G + 1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [h, e]
    exact ⟨(at' hs _ (by linarith) (by linarith)).1, _, by linarith, by linarith,
      (at' hs _ (by linarith) (by linarith)).2, Or.inr ⟨g, hg, rfl⟩⟩
  unfold View.special at hq
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range] at hq
  rcases hq with ((h | h) | ⟨a, ⟨ha, -⟩, h⟩ | ⟨a, ⟨ha, -⟩, h⟩) | ⟨g, hg, h⟩ | ⟨g, hg, h⟩
  · exact gr (Or.inr rfl) 0 hI.le (by rw [h]; simp [View.grid, polar, endL])
  · exact gr (Or.inl rfl) 0 hI.le (by rw [h]; simp [View.grid, polar, endR])
  · exact gr (Or.inl rfl) a ha.le h.symm
  · exact gr (Or.inr rfl) a ha.le h.symm
  · exact cd (Or.inl rfl) g (by omega) h.symm
  · exact cd (Or.inr rfl) g (by omega) h.symm

/-- The robots in sight, the observer and the special places. -/
theorem places_pl {q : ℝ × ℝ}
    (hq : q ∈ insert (vw w J i).me ((vw w J i).seen.image Prod.fst) ∪ (vw w J i).special) : q ∈ Pl w := by
  rcases Finset.mem_union.1 hq with hq | hq
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · exact H.pl i
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, -, rfl⟩ := mem_vw.1 ho
      exact H.pl j
  · exact Or.inl (special_at _ hq).1

/-- **The blockers are in general position in a view that does not show both robots that they hide.** -/
theorem vw_generalPos (h : ∀ q ∈ insert (vw w J i).me ((vw w J i).seen.image Prod.fst) ∪ (vw w J i).special,
      ∀ r ∈ insert (vw w J i).me ((vw w J i).seen.image Prod.fst) ∪ (vw w J i).special,
        (q = pJ ∨ r = pJ) → (q = pI ∨ q = pO ∨ r = pI ∨ r = pO) → False) : (vw w J i).GeneralPos := by
  intro z hz hC q hq hqz
  obtain ⟨l, rfl⟩ : ∃ l, z = w l := by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨i, rfl⟩
    · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨j, -, rfl⟩ := mem_vw.1 ho
      exact ⟨j, rfl⟩
  have hl : 5 ≤ l := by by_contra h5; exact hC (H.circ h5)
  refine ⟨(H.colm l hl q (places_pl H hq) hqz).symm, fun r hr hrz hqr hc => ?_⟩
  obtain ⟨a1, a2⟩ := H.tri l hl q (places_pl H hq) r (places_pl H hr) hqz.symm hrz.symm hqr hc
  exact h q hq r hr a1 a2

/-- **The destination on the first semicircle inside** is the same place for every number of robots. -/
theorem vw_innerPt (hJ : Sees w J i) : (vw w J i).innerPt 1 1 = pT 1 := by
  have hn : (0 : ℝ) < (vw w J i).n := by exact_mod_cast Nat.succ_pos _
  have e : (vw w J i).cand 1 1 0 = pT 1 := by
    unfold View.cand pT
    rw [vw_k hJ]
    unfold View.alpha View.I
    congr 1
    · push_cast; field_simp; norm_num
    · norm_num
  have hg : (vw w J i).GoodPt ((vw w J i).cand 1 1 0) := by
    rw [e]
    have sub : ∀ q ∈ (vw w J i).special ∪ (vw w J i).others.image Prod.fst, q ∈ Pl w := by
      intro q hq
      rcases Finset.mem_union.1 hq with hq | hq
      · exact Or.inl (special_at _ hq).1
      · obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨j, -, -, rfl⟩ := (vw_others H).1 ho
        exact H.pl j
    intro z hz
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ z = pT s := by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨1, Or.inl rfl, rfl⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [Finset.mem_singleton.1 hz]; simp [pT, polar]
    exact ⟨fun q hq => ⟨((H.dest s hs q (sub q hq)).2.1).symm, ((H.dest s hs q (sub q hq)).1).symm⟩,
      fun q hq r hr => (H.dest s hs q (sub q hq)).2.2 r (sub r hr)⟩
  have hex : ∃ t, (vw w J i).GoodPt ((vw w J i).cand 1 1 t) := ⟨0, hg⟩
  unfold View.innerPt
  rw [dite_eq_left hex, (Nat.find_eq_zero hex).2 hg, e]

/-- A robot inside is on the semicircle of its colour. -/
theorem vw_settled (hJ : Sees w J i) {j : Fin 10} (hj : 5 ≤ j) :
    (vw w J i).Settled (w j, tenCol j) := by
  unfold View.Settled
  rw [vw_rank H hJ, vw_k hJ]
  refine ⟨by have := tenCol_le j hj; simp only; omega, ?_⟩
  rw [H.nrm j hj]; push_cast; rfl

/-- No robot is on a heir place. -/
theorem vw_heir {r : Fin 10 → ℚ} (h : ∀ j, (j = i ∨ j ∈ J) → j ≠ 0 → j ≠ 1 → ¬ 5 ≤ j →
      (0 ≤ r j ∧ r j ≤ 1 / 2) ∧ (w j).2 = -Real.sin (Real.pi * r j) ∧ r j ≠ 1 / (4 * (vw w J i).I))
    (hi : i ≠ 0 ∧ i ≠ 1) : ¬ HeirIn (vw w J i) := by
  have hI := StageGrid.I_pos (D := vw w J i) (by norm_num : 0 < 5)
  have hI1 : (1 : ℚ) ≤ (vw w J i).I := by exact_mod_cast hI
  have key : ∀ j, (j = i ∨ j ∈ J) → j ≠ 0 → j ≠ 1 → ∀ s : ℝ, (s = 1 ∨ s = -1) →
      w j ≠ heirPt (vw w J i) s := by
    intro j hj h0 h1 s hs e
    have hC : OnC (w j) := by
      rw [e]; have := InnerPoint.polar_sq hs ((vw w J i).alpha / 2) 1; rw [one_pow] at this; exact this
    obtain ⟨⟨a0, a1⟩, a2, a3⟩ := h j hj h0 h1 ((onC_iff H j).1 hC)
    refine a3 (sin_rat a0 a1 (by positivity) ?_ ?_)
    · rw [div_le_iff₀ (by positivity)]; linarith
    · have e2 := congrArg Prod.snd e
      rw [a2] at e2
      have e3 : (heirPt (vw w J i) s).2 = -Real.sin (Real.pi * ((1 / (4 * (vw w J i).I) : ℚ) : ℝ)) := by
        have : ((vw w J i).I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
        have e4 : (vw w J i).alpha / 2 = Real.pi * ((1 / (4 * (vw w J i).I) : ℚ) : ℝ) := by
          unfold View.alpha; push_cast; field_simp; norm_num
        unfold heirPt polar; rw [e4]; simp
      rw [e3] at e2; exact neg_inj.1 e2
  rintro ⟨s, hs, h | ⟨o, ho, h⟩⟩
  · exact key i (Or.inl rfl) hi.1 hi.2 s hs h
  · obtain ⟨j, hj, ⟨h0, h1⟩, rfl⟩ := (vw_others H).1 ho
    exact key j (Or.inr hj) h0 h1 s hs h

end Views
/-! ## The leader, robot `2` -/

section Leader

variable {w : Fin 10 → ℝ × ℝ} (H : Start w)
include H

/-- What robot `2` sees: all but robot `3`. -/
def seenTwo : Finset (Fin 10) := {0, 1, 4, 5, 6, 7, 8, 9}

theorem sees_two : Sees w seenTwo 2 := by
  refine ⟨fun j => ⟨fun h => ?_, fun h => ?_⟩, by decide, by decide, by decide⟩
  · have h3 : j ≠ 3 := fun e => H.hidden.1.2 (e ▸ h.2)
    have h2 := h.1
    clear h
    revert j; decide
  · have h2 : j ≠ 2 ∧ j ≠ 3 := by revert j; decide
    exact ⟨h2.1, H.sees h2.1.symm (by rintro ⟨h | h, -⟩; exacts [absurd h (by decide), h2.2 h])⟩

local notation "D₂" => vw w seenTwo 2

theorem two_I : (D₂).I = 90 := by unfold View.I; rw [vw_n H]; rfl
theorem two_n : (D₂).n = 9 := by rw [vw_n H]; rfl
theorem two_G : (D₂).G = 8377 := by unfold View.G View.M; rw [two_I H]
theorem two_alpha : (D₂).alpha = Real.pi / 180 := by unfold View.alpha; rw [two_I H]; push_cast; ring

theorem two_me : (D₂).me = (D₂).codePt 1 1 := by
  show w 2 = _
  rw [H.e2]; unfold pI View.codePt
  rw [two_alpha H, two_G H]; congr 1; push_cast; ring

theorem two_code : (D₂).code (D₂).me = 1 := by
  rw [two_me H]; exact StageGrid.code_codePt (by norm_num) (Or.inl rfl) (by rw [two_G H]; norm_num)
theorem two_arc : (D₂).Arc (D₂).me := by
  rw [two_me H]; exact StageGrid.arc_codePt (by norm_num) (Or.inl rfl) (by rw [two_G H]; norm_num)
theorem two_side : side (D₂).me = 1 := by
  rw [two_me H]; exact StageGrid.side_codePt (by norm_num) (Or.inl rfl) (by rw [two_G H]; norm_num)

theorem two_idx : (D₂).idx (w 4) = 46 := by
  refine StageGrid.idx_eq (by norm_num) (by rw [two_I H]; norm_num) ?_
  rw [H.e4, two_alpha H]
  show -(1 * Real.sin _) = _
  rw [one_mul]; congr 2; push_cast; ring

theorem two_others {o : (ℝ × ℝ) × Fin 5} (ho : o ∈ (D₂).others) :
    o = (w 4, 2) ∨ ∃ j, 5 ≤ j ∧ (w j, tenCol j) = o := by
  obtain ⟨j, hj, h01, rfl⟩ := (vw_others H).1 ho
  have : j = 4 ∨ 5 ≤ j := by clear ho; revert j; decide
  rcases this with rfl | h
  · exact Or.inl rfl
  · exact Or.inr ⟨j, h, rfl⟩

theorem two_arcs : (D₂).arcs = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun o ho h => ?_
  rcases two_others H ho with rfl | ⟨j, hj, rfl⟩
  · exact (StageGrid.code_of_idx (by rw [two_idx H]; norm_num)).1 h
  · exact (onC_iff H j).1 h.1 hj

theorem two_onW {o : (ℝ × ℝ) × Fin 5} : o ∈ (D₂).onW ↔ o = (w 4, 2) := by
  constructor
  · intro ho
    obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
    rcases two_others H (Finset.mem_filter.1 ho).1 with h | ⟨j, hj, rfl⟩
    · exact h
    · exact absurd hj ((onC_iff H j).1 hC)
  · rintro rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨(vw_others H).2 ⟨4, by decide, by decide, rfl⟩, ?_⟩, ?_⟩
    · exact (StageGrid.code_of_idx (by rw [two_idx H]; norm_num)).1
    · exact (onC_iff H 4).2 (by decide)

theorem two_inner {o : (ℝ × ℝ) × Fin 5} (ho : o ∈ (D₂).inner) : (D₂).Settled o := by
  obtain ⟨ho, hC⟩ := Finset.mem_filter.1 ho
  rcases two_others H (Finset.mem_filter.1 ho).1 with rfl | ⟨j, hj, rfl⟩
  · exact absurd ((onC_iff H 4).2 (by decide)) hC
  · exact vw_settled H (sees_two H) hj

theorem two_mark : (D₂).mark 46 = 1 := by
  unfold View.mark View.off; rw [two_I H, two_n H, vw_k (sees_two H)]; rfl

theorem two_gridOK : (D₂).GridOK := by
  refine ⟨Or.inl ⟨two_arc H, Or.inl (two_arcs H)⟩, fun o ho => ?_, fun _ h => absurd (two_arc H) h⟩
  rw [(two_onW H).1 ho, two_idx H]; norm_num

theorem two_othersOK : (D₂).OthersOK := by
  refine ⟨two_gridOK H, vw_same H (sees_two H), fun o ho => ?_, fun o ho => two_inner H ho⟩
  rw [(two_onW H).1 ho]
  unfold View.Sorted View.Slot
  rw [two_idx H, two_mark H, vw_rank H (sees_two H)]
  exact ⟨Or.inr one_pos, by unfold View.sect; rw [two_n H]; rfl⟩

theorem two_three_not : ∀ q ∈ insert (D₂).me ((D₂).seen.image Prod.fst) ∪ (D₂).special, q ≠ pJ := by
  rintro q hq rfl
  rcases Finset.mem_union.1 hq with hq | hq
  · rw [← H.e3] at hq
    rcases Finset.mem_insert.1 hq with h | hq
    · exact absurd (H.inj (h : w 3 = w 2)) (by decide)
    · obtain ⟨o, ho, h⟩ := Finset.mem_image.1 hq
      obtain ⟨j, hj, rfl⟩ := mem_vw.1 ho
      rw [H.inj h] at hj; exact absurd hj (by decide)
  · obtain ⟨-, r, h0, h1, h2, h3⟩ := special_at _ hq
    have h4 : pJ.2 = -Real.sin (Real.pi * ((9 / 160 : ℚ) : ℝ)) := by
      show -(1 * Real.sin _) = _; rw [one_mul]
    have h5 : (9 / 160 : ℚ) = r :=
      sin_rat (by norm_num) (by norm_num) h0 h1 (neg_inj.1 (h4.symm.trans h2))
    rw [two_I H, two_G H] at h3
    rcases h3 with ⟨a, h3⟩ | ⟨g, hg, h3⟩
    · rw [h3] at h5; push_cast at h5
      have h6 : (8 * a : ℚ) = 81 := by linarith
      have : 8 * a = 81 := by exact_mod_cast h6
      omega
    · rw [h3] at h5; push_cast at h5
      have : (g : ℚ) < 7 := by exact_mod_cast hg
      linarith

theorem two_full : (D₂).Full :=
  ⟨two_othersOK H, Or.inl (two_arc H), vw_generalPos H fun q hq r hr h _ =>
    h.elim (two_three_not H q hq) (two_three_not H r hr)⟩

theorem two_onW_ne : (D₂).onW.Nonempty := ⟨_, (two_onW H).2 rfl⟩

theorem two_legit : (D₂).Legit := by
  refine ⟨two_full H, ?_⟩
  rw [ite_eq_left (Or.inl (two_arc H)), two_arcs H]
  exact ⟨fun o ho => absurd ho (Finset.notMem_empty o), Or.inr (Or.inr (Or.inl (two_onW_ne H)))⟩

theorem two_not_heir : ¬ HeirIn (D₂) := by
  refine vw_heir H (r := fun j => if j = 2 then 1 / 2 - 1 / 754020 else 46 / 180) (fun j hj h0 h1 h5 => ?_)
    (by decide)
  have : j = 2 ∨ j = 4 := by
    rcases hj with rfl | hj
    · exact Or.inl rfl
    · revert j; decide
  rw [two_I H]
  rcases this with rfl | rfl
  · rw [ite_eq_left rfl]
    refine ⟨by norm_num, ?_, by norm_num⟩
    rw [H.e2]; show -(1 * Real.sin _) = _; rw [one_mul]
  · rw [ite_eq_right (by decide)]
    refine ⟨by norm_num, ?_, by norm_num⟩
    rw [H.e4]; show -(1 * Real.sin _) = _; rw [one_mul]

theorem two_act : act2 (D₂) = .go (pT 1) := by
  have hin : (D₂).inner ≠ ∅ := by
    refine Finset.nonempty_iff_ne_empty.1 ⟨(w 5, tenCol 5), Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨(vw_others H).2 ⟨5, by decide, by decide, rfl⟩, fun h => ?_⟩, fun h => ?_⟩⟩
    · exact (onC_iff H 5).1 h.1 (by decide)
    · exact (onC_iff H 5).1 h (by decide)
  have hM : (D₂).Mark 1 := by
    refine ⟨fun o ho o' ho' => ?_, (w 4, 2), (two_onW H).2 rfl, fun o ho => ?_, one_pos, ?_⟩
    · rw [(two_onW H).1 (Finset.mem_filter.1 ho).1, (two_onW H).1 ho']
    · rw [(two_onW H).1 ho]
    · rw [two_idx H, two_mark H]
  have hex : ∃ v, (D₂).Mark v := ⟨1, hM⟩
  have hf : Nat.find hex = 1 := by
    refine (Nat.find_eq_iff hex).2 ⟨hM, fun v hv => ?_⟩
    rintro ⟨-, o, -, -, h, -⟩; omega
  have hk := vw_k (sees_two H)
  have hna : ¬ ((D₂).arcs.Nonempty ∧ ¬ (D₂).SameEnds) := fun h => h.2 (vw_same H (sees_two H))
  have hna' : ¬ (D₂).arcs.Nonempty := by rw [two_arcs H]; exact Finset.not_nonempty_empty
  have hOK : (D₂).OthersOK ∧ ((D₂).inner = ∅ ∨ ((D₂).Full ∧ (D₂).Told)) :=
    ⟨two_othersOK H, Or.inr ⟨two_full H, Or.inr (Or.inr (Or.inl (two_onW_ne H)))⟩⟩
  have hQ : (D₂).onW.Nonempty ∧ (D₂).Quiet ((D₂).code (D₂).me) :=
    ⟨two_onW_ne H, by rw [two_code H]; exact ⟨le_rfl, by norm_num⟩⟩
  unfold act2
  rw [ite_eq_right (by rw [hk]; norm_num), ite_eq_right (two_not_heir H),
    ite_eq_right (not_not.2 (two_gridOK H)), ite_eq_left (two_arc H)]
  unfold lead2
  rw [ite_eq_right (fun h => hin h.2.1), ite_eq_left (Or.inr (Or.inl hOK))]
  unfold View.lead
  rw [ite_eq_right hna, ite_eq_left hOK, ite_eq_right hna']
  unfold View.leadOne
  rw [ite_eq_left hQ, dite_eq_left hex, hf, ite_eq_left (by rw [hk]; norm_num), two_side H,
    vw_innerPt H (sees_two H)]

/-- **The leader goes to the common destination.** -/
theorem two_dest : destOf revisedTwo tenCol 1 (cfg w) 2 = !₂[(pT 1).1, (pT 1).2] :=
  dest_eq H (sees_two H) (Or.inl rfl) (two_legit H) (two_act H)

end Leader
/-! ## The robot of the first sector, robot `3` -/

section Follower

variable {w : Fin 10 → ℝ × ℝ} (H : Start w)
include H

/-- What robot `3` sees: all but the robots `2` and `4`. -/
def seenThree : Finset (Fin 10) := {0, 1, 5, 6, 7, 8, 9}

theorem sees_three : Sees w seenThree 3 := by
  refine ⟨fun j => ⟨fun h => ?_, fun h => ?_⟩, by decide, by decide, by decide⟩
  · have h2 : j ≠ 2 := fun e => H.hidden.1.1 (e ▸ h.2)
    have h4 : j ≠ 4 := fun e => H.hidden.2.2 (e ▸ h.2)
    have h3 := h.1
    clear h
    revert j; decide
  · have h2 : j ≠ 3 ∧ j ≠ 2 ∧ j ≠ 4 := by revert j; decide
    refine ⟨h2.1, H.sees h2.1.symm ?_⟩
    rintro ⟨-, h | h | h | h⟩
    exacts [absurd h (by decide), absurd h (by decide), h2.2.1 h, h2.2.2 h]

local notation "D₃" => vw w seenThree 3

theorem three_I : (D₃).I = 80 := by unfold View.I; rw [vw_n H]; rfl
theorem three_n : (D₃).n = 8 := by rw [vw_n H]; rfl
theorem three_G : (D₃).G = 6647 := by unfold View.G View.M; rw [three_I H]
theorem three_alpha : (D₃).alpha = Real.pi / 160 := by unfold View.alpha; rw [three_I H]; push_cast; ring

theorem three_idx : (D₃).idx (D₃).me = 9 := by
  refine StageGrid.idx_eq (by norm_num) (by rw [three_I H]; norm_num) ?_
  show (w 3).2 = _
  rw [H.e3, three_alpha H]
  show -(1 * Real.sin _) = _
  rw [one_mul]; congr 2; push_cast; ring

theorem three_mark : (D₃).mark 9 = 1 := by
  unfold View.mark View.off; rw [three_I H, three_n H, vw_k (sees_three H)]; rfl
theorem three_sect : (D₃).sect 9 = 1 := by unfold View.sect; rw [three_n H]

theorem three_onC : OnC (D₃).me := (onC_iff H 3).2 (by decide)
theorem three_arc : ¬ (D₃).Arc (D₃).me :=
  (StageGrid.code_of_idx (by rw [three_idx H]; norm_num)).1

theorem three_others {o : (ℝ × ℝ) × Fin 5} (ho : o ∈ (D₃).others) :
    ∃ j, 5 ≤ j ∧ (w j, tenCol j) = o := by
  obtain ⟨j, hj, h01, rfl⟩ := (vw_others H).1 ho
  exact ⟨j, by clear ho; revert j; decide, rfl⟩

theorem three_arcs : (D₃).arcs = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun o ho h => ?_
  obtain ⟨j, hj, rfl⟩ := three_others H ho
  exact (onC_iff H j).1 h.1 hj

theorem three_onW : (D₃).onW = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun o ho h => ?_
  obtain ⟨j, hj, rfl⟩ := three_others H (Finset.mem_filter.1 ho).1
  exact (onC_iff H j).1 h hj

theorem three_U : (D₃).U = ∅ := by unfold View.U; rw [three_onW H]; rfl

theorem three_gridOK : (D₃).GridOK := by
  refine ⟨Or.inr ⟨three_arc H, Or.inl (by rw [three_arcs H]; simp)⟩, ?_, fun _ _ => by
    rw [three_idx H]; norm_num⟩
  rw [three_onW H]; exact fun o ho => absurd ho (Finset.notMem_empty o)

theorem three_not {j : Fin 10} (hj : j = 2 ∨ j = 4) :
    ∀ q ∈ insert (D₃).me ((D₃).seen.image Prod.fst) ∪ (D₃).special, q ≠ w j := by
  rintro q hq rfl
  rcases Finset.mem_union.1 hq with hq | hq
  · rcases Finset.mem_insert.1 hq with h | hq
    · have := H.inj (h : w j = w 3)
      rcases hj with rfl | rfl <;> exact absurd this (by decide)
    · obtain ⟨o, ho, h⟩ := Finset.mem_image.1 hq
      obtain ⟨l, hl, rfl⟩ := mem_vw.1 ho
      rw [H.inj h] at hl
      rcases hj with rfl | rfl <;> exact absurd hl (by decide)
  · obtain ⟨-, r, h0, h1, h2, h3⟩ := special_at _ hq
    rw [three_I H, three_G H] at h3
    rcases hj with rfl | rfl
    · rw [H.e2] at h2
      have h4 : pI.2 = -Real.sin (Real.pi * ((1 / 2 - 1 / 754020 : ℚ) : ℝ)) := by
        show -(1 * Real.sin _) = _; rw [one_mul]
      have h5 : (1 / 2 - 1 / 754020 : ℚ) = r :=
        sin_rat (by norm_num) (by norm_num) h0 h1 (neg_inj.1 (h4.symm.trans h2))
      rcases h3 with ⟨a, h3⟩ | ⟨g, hg, h3⟩
      · rw [h3] at h5; push_cast at h5
        have h6 : (754020 * a : ℚ) = 60321440 := by linarith
        have : 754020 * a = 60321440 := by exact_mod_cast h6
        omega
      · rw [h3] at h5; push_cast at h5
        have h6 : (754020 * (g + 1) : ℚ) = 1063680 := by linarith
        have : 754020 * (g + 1) = 1063680 := by exact_mod_cast h6
        omega
    · rw [H.e4] at h2
      have h4 : pO.2 = -Real.sin (Real.pi * ((46 / 180 : ℚ) : ℝ)) := by
        show -(1 * Real.sin _) = _; rw [one_mul]
      have h5 : (46 / 180 : ℚ) = r :=
        sin_rat (by norm_num) (by norm_num) h0 h1 (neg_inj.1 (h4.symm.trans h2))
      rcases h3 with ⟨a, h3⟩ | ⟨g, hg, h3⟩
      · rw [h3] at h5; push_cast at h5
        have h6 : (9 * a : ℚ) = 368 := by linarith
        have : 9 * a = 368 := by exact_mod_cast h6
        omega
      · rw [h3] at h5; push_cast at h5
        have : (g : ℚ) < 7 := by exact_mod_cast hg
        linarith

theorem three_generalPos : (D₃).GeneralPos := by
  refine vw_generalPos H fun q hq r hr _ h => ?_
  rw [← H.e2, ← H.e4] at h
  rcases h with h | h | h | h
  · exact three_not H (Or.inl rfl) q hq h
  · exact three_not H (Or.inr rfl) q hq h
  · exact three_not H (Or.inl rfl) r hr h
  · exact three_not H (Or.inr rfl) r hr h

theorem three_meU : (D₃).MeU :=
  ⟨⟨three_onC H, three_arc H⟩, by rw [three_idx H, three_sect H, vw_k (sees_three H)]; norm_num⟩

theorem three_legit : (D₃).Legit := by
  refine ⟨⟨⟨three_gridOK H, vw_same H (sees_three H), ?_, fun o ho => ?_⟩, ?_, three_generalPos H⟩, ?_⟩
  · rw [three_onW H]; exact fun o ho => absurd ho (Finset.notMem_empty o)
  · obtain ⟨j, hj, rfl⟩ := three_others H (Finset.mem_filter.1 (Finset.mem_filter.1 ho).1).1
    exact vw_settled H (sees_three H) hj
  · exact Or.inr (Or.inl ⟨three_onC H, Or.inr (by rw [three_idx H, three_mark H]; norm_num)⟩)
  · rw [ite_eq_right (by rw [three_arcs H]; exact fun h => h.elim (three_arc H) Finset.not_nonempty_empty)]
    exact Or.inr (Or.inl ⟨three_meU H, by rw [three_idx H, three_mark H]; norm_num⟩)

theorem three_not_heir : ¬ HeirIn (D₃) := by
  refine vw_heir H (r := fun _ => 9 / 160) (fun j hj h0 h1 h5 => ?_) (by decide)
  obtain rfl : j = 3 := by
    rcases hj with rfl | hj
    · rfl
    · revert j; decide
  rw [three_I H]
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [H.e3]; show -(1 * Real.sin _) = _; rw [one_mul]

theorem three_act : act2 (D₃) = .go (pT 1) := by
  have hs : side (D₃).me = 1 := by
    have : 0 < (D₃).me.1 := by
      show 0 < (w 3).1
      rw [H.e3]; linarith [pJ_bounds.1]
    unfold side; rw [ite_eq_left this]
  have hU : ¬ ∃ o ∈ (D₃).U, (D₃).mark ((D₃).idx o.1) = 0 := by
    rw [three_U H]; rintro ⟨o, ho, -⟩; exact absurd ho (Finset.notMem_empty o)
  have hU' : ¬ ∃ o ∈ (D₃).U, (D₃).me.2 < o.1.2 := by
    rw [three_U H]; rintro ⟨o, ho, -⟩; exact absurd ho (Finset.notMem_empty o)
  unfold act2
  rw [ite_eq_right (by rw [vw_k (sees_three H)]; norm_num), ite_eq_right (three_not_heir H),
    ite_eq_right (not_not.2 (three_gridOK H)), ite_eq_right (three_arc H),
    ite_eq_right (by rw [three_arcs H]; exact Finset.not_nonempty_empty)]
  unfold unled2
  rw [ite_eq_left (three_legit H)]
  unfold View.unled
  rw [ite_eq_left (three_legit H), ite_eq_right (not_not.2 (three_meU H)),
    ite_eq_right (by rw [three_idx H, three_mark H]; norm_num), ite_eq_right hU]
  unfold View.goIn
  rw [ite_eq_right hU', three_idx H, three_sect H, hs, vw_innerPt H (sees_three H)]

/-- **The robot of the first sector goes to the common destination.** -/
theorem three_dest : destOf revisedTwo tenCol 1 (cfg w) 3 = !₂[(pT 1).1, (pT 1).2] :=
  dest_eq H (sees_three H) (Or.inr rfl) (three_legit H) (three_act H)

end Follower

/-! ## The refutation -/

section Refutation

variable {w : Fin 10 → ℝ × ℝ}

theorem cfg_injective (H : Start w) : Function.Injective (cfg w) := fun i j h =>
  H.inj (Prod.ext (by rw [← cfg_zero, ← cfg_zero, h]) (by rw [← cfg_one, ← cfg_one, h]))

/-- **The round of the collision**: only robots `2` and `3` are active, and they go to one point. -/
theorem collision (H : Start w) :
    revStep2 10 5 tenCol {2, 3} (fun _ => 1) (cfg w) 2 =
      revStep2 10 5 tenCol {2, 3} (fun _ => 1) (cfg w) 3 := by
  show stepOf revisedTwo tenCol {2, 3} (fun _ => 1) (cfg w) 2 =
    stepOf revisedTwo tenCol {2, 3} (fun _ => 1) (cfg w) 3
  have h2 : (2 : Fin 10) ∈ ({2, 3} : Set (Fin 10)) := Or.inl rfl
  have h3 : (3 : Fin 10) ∈ ({2, 3} : Set (Fin 10)) := Or.inr rfl
  rw [stepOf, ite_eq_left h2, stepOf, ite_eq_left h3, two_dest H, three_dest H]

theorem tenCol_twice : Twice tenCol := by unfold Twice; decide

/-- **`KeepsDistinct` is false for the second revision of the revised program.** -/
theorem not_keepsDistinct_revStep2 : ¬ KeepsDistinct revStep2 := fun h => by
  obtain ⟨w, H⟩ := exists_start
  exact absurd (h 10 5 tenCol tenCol_twice {2, 3} (fun _ => 1) (cfg w) (fun _ => Or.inl rfl)
    (cfg_injective H) (collision H)) (by decide)

/-- So the statements about all stages together are false for every constant. -/
theorem not_stageProps2_revStep2 (c : ℕ) : ¬ StageProps2 revStep2 c :=
  fun h => not_keepsDistinct_revStep2 h.distinct

end Refutation

end

end MobilityMatters.Survey.Separation.Opaque.TwoDistinct
