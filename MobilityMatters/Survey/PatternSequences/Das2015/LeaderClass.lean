module

public import MobilityMatters.Formalization.Framework.SymmetricityClasses
public import MobilityMatters.Plane.SmallestDisk
public import MobilityMatters.Formalization.Framework.SymmetricityPolygon
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public section

/-!
# Symmetricity classes and the choice of the leader class (hub task 6846, S3 of #6841)

Plane geometry for the "if" half of [Das2015Sequences] Theorem 1 (p. 138): the part of Lemma 4
(pp. 136-137) that partitions the robots into classes by their views and chooses the class `R` of
leaders.  No engine and no survey row is used here; **no row is proved here**.

**Contents.**  For a finite set `V` of distinct points with centre `c = centroid V`:
* the symmetries of `V` about `c` are the `q(V)`-th roots of unity (`symGroup_eq`, hypotheses:
  `V` nonempty and the centroid not in `V`), so two points have the same view iff they are in one
  class (`viewSeq_eq_iff_mem_orbit`, hypothesis: the centroid is not in `V`);
* `viewKey V x` is a key in a linear order that direct similarities do not change
  (`viewKey_dirSim`, hypothesis: `V` nonempty); two points of `V` have the same key iff they are in one class
  (`viewKey_eq_iff_mem_orbit`, hypothesis: the centroid is not in `V`);
* `leastIn V T` is the least class of a set `T` of robots: it is one orbit class
  (`leastIn_eq_orbit`) when the centroid is not in `V`, `T ⊆ V` and `T` is closed under the
  orbits of `V`.  It commutes with direct similarities (`leastIn_dirSim`, hypothesis: `V`
  nonempty), so robots with a common chirality agree on it from their own frames;
* `leaderClass V = leastIn V V`: one class, of exactly `q(V)` robots; for `1 < q(V) < n` the
  other robots have the same smallest enclosing circle and `q(V)` of them are on it.

## Table: source → Lean name → status

| source ([Das2015Sequences]) | Lean name | status |
|---|---|---|
| Def. 1, p. 134: centred view, own position at the origin, centre at `(1,0)` | `viewPt`, `view` | DEFINED (about the centroid, see below) |
| p. 135: the ordered sequence `Q(CV_r)`, ordered lexicographically | `viewSeq` | DEFINED |
| p. 135: the view is independent of the local coordinate system | `view_dirSim`, `viewKey_dirSim` | PROVED (`V` nonempty) |
| Def. 2, p. 135: `ρ(γ)` by numbers of equal views | `rhoView`, `symQ_eq_rhoView` | DEFINED, PROVED (equal to `symQ`, distinct positions) |
| Property 3(i), p. 135: a robot at the centre gives `ρ = 1` | `viewSeq_centroid` (its view is unique), `symQ_of_centroid_mem` (library) | PROVED (centre = centroid) |
| Property 3(ii), p. 135, and p. 136: classes of `q` robots, same class iff same view | `viewSeq_eq_iff_mem_orbit`, `card_sameView`, `center_eq_centroid` | PROVED (centroid not in `V` for the first two; `2 ≤ symQ V` for `center_eq_centroid`) |
| `q(V)` and the classes under direct similarities | `symQ_dirSim`, `symQ_of_directSim`, `orbit_dirSim` | PROVED (`V` nonempty for `symQ_dirSim` and `orbit_dirSim`) |
| Lemma 4, `q = 1`, p. 136: a leader can be elected | `exists_leader_of_symQ_one` | PROVED (`V` nonempty, `symQ V = 1`) |
| p. 137: the class `R` with the minimum view, "some predefined ordering" | `viewKey`, `leaderClass`, `leaderClass_eq_orbit`, `card_leaderClass`, `leaderClass_dirSim` | DEFINED, PROVED (`V` nonempty for `card_leaderClass` and `leaderClass_dirSim`) |
| p. 137: robots outside `R` exist when `ρ(γ) < n` | `rest_nonempty` | PROVED (`V` nonempty, `symQ V < V.card`) |
| p. 137: `R` can be chosen with remaining robots on `SEC(γ)` | `exists_rest_farthest`, `exists_rest_class_on_circle` | PROVED (`V` nonempty, `symQ V < V.card` for `exists_rest_farthest`; on the circle: for `1 < q(V) < n`) |
| p. 137: "`C2` is identical to `SEC(γ)`" | `rest_same_circle` | PROVED (`1 < q(V) < n`) |
| p. 137: one of the classes of failed robots is chosen | `leastIn`, `leastIn_eq_orbit`, `leastIn_dirSim` | DEFINED, PROVED (choice only; `leastIn_eq_orbit`: centroid not in `V`, `T ⊆ V`, `T` orbit-closed; `leastIn_dirSim`: `V` nonempty) |
| Lemma 4 itself (the moves, SCC and BCC) | none | NOT STATED (S4, S5) |

## Differences from the text of the paper

* **Centre.**  The paper's views use the centre of `SEC(γ)`; `symQ`, and so this file, uses the
  centroid (ruling Q5 on #92).  For `q(V) ≥ 2` the two are equal (`center_eq_centroid`).  For
  `q(V) = 1` they can differ; then `viewSeq` is the view about the centroid.
* **A robot at the centre.**  Def. 1 puts the other robot of least view at `(1,0)`.  Here every
  point gets the coordinates `(0,0)` (division by zero); only the uniqueness of this view is used.
* **Order of the views.**  The key compares the distance to the centre first and the ordered view
  second.  The paper asks for "some predefined ordering" (p. 137) and that remaining robots are
  on `SEC(γ)`; the distance gives this, because the least class is nearest to the centre.
* **Occupied centre** (remark G4 of #6841).  Then `q(V) = 1` and the leader is the robot at the
  centre.  The other robots may be symmetric, so the leader's direction of movement cannot be
  read from `V`; this file chooses only the robot.
* For `q(V) = 1` the circle of the other robots can be smaller than `SEC(V)`; nothing is claimed.
* One robot per point: multiplicities `k_i` of Def. 1 are all `1` and are left out.

`dirSim_inj` is the shared lemma `Formalization.Symmetricity.dirSim_inj` (hub task #6912;
proved via `pgC` in `Formalization/Framework/SymmetricityPolygon.lean`, not in an engine file).
To pass from
`IsDirectSimilarity` to `dirSim` use `eq_dirSim_of_isDirectSimilarity` (`GoalBridge.lean`).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015

open MobilityMatters.Plane
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED isSED_unique exists_isSED
  isSED_center center radius)
open Classical
open scoped Pointwise

noncomputable section

/-! ## Points as complex numbers about a centre -/

/-- The offset `x - c`, read as a complex number. -/
def toC (c x : P) : ℂ := ⟨x 0 - c 0, x 1 - c 1⟩

theorem toC_inj {c x y : P} : toC c x = toC c y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [toC] at h0 h1
  exact P_ext (by linarith) (by linarith)

theorem toC_self (c : P) : toC c c = 0 := by
  apply Complex.ext <;> simp [toC]

theorem toC_ne_zero {c x : P} (h : x ≠ c) : toC c x ≠ 0 := fun h0 =>
  h (toC_inj.mp (h0.trans (toC_self c).symm))

theorem norm_toC (c x : P) : ‖toC c x‖ = dist x c := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [toC]
  ring

/-- The rotation by `θ`, as a unit of `ℂ`. -/
def rotU (θ : ℝ) : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)

theorem rotU_val (θ : ℝ) : ((rotU θ : ℂˣ) : ℂ) = Complex.exp (θ * Complex.I) := rfl

theorem toC_rotAbout (c : P) (θ : ℝ) (x : P) :
    toC c (rotAbout c θ x) = (rotU θ : ℂ) * toC c x := by
  rw [rotU_val]
  apply Complex.ext
  · simp only [toC, rotAbout_apply_zero, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · simp only [toC, rotAbout_apply_one, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

theorem toC_dirSim (r θ : ℝ) (b c x : P) :
    toC (dirSim r θ b c) (dirSim r θ b x) = ((r : ℂ) * (rotU θ : ℂ)) * toC c x := by
  rw [rotU_val, mul_assoc]
  apply Complex.ext
  · simp only [toC, dirSim, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp
    ring
  · simp only [toC, dirSim, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp
    ring

theorem simFactor_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : (r : ℂ) * (rotU θ : ℂ) ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hr.ne') (rotU θ).ne_zero

theorem dirSim_inj {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) : Function.Injective (dirSim r θ b) :=
  MobilityMatters.Formalization.Symmetricity.dirSim_inj hr θ b

theorem dist_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (b x y : P) :
    dist (dirSim r θ b x) (dirSim r θ b y) = r * dist x y := by
  rw [← norm_toC, toC_dirSim, norm_mul, norm_mul, norm_toC, rotU_val,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem rotAbout_inj (c : P) (θ : ℝ) : Function.Injective (rotAbout c θ) := by
  intro x y h
  have h1 := congrArg (toC c) h
  rw [toC_rotAbout, toC_rotAbout] at h1
  exact toC_inj.mp (mul_left_cancel₀ (rotU θ).ne_zero h1)

theorem dist_rotAbout (c : P) (θ : ℝ) (x : P) : dist (rotAbout c θ x) c = dist x c := by
  rw [← norm_toC, toC_rotAbout, norm_mul, norm_toC, rotU_val, Complex.norm_exp_ofReal_mul_I,
    one_mul]

theorem dist_rotAbout_rotAbout (c : P) (θ : ℝ) (x y : P) :
    dist (rotAbout c θ x) (rotAbout c θ y) = dist x y := by
  have h : ∀ a b : P, dist a b = ‖toC c a - toC c b‖ := fun a b => by
    rw [← norm_toC]
    congr 1
    apply Complex.ext <;> simp [toC]
  rw [h, h, toC_rotAbout, toC_rotAbout, ← mul_sub, norm_mul, rotU_val,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A direct similarity carries the rotations about `c` to the rotations about its image. -/
theorem dirSim_rotAbout (r θ : ℝ) (b c : P) (φ : ℝ) (x : P) :
    dirSim r θ b (rotAbout c φ x) = rotAbout (dirSim r θ b c) φ (dirSim r θ b x) := by
  apply toC_inj (c := dirSim r θ b c) |>.mp
  rw [toC_dirSim, toC_rotAbout, toC_rotAbout, toC_dirSim]
  ring

/-! ## The centre, the classes and the symmetricity under direct similarities -/

theorem centroid_apply (V : Finset P) (i : Fin 2) :
    centroid V i = (V.card : ℝ)⁻¹ * ∑ x ∈ V, x i := by
  simp [centroid]

theorem centroid_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    centroid (V.image (dirSim r θ b)) = dirSim r θ b (centroid V) := by
  have hn : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  have hs := (dirSim_inj hr θ b).injOn (s := (V : Set P))
  have e0 : ∀ x, dirSim r θ b x 0 = b 0 + r * (Real.cos θ * x 0 - Real.sin θ * x 1) := by
    simp [dirSim]
  have e1 : ∀ x, dirSim r θ b x 1 = b 1 + r * (Real.sin θ * x 0 + Real.cos θ * x 1) := by
    simp [dirSim]
  apply P_ext
  · rw [centroid_apply, Finset.card_image_of_injOn hs, Finset.sum_image hs, e0, centroid_apply,
      centroid_apply]
    simp only [e0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    field_simp
  · rw [centroid_apply, Finset.card_image_of_injOn hs, Finset.sum_image hs, e1, centroid_apply,
      centroid_apply]
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    field_simp

/-- The offsets of the points of `V` from the centre. -/
def offsets (V : Finset P) : Finset ℂ := V.image (toC (centroid V))

theorem card_offsets (V : Finset P) : (offsets V).card = V.card :=
  Finset.card_image_of_injective _ fun _ _ h => toC_inj.mp h

/-- The **symmetry group** of `V`: the complex units that map the offsets of `V` onto
themselves by multiplication. -/
def symGroup (V : Finset P) : Subgroup ℂˣ := MulAction.stabilizer ℂˣ (offsets V)

theorem mem_symGroup {V : Finset P} {g : ℂˣ} : g ∈ symGroup V ↔
    ∀ p ∈ V, ∃ p' ∈ V, toC (centroid V) p' = (g : ℂ) * toC (centroid V) p := by
  rw [symGroup, MulAction.mem_stabilizer_iff]
  constructor
  · intro h p hp
    have h1 : g • toC (centroid V) p ∈ g • offsets V :=
      Finset.smul_mem_smul_finset (Finset.mem_image_of_mem _ hp)
    rw [h] at h1
    obtain ⟨p', hp', e⟩ := Finset.mem_image.mp h1
    exact ⟨p', hp', e⟩
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_smul_finset.mp hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw'
      obtain ⟨p', hp', e⟩ := h p hp
      exact Finset.mem_image.mpr ⟨p', hp', e⟩
    · rw [Finset.card_smul_finset]

/-- `V` is invariant under a rotation about its centre iff that rotation is in the group. -/
theorem image_rotAbout_eq_iff {V : Finset P} {θ : ℝ} :
    V.image (rotAbout (centroid V) θ) = V ↔ rotU θ ∈ symGroup V := by
  rw [mem_symGroup]
  constructor
  · intro h p hp
    have h1 := Finset.mem_image_of_mem (rotAbout (centroid V) θ) hp
    rw [h] at h1
    exact ⟨_, h1, toC_rotAbout _ _ _⟩
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨p', hp', e⟩ := h p hp
      rw [← toC_rotAbout, toC_inj] at e
      exact e ▸ hp'
    · rw [Finset.card_image_of_injective _ (rotAbout_inj _ _)]

theorem exists_ne_of_centroid_notMem {V : Finset P} (hV : V.Nonempty) (hc : centroid V ∉ V) :
    ∃ x ∈ V, x ≠ centroid V := by
  obtain ⟨x, hx⟩ := hV
  exact ⟨x, hx, fun h => hc (h ▸ hx)⟩

theorem symGroup_finite {V : Finset P} {x : P} (hx : x ∈ V) (hxc : x ≠ centroid V) :
    Finite (symGroup V) ∧ Nat.card (symGroup V) ≤ V.card := by
  have hm : ∀ g : symGroup V, ((g : ℂˣ) : ℂ) * toC (centroid V) x ∈ offsets V := fun g => by
    obtain ⟨p', hp', e⟩ := mem_symGroup.mp g.2 x hx
    exact Finset.mem_image.mpr ⟨p', hp', e⟩
  let f : symGroup V → offsets V := fun g => ⟨_, hm g⟩
  have hf : Function.Injective f := by
    intro g h e
    have e1 : ((g : ℂˣ) : ℂ) * toC (centroid V) x = ((h : ℂˣ) : ℂ) * toC (centroid V) x :=
      congrArg Subtype.val e
    exact Subtype.ext (Units.ext (mul_right_cancel₀ (toC_ne_zero hxc) e1))
  refine ⟨Finite.of_injective f hf, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  rwa [Nat.card_eq_fintype_card (α := offsets V), Fintype.card_coe, card_offsets] at h

theorem rotU_two_pi_div (q j : ℕ) :
    ((rotU (2 * Real.pi * j / q) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (j / q)) := by
  rw [rotU_val]
  congr 1
  push_cast
  ring

theorem rotU_primitive {q : ℕ} (hq : q ≠ 0) :
    IsPrimitiveRoot ((rotU (2 * Real.pi / q) : ℂˣ) : ℂ) q := by
  have h := Complex.isPrimitiveRoot_exp q hq
  have e : ((rotU (2 * Real.pi / q) : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I / q) := by
    rw [rotU_val]
    congr 1
    push_cast
    ring
  rwa [e]

theorem symQ_pos {V : Finset P} (hV : V.Nonempty) : 0 < symQ V := one_le_symQ hV

/-- The symmetry group consists of the `q(V)`-th roots of unity, when the centre is not a
point of `V`. -/
theorem symGroup_eq {V : Finset P} (hV : V.Nonempty) (hc : centroid V ∉ V) :
    symGroup V = rootsOfUnity (symQ V) ℂ := by
  obtain ⟨x, hx, hxc⟩ := exists_ne_of_centroid_notMem hV hc
  obtain ⟨hfin, hcard⟩ := symGroup_finite hx hxc
  set m := Nat.card (symGroup V) with hm
  have hm0 : 0 < m := Nat.card_pos
  have : NeZero m := ⟨hm0.ne'⟩
  have hpow : ∀ g ∈ symGroup V, g ^ m = 1 := fun g hg => by
    have h := pow_card_eq_one' (x := (⟨g, hg⟩ : symGroup V))
    exact congrArg Subtype.val h
  have heq : symGroup V = rootsOfUnity m ℂ :=
    Subgroup.eq_of_le_of_card_ge (fun g hg => (mem_rootsOfUnity m g).mpr (hpow g hg))
      (by rw [Complex.card_rootsOfUnity])
  have h1 : m ≤ symQ V := by
    apply le_symQ hm0 hcard hc
    unfold IsRotSym
    rw [image_rotAbout_eq_iff, heq, mem_rootsOfUnity]
    exact Units.ext (by simpa using (rotU_primitive hm0.ne').pow_eq_one)
  have hq0 : symQ V ≠ 0 := (symQ_pos hV).ne'
  have h2 : symQ V ≤ m := by
    have h := image_rotAbout_eq_iff.mp (isRotSym_symQ hV)
    have h' := congrArg (Units.val) (hpow _ h)
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h'
    exact Nat.le_of_dvd hm0 ((rotU_primitive hq0).dvd_of_pow_eq_one _ h')
  rw [heq, le_antisymm h1 h2]

/-- The classes are the orbits of the symmetry group (centre not occupied). -/
theorem mem_orbit_iff_symGroup {V : Finset P} (hV : V.Nonempty) (hc : centroid V ∉ V)
    {x y : P} : y ∈ orbit V x ↔
      ∃ g ∈ symGroup V, toC (centroid V) y = (g : ℂ) * toC (centroid V) x := by
  have : NeZero (symQ V) := ⟨(symQ_pos hV).ne'⟩
  rw [mem_orbit, symGroup_eq hV hc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨rotU (2 * Real.pi * j / symQ V), ?_, toC_rotAbout _ _ _⟩
    exact (Complex.mem_rootsOfUnity _ _).mpr ⟨j, hj, (rotU_two_pi_div _ _).symm⟩
  · rintro ⟨g, hg, e⟩
    obtain ⟨j, hj, hj'⟩ := (Complex.mem_rootsOfUnity _ _).mp hg
    refine ⟨j, hj, toC_inj (c := centroid V) |>.mp ?_⟩
    rw [toC_rotAbout, rotU_two_pi_div, hj', e]

/-- The points of a class are at one distance from the centre. -/
theorem dist_of_mem_orbit {V : Finset P} {x y : P} (h : y ∈ orbit V x) :
    dist y (centroid V) = dist x (centroid V) := by
  obtain ⟨j, -, rfl⟩ := mem_orbit.mp h
  exact dist_rotAbout _ _ _

theorem centroid_mem_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (b : P) : centroid (V.image (dirSim r θ b)) ∈ V.image (dirSim r θ b) ↔ centroid V ∈ V := by
  rw [centroid_dirSim hV hr, (dirSim_inj hr θ b).mem_finset_image]

theorem symGroup_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    symGroup (V.image (dirSim r θ b)) = symGroup V := by
  have hk := simFactor_ne_zero hr θ
  ext g
  rw [mem_symGroup, mem_symGroup, centroid_dirSim hV hr]
  have key : ∀ p p' : P, toC (dirSim r θ b (centroid V)) (dirSim r θ b p') =
      (g : ℂ) * toC (dirSim r θ b (centroid V)) (dirSim r θ b p) ↔
      toC (centroid V) p' = (g : ℂ) * toC (centroid V) p := fun p p' => by
    rw [toC_dirSim, toC_dirSim, mul_left_comm]
    exact ⟨fun h => mul_left_cancel₀ hk h, fun h => by rw [h]⟩
  simp only [Finset.forall_mem_image, Finset.exists_mem_image, key]

/-- **The symmetricity is invariant under direct similarities.** -/
theorem symQ_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) :
    symQ (V.image (dirSim r θ b)) = symQ V := by
  by_cases hc : centroid V ∈ V
  · rw [symQ_of_centroid_mem hc, symQ_of_centroid_mem ((centroid_mem_dirSim hV hr θ b).mpr hc)]
  have hc' : centroid (V.image (dirSim r θ b)) ∉ V.image (dirSim r θ b) := fun h =>
    hc ((centroid_mem_dirSim hV hr θ b).mp h)
  have h := symGroup_dirSim hV hr θ b
  rw [symGroup_eq hV hc, symGroup_eq (hV.image _) hc'] at h
  have : NeZero (symQ V) := ⟨(symQ_pos hV).ne'⟩
  have : NeZero (symQ (V.image (dirSim r θ b))) := ⟨(symQ_pos (hV.image _)).ne'⟩
  rw [← Complex.card_rootsOfUnity (symQ (V.image (dirSim r θ b))), h, Complex.card_rootsOfUnity]

theorem symQ_of_directSim {V W : Finset P} (h : DirectSim V W) : symQ W = symQ V := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  rcases V.eq_empty_or_nonempty with rfl | hV
  · simp
  · exact symQ_dirSim hV hr θ b

/-- **The classes are carried to the classes** by a direct similarity. -/
theorem orbit_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b x : P) :
    orbit (V.image (dirSim r θ b)) (dirSim r θ b x) = (orbit V x).image (dirSim r θ b) := by
  unfold orbit
  rw [symQ_dirSim hV hr, centroid_dirSim hV hr, Finset.image_image]
  exact Finset.image_congr fun j _ => (dirSim_rotAbout _ _ _ _ _ _).symm

/-! ## Centred views and their order -/

/-- The coordinates of `y` in the system of `x`: origin `x`, the centre `c` at `(1, 0)`, no
reflection (Definition 1, p. 134).  Pairs are ordered lexicographically. -/
def viewPt (c x y : P) : ℝ ×ₗ ℝ := toLex ((toC x y / toC x c).re, (toC x y / toC x c).im)

/-- The **centred view** of `x` in the set `V` (Definition 1, p. 134), about the centroid. -/
def view (V : Finset P) (x : P) : Finset (ℝ ×ₗ ℝ) := V.image (viewPt (centroid V) x)

/-- The ordered sequence `Q(CV_x)` of the view (p. 135). -/
def viewSeq (V : Finset P) (x : P) : List (ℝ ×ₗ ℝ) := (view V x).sort

/-- The **key** of `x` in `V`: the distance to the centre (as a share of the sum of these
distances over `V`), then the ordered view.  Keys are ordered lexicographically; this is the
"predefined ordering on the views" (p. 137), chosen so that the least class is nearest to the
centre. -/
def viewKey (V : Finset P) (x : P) : ℝ ×ₗ List (ℝ ×ₗ ℝ) :=
  toLex (dist x (centroid V) / ∑ y ∈ V, dist y (centroid V), viewSeq V x)

theorem viewSeq_eq_iff {V : Finset P} {x y : P} :
    viewSeq V x = viewSeq V y ↔ view V x = view V y := by
  refine ⟨fun h => ?_, fun h => by rw [viewSeq, viewSeq, h]⟩
  have h' := congrArg List.toFinset h
  rwa [viewSeq, viewSeq, Finset.sort_toFinset, Finset.sort_toFinset] at h'

theorem viewPt_eq_iff {c x y p p' : P} (hx : x ≠ c) (hy : y ≠ c) :
    viewPt c x p = viewPt c y p' ↔ toC c p / toC c x = toC c p' / toC c y := by
  have e : ∀ {x : P}, x ≠ c → ∀ p, toC x p / toC x c = 1 - toC c p / toC c x := by
    intro x hx p
    have h0 := toC_ne_zero hx
    have h1 : toC x p = toC c p - toC c x := by apply Complex.ext <;> simp [toC]
    have h2 : toC x c = - toC c x := by apply Complex.ext <;> simp [toC]
    rw [h1, h2]
    field_simp
    ring
  unfold viewPt
  rw [e hx, e hy, toLex_inj, Prod.mk.injEq, ← Complex.ext_iff, sub_right_inj]

theorem viewPt_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (b c x y : P) :
    viewPt (dirSim r θ b c) (dirSim r θ b x) (dirSim r θ b y) = viewPt c x y := by
  unfold viewPt
  rw [toC_dirSim, toC_dirSim, mul_div_mul_left _ _ (simFactor_ne_zero hr θ)]

/-- **The view does not depend on the coordinate system** (p. 135): direct similarities keep it. -/
theorem view_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b x : P) :
    view (V.image (dirSim r θ b)) (dirSim r θ b x) = view V x := by
  unfold view
  rw [centroid_dirSim hV hr, Finset.image_image]
  exact Finset.image_congr fun y _ => viewPt_dirSim hr _ _ _ _ _

/-- **The key does not depend on the coordinate system.** -/
theorem viewKey_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ) (b x : P) :
    viewKey (V.image (dirSim r θ b)) (dirSim r θ b x) = viewKey V x := by
  unfold viewKey viewSeq
  rw [view_dirSim hV hr, centroid_dirSim hV hr, Finset.sum_image (dirSim_inj hr θ b).injOn]
  simp only [dist_dirSim hr, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ hr.ne']

theorem view_subset_of_symGroup {V : Finset P} {x y : P} (hx : x ≠ centroid V)
    (hy : y ≠ centroid V) {g : ℂˣ} (hg : g ∈ symGroup V)
    (e : toC (centroid V) y = (g : ℂ) * toC (centroid V) x) : view V x ⊆ view V y := by
  intro w hw
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨p', hp', e'⟩ := mem_symGroup.mp hg p hp
  refine Finset.mem_image.mpr ⟨p', hp', ?_⟩
  rw [viewPt_eq_iff hy hx, e, e', mul_div_mul_left _ _ g.ne_zero]

/-- Two robots off the centre have the same view iff a symmetry of `V` carries one to the
other. -/
theorem view_eq_iff_symGroup {V : Finset P} {x y : P} (hx : x ≠ centroid V)
    (hy : y ≠ centroid V) : view V x = view V y ↔
      ∃ g ∈ symGroup V, toC (centroid V) y = (g : ℂ) * toC (centroid V) x := by
  have hx0 := toC_ne_zero hx
  have hy0 := toC_ne_zero hy
  constructor
  · intro h
    refine ⟨Units.mk0 _ (div_ne_zero hy0 hx0), mem_symGroup.mpr fun p hp => ?_, ?_⟩
    · have h1 : viewPt (centroid V) x p ∈ view V y := h ▸ Finset.mem_image_of_mem _ hp
      obtain ⟨p', hp', e⟩ := Finset.mem_image.mp h1
      rw [viewPt_eq_iff hy hx] at e
      refine ⟨p', hp', ?_⟩
      rw [Units.val_mk0]
      field_simp at e ⊢
      linear_combination e
    · rw [Units.val_mk0]
      field_simp
  · rintro ⟨g, hg, e⟩
    refine (view_subset_of_symGroup hx hy hg e).antisymm
      (view_subset_of_symGroup hy hx (inv_mem hg) ?_)
    rw [e, ← mul_assoc, Units.inv_mul, one_mul]

/-- **Robots have the same view iff they are in one class**, when the centre is free
(Property 3(ii), p. 135, and p. 136). -/
theorem viewSeq_eq_iff_mem_orbit {V : Finset P} (hc : centroid V ∉ V) {x y : P} (hx : x ∈ V)
    (hy : y ∈ V) : viewSeq V x = viewSeq V y ↔ y ∈ orbit V x := by
  rw [viewSeq_eq_iff, mem_orbit_iff_symGroup ⟨x, hx⟩ hc]
  exact view_eq_iff_symGroup (fun h => hc (h ▸ hx)) (fun h => hc (h ▸ hy))

/-- A robot at the centre has a view of its own (Property 3(i), p. 135). -/
theorem viewSeq_centroid {V : Finset P} {x : P} (hx : x ∈ V) :
    viewSeq V x = viewSeq V (centroid V) ↔ x = centroid V := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_contra hxc
  rw [viewSeq_eq_iff] at h
  have h0 : toC x (centroid V) ≠ 0 := toC_ne_zero (Ne.symm hxc)
  have hz : ∀ w ∈ view V (centroid V), w = toLex (0, 0) := by
    intro w hw
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hw
    simp [viewPt, toC_self]
  by_cases hex : ∃ p ∈ V, p ≠ x
  · obtain ⟨p, hp, hpx⟩ := hex
    have h3 : viewPt (centroid V) x p ∈ view V x := Finset.mem_image_of_mem _ hp
    rw [h] at h3
    have h1 := hz _ h3
    unfold viewPt at h1
    rw [toLex_inj, Prod.mk.injEq] at h1
    have h2 : toC x p / toC x (centroid V) = 0 := Complex.ext h1.1 h1.2
    exact div_ne_zero (toC_ne_zero hpx) h0 h2
  · push Not at hex
    have hs : V = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, hex⟩
    apply hxc
    rw [hs]
    simp [centroid]

/-- **Equal keys iff one class**, when the centre is free. -/
theorem viewKey_eq_iff_mem_orbit {V : Finset P} (hc : centroid V ∉ V) {x y : P} (hx : x ∈ V)
    (hy : y ∈ V) : viewKey V x = viewKey V y ↔ y ∈ orbit V x := by
  rw [← viewSeq_eq_iff_mem_orbit hc hx hy]
  unfold viewKey
  rw [toLex_inj, Prod.mk.injEq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [dist_of_mem_orbit ((viewSeq_eq_iff_mem_orbit hc hx hy).mp h)]

/-- A smaller key means a point at least as near to the centre. -/
theorem dist_le_of_viewKey_le {V : Finset P} {x y : P} (hx : x ∈ V)
    (h : viewKey V x ≤ viewKey V y) : dist x (centroid V) ≤ dist y (centroid V) := by
  have h1 : dist x (centroid V) / ∑ y ∈ V, dist y (centroid V) ≤
      dist y (centroid V) / ∑ y ∈ V, dist y (centroid V) := by
    rcases Prod.Lex.toLex_le_toLex.mp h with h | h
    · exact h.le
    · exact h.1.le
  have hle : dist x (centroid V) ≤ ∑ y ∈ V, dist y (centroid V) :=
    Finset.single_le_sum (f := fun y => dist y (centroid V)) (fun _ _ => dist_nonneg) hx
  rcases (dist_nonneg.trans hle).eq_or_lt with h0 | h0
  · rw [← h0] at hle
    exact hle.trans dist_nonneg
  · exact (div_le_div_iff_of_pos_right h0).mp h1

/-! ## Definition 2: the symmetricity by views -/

/-- The symmetricity as in Definition 2 (p. 135): the largest `q` that divides, for every robot,
the number of robots with its view (distinct positions; views about the centroid). -/
def rhoView (V : Finset P) : ℕ :=
  ((Finset.Icc 1 V.card).filter
    (fun q => ∀ x ∈ V, q ∣ (V.filter (fun y => viewSeq V y = viewSeq V x)).card)).sup id

theorem card_sameView {V : Finset P} (hc : centroid V ∉ V) {x : P} (hx : x ∈ V) :
    (V.filter (fun y => viewSeq V y = viewSeq V x)).card = symQ V := by
  rw [← card_orbit (V := V) (x := x) (fun h => hc (h ▸ hx))]
  congr 1
  ext y
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact (viewSeq_eq_iff_mem_orbit hc hx hy).mp h.symm
  · intro h
    have hy := orbit_subset ⟨x, hx⟩ hx h
    exact ⟨hy, ((viewSeq_eq_iff_mem_orbit hc hx hy).mpr h).symm⟩

/-- **Definition 2 agrees with `symQ`** on sets of distinct points. -/
theorem symQ_eq_rhoView {V : Finset P} (hV : V.Nonempty) : symQ V = rhoView V := by
  have hx0 : ∃ x ∈ V, (V.filter (fun y => viewSeq V y = viewSeq V x)).card = symQ V := by
    by_cases hc : centroid V ∈ V
    · refine ⟨_, hc, ?_⟩
      rw [symQ_of_centroid_mem hc, Finset.card_eq_one]
      refine ⟨centroid V, Finset.ext fun y => ?_⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => (viewSeq_centroid h.1).mp h.2, fun h => by rw [h]; exact ⟨hc, rfl⟩⟩
    · obtain ⟨x, hx⟩ := hV
      exact ⟨x, hx, card_sameView hc hx⟩
  apply le_antisymm
  · suffices h : symQ V ∈ (Finset.Icc 1 V.card).filter
        (fun q => ∀ x ∈ V, q ∣ (V.filter (fun y => viewSeq V y = viewSeq V x)).card) from
      Finset.le_sup (f := id) h
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨one_le_symQ hV, symQ_le_card V⟩, fun x hx => ?_⟩
    by_cases hc : centroid V ∈ V
    · rw [symQ_of_centroid_mem hc]
      exact one_dvd _
    · rw [card_sameView hc hx]
  · refine Finset.sup_le fun q hq => ?_
    obtain ⟨x, hx, e⟩ := hx0
    have h := (Finset.mem_filter.mp hq).2 x hx
    rw [e] at h
    exact Nat.le_of_dvd (one_le_symQ hV) h

/-! ## The least class of a set of robots -/

/-- The robots of `T` whose key in `V` is least. -/
def leastIn (V T : Finset P) : Finset P :=
  T.filter (fun x => ∀ y ∈ T, viewKey V x ≤ viewKey V y)

theorem mem_leastIn {V T : Finset P} {x : P} :
    x ∈ leastIn V T ↔ x ∈ T ∧ ∀ y ∈ T, viewKey V x ≤ viewKey V y := Finset.mem_filter

theorem leastIn_subset (V T : Finset P) : leastIn V T ⊆ T := Finset.filter_subset _ _

theorem leastIn_nonempty (V : Finset P) {T : Finset P} (hT : T.Nonempty) :
    (leastIn V T).Nonempty := by
  obtain ⟨x, hx, h⟩ := T.exists_min_image (viewKey V) hT
  exact ⟨x, mem_leastIn.mpr ⟨hx, h⟩⟩

/-- **The choice of the least class commutes with direct similarities**, so all robots with a
common chirality choose the same class. -/
theorem leastIn_dirSim {V : Finset P} (hV : V.Nonempty) (T : Finset P) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) (b : P) : leastIn (V.image (dirSim r θ b)) (T.image (dirSim r θ b)) =
      (leastIn V T).image (dirSim r θ b) := by
  unfold leastIn
  rw [Finset.filter_image]
  simp only [Finset.forall_mem_image, viewKey_dirSim hV hr]

/-- **The least class of a union of classes is one class** (centre free). -/
theorem leastIn_eq_orbit {V T : Finset P} (hc : centroid V ∉ V) (hTV : T ⊆ V)
    (hcl : ∀ x ∈ T, orbit V x ⊆ T) {x : P} (hx : x ∈ leastIn V T) :
    leastIn V T = orbit V x := by
  obtain ⟨hxT, hmin⟩ := mem_leastIn.mp hx
  ext y
  rw [mem_leastIn]
  constructor
  · rintro ⟨hyT, hy⟩
    exact (viewKey_eq_iff_mem_orbit hc (hTV hxT) (hTV hyT)).mp
      (le_antisymm (hmin y hyT) (hy x hxT))
  · intro hy
    have hyT := hcl x hxT hy
    refine ⟨hyT, fun z hz => ?_⟩
    rw [← (viewKey_eq_iff_mem_orbit hc (hTV hxT) (hTV hyT)).mpr hy]
    exact hmin z hz

/-- A robot of the least class is nearest to the centre among `T`. -/
theorem dist_le_of_mem_leastIn {V T : Finset P} (hTV : T ⊆ V) {x y : P} (hx : x ∈ leastIn V T)
    (hy : y ∈ T) : dist x (centroid V) ≤ dist y (centroid V) :=
  dist_le_of_viewKey_le (hTV (mem_leastIn.mp hx).1) ((mem_leastIn.mp hx).2 y hy)

/-! ## The leader class -/

/-- The **leader class** `R` of `V` (p. 137): the robots with the least key. -/
def leaderClass (V : Finset P) : Finset P := leastIn V V

theorem leaderClass_subset (V : Finset P) : leaderClass V ⊆ V := leastIn_subset V V

theorem leaderClass_nonempty {V : Finset P} (hV : V.Nonempty) : (leaderClass V).Nonempty :=
  leastIn_nonempty V hV

/-- **The leader class commutes with direct similarities.** -/
theorem leaderClass_dirSim {V : Finset P} (hV : V.Nonempty) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (b : P) : leaderClass (V.image (dirSim r θ b)) = (leaderClass V).image (dirSim r θ b) :=
  leastIn_dirSim hV V hr θ b

/-- A robot at the centre is the leader. -/
theorem leaderClass_of_centroid_mem {V : Finset P} (hc : centroid V ∈ V) :
    leaderClass V = {centroid V} := by
  have h : ∀ x ∈ leaderClass V, x = centroid V := fun x hx => by
    have h1 := dist_le_of_mem_leastIn (Finset.Subset.refl V) hx hc
    rw [dist_self] at h1
    exact dist_le_zero.mp h1
  obtain ⟨x, hx⟩ := leaderClass_nonempty ⟨_, hc⟩
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨h x hx ▸ hx, h⟩

/-- **The leader class is one symmetricity class.** -/
theorem leaderClass_eq_orbit {V : Finset P} {x : P} (hx : x ∈ leaderClass V) :
    leaderClass V = orbit V x := by
  have hxV := leaderClass_subset V hx
  by_cases hc : centroid V ∈ V
  · rw [leaderClass_of_centroid_mem hc] at hx ⊢
    rw [Finset.mem_singleton.mp hx, orbit_centroid ⟨_, hc⟩]
  · exact leastIn_eq_orbit hc (Finset.Subset.refl V) (fun y hy => orbit_subset ⟨x, hxV⟩ hy) hx

/-- **The leader class has exactly `q(V)` robots.** -/
theorem card_leaderClass {V : Finset P} (hV : V.Nonempty) : (leaderClass V).card = symQ V := by
  by_cases hc : centroid V ∈ V
  · rw [leaderClass_of_centroid_mem hc, symQ_of_centroid_mem hc, Finset.card_singleton]
  · obtain ⟨x, hx⟩ := leaderClass_nonempty hV
    rw [leaderClass_eq_orbit hx]
    exact card_orbit fun h => hc (h ▸ leaderClass_subset V hx)

/-- An asymmetric configuration has a unique leader (p. 136, the case `q = 1` of Lemma 4). -/
theorem exists_leader_of_symQ_one {V : Finset P} (hV : V.Nonempty) (h : symQ V = 1) :
    ∃ x ∈ V, leaderClass V = {x} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ((card_leaderClass hV).trans h)
  exact ⟨x, leaderClass_subset V (hx ▸ Finset.mem_singleton_self x), hx⟩

/-- **Some robots are not leaders** when `q(V) < n` (p. 137). -/
theorem rest_nonempty {V : Finset P} (hV : V.Nonempty) (hq : symQ V < V.card) :
    (V \ leaderClass V).Nonempty := by
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset (leaderClass_subset V), card_leaderClass hV]
  omega

/-- The other robots are a union of classes. -/
theorem orbit_subset_rest {V : Finset P} {y : P} (hy : y ∈ V \ leaderClass V) :
    orbit V y ⊆ V \ leaderClass V := by
  obtain ⟨hyV, hyL⟩ := Finset.mem_sdiff.mp hy
  have hV : V.Nonempty := ⟨y, hyV⟩
  intro z hz
  refine Finset.mem_sdiff.mpr ⟨orbit_subset hV hyV hz, fun hzL => hyL ?_⟩
  rw [leaderClass_eq_orbit hzL, orbit_eq_of_mem hV hz]
  exact self_mem_orbit hV y

/-- **A robot outside the leader class is farthest from the centre** (p. 137: the leaders can be
chosen so that remaining robots are on the smallest enclosing circle). -/
theorem exists_rest_farthest {V : Finset P} (hV : V.Nonempty) (hq : symQ V < V.card) :
    ∃ y ∈ V \ leaderClass V, ∀ z ∈ V, dist z (centroid V) ≤ dist y (centroid V) := by
  obtain ⟨z0, hz0, hmax⟩ := V.exists_max_image (fun z => dist z (centroid V)) hV
  by_cases hL : z0 ∈ leaderClass V
  · obtain ⟨y, hy⟩ := rest_nonempty hV hq
    exact ⟨y, hy, fun z hz => (hmax z hz).trans
      (dist_le_of_mem_leastIn (Finset.Subset.refl V) hL (Finset.mem_sdiff.mp hy).1)⟩
  · exact ⟨z0, Finset.mem_sdiff.mpr ⟨hz0, hL⟩, hmax⟩

/-! ## The smallest enclosing circle stays -/

/-- A nonempty finite set invariant under the rotation by `2π/q` about `c`, `q ≥ 2`, has its
smallest enclosing disk centred at `c`, through its farthest points. -/
theorem isSED_of_rot {T : Finset P} {c y : P} {q : ℕ} (hq : 2 ≤ q)
    (hT : ∀ x ∈ T, rotAbout c (2 * Real.pi / q) x ∈ T) (hy : y ∈ T)
    (hmax : ∀ z ∈ T, dist z c ≤ dist y c) : IsSED T c (dist y c) := by
  obtain ⟨c0, ρ0, h0⟩ := exists_isSED (S := T) ⟨y, hy⟩
  have himg : T.image (rotAbout c (2 * Real.pi / q)) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hT x hx
    · rw [Finset.card_image_of_injective _ (rotAbout_inj _ _)]
  have h1 : IsSED T (rotAbout c (2 * Real.pi / q) c0) ρ0 := by
    refine ⟨fun x hx => ?_, h0.2⟩
    rw [← himg] at hx
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    rw [dist_rotAbout_rotAbout]
    exact h0.1 x' hx'
  have hfix := (isSED_unique h1 h0).1
  have hcc : c0 = c := by
    by_contra hne
    have := rot_index_inj hne (q := q) (i := 1) (j := 0) (by omega) (by omega) (by
      simpa [rotAbout_zero_apply] using hfix)
    omega
  subst hcc
  exact ⟨hmax, fun c' ρ' h' => (h0.2 c' ρ' h').trans' (h0.1 y hy)⟩

theorem rot_step_mem {V T : Finset P} (hV : V.Nonempty) (hcl : ∀ x ∈ T, orbit V x ⊆ T) {x : P}
    (hx : x ∈ T) : rotAbout (centroid V) (2 * Real.pi / symQ V) x ∈ T := by
  have h := hcl x hx (rot_mem_orbit hV 1 x)
  simpa using h

/-- For `q(V) ≥ 2`, the smallest enclosing disk of a union of classes `T ⊆ V` is centred at the
centre of `V`. -/
theorem isSED_of_classes {V T : Finset P} (hV : V.Nonempty) (hq : 2 ≤ symQ V)
    (hcl : ∀ x ∈ T, orbit V x ⊆ T) {y : P} (hy : y ∈ T)
    (hmax : ∀ z ∈ T, dist z (centroid V) ≤ dist y (centroid V)) :
    IsSED T (centroid V) (dist y (centroid V)) :=
  isSED_of_rot hq (fun _ hx => rot_step_mem hV hcl hx) hy hmax

/-- The centre of `SEC(V)` is the centroid when `q(V) ≥ 2` (Property 3(ii), p. 135). -/
theorem center_eq_centroid {V : Finset P} (hq : 2 ≤ symQ V) : center V = centroid V := by
  have hV : V.Nonempty := Finset.card_pos.mp (by have := symQ_le_card V; omega)
  obtain ⟨y, hy, hmax⟩ := V.exists_max_image (fun z => dist z (centroid V)) hV
  exact (isSED_unique (isSED_center hV)
    (isSED_of_classes hV hq (fun x hx => orbit_subset hV hx) hy hmax)).1

/-- **`C2` is identical to `SEC(γ)`** (p. 137): for `1 < q(V) < n`, `V` and the robots outside
the leader class have the same smallest enclosing circle. -/
theorem rest_same_circle {V : Finset P} (hq : 2 ≤ symQ V) (hn : symQ V < V.card) :
    center (V \ leaderClass V) = center V ∧ radius (V \ leaderClass V) = radius V := by
  have hV : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y, hy, hmax⟩ := exists_rest_farthest hV hn
  have h1 := isSED_of_classes hV hq (fun x hx => orbit_subset hV hx) (Finset.mem_sdiff.mp hy).1
    hmax
  have h2 := isSED_of_classes hV hq (fun x hx => orbit_subset_rest hx) hy
    (fun z hz => hmax z (Finset.mem_sdiff.mp hz).1)
  have e1 := isSED_unique (isSED_center hV) h1
  have e2 := isSED_unique (isSED_center ⟨y, hy⟩) h2
  exact ⟨e2.1.trans e1.1.symm, e2.2.trans e1.2.symm⟩

/-- For `1 < q(V) < n`, a whole class of `q(V)` robots outside the leader class lies on
`SEC(V)`. -/
theorem exists_rest_class_on_circle {V : Finset P} (hq : 2 ≤ symQ V) (hn : symQ V < V.card) :
    ∃ y ∈ V \ leaderClass V, orbit V y ⊆ V \ leaderClass V ∧ (orbit V y).card = symQ V ∧
      ∀ z ∈ orbit V y, dist z (center V) = radius V := by
  have hV : V.Nonempty := Finset.card_pos.mp (by omega)
  have hc : centroid V ∉ V := fun h => by
    have := symQ_of_centroid_mem h
    omega
  obtain ⟨y, hy, hmax⟩ := exists_rest_farthest hV hn
  have hyV := (Finset.mem_sdiff.mp hy).1
  have h1 := isSED_of_classes hV hq (fun x hx => orbit_subset hV hx) hyV hmax
  have e1 := isSED_unique (isSED_center hV) h1
  refine ⟨y, hy, orbit_subset_rest hy, card_orbit fun h => hc (h ▸ hyV), fun z hz => ?_⟩
  rw [e1.1, e1.2, dist_of_mem_orbit hz]

end

end MobilityMatters.Survey.PatternSequences.Das2015
