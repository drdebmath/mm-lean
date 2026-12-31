module

public import MobilityMatters.Survey.PatternSequences.SsyncChiralityModel
public import MobilityMatters.Formalization.Framework.SymmetricityPolygon

@[expose] public section

/-!
# `pattern-sequences/ssync-chirality`: the "only if" half of Theorem 1 of [Das2015Sequences]

Hub task #6849 (step S7 of the plan of hub task #6841).

**Source.**  [Das2015Sequences] Theorem 1, p. 138: robots at distinct points of `γ` can form a
cyclic series of distinct patterns `⟨P1, ..., Pm⟩^∞`, each of size `n`, **only if**
`ρ(Pi) = ρ(Pj) = a·ρ(γ)` for some integer `a ≥ 1`.  The reason is Lemma 2, p. 135: "If the current
configuration γ has symmetricity q = ρ(γ) then, for any algorithm, there exists an execution where
all subsequent configurations γ' satisfy ρ(γ') = l·q, for some integer l ≥ 1."  The source activates
robots with the same view together; here all robots are active in every round, and the frames are
rotated with the symmetry of the configuration (a frame may change at each activation, p. 133).

**Proof.**  The adversary activates every robot in every round.  It gives a robot at the point `p`
the frame whose origin is the centroid `c` of the occupied points, whose unit is the global one and
whose first axis points from `c` to `p` (`cFrame`; the global directions if `p = c`).  All frames
have the common chirality.
1. The next point of a robot is a function of its present point and of the occupied points
   (`nextPt`), so robots at one point stay together for ever (`merged_forever`).  Each pattern has
   `n` points and patterns are formed in arbitrarily late rounds, so no two robots ever meet.
2. Let `V` be the set of occupied points, `q = ρ(V) > 1`.  No robot is on `c`, and the rotation by
   `2π/q` about `c` maps the view of a robot to the same view of its image.  So the next set is
   invariant too, has the same centroid, and the centroid stays free (`symQ_dvd_next`).
3. If a set is invariant under the rotations of orders `a` and `b` about a free centre, it is
   invariant under the rotation of order `lcm a b`; so every order divides `ρ` (`dvd_symQ`).
   Hence `ρ(V)` divides `ρ` of every later set (`symQ_dvd_later`).
4. `ρ` is the same for similar sets (`symQ_directSim`).  So `ρ(γ) ∣ ρ(P1) ∣ ... ∣ ρ(Pm) ∣ ρ(P1)`,
   and all `ρ(Pi)` are equal (`theorem1_onlyIf`).

An occupied centre gives `ρ = 1` (Property 3(i), p. 135), and then there is nothing to prove in step 2; so
the source gap G4 of `SsyncChiralityModel.lean` does not matter here.  The hypothesis that the
patterns are pairwise not similar is not used.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| [Das2015Sequences] Theorem 1, "only if", p. 138 | `theorem1_onlyIf` | PROVED (`Theorem1OnlyIf`, series of length `m ≥ 2`) |
| [Das2015Sequences] Lemma 2, p. 135, for one round of the run above, robots never meeting | `symQ_dvd_next` | PROVED |
| the same, for any number of rounds | `symQ_dvd_later` | PROVED |
| [Das2015Sequences] Lemma 2 for configurations in which robots share a point | — | NOT FORMALISED (not needed: every pattern has `n` points) |
| the run is admitted (fair SSYNC, common chirality, no faults) | `symRun_admitted` | PROVED |
| every order of rotation about a free centre divides `ρ` | `dvd_symQ` | PROVED (helper) |
| similar sets have the same `ρ` | `symQ_directSim` | PROVED (helper) |
| Theorem 1, "only if", for a series of one pattern (`m = 1`) | — | NOT FORMALISED (`SeqInstance.consecutive` excludes `m = 1`) |

The survey rows of the variant say the "if" half only; this file books none of them.
-/

namespace MobilityMatters.Survey.PatternSequences.Das2015.OnlyIf

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.SsyncChiralityModel
open MobilityMatters.Assemble.Plane.Sequence.NonVacuity
open Classical

noncomputable section

/-! ## Rotations about a point -/

/-- The first coordinate of a rotated point. -/
theorem rot_0 (c : P) (θ : ℝ) (x : P) :
    rotAbout c θ x 0 = c 0 + (Real.cos θ * (x 0 - c 0) - Real.sin θ * (x 1 - c 1)) := by
  simp [rotAbout]

/-- The second coordinate of a rotated point. -/
theorem rot_1 (c : P) (θ : ℝ) (x : P) :
    rotAbout c θ x 1 = c 1 + (Real.sin θ * (x 0 - c 0) + Real.cos θ * (x 1 - c 1)) := by
  simp [rotAbout]

/-- Rotations about one point add their angles. -/
theorem rot_rot (c : P) (α β : ℝ) (x : P) :
    rotAbout c α (rotAbout c β x) = rotAbout c (α + β) x := by
  apply pt_ext <;> simp only [rot_0, rot_1, Real.cos_add, Real.sin_add] <;> ring

/-- A rotation is undone by the opposite one. -/
theorem rot_neg_rot (c : P) (θ : ℝ) (x : P) : rotAbout c (-θ) (rotAbout c θ x) = x := by
  rw [rot_rot, neg_add_cancel, rotAbout_angle_zero]

/-- A rotation is undone by the opposite one. -/
theorem rot_rot_neg (c : P) (θ : ℝ) (x : P) : rotAbout c θ (rotAbout c (-θ) x) = x := by
  rw [rot_rot, add_neg_cancel, rotAbout_angle_zero]

/-- A rotation is injective. -/
theorem rot_injective (c : P) (θ : ℝ) : Function.Injective (rotAbout c θ) := by
  intro x y h
  rw [← rot_neg_rot c θ x, h, rot_neg_rot]

/-- A rotation fixes its centre. -/
theorem rot_centre (c : P) (θ : ℝ) : rotAbout c θ c = c := by
  apply pt_ext <;> simp [rot_0, rot_1]

/-- A rotation keeps the distance to its centre. -/
theorem sqd_rot (c : P) (θ : ℝ) (x : P) : sqd (rotAbout c θ x) c = sqd x c := by
  simp only [sqd, rot_0, rot_1]
  linear_combination ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Another point has a positive squared distance. -/
theorem sqd_pos {x c : P} (h : x ≠ c) : 0 < sqd x c :=
  lt_of_le_of_ne (by unfold sqd; positivity) fun h0 => h (sqd_eq_zero h0.symm)

/-- Only a full turn fixes a point other than the centre. -/
theorem cos_eq_one_of_fixed {c x : P} {θ : ℝ} (hx : x ≠ c) (h : rotAbout c θ x = x) :
    Real.cos θ = 1 := by
  have h0 := congrArg (fun y : P => y 0) h
  have h1 := congrArg (fun y : P => y 1) h
  simp only [rot_0, rot_1] at h0 h1
  have hs := sqd_pos hx
  have : (Real.cos θ - 1) * sqd x c = 0 := by
    unfold sqd
    linear_combination (x 0 - c 0) * h0 + (x 1 - c 1) * h1
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hs.ne'

/-- The rotation by `2π/q`, `q ≥ 2`, is not a full turn. -/
theorem cos_ne_one {q : ℕ} (hq : 2 ≤ q) : Real.cos (2 * Real.pi / q) ≠ 1 := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp := Real.pi_pos
  have h0 : 0 < 2 * Real.pi / q := by positivity
  have h1 : 2 * Real.pi / q < 2 * Real.pi := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  intro h
  exact h0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).1 h)

/-- A nonempty set that a proper rotation about `c` maps to itself has the centroid `c`. -/
theorem centroid_of_inv {V : Finset P} {c : P} {θ : ℝ} (hV : V.Nonempty)
    (hθ : Real.cos θ ≠ 1) (h : V.image (rotAbout c θ) = V) : centroid V = c := by
  have hn : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hV).ne'
  have hs : ∀ f : P → ℝ, ∑ x ∈ V, f (rotAbout c θ x) = ∑ x ∈ V, f x := by
    intro f
    conv_rhs => rw [← h]
    exact (Finset.sum_image fun x _ y _ e => rot_injective c θ e).symm
  have e0 := hs fun x => x 0 - c 0
  have e1 := hs fun x => x 1 - c 1
  simp only [rot_0, rot_1, add_sub_cancel_left, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at e0 e1
  set A := ∑ x ∈ V, x 0 with hA
  set B := ∑ x ∈ V, x 1 with hB
  have hd : 0 < 2 - 2 * Real.cos θ := by
    have := lt_of_le_of_ne (Real.cos_le_one θ) hθ
    linarith
  have hu : A - V.card * c 0 = 0 := by
    have : (2 - 2 * Real.cos θ) * (A - V.card * c 0) = 0 := by
      linear_combination (Real.cos θ - 1) * e0 + Real.sin θ * e1 -
        (A - V.card * c 0) * Real.sin_sq_add_cos_sq θ
    exact (mul_eq_zero.1 this).resolve_left hd.ne'
  have hv : B - V.card * c 1 = 0 := by
    have : (2 - 2 * Real.cos θ) * (B - V.card * c 1) = 0 := by
      linear_combination (Real.cos θ - 1) * e1 - Real.sin θ * e0 -
        (B - V.card * c 1) * Real.sin_sq_add_cos_sq θ
    exact (mul_eq_zero.1 this).resolve_left hd.ne'
  have s0 : (∑ x ∈ V, x) 0 = A := by simp [hA]
  have s1 : (∑ x ∈ V, x) 1 = B := by simp [hB]
  apply pt_ext
  · show (V.card : ℝ)⁻¹ * (∑ x ∈ V, x) 0 = c 0
    rw [s0, show A = V.card * c 0 by linarith, inv_mul_cancel_left₀ hn]
  · show (V.card : ℝ)⁻¹ * (∑ x ∈ V, x) 1 = c 1
    rw [s1, show B = V.card * c 1 by linarith, inv_mul_cancel_left₀ hn]

/-! ## Every order of symmetry divides the symmetricity -/

/-- The angles of the rotations about `c` that keep `V`, as a group. -/
def invAngles (V : Finset P) (c : P) : AddSubgroup ℝ where
  carrier := {θ | (∀ x ∈ V, rotAbout c θ x ∈ V) ∧ ∀ x ∈ V, rotAbout c (-θ) x ∈ V}
  zero_mem' := by
    constructor <;> intro x hx
    · rwa [rotAbout_angle_zero]
    · rwa [neg_zero, rotAbout_angle_zero]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor <;> intro x hx
    · rw [← rot_rot]; exact ha _ (hb _ hx)
    · rw [neg_add, ← rot_rot]; exact ha' _ (hb' _ hx)
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by simpa using ha⟩

/-- An angle is in the group if its rotation maps `V` onto `V`. -/
theorem mem_invAngles {V : Finset P} {c : P} {θ : ℝ} :
    θ ∈ invAngles V c ↔ V.image (rotAbout c θ) = V := by
  constructor
  · rintro ⟨h, h'⟩
    apply Finset.Subset.antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact h x hx
    · intro x hx
      exact Finset.mem_image.2 ⟨_, h' x hx, rot_rot_neg c θ x⟩
  · intro h
    constructor <;> intro x hx
    · rw [← h]; exact Finset.mem_image_of_mem _ hx
    · rw [← h] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rwa [rot_neg_rot]

/-- A set with a rotation symmetry of order `L` about a free centre has at least `L` points. -/
theorem order_le_card {V : Finset P} (hV : V.Nonempty) (hc : centroid V ∉ V) {L : ℕ}
    (h : IsRotSym V L) : L ≤ V.card := by
  obtain ⟨x, hx⟩ := hV
  have hxc : x ≠ centroid V := fun e => hc (e ▸ hx)
  have hm : ∀ j : ℕ, (j : ℝ) * (2 * Real.pi / L) ∈ invAngles V (centroid V) := by
    intro j
    rw [← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (mem_invAngles.2 h) j
  have hlt : ∀ i j : ℕ, i < j → j < L →
      rotAbout (centroid V) (i * (2 * Real.pi / L)) x ≠
        rotAbout (centroid V) (j * (2 * Real.pi / L)) x := by
    intro i j hij hj e
    have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    have hj' : (j : ℝ) < L := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hp := Real.pi_pos
    have e' := congrArg (rotAbout (centroid V) (-(i * (2 * Real.pi / L)))) e
    rw [rot_neg_rot, rot_rot] at e'
    have hcos := cos_eq_one_of_fixed hxc e'.symm
    have ha : -(i * (2 * Real.pi / L)) + j * (2 * Real.pi / L) =
        (j - i) / L * (2 * Real.pi) := by ring
    rw [ha] at hcos
    have h0 : 0 < ((j : ℝ) - i) / L := div_pos (by linarith) hL
    have h1 : ((j : ℝ) - i) / L < 1 := by rw [div_lt_one hL]; linarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 hcos
    nlinarith
  have hinj : Set.InjOn (fun j : ℕ => rotAbout (centroid V) (j * (2 * Real.pi / L)) x)
      (Finset.range L : Set ℕ) := by
    intro i hi j hj e
    have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (hlt i j h hj')
    · exact h
    · exact absurd e.symm (hlt j i h hi')
  calc L = (Finset.range L).card := (Finset.card_range L).symm
    _ ≤ V.card := Finset.card_le_card_of_injOn _ (fun j _ => (hm j).1 x hx) hinj

/-- **Every order of a rotation symmetry about a free centre divides the symmetricity.** -/
theorem dvd_symQ {V : Finset P} (hV : V.Nonempty) (hc : centroid V ∉ V) {a : ℕ} (ha : 1 ≤ a)
    (h : IsRotSym V a) : a ∣ symQ V := by
  have hq := one_le_symQ hV
  have hg : 0 < Nat.gcd a (symQ V) := Nat.gcd_pos_of_pos_left _ ha
  have hL : 0 < Nat.lcm a (symQ V) := Nat.lcm_pos ha hq
  have hmul : (Nat.gcd a (symQ V) : ℝ) * Nat.lcm a (symQ V) = a * symQ V := by
    exact_mod_cast Nat.gcd_mul_lcm a (symQ V)
  have hbez : (Nat.gcd a (symQ V) : ℝ) =
      a * (Nat.gcdA a (symQ V) : ℤ) + symQ V * (Nat.gcdB a (symQ V) : ℤ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a (symQ V)
  have hs : IsRotSym V (Nat.lcm a (symQ V)) := by
    refine mem_invAngles.1 ?_
    have e : 2 * Real.pi / (Nat.lcm a (symQ V) : ℕ) =
        Nat.gcdB a (symQ V) • (2 * Real.pi / a) +
          Nat.gcdA a (symQ V) • (2 * Real.pi / symQ V) := by
      have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      have q0 : (symQ V : ℝ) ≠ 0 := by exact_mod_cast (by omega : symQ V ≠ 0)
      have l0 : (Nat.lcm a (symQ V) : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      rw [zsmul_eq_mul, zsmul_eq_mul]
      field_simp
      rw [← hmul, hbez]
      ring
    rw [e]
    exact add_mem (AddSubgroup.zsmul_mem _ (mem_invAngles.2 h) _)
      (AddSubgroup.zsmul_mem _ (mem_invAngles.2 (isRotSym_symQ hV)) _)
  have hle := le_symQ hL (order_le_card hV hc hs) hc hs
  have := Nat.le_antisymm hle (Nat.le_of_dvd hL (Nat.dvd_lcm_right a (symQ V)))
  rw [← this]
  exact Nat.dvd_lcm_left a (symQ V)

/-! ## Similar sets have the same symmetricity -/

/-- A direct similarity is injective. -/
theorem dirSim_inj {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) : Function.Injective (dirSim r θ b) :=
  MobilityMatters.Formalization.Symmetricity.dirSim_inj hr θ b

/-- The centroid moves with a direct similarity. -/
theorem centroid_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) {V : Finset P} (hV : V.Nonempty) :
    centroid (V.image (dirSim r θ b)) = dirSim r θ b (centroid V) := by
  have hn : (V.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hV).ne'
  unfold centroid
  rw [Finset.card_image_of_injective _ (dirSim_inj hr θ b),
    Finset.sum_image fun x _ y _ e => dirSim_inj hr θ b e]
  apply pt_ext
  · simp [dirSim, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  · simp [dirSim, Finset.sum_add_distrib, ← Finset.mul_sum]
    field_simp

/-- A direct similarity carries rotations to rotations by the same angle. -/
theorem dirSim_rot (r θ : ℝ) (b c : P) (α : ℝ) (x : P) :
    rotAbout (dirSim r θ b c) α (dirSim r θ b x) = dirSim r θ b (rotAbout c α x) := by
  apply pt_ext <;> simp [rotAbout, dirSim] <;> ring

/-- The rotation symmetries are kept by a direct similarity. -/
theorem isRotSym_dirSim {r : ℝ} (hr : 0 < r) (θ : ℝ) (b : P) {V : Finset P} (hV : V.Nonempty)
    (q : ℕ) : IsRotSym (V.image (dirSim r θ b)) q ↔ IsRotSym V q := by
  unfold IsRotSym
  rw [centroid_dirSim hr θ b hV, Finset.image_image,
    show rotAbout (dirSim r θ b (centroid V)) (2 * Real.pi / q) ∘ dirSim r θ b =
      dirSim r θ b ∘ rotAbout (centroid V) (2 * Real.pi / q) from
        funext fun x => dirSim_rot r θ b _ _ x,
    ← Finset.image_image]
  exact (Finset.image_injective (dirSim_inj hr θ b)).eq_iff

/-- **Similar sets have the same symmetricity.** -/
theorem symQ_directSim {V W : Finset P} (hV : V.Nonempty) (h : DirectSim V W) :
    symQ W = symQ V := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  have hi := dirSim_inj hr θ b
  have hm : centroid (V.image (dirSim r θ b)) ∈ V.image (dirSim r θ b) ↔ centroid V ∈ V := by
    rw [centroid_dirSim hr θ b hV]
    exact hi.mem_finset_image
  have hf : IsRotSym (V.image (dirSim r θ b)) = IsRotSym V :=
    funext fun q => propext (isRotSym_dirSim hr θ b hV q)
  unfold symQ
  simp only [hm, Finset.card_image_of_injective _ hi, hf]

/-- Similar sets have the same number of points. -/
theorem card_directSim {V W : Finset P} (h : DirectSim V W) : W.card = V.card := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  exact Finset.card_image_of_injective _ (dirSim_inj hr θ b)

/-! ## The frames of the adversary -/

/-- First coordinate of the direction from `c` to `p` (`1` if `p = c`). -/
def dirX (c p : P) : ℝ := if p = c then 1 else (p 0 - c 0) / √(sqd p c)

/-- Second coordinate of the direction from `c` to `p` (`0` if `p = c`). -/
def dirY (c p : P) : ℝ := if p = c then 0 else (p 1 - c 1) / √(sqd p c)

/-- The direction is a unit vector. -/
theorem dir_unit (c p : P) : dirX c p ^ 2 + dirY c p ^ 2 = 1 := by
  unfold dirX dirY
  split_ifs with h
  · norm_num
  · have hs := sqd_pos h
    rw [div_pow, div_pow, Real.sq_sqrt hs.le, ← add_div]
    exact div_self hs.ne'

/-- The direction turns with the point. -/
theorem dir_rot {c p : P} (h : p ≠ c) (θ : ℝ) :
    dirX c (rotAbout c θ p) = Real.cos θ * dirX c p - Real.sin θ * dirY c p ∧
      dirY c (rotAbout c θ p) = Real.sin θ * dirX c p + Real.cos θ * dirY c p := by
  have h' : rotAbout c θ p ≠ c := fun e => h (rot_injective c θ (e.trans (rot_centre c θ).symm))
  unfold dirX dirY
  simp only [h, h', ite_false, sqd_rot, rot_0, rot_1, add_sub_cancel_left]
  constructor <;> ring

/-- The frame of a robot at `p` when the centroid is `c`: origin `c`, global unit, first axis
towards `p`, common chirality. -/
def cFrame (c p : P) : Frame where
  origin := c
  scale := 1
  scale_pos := one_pos
  R := !![dirX c p, dirY c p; -dirY c p, dirX c p]
  orthogonal := by
    have h := dir_unit c p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- The frame is not reflected. -/
theorem cFrame_det (c p : P) : (cFrame c p).R.det = 1 := by
  have h := dir_unit c p
  simp only [cFrame, Matrix.det_fin_two_of]
  nlinarith

/-- A robot and its image see a point and its image at the same local coordinates. -/
theorem cFrame_toLocal {c p : P} (h : p ≠ c) (θ : ℝ) (x : P) :
    (cFrame c (rotAbout c θ p)).toLocal (rotAbout c θ x) = (cFrame c p).toLocal x := by
  obtain ⟨hx, hy⟩ := dir_rot h θ
  have ht := Real.sin_sq_add_cos_sq θ
  apply pt_ext
  · rw [toLocal_0, toLocal_0]
    simp only [cFrame, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hx, hy, rot_0, rot_1]
    linear_combination (dirX c p * (x 0 - c 0) + dirY c p * (x 1 - c 1)) * ht
  · rw [toLocal_1, toLocal_1]
    simp only [cFrame, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hx, hy, rot_0, rot_1]
    linear_combination (-dirY c p * (x 0 - c 0) + dirX c p * (x 1 - c 1)) * ht

/-- The same local destination denotes a global point and its image. -/
theorem cFrame_toGlobal {c p : P} (h : p ≠ c) (θ : ℝ) (u : P) :
    (cFrame c (rotAbout c θ p)).toGlobal u = rotAbout c θ ((cFrame c p).toGlobal u) := by
  apply toLocal_injective (cFrame c (rotAbout c θ p))
  rw [cFrame_toLocal h, Frame.toLocal_toGlobal, Frame.toLocal_toGlobal]

/-! ## One round, as a map of the plane -/

/-- The point that a robot at `p` reaches, when the robots are at the points `M`, for the local
rule `g` (own point, occupied points) and the frames around `c`. -/
def nextPt (g : P → Multiset P → P) (c : P) (M : Multiset P) (p : P) : P :=
  (cFrame c p).toGlobal (g ((cFrame c p).toLocal p) (M.map (cFrame c p).toLocal))

/-- The round commutes with a rotation that keeps the configuration. -/
theorem nextPt_rot (g : P → Multiset P → P) {c p : P} (h : p ≠ c) {θ : ℝ} {M : Multiset P}
    (hM : M.map (rotAbout c θ) = M) :
    nextPt g c M (rotAbout c θ p) = rotAbout c θ (nextPt g c M p) := by
  unfold nextPt
  have e : M.map (cFrame c (rotAbout c θ p)).toLocal = M.map (cFrame c p).toLocal := by
    conv_lhs => rw [← hM]
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => cFrame_toLocal h θ x
  rw [e, cFrame_toLocal h, cFrame_toGlobal h]

/-- **Lemma 2, one round** ([Das2015Sequences] p. 135): if no two robots meet, the symmetricity of
the occupied points divides the symmetricity after the round. -/
theorem symQ_dvd_next (g : P → Multiset P → P) {V : Finset P} (hV : V.Nonempty)
    (hinj : Set.InjOn (nextPt g (centroid V) V.val) (V : Set P)) :
    symQ V ∣ symQ (V.image (nextPt g (centroid V) V.val)) := by
  have hq1 := one_le_symQ hV
  rcases Nat.lt_or_ge (symQ V) 2 with h1 | hq
  · rw [show symQ V = 1 by omega]; exact one_dvd _
  have hc : centroid V ∉ V := fun h => by rw [symQ_of_centroid_mem h] at hq; omega
  have hne : ∀ p ∈ V, p ≠ centroid V := fun p hp e => hc (e ▸ hp)
  have hs : V.image (rotAbout (centroid V) (2 * Real.pi / symQ V)) = V := isRotSym_symQ hV
  have hcos := cos_ne_one hq
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 * Real.pi / (symQ V : ℝ) := ⟨_, rfl⟩
  rw [← hθ] at hs hcos
  set G := nextPt g (centroid V) V.val with hG
  have hM : V.val.map (rotAbout (centroid V) θ) = V.val := by
    rw [← Finset.image_val_of_injOn (rot_injective _ θ).injOn, hs]
  have hcomm : ∀ p ∈ V, G (rotAbout (centroid V) θ p) = rotAbout (centroid V) θ (G p) :=
    fun p hp => nextPt_rot g (hne p hp) hM
  have hinv : (V.image G).image (rotAbout (centroid V) θ) = V.image G := by
    conv_rhs => rw [← hs]
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun p hp => (hcomm p hp).symm
  have hcen : centroid (V.image G) = centroid V := centroid_of_inv (hV.image G) hcos hinv
  refine dvd_symQ (hV.image G) ?_ hq1 ?_
  · rw [hcen]
    intro hmem
    obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 hmem
    have hp' : rotAbout (centroid V) θ p ∈ V := by
      have := Finset.mem_image_of_mem (rotAbout (centroid V) θ) hp
      rwa [hs] at this
    have : rotAbout (centroid V) θ p = p :=
      hinj hp' hp (by rw [hcomm p hp, hpc, rot_centre])
    exact hcos (cos_eq_one_of_fixed (hne p hp) this)
  · unfold IsRotSym
    rw [hcen, ← hθ]
    exact hinv

/-! ## The run -/

/-- The adversary's choice in a configuration: the frames around the centroid. -/
def symAdv {k : ℕ} (c : Config k) : PlaneAdv k :=
  ⟨fun i => cFrame (centroid (points c)) (c i), fun _ => 1⟩

/-- The run in which every robot is active in every round, with the frames `symAdv`. -/
def symRun {k : ℕ} (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    PlaneRun axes alg :=
  let conf : ℕ → Configuration (PlaneAlgo.system axes alg) (planeState axes.memory) :=
    fun t => Nat.rec c₀ (fun _ c => step (PlaneAlgo.system axes alg)
      (PlaneAlgo.algorithm axes alg) Set.univ (symAdv fun i => (c i).1.1) c) t
  { conf := conf
    sched := fun _ => Set.univ
    adv := fun t => symAdv fun i => (conf t i).1.1 }

/-- **The run is admitted**: fair SSYNC, common chirality, no faults. -/
theorem symRun_admitted (w : SeqWorld) (hk : 0 < w.1) (prog : SeqProgram axes w.1) :
    Adm prog w rfl (symRun (prog.at w.2.2.data)
      (PlaneInstance.initialConf axes (prog.at w.2.2.data) rfl w.2.2.planeInstance)) := by
  refine ⟨rfl, ⟨fun _ => ⟨⟨0, hk⟩, Set.mem_univ _⟩, ?_⟩, ?_, fun _ _ => rfl⟩
  · intro i T
    exact ⟨T, le_rfl, Set.mem_univ i⟩
  · refine Parts.frames_of_one parts ?_ (fun _ _ => rfl)
    intro t i
    exact mem_chiralityFrames_similarity.2 (cFrame_det _ _)

/-- The local rule of a program: the destination from the own point and the occupied points. -/
def ruleOf {k : ℕ} (alg : PlaneAlgo axes k) (o : P) (M : Multiset P) : P :=
  (alg.compute (⟨o, Multiplicity.observe .strong M⟩ : MobilityMatters.Plane.View .strong)).2.2

/-- A robot with unlimited visibility sees the points of all robots, its own included. -/
theorem visible_all {k : ℕ} (F : Frame) (c : Config k) (i : Fin k) :
    visiblePositions .unlimited F c i = (Finset.univ.val.map c).map F.toLocal := by
  have h : visibleRobots .unlimited c i = Finset.univ.erase i := by
    ext j
    simp [visibleRobots, Visibility.Sees, SeesUnlimited]
  unfold visiblePositions
  rw [h, Finset.erase_val, Multiset.map_map,
    ← Multiset.map_cons (fun j => F.toLocal (c j)), Multiset.cons_erase (Finset.mem_univ_val i)]
  rfl

/-- The points of the robots in round `t`. -/
def posAt {k : ℕ} {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (t : ℕ) : Config k :=
  fun i => (e.conf t i).1.1

/-- One round of the run is the map `nextPt`. -/
theorem symRun_next {k : ℕ} (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) (t : ℕ) (i : Fin k) :
    posAt (symRun alg c₀) (t + 1) i =
      nextPt (ruleOf alg) (centroid (points (posAt (symRun alg c₀) t)))
        (Finset.univ.val.map (posAt (symRun alg c₀) t)) (posAt (symRun alg c₀) t i) := by
  have h := step_active_position (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
    Set.univ (symAdv (posAt (symRun alg c₀) t)) ((symRun alg c₀).conf t) (Set.mem_univ i)
  refine Eq.trans h ?_
  unfold nextPt
  rw [← visible_all _ _ i]
  rfl

/-- **Robots that meet stay together for ever.** -/
theorem merged_forever {k : ℕ} (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) {i j : Fin k}
    {s t : ℕ} (hst : s ≤ t)
    (h : posAt (symRun alg c₀) s i = posAt (symRun alg c₀) s j) :
    posAt (symRun alg c₀) t i = posAt (symRun alg c₀) t j := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => rw [symRun_next, symRun_next, ih]

/-- **Lemma 2** ([Das2015Sequences] p. 135) along the run: if no two robots ever meet, the
symmetricity of the occupied points divides every later one. -/
theorem symQ_dvd_later {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (hinj : ∀ t, Function.Injective (posAt (symRun alg c₀) t)) {s t : ℕ} (hst : s ≤ t) :
    symQ (points (posAt (symRun alg c₀) s)) ∣ symQ (points (posAt (symRun alg c₀) t)) := by
  induction t, hst using Nat.le_induction with
  | base => exact dvd_rfl
  | succ t _ ih =>
    refine ih.trans ?_
    set c := posAt (symRun alg c₀) t with hc
    have hval : (points c).val = Finset.univ.val.map c :=
      Finset.image_val_of_injOn (hinj t).injOn
    have hne : (points c).Nonempty := ⟨c ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hstep : ∀ i, posAt (symRun alg c₀) (t + 1) i =
        nextPt (ruleOf alg) (centroid (points c)) (points c).val (c i) := by
      intro i
      rw [hval, symRun_next]
    have hnext : points (posAt (symRun alg c₀) (t + 1)) =
        (points c).image (nextPt (ruleOf alg) (centroid (points c)) (points c).val) := by
      unfold points
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ => hstep i
    rw [hnext]
    refine symQ_dvd_next _ hne ?_
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    rw [← hstep, ← hstep] at hxy
    rw [hinj (t + 1) hxy]

/-! ## The theorem -/

/-- **[Das2015Sequences] Theorem 1, "only if"** (p. 138): if some program, even one written for this
start and this series, forms the series of patterns of size `n` from `n` distinct points in every
admitted run, then all patterns have the same symmetricity, a multiple of that of the start. -/
theorem theorem1_onlyIf : Theorem1OnlyIf := by
  intro w hsize prog _ hsolves
  have hm := w.2.2.length
  have hk : 0 < w.1 := by
    rw [← hsize.size ⟨0, hm⟩]
    exact Finset.card_pos.2 (w.2.2.nonempty _)
  have h' := hsolves rfl
  rw [ite_eq_right no_events] at h'
  obtain ⟨a1, a2, a3, a4⟩ := symRun_admitted w hk prog
  obtain ⟨τ, hτ, hform⟩ := h' _ a1 a2 a3 a4
  set c₀ := PlaneInstance.initialConf axes (prog.at w.2.2.data) rfl w.2.2.planeInstance with hc₀
  set e := symRun (prog.at w.2.2.data) c₀ with he
  have hform' : ∀ i, DirectSim (w.2.2.seq ⟨i % w.2.1, Nat.mod_lt i hm⟩) (points (posAt e (τ i))) :=
    hform
  have hinj : ∀ t, Function.Injective (posAt e t) := by
    intro t i j hij
    have hlate := merged_forever (prog.at w.2.2.data) c₀ (hτ.id_le t) hij
    have hcard : (points (posAt e (τ t))).card = (Finset.univ : Finset (Fin w.1)).card := by
      rw [card_directSim (hform' t), hsize.size, Finset.card_univ, Fintype.card_fin]
    exact Finset.card_image_iff.1 hcard (Finset.mem_coe.2 (Finset.mem_univ i))
      (Finset.mem_coe.2 (Finset.mem_univ j)) hlate
  have hsym : ∀ i, symQ (points (posAt e (τ i))) =
      symQ (w.2.2.seq ⟨i % w.2.1, Nat.mod_lt i hm⟩) :=
    fun i => symQ_directSim (w.2.2.nonempty _) (hform' i)
  have hdvd : ∀ i j, i ≤ j → symQ (w.2.2.seq ⟨i % w.2.1, Nat.mod_lt i hm⟩) ∣
      symQ (w.2.2.seq ⟨j % w.2.1, Nat.mod_lt j hm⟩) := by
    intro i j hij
    rw [← hsym, ← hsym]
    exact symQ_dvd_later hk _ c₀ hinj (hτ.monotone hij)
  have hstart : symQ (startSet w) ∣ symQ (w.2.2.seq ⟨0, hm⟩) := by
    have h0 := symQ_dvd_later hk _ c₀ hinj (Nat.zero_le (τ 0))
    have h1 := hsym 0
    simp only [Nat.zero_mod] at h1
    rw [← h1]
    exact h0
  have hall : ∀ i : Fin w.2.1, symQ (w.2.2.seq i) = symQ (w.2.2.seq ⟨0, hm⟩) := by
    intro i
    have h1 := hdvd 0 i.1 (Nat.zero_le _)
    have h2 := hdvd i.1 w.2.1 i.2.le
    simp only [Nat.zero_mod, Nat.mod_self, Nat.mod_eq_of_lt i.2] at h1 h2
    exact Nat.dvd_antisymm h2 h1
  obtain ⟨a, ha⟩ := hstart
  refine ⟨a, ?_, fun i => by rw [hall i, ha, mul_comm]⟩
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · have := one_le_symQ (w.2.2.nonempty ⟨0, hm⟩)
    rw [ha, h0] at this
    omega
  · exact h0

end
end MobilityMatters.Survey.PatternSequences.Das2015.OnlyIf
