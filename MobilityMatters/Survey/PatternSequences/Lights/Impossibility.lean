module

public import MobilityMatters.Survey.PatternSequences.LightsAsyncModel
public import MobilityMatters.Survey.PatternSequences.Das2015.OnlyIf

@[expose] public section

/-!
# `pattern-sequences/lights-async`: Lemma 1 and Theorem 2 of [Das2020Luminous]

Hub task #6864 (step S1 of the plan of hub task #6844).

**Source.**  [Das2020Luminous] Lemma 1, p. 90581: from a configuration `Γ` with chromatic
symmetricity `q_c(Γ)` the robots cannot form a configuration `Γ'` where `q_c(Γ')/q_c(Γ)` is not an
integer.  Theorem 2, p. 90581 (proof pp. 90581-90582): from distinct points and with one colour, the
robots cannot perform `S` if (1) `size(S_i) > n` for some `i`, or (2) `q(S_j⁻)` is not a multiple of
`q(Γ)` for some `j`, or (3) `S` has central and non-central patterns, `q(Γ) > 1` and
`α(Γ) = α(S)`.  Both hold "even in FSYNC, with rigid movements, and regardless of the number of
available colors".  Case (3) is read by size, `size(S_i) = n` for some `i`: as printed it is not what
the proof uses (finding and ruling of hub task #6844).

**Proof.**  All robots are active in every round.  Let `q = q_c(Γ) ≥ 2`, let `z` be the centre and
`ρ` the rotation by `2π/q` about `z`.  The start points are distinct, so `z` is free, and `ρ`
permutes the robots by a permutation `σ` (`exists_perm`).
1. A robot keeps for ever the frame with origin `z` whose first axis points to its *start* point
   (`cFrame z (start i)`).  So the frames of `σ i` and `i` differ by `ρ`, also after the two robots
   have met at `z`.
2. If `x (σ i) = ρ (x i)` with equal colours, for every `i`, then the same holds after the round
   (`nx_rot`).  So `ρ` keeps every later coloured configuration, and in each colour the number of
   robots at `z` is a multiple of `q` (`csym_of_perm`).  This gives Lemma 1 (`lemma1`), and
   `q ∣ q(S_j⁻)` for every pattern formed (`dvd_core`), which is case (2).
3. For case (3) all robots get one common frame as soon as some `i` and `σ i` have equal points and
   colours.  From then on these two stay together (`met_step`), so fewer than `n` points are occupied
   for ever (`met_card`).  This happens at the latest when a central pattern is formed: the centre is
   then `z`, and a robot at `z` has met its image.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Theorem 2, p. 90581, with (3) by size | `theorem2` | PROVED (`Theorem2` of `LightsAsyncModel.lean`) |
| Theorem 2 (1) | `case_size` | PROVED |
| Theorem 2 (2) | `case_sym` | PROVED |
| Theorem 2 (3), by size | `case_mixed` | PROVED (a central pattern suffices; the non-central one is not used) |
| Theorem 2 (3) as printed, `α(Γ) = α(S)` | none | NOT STATED (see "Limits") |
| Lemma 1, p. 90581, from distinct points, any colours | `lemma1` | PROVED |
| Lemma 1 from a configuration in which robots share a point | none | NOT FORMALISED (see "Limits") |
| chromatic symmetricity `q_c` of a coloured multiset, p. 90580 | `CSym`, `qc` | DEFINED |
| "since in the initial configuration all robots have the same color, `q_c(Γ) = q(Γ)`", p. 90581 | `qc_of_same_colour` | PROVED |

**Limits.**
* Lemma 1 is proved from distinct start points.  The source says "We assume that the robots always
  start from distinct points in the plane" (p. 90579).  Later configurations may have robots that
  share a point.
* The centre is the centroid of the occupied points, as in hub task 92, not the centre of the
  smallest enclosing circle.
* One-point patterns: `q(∅)` is `0` here, so case (2) says nothing about them.  The source does not
  define `q(P⁻)` for them (hub task #6844).
* The printed (3) may hold for a sequence with `size(S_i) < n` for all `i`.  The proof of the source
  does not cover this, and `LightsAsyncModel.lean` gives an example that looks solvable.
* The theorems are about the FSYNC round model, where the source claims them.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Impossibility

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Assemble.Plane.Sequence.NonVacuity (goalLA)
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Das2015.OnlyIf (rot_rot rot_injective rot_centre
  cos_eq_one_of_fixed cos_ne_one centroid_of_inv order_le_card dvd_symQ dirSim_inj centroid_dirSim
  symQ_directSim card_directSim cFrame cFrame_det cFrame_toLocal cFrame_toGlobal)
open Classical

noncomputable section

/-! ## Chromatic symmetricity -/

section Chromatic
variable {k c : ℕ}

/-- The set `L(Γ)` of the occupied points of a coloured configuration. -/
def pts (x : Fin k → P × Fin c) : Finset P := points fun i => (x i).1

/-- The rotation by `θ` about `z`; the colour is kept. -/
def rotC (z : P) (θ : ℝ) (u : P × Fin c) : P × Fin c := (rotAbout z θ u.1, u.2)

/-- The coloured multiset of the robots splits into regular `q`-gons of one colour about its
centre: it is invariant under the rotation by `2π/q`, and in each colour the number of robots at the
centre is a multiple of `q` (a centre point of multiplicity `m` is a degenerate `m`-gon,
p. 90580). -/
def CSym (x : Fin k → P × Fin c) (q : ℕ) : Prop :=
  (Finset.univ.val.map x).map (rotC (centroid (pts x)) (2 * Real.pi / q)) = Finset.univ.val.map x ∧
    ∀ a, q ∣ (Finset.univ.filter fun i => x i = (centroid (pts x), a)).card

/-- The **chromatic symmetricity** `q_c(Γ)`, p. 90580: the largest such `q`. -/
def qc (x : Fin k → P × Fin c) : ℕ := ((Finset.Icc 1 k).filter (CSym x)).sup id

theorem rotC_zero (z : P) : (rotC z 0 : P × Fin c → P × Fin c) = id :=
  funext fun u => Prod.ext (rotAbout_angle_zero z u.1) rfl

theorem rotC_comp (z : P) (α β : ℝ) :
    (rotC z α : P × Fin c → P × Fin c) ∘ rotC z β = rotC z (α + β) :=
  funext fun u => Prod.ext (rot_rot z α β u.1) rfl

/-- The angles of the rotations about `z` that keep a coloured multiset, as a group. -/
def angles (M : Multiset (P × Fin c)) (z : P) : AddSubgroup ℝ where
  carrier := {θ | M.map (rotC z θ) = M}
  zero_mem' := by
    show M.map (rotC z 0) = M
    rw [rotC_zero, Multiset.map_id]
  add_mem' := by
    intro a b ha hb
    show M.map (rotC z (a + b)) = M
    rw [← rotC_comp, ← Multiset.map_map]
    exact (congrArg _ hb).trans ha
  neg_mem' := by
    intro a ha
    show M.map (rotC z (-a)) = M
    have h : M.map (rotC z a) = M := ha
    conv_lhs => rw [← h]
    rw [Multiset.map_map, rotC_comp, neg_add_cancel, rotC_zero, Multiset.map_id]

/-- A group of angles with `2π/a` and `2π/b` has `2π/lcm a b`. -/
theorem lcm_angle {H : AddSubgroup ℝ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : 2 * Real.pi / a ∈ H) (h' : 2 * Real.pi / b ∈ H) :
    2 * Real.pi / (Nat.lcm a b : ℕ) ∈ H := by
  have hL : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hmul : (Nat.gcd a b : ℝ) * Nat.lcm a b = a * b := by exact_mod_cast Nat.gcd_mul_lcm a b
  have hbez : (Nat.gcd a b : ℝ) = a * (Nat.gcdA a b : ℤ) + b * (Nat.gcdB a b : ℤ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a b
  have e : 2 * Real.pi / (Nat.lcm a b : ℕ) =
      Nat.gcdB a b • (2 * Real.pi / a) + Nat.gcdA a b • (2 * Real.pi / b) := by
    have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have q0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have l0 : (Nat.lcm a b : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [zsmul_eq_mul, zsmul_eq_mul]
    field_simp
    rw [← hmul, hbez]
    ring
  rw [e]
  exact add_mem (AddSubgroup.zsmul_mem _ h _) (AddSubgroup.zsmul_mem _ h' _)

variable {x : Fin k → P × Fin c}

theorem csym_one (x : Fin k → P × Fin c) : CSym x 1 := by
  refine ⟨?_, fun _ => one_dvd _⟩
  have : (rotC (centroid (pts x)) (2 * Real.pi / (1 : ℕ)) : P × Fin c → P × Fin c) = id :=
    funext fun u => Prod.ext (by
      show rotAbout _ _ u.1 = u.1
      rw [Nat.cast_one, div_one, rotAbout_two_pi]; rfl) rfl
  rw [this, Multiset.map_id]

/-- The occupied points of a symmetric coloured configuration are symmetric. -/
theorem CSym.image {q : ℕ} (h : CSym x q) :
    (pts x).image (rotAbout (centroid (pts x)) (2 * Real.pi / q)) = pts x := by
  have h1 := congrArg (fun M : Multiset (P × Fin c) => (M.map Prod.fst).toFinset) h.1
  simp only [Multiset.map_map] at h1
  ext p
  have h2 := Finset.ext_iff.1 h1 p
  simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and,
    Function.comp, rotC] at h2
  simp only [pts, points, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    at h2 ⊢
  exact h2

/-- The order of a symmetry is at most the number of robots. -/
theorem CSym.le (hk : 0 < k) {q : ℕ} (h : CSym x q) : q ≤ k := by
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  by_cases hc : centroid (pts x) ∈ pts x
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hc
    refine (Nat.le_of_dvd (Finset.card_pos.2 ⟨i, ?_⟩) (h.2 (x i).2)).trans
      ((Finset.card_filter_le _ _).trans hcard.le)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.ext hi rfl⟩
  · have hne : (pts x).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hk⟩)⟩
    exact (order_le_card hne hc h.image).trans (Finset.card_image_le.trans hcard.le)

theorem CSym.lcm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : CSym x a) (h' : CSym x b) :
    CSym x (Nat.lcm a b) :=
  ⟨lcm_angle (H := angles (Finset.univ.val.map x) (centroid (pts x))) ha hb h.1 h'.1,
    fun i => Nat.lcm_dvd (h.2 i) (h'.2 i)⟩

theorem le_qc (hk : 0 < k) {q : ℕ} (hq : 1 ≤ q) (h : CSym x q) : q ≤ qc x :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hq, h.le hk⟩, h⟩)

theorem one_le_qc (hk : 0 < k) (x : Fin k → P × Fin c) : 1 ≤ qc x := le_qc hk le_rfl (csym_one x)

/-- The largest order is an order of symmetry. -/
theorem csym_qc (hk : 0 < k) (x : Fin k → P × Fin c) : CSym x (qc x) := by
  have hne : ((Finset.Icc 1 k).filter (CSym x)).Nonempty :=
    ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hk⟩, csym_one x⟩⟩
  obtain ⟨q, hq, hs⟩ := Finset.exists_mem_eq_sup _ hne id
  unfold qc
  rw [hs]
  exact (Finset.mem_filter.1 hq).2

/-- Every order of symmetry divides the chromatic symmetricity. -/
theorem dvd_qc (hk : 0 < k) {q : ℕ} (hq : 1 ≤ q) (h : CSym x q) : q ∣ qc x := by
  have h1 := one_le_qc hk x
  have h2 := le_qc hk (Nat.lcm_pos hq h1) (h.lcm hq h1 (csym_qc hk x))
  have h3 := Nat.le_antisymm h2 (Nat.le_of_dvd (Nat.lcm_pos hq h1) (Nat.dvd_lcm_right q (qc x)))
  rw [← h3]
  exact Nat.dvd_lcm_left q (qc x)

/-- With distinct points and one colour, a symmetry of the set of points is a symmetry of the
coloured configuration. -/
theorem csym_symQ (hk : 0 < k) (hinj : Function.Injective fun i => (x i).1) {a : Fin c}
    (ha : ∀ i, (x i).2 = a) : CSym x (symQ (pts x)) := by
  have hne : (pts x).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hk⟩)⟩
  by_cases hc : centroid (pts x) ∈ pts x
  · rw [symQ_of_centroid_mem hc]; exact csym_one x
  constructor
  · have hs : (pts x).image (rotAbout (centroid (pts x)) (2 * Real.pi / symQ (pts x))) = pts x :=
      isRotSym_symQ hne
    have hv : (pts x).val = Finset.univ.val.map fun i => (x i).1 :=
      Finset.image_val_of_injOn hinj.injOn
    have hM : Finset.univ.val.map x = (pts x).val.map fun p => (p, a) := by
      rw [hv, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => Prod.ext rfl (ha i)
    have e : (pts x).val.map (rotAbout (centroid (pts x)) (2 * Real.pi / symQ (pts x))) =
        (pts x).val := by
      rw [← Finset.image_val_of_injOn (rot_injective _ _).injOn, hs]
    rw [hM, Multiset.map_map]
    conv_rhs => rw [← e, Multiset.map_map]
    rfl
  · intro b
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => hc ?_)]
    · exact dvd_zero _
    · exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, congrArg Prod.fst h⟩

/-- With distinct points, a symmetry of order `q ≥ 2` leaves the centre free. -/
theorem CSym.centre_free (hinj : Function.Injective fun i => (x i).1) {q : ℕ} (hq : 2 ≤ q)
    (h : CSym x q) (i : Fin k) : (x i).1 ≠ centroid (pts x) := by
  intro hi
  have h1 := h.2 (x i).2
  have h2 : (Finset.univ.filter fun j => x j = (centroid (pts x), (x i).2)) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      exact hinj ((congrArg Prod.fst hj).trans hi.symm)
    · rintro rfl
      exact Prod.ext hi rfl
  rw [h2, Finset.card_singleton] at h1
  have := Nat.le_of_dvd one_pos h1
  omega

/-- **"since in the initial configuration `Γ` all robots have the same color, `q_c(Γ) = q(Γ)`"**
([Das2020Luminous] p. 90581, proof of Theorem 2 (2)). -/
theorem qc_of_same_colour (hk : 0 < k) (hinj : Function.Injective fun i => (x i).1) {a : Fin c}
    (ha : ∀ i, (x i).2 = a) : qc x = symQ (pts x) := by
  have hne : (pts x).Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hk⟩)⟩
  refine Nat.le_antisymm ?_ (le_qc hk (one_le_symQ hne) (csym_symQ hk hinj ha))
  have h := csym_qc hk x
  rcases Nat.lt_or_ge (qc x) 2 with h1 | h1
  · have := one_le_symQ hne
    omega
  · have hc : centroid (pts x) ∉ pts x := by
      intro hm
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
      exact h.centre_free hinj h1 i hi
    exact le_symQ (by omega) (order_le_card hne hc h.image) hc h.image

end Chromatic

/-! ## Patterns without their centre -/

/-- The symmetricity of a set with a free centre divides its size. -/
theorem symQ_dvd_card {V : Finset P} (hV : V.Nonempty) (hc : centroid V ∉ V) :
    symQ V ∣ V.card := by
  rw [Finset.card_eq_sum_card_image (orbit V) V]
  refine Finset.dvd_sum fun o ho => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ho
  have : V.filter (fun a => orbit V a = orbit V x) = orbit V x := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨-, ha⟩
      rw [← ha]
      exact self_mem_orbit hV a
    · intro ha
      exact ⟨orbit_subset hV hx ha, orbit_eq_of_mem hV ha⟩
  rw [this, card_orbit fun e => hc (e ▸ hx)]

/-- `P⁻` of similar patterns has the same symmetricity. -/
theorem symQ_core {V W : Finset P} (hV : V.Nonempty) (h : DirectSim V W) :
    symQ (core W) = symQ (core V) := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  have e : core (V.image (dirSim r θ b)) = (core V).image (dirSim r θ b) := by
    unfold core
    rw [centroid_dirSim hr θ b hV, Finset.image_erase (dirSim_inj hr θ b)]
  rw [e]
  rcases (core V).eq_empty_or_nonempty with h0 | h0
  · rw [h0, Finset.image_empty]
  · exact symQ_directSim h0 ⟨r, hr, θ, b, rfl⟩

/-- A pattern similar to a central pattern is central. -/
theorem central_directSim {V W : Finset P} (hV : V.Nonempty) (h : DirectSim V W)
    (hc : Central V) : Central W := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  unfold Central
  rw [centroid_dirSim hr θ b hV]
  exact Finset.mem_image_of_mem _ hc

/-- If the coloured configuration has a symmetry of order `q`, then `q` divides `q(L(Γ)⁻)`. -/
theorem dvd_core {k c : ℕ} {x : Fin k → P × Fin c} {q : ℕ} (hq : 1 ≤ q)
    (h : CSym x q) : q ∣ symQ (core (pts x)) := by
  rcases Nat.lt_or_ge q 2 with h1 | h2
  · rw [show q = 1 by omega]; exact one_dvd _
  rcases (core (pts x)).eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp [symQ, centroid]
  have hi : (core (pts x)).image (rotAbout (centroid (pts x)) (2 * Real.pi / q)) =
      core (pts x) := by
    have := Finset.image_erase (rot_injective (centroid (pts x)) (2 * Real.pi / q)) (pts x)
      (centroid (pts x))
    rw [h.image, rot_centre] at this
    exact this
  have hz := centroid_of_inv h0 (cos_ne_one h2) hi
  refine dvd_symQ h0 ?_ hq ?_
  · rw [hz]; exact Finset.notMem_erase _ _
  · unfold IsRotSym; rw [hz]; exact hi

/-! ## One round -/

section Round
variable {k c : ℕ}

/-- The points and colours after one round with the frames `F`, for the rule `f`. -/
def nx (F : Fin k → Frame) (f : LightView .weak (Fin c) k → (ℕ → Bool) × Fin c × P)
    (x : Fin k → P × Fin c) (i : Fin k) : P × Fin c :=
  ((F i).toGlobal (f (viewOf (F i) x i)).2.2, (f (viewOf (F i) x i)).2.1)

theorem map_perm {β : Type} (σ : Equiv.Perm (Fin k)) (g : Fin k → β) :
    (Finset.univ.val.map fun j => g (σ j)) = Finset.univ.val.map g := by
  have := congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [Finset.map_val] at this
  conv_rhs => rw [← this, Multiset.map_map]
  rfl

variable {σ : Equiv.Perm (Fin k)} {z : P} {θ : ℝ} {F : Fin k → Frame}
  (f : LightView .weak (Fin c) k → (ℕ → Bool) × Fin c × P) {x x₀ : Fin k → P × Fin c}

/-- **One round keeps the symmetry**, if the frames of `i` and `σ i` differ by the rotation. -/
theorem nx_rot (hL : ∀ i p, (F (σ i)).toLocal (rotAbout z θ p) = (F i).toLocal p)
    (hG : ∀ i u, (F (σ i)).toGlobal u = rotAbout z θ ((F i).toGlobal u))
    (hx : ∀ i, x (σ i) = rotC z θ (x i)) (i : Fin k) :
    nx F f x (σ i) = rotC z θ (nx F f x i) := by
  have h1 : ∀ j, (F (σ i)).toLocal (x (σ j)).1 = (F i).toLocal (x j).1 := fun j => by
    rw [hx j]; exact hL i _
  have h2 : ∀ j, (x (σ j)).2 = (x j).2 := fun j => by rw [hx j]; rfl
  have hv : viewOf (F (σ i)) x (σ i) = viewOf (F i) x i := by
    unfold viewOf
    congr 1
    · exact h1 i
    · rw [← map_perm σ fun j => (F (σ i)).toLocal (x j).1]
      simp only [h1]
    · rw [h2]
    · rw [← map_perm σ fun j => ((F (σ i)).toLocal (x j).1, (x j).2)]
      simp only [h1, h2]
  unfold nx
  rw [hv, hG]
  rfl

/-- From distinct points, the rotation permutes the robots. -/
theorem exists_perm (hinj : Function.Injective fun i => (x₀ i).1)
    (h : (Finset.univ.val.map x₀).map (rotC z θ) = Finset.univ.val.map x₀) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, x₀ (σ i) = rotC z θ (x₀ i) := by
  have h1 : ∀ i, ∃ j, x₀ j = rotC z θ (x₀ i) := by
    intro i
    have : rotC z θ (x₀ i) ∈ Finset.univ.val.map x₀ := by
      rw [← h]
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩
  choose s hs using h1
  have hsi : Function.Injective s := by
    intro i j hij
    have h2 := (hs i).symm.trans ((congrArg x₀ hij).trans (hs j))
    exact hinj (rot_injective z θ (congrArg Prod.fst h2))
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsi), hs⟩

/-- A configuration that the robot permutation `σ` rotates by `2π/q` has a symmetry of order `q`:
the robots at the centre form degenerate `q`-gons, because `σ` has no short cycle. -/
theorem csym_of_perm (hk : 0 < k) {q : ℕ} (hq : 2 ≤ q)
    (hinj : Function.Injective fun i => (x₀ i).1) (hz : ∀ i, (x₀ i).1 ≠ z)
    (h₀ : ∀ i, x₀ (σ i) = rotC z (2 * Real.pi / q) (x₀ i))
    (hx : ∀ i, x (σ i) = rotC z (2 * Real.pi / q) (x i)) :
    CSym x q ∧ centroid (pts x) = z := by
  have hcos := cos_ne_one hq
  have hM : (Finset.univ.val.map x).map (rotC z (2 * Real.pi / q)) = Finset.univ.val.map x := by
    rw [Multiset.map_map, ← map_perm σ x]
    exact Multiset.map_congr rfl fun i _ => (hx i).symm
  -- a set of robots that `σ` keeps gives a set of start points that the rotation keeps
  have hset : ∀ (y : Fin k → P × Fin c) (T : Finset (Fin k)),
      (∀ i, y (σ i) = rotC z (2 * Real.pi / q) (y i)) → (∀ i, i ∈ T ↔ σ i ∈ T) →
      (T.image fun i => (y i).1).image (rotAbout z (2 * Real.pi / q)) =
        T.image fun i => (y i).1 := by
    intro y T hy hT
    ext p
    simp only [Finset.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨σ i, (hT i).1 hi, by rw [hy]; rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨σ.symm i, (hT _).2 (by rwa [Equiv.apply_symm_apply]), ?_⟩
      have := hy (σ.symm i)
      rw [Equiv.apply_symm_apply] at this
      rw [this]; rfl
  have hc : centroid (pts x) = z :=
    centroid_of_inv ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hk⟩)⟩ hcos
      (hset x Finset.univ hx fun i => by simp)
  refine ⟨⟨by rw [hc]; exact hM, fun a => ?_⟩, hc⟩
  rw [hc]
  set T := Finset.univ.filter fun i => x i = (z, a) with hT
  have hTσ : ∀ i, i ∈ T ↔ σ i ∈ T := by
    intro i
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, hx i]
    constructor
    · intro h
      rw [h]
      exact Prod.ext (rot_centre z _) rfl
    · intro h
      exact Prod.ext (rot_injective z _ ((congrArg Prod.fst h).trans (rot_centre z _).symm))
        (show (x i).2 = a from congrArg Prod.snd h)
  rcases T.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; exact dvd_zero _
  have hU := hset x₀ T h₀ hTσ
  have hUne := h0.image fun i => (x₀ i).1
  have hUc := centroid_of_inv hUne hcos hU
  have hfree : centroid (T.image fun i => (x₀ i).1) ∉ T.image fun i => (x₀ i).1 := by
    rw [hUc]
    intro hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
    exact hz i hi
  rw [← Finset.card_image_of_injective T hinj]
  exact (dvd_symQ hUne hfree (by omega) (by unfold IsRotSym; rw [hUc]; exact hU)).trans
    (symQ_dvd_card hUne hfree)

/-- **The frames of the proof of Lemma 1**: they depend only on the start, and under them every
later configuration has every symmetry of the start. -/
theorem symmetric_frames (hk : 0 < k) (hinj : Function.Injective fun i => (x₀ i).1) {q : ℕ}
    (hq : 1 ≤ q) (h : CSym x₀ q) :
    ∀ y : ℕ → Fin k → P × Fin c, y 0 = x₀ →
      (∀ t, y (t + 1) = nx (fun i => cFrame (centroid (pts x₀)) (x₀ i).1) f (y t)) →
      ∀ t, CSym (y t) q := by
  intro y h0 hy t
  rcases Nat.lt_or_ge q 2 with h1 | h2
  · rw [show q = 1 by omega]; exact csym_one _
  have hz := h.centre_free hinj h2
  obtain ⟨σ, hσ⟩ := exists_perm hinj h.1
  refine (csym_of_perm hk h2 hinj hz hσ (?_ : ∀ i, y t (σ i) = _)).1
  induction t with
  | zero => rw [h0]; exact hσ
  | succ t ih =>
    rw [hy]
    refine nx_rot f (fun i p => ?_) (fun i u => ?_) ih
    · rw [hσ i]; exact cFrame_toLocal (hz i) _ p
    · rw [hσ i]; exact cFrame_toGlobal (hz i) _ u

/-! ## Two robots of one class that have met -/

/-- Some robot has met its image under `σ`. -/
def Met (σ : Equiv.Perm (Fin k)) (x : Fin k → P × Fin c) : Prop := ∃ i, σ i ≠ i ∧ x i = x (σ i)

/-- The frames for case (3): those of Lemma 1 until some robot meets its image, then one common
frame. -/
def mFrames (σ : Equiv.Perm (Fin k)) (F : Fin k → Frame) (x : Fin k → P × Fin c) : Fin k → Frame :=
  if Met σ x then fun _ => compassFrame else F

theorem met_step (h : Met σ x) : Met σ (nx (mFrames σ F x) f x) := by
  have hF : mFrames σ F x = fun _ => compassFrame := by unfold mFrames; rw [ite_eq_left h]
  obtain ⟨i, hi, hc⟩ := h
  refine ⟨i, hi, ?_⟩
  have hv : viewOf compassFrame x i = viewOf compassFrame x (σ i) := by unfold viewOf; rw [hc]
  rw [hF]
  unfold nx
  dsimp only
  rw [hv]

theorem met_card (h : Met σ x) : (pts x).card < k := by
  obtain ⟨i, hi, hc⟩ := h
  refine lt_of_le_of_ne (Finset.card_image_le.trans (by simp)) fun he => hi ?_
  have h1 := Finset.card_image_iff.1 (he.trans (by simp : k = (Finset.univ : Finset (Fin k)).card))
  exact (h1 (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ (σ i)))
    (congrArg Prod.fst hc)).symm

end Round

/-! ## The runs of the engine -/

/-- The adversary that gives the frames `A x` in the configuration `x`. -/
def advOf {k c : ℕ} (A : (Fin k → P × Fin c) → Fin k → Frame) (x : Fin k → P × Fin c) :
    PlaneAdv k := ⟨A x, fun _ => 1⟩

/-- The FSYNC rigid execution with the frames `A`. -/
def execOf {k : ℕ} (alg : PlaneAlgo axesFS k) (A : (Fin k → P × Fin alg.c) → Fin k → Frame)
    (c₀ : Cf .fsync .rigid k alg) :
    Execution (PlaneAlgo.system axesFS alg) (PlaneAlgo.algorithm axesFS alg) :=
  fsyncExec (s := .fsync) (m := .rigid) alg (fun c => advOf A fun j => (c j).1) c₀

/-- One round of the execution is the map `nx`. -/
theorem execOf_next {k : ℕ} (alg : PlaneAlgo axesFS k)
    (A : (Fin k → P × Fin alg.c) → Fin k → Frame) (c₀ : Cf .fsync .rigid k alg) (t : ℕ) :
    (fun j => ((execOf alg A c₀).conf (t + 1) j).1) =
      nx (A fun j => ((execOf alg A c₀).conf t j).1) alg.compute
        (fun j => ((execOf alg A c₀).conf t j).1) :=
  funext fun i => step_all (s := .fsync) (m := .rigid) alg
    (advOf A fun j => ((execOf alg A c₀).conf t j).1) ((execOf alg A c₀).conf t) i

/-- **Lemma 1** ([Das2020Luminous] p. 90581), from distinct points and with any colours.  For every
algorithm there is an FSYNC execution with rigid moves, frames of one chirality and one unit, in
which `q_c(Γ')` is a multiple of `q_c(Γ)` for every configuration `Γ'` reached.  So no algorithm can
be sure to form a configuration where `q_c(Γ')/q_c(Γ)` is not an integer. -/
theorem lemma1 {k : ℕ} (hk : 0 < k) (alg : PlaneAlgo axesFS k) (c₀ : Cf .fsync .rigid k alg)
    (hinj : Function.Injective fun i => (c₀ i).1.1) :
    ∃ e : Execution (PlaneAlgo.system axesFS alg) (PlaneAlgo.algorithm axesFS alg),
      e.conf 0 = c₀ ∧ (∀ t, e.sched t = Set.univ) ∧
      (∀ t i, ((e.adv t).frames i).R.det = 1 ∧ ((e.adv t).frames i).scale = 1) ∧
      ∀ t, qc (fun i => (c₀ i).1) ∣ qc (fun i => (e.conf t i).1) := by
  let x₀ : Fin k → P × Fin alg.c := fun i => (c₀ i).1
  let A : (Fin k → P × Fin alg.c) → Fin k → Frame :=
    fun _ i => cFrame (centroid (pts x₀)) (x₀ i).1
  refine ⟨execOf alg A c₀, rfl, fun _ => rfl, fun _ _ => ⟨cFrame_det _ _, rfl⟩, fun t => ?_⟩
  exact dvd_qc hk (one_le_qc hk x₀) (symmetric_frames alg.compute hk hinj (one_le_qc hk x₀)
    (csym_qc hk x₀) (fun t j => ((execOf alg A c₀).conf t j).1) rfl (execOf_next alg A c₀) t)

/-! ## Theorem 2 -/

/-- If a program performs the sequence, it does so in the run with the frames `A`. -/
theorem formed_of_solves (w : SeqWorld) (prog : SeqProgram axesFS w.1)
    (h : SeqSolves axesFS goalLA partsFS .direct prog w)
    (A : (Fin w.1 → P × Fin (prog.at w.2.2.data).c) → Fin w.1 → Frame)
    (hA : ∀ x i, (A x i).R.det = 1 ∧ (A x i).scale = 1) :
    ∃ y : ℕ → Fin w.1 → P × Fin (prog.at w.2.2.data).c,
      y 0 = (fun i => (w.2.2.start i, (prog.at w.2.2.data).initLight)) ∧
      (∀ t, y (t + 1) = nx (A (y t)) (prog.at w.2.2.data).compute (y t)) ∧
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i,
        DirectSim (w.2.2.seq ⟨i % w.2.1, Nat.mod_lt i w.2.2.length⟩) (pts (y (τ i))) := by
  have h' := h rfl
  rw [ite_eq_right no_events_FS] at h'
  let c₀ := PlaneInstance.initialConf axesFS (prog.at w.2.2.data) rfl w.2.2.planeInstance
  let e := execOf (prog.at w.2.2.data) A c₀
  obtain ⟨τ, hτ, hq⟩ := h' ⟨e.conf, e.sched, e.adv⟩ rfl (fun _ => rfl)
    (Parts.frames_of_one partsFS
      (fun t i => mem_chiralityFrames_similarity.2 (hA _ i).1) (fun t i => (hA _ i).2))
    (fun _ _ => rfl)
  exact ⟨fun t j => (e.conf t j).1, rfl, execOf_next (prog.at w.2.2.data) A c₀, τ, hτ, hq⟩

/-- **Theorem 2 (1)**, p. 90581: `n` robots occupy at most `n` points. -/
theorem case_size (w : SeqWorld) (a : Fin w.2.1) (ha : w.1 < (w.2.2.seq a).card)
    (prog : SeqProgram axesFS w.1) : ¬ SeqSolves axesFS goalLA partsFS .direct prog w := by
  intro h
  obtain ⟨y, -, -, τ, -, hf⟩ := formed_of_solves w prog h (fun _ _ => compassFrame)
    (fun _ _ => ⟨by simp [compassFrame], rfl⟩)
  have h1 := card_directSim (hf a.1)
  simp only [Nat.mod_eq_of_lt a.2, Fin.eta] at h1
  have h2 : (pts (y (τ a.1))).card ≤ w.1 := Finset.card_image_le.trans (by simp)
  omega

/-- The start, all robots with colour `a`. -/
theorem start_csym (w : SeqWorld) (hk : 0 < w.1) {c : ℕ} (a : Fin c) :
    CSym (fun i => (w.2.2.start i, a)) (symQ (startSet w)) := by
  have h := csym_symQ (x := fun i => (w.2.2.start i, a)) hk w.2.2.startDistinct (fun _ => rfl)
  convert h using 2
  ext p
  simp [pts, points, startSet]

theorem start_pos (w : SeqWorld) (hk : 0 < w.1) : 1 ≤ symQ (startSet w) :=
  one_le_symQ ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, hk⟩)⟩

/-- **Theorem 2 (2)**, p. 90581: `q(S_j⁻)` must be a multiple of `q(Γ)`. -/
theorem case_sym (w : SeqWorld) (hk : 0 < w.1) (j : Fin w.2.1)
    (hj : ¬ symQ (startSet w) ∣ symQ (core (w.2.2.seq j)))
    (prog : SeqProgram axesFS w.1) : ¬ SeqSolves axesFS goalLA partsFS .direct prog w := by
  intro h
  let x₀ : Fin w.1 → P × Fin (prog.at w.2.2.data).c :=
    fun i => (w.2.2.start i, (prog.at w.2.2.data).initLight)
  obtain ⟨y, h0, hy, τ, -, hf⟩ := formed_of_solves w prog h
    (fun _ i => cFrame (centroid (pts x₀)) (x₀ i).1) (fun _ _ => ⟨cFrame_det _ _, rfl⟩)
  have h1 := symmetric_frames (x₀ := x₀) _ hk w.2.2.startDistinct (start_pos w hk)
    (start_csym w hk _) y h0 hy (τ j.1)
  have h2 := symQ_core (w.2.2.nonempty _) (hf j.1)
  simp only [Nat.mod_eq_of_lt j.2, Fin.eta] at h2
  exact hj (h2 ▸ dvd_core (start_pos w hk) h1)

/-- **Theorem 2 (3) by size**, p. 90581, proof p. 90582: with `q(Γ) > 1`, a sequence with a central
pattern and a pattern of `n` points cannot be performed.  The source also assumes a non-central
pattern, which is not needed. -/
theorem case_mixed (w : SeqWorld) (hk : 0 < w.1) (hq : 1 < symQ (startSet w)) (a b : Fin w.2.1)
    (ha : Central (w.2.2.seq a)) (hb : (w.2.2.seq b).card = w.1)
    (prog : SeqProgram axesFS w.1) : ¬ SeqSolves axesFS goalLA partsFS .direct prog w := by
  intro h
  let x₀ : Fin w.1 → P × Fin (prog.at w.2.2.data).c :=
    fun i => (w.2.2.start i, (prog.at w.2.2.data).initLight)
  have hinj : Function.Injective fun i => (x₀ i).1 := w.2.2.startDistinct
  have hs : CSym x₀ (symQ (startSet w)) := start_csym w hk _
  have hz := hs.centre_free hinj hq
  obtain ⟨σ, hσ⟩ := exists_perm hinj hs.1
  have hσne : ∀ i, σ i ≠ i := fun i e => cos_ne_one hq
    (cos_eq_one_of_fixed (hz i) (by
      have := congrArg Prod.fst (hσ i)
      rw [e] at this
      exact this.symm))
  let F : Fin w.1 → Frame := fun i => cFrame (centroid (pts x₀)) (x₀ i).1
  obtain ⟨y, h0, hy, τ, hτ, hf⟩ := formed_of_solves w prog h (mFrames σ F) (fun x i => by
    unfold mFrames
    split_ifs
    · exact ⟨by simp [compassFrame], rfl⟩
    · exact ⟨cFrame_det _ _, rfl⟩)
  have hinv : ∀ t, (∀ i, y t (σ i) =
      rotC (centroid (pts x₀)) (2 * Real.pi / symQ (startSet w)) (y t i)) ∨ Met σ (y t) := by
    intro t
    induction t with
    | zero => left; rw [h0]; exact hσ
    | succ t ih =>
      by_cases hm : Met σ (y t)
      · right; rw [hy]; exact met_step _ hm
      · left
        have hF : mFrames σ F (y t) = F := by unfold mFrames; rw [ite_eq_right hm]
        rw [hy, hF]
        refine nx_rot _ (fun i p => ?_) (fun i u => ?_) (ih.resolve_right hm)
        · show (cFrame _ (x₀ (σ i)).1).toLocal _ = _
          rw [hσ i]; exact cFrame_toLocal (hz i) _ p
        · show (cFrame _ (x₀ (σ i)).1).toGlobal _ = _
          rw [hσ i]; exact cFrame_toGlobal (hz i) _ u
  have hlater : ∀ t d, Met σ (y t) → Met σ (y (t + d)) := by
    intro t d hm
    induction d with
    | zero => exact hm
    | succ d ih => rw [← Nat.add_assoc, hy]; exact met_step _ ih
  have hm := w.2.2.length
  -- when the central pattern is formed, a robot at the centre has met its image
  have hmet : Met σ (y (τ a.1)) := by
    by_contra hn
    have hS := (hinv (τ a.1)).resolve_right hn
    have hc := (csym_of_perm hk hq hinj hz hσ hS).2
    have h1 := hf a.1
    simp only [Nat.mod_eq_of_lt a.2, Fin.eta] at h1
    have h2 := central_directSim (w.2.2.nonempty a) h1 ha
    unfold Central at h2
    rw [hc] at h2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h2
    refine hn ⟨i, hσne i, ?_⟩
    rw [hS i]
    refine Prod.ext ?_ rfl
    show (y (τ a.1) i).1 = rotAbout _ _ (y (τ a.1) i).1
    rw [show (y (τ a.1) i).1 = centroid (pts x₀) from hi, rot_centre]
  -- the pattern with `n` points is formed again later
  have hI : (b.1 + w.2.1 * (a.1 + 1)) % w.2.1 = b.1 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have hle : τ a.1 ≤ τ (b.1 + w.2.1 * (a.1 + 1)) := by
    refine hτ.monotone ?_
    have : a.1 + 1 ≤ w.2.1 * (a.1 + 1) := Nat.le_mul_of_pos_left _ hm
    omega
  have h3 := hlater _ (τ (b.1 + w.2.1 * (a.1 + 1)) - τ a.1) hmet
  rw [Nat.add_sub_cancel' hle] at h3
  have h4 := met_card h3
  have h5 := card_directSim (hf (b.1 + w.2.1 * (a.1 + 1)))
  simp only [hI, Fin.eta] at h5
  omega

/-- **Theorem 2** of [Das2020Luminous], p. 90581, with case (3) read by size: FSYNC, rigid moves,
every program and every palette. -/
theorem theorem2 : Theorem2 := by
  rintro w hk (⟨i, hi⟩ | ⟨j, hj⟩ | ⟨⟨⟨a, ha⟩, -⟩, hq, b, hb⟩) prog
  · exact case_size w i hi prog
  · exact case_sym w hk j hj prog
  · exact case_mixed w hk hq a b ha hb prog

end
end MobilityMatters.Survey.PatternSequences.Lights.Impossibility
