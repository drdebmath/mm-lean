module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Variant `k-grouping/no-compass`

Survey: `n` robots (points of the plane, initially at distinct positions) must form `k`
size-balanced groups, each converging, with different groups more than `2η` apart. Model
(Efrima–Peleg 2009, Section 1): FSYNC, oblivious, anonymous robots, each reading the snapshot
(with multiplicities) in its own local coordinate system; **no compass**: the local coordinate
systems share no axis, no orientation and no unit of length. Here a frame is `z ↦ p + u z`
with `u ≠ 0` (origin at the robot, any rotation and unit), chosen by the adversary and fixed;
moves are rigid. Allowing the adversary also reflections would only make it stronger, so the
lower bound holds a fortiori. Algorithms are deterministic maps view ↦ destination.

Goal (`Goal`): for the fixed `η`, for every `0 < ε ≤ η` there is `T` such that for all `t > T` the
robots split into `k` groups of `n/k` robots, within `ε` inside a group (strictly), and more
than `2η` apart across groups.

| source | Lean name | status |
|---|---|---|
| Efrima–Peleg 2009, Prop. 3.3 (p. 1362): Partition(n,k) is unsolvable in no-compass FSYNC for k > 1 | `no_compass_unsolvable` (for `1 < k < n`, `k ∣ n`; every `η > 0`: `no_compass_unsolvable_every_eta`) | PROVED (the paper's proof uses the regular `n`-gon; the case `k = n` is excluded, see caveat) |
| non-vacuity: some algorithm meets the goal in the same model (`k = 1`, convergence: move to the centre of gravity) | `centroid_solves_one_group` | PROVED |
| the same, `k = n` (singleton groups): the "stay" algorithm | — | STATED ONLY (not needed) |
| Prop. 3.4 (axes-only, `n=4,k=2`), Prop. 3.1, 3.2, 3.5, randomized algorithms (Section 2.3) | — | STATED ONLY |

Caveat: for `k = n` (groups of one robot) the paper's statement `k > 1` is false as written
in the model above: proximity is vacuous and the robots may simply stay on a start whose
minimum distance exceeds `2η`; so the Lean theorem requires `k < n` (group size `n/k ≥ 2`).

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), the proof engine of generated rows. `Survey.KGrouping.NoCompassRows` bridges the generated model `model_no_compass` to this engine (`bExec_positions`, `bridge_step`) and proves record `k-grouping/no-compass/lower_bound/Efrima2009Partition` (`Claims.k_grouping.obligation_lb_Efrima2009Partition_no_compass_0`, as `obligation_lb_Efrima2009Partition_no_compass_0_proved`) and record `k-grouping/no-compass/optimality/time` (`obligation_optimal_time_no_compass_proved`).
-/

namespace MobilityMatters.Variants.KGrouping.NoCompass

open Complex

abbrev Config (n : ℕ) := Fin n → ℂ

/-- The robots' local frames: robot `i` has origin its position, and `z ↦ P i + u i * z`. -/
structure Frames (n : ℕ) where
  u : Fin n → ℂ
  u_ne : ∀ i, u i ≠ 0

/-- The snapshot of robot `i` (a multiset, so multiplicities are seen), in its local frame. -/
noncomputable def view {n : ℕ} (F : Frames n) (P : Config n) (i : Fin n) : Multiset ℂ :=
  Finset.univ.val.map (fun j => (P j - P i) / F.u i)

/-- A deterministic oblivious algorithm: snapshot to destination, both in local coordinates. -/
abbrev Algo := Multiset ℂ → ℂ

/-- One FSYNC round (rigid moves). -/
noncomputable def step {n : ℕ} (A : Algo) (F : Frames n) (P : Config n) : Config n :=
  fun i => P i + F.u i * A (view F P i)

/-- The execution from `P0`. -/
noncomputable def exec {n : ℕ} (A : Algo) (F : Frames n) (P0 : Config n) : ℕ → Config n
  | 0 => P0
  | t + 1 => step A F (exec A F P0 t)

/-- The goal `Partition(n,k)` with separation parameter `η`. -/
def Goal (n k : ℕ) (η : ℝ) (P : ℕ → Config n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ η → ∃ T : ℕ, ∀ t, T < t → ∃ g : Fin n → Fin k,
    (∀ s, (Finset.univ.filter (fun i => g i = s)).card = n / k) ∧
    (∀ i j, g i = g j → dist (P t i) (P t j) < ε) ∧
    (∀ i j, g i ≠ g j → 2 * η < dist (P t i) (P t j))

/-- `A` solves `Partition(n,k)` with parameter `η`: from every start with distinct positions
and all frames. -/
def Solves (n k : ℕ) (η : ℝ) (A : Algo) : Prop :=
  ∀ (P0 : Config n) (F : Frames n), Function.Injective P0 → Goal n k η (exec A F P0)

/-! ### The regular polygon -/

/-- The primitive `n`-th root of unity. -/
noncomputable def ω (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)

lemma ω_prim {n : ℕ} (h : n ≠ 0) : IsPrimitiveRoot (ω n) n := Complex.isPrimitiveRoot_exp n h

lemma ω_pow_n {n : ℕ} (h : n ≠ 0) : ω n ^ n = 1 := (ω_prim h).pow_eq_one

lemma ω_ne_zero (n : ℕ) : ω n ≠ 0 := Complex.exp_ne_zero _

lemma norm_ω {n : ℕ} (h : n ≠ 0) : ‖ω n‖ = 1 := (ω_prim h).norm'_eq_one h

/-- The configuration `i ↦ ω^i q`: a regular `n`-gon of radius `‖q‖` (a point if `q = 0`). -/
noncomputable def sym (n : ℕ) (q : ℂ) : Config n := fun i => ω n ^ (i : ℕ) * q

lemma ω_pow_add [NeZero n] (i j : Fin n) : ω n ^ ((i + j : Fin n) : ℕ) = ω n ^ (i : ℕ) * ω n ^ (j : ℕ) := by
  rw [Fin.val_add, ← pow_eq_pow_mod _ (ω_pow_n (NeZero.ne n)), pow_add]

/-- All robots of `sym n q` have the same snapshot, when frames are `u i = ω^i`. -/
lemma view_sym [NeZero n] (q : ℂ) (F : Frames n) (hF : ∀ i, F.u i = ω n ^ (i : ℕ)) (i : Fin n) :
    view F (sym n q) i = view F (sym n q) 0 := by
  unfold view
  have h0 : ω n ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (ω_ne_zero n)
  conv_lhs => rw [← Multiset.map_univ_val_equiv (Equiv.addLeft i), Multiset.map_map]
  congr 1
  funext j
  simp only [Function.comp, Equiv.coe_addLeft, sym, hF, ω_pow_add, Fin.val_zero, pow_zero,
    one_mul]
  field_simp

/-- Rotation symmetry is preserved by every round. -/
lemma exec_sym [NeZero n] (A : Algo) (F : Frames n) (hF : ∀ i, F.u i = ω n ^ (i : ℕ)) (q : ℂ) :
    ∀ t, ∃ q', exec A F (sym n q) t = sym n q' := by
  intro t
  induction t with
  | zero => exact ⟨q, rfl⟩
  | succ t ih =>
    obtain ⟨q', h⟩ := ih
    refine ⟨q' + A (view F (sym n q') 0), ?_⟩
    funext i
    simp only [exec, step, h, view_sym q' F hF i, hF, sym]
    ring

/-! ### Distances in the polygon -/

lemma sq_norm_exp_sub_one (x : ℝ) : ‖Complex.exp (x * Complex.I) - 1‖ ^ 2 = 2 - 2 * Real.cos x := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq x]

lemma ω_pow_eq (n j : ℕ) : ω n ^ j = Complex.exp (((2 * Real.pi / n * j : ℝ)) * Complex.I) := by
  unfold ω
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma cos_le_of_lt {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    Real.cos (2 * Real.pi / n * j) ≤ Real.cos (2 * Real.pi / n * 1) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (hj.trans hjn)
  have hπ := Real.pi_pos
  have hθ : 0 < 2 * Real.pi / n := by positivity
  rcases le_or_gt (2 * j) n with h | h
  · have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h2 : (2 * j : ℝ) ≤ n := by exact_mod_cast h
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · calc 2 * Real.pi / n * j ≤ 2 * Real.pi / n * (n / 2) := by gcongr; linarith
        _ = Real.pi := by field_simp
    · nlinarith
  · have h2 : ((n : ℝ) < 2 * j) := by exact_mod_cast h
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    have e : 2 * Real.pi / n * ((n - j : ℕ) : ℝ) = 2 * Real.pi - 2 * Real.pi / n * j := by
      rw [Nat.cast_sub hjn.le]; field_simp
    have : Real.cos (2 * Real.pi / n * j) = Real.cos (2 * Real.pi / n * ((n - j : ℕ) : ℝ)) := by
      rw [e, Real.cos_two_pi_sub]
    rw [this]
    have hnj : 0 < n - j := by omega
    have h1 : (1 : ℝ) ≤ ((n - j : ℕ) : ℝ) := by exact_mod_cast hnj
    have h3 : (2 * ((n - j : ℕ) : ℝ)) ≤ n := by
      have : 2 * (n - j) ≤ n := by omega
      exact_mod_cast this
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · calc 2 * Real.pi / n * ((n - j : ℕ) : ℝ) ≤ 2 * Real.pi / n * (n / 2) := by gcongr; linarith
        _ = Real.pi := by field_simp
    · nlinarith

lemma norm_ω_sub_one_le {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    ‖ω n - 1‖ ≤ ‖ω n ^ j - 1‖ := by
  have h1 : ω n = Complex.exp (((2 * Real.pi / n * 1 : ℝ)) * Complex.I) := by
    have := ω_pow_eq n 1
    rw [pow_one] at this
    simpa using this
  have := cos_le_of_lt hj hjn
  have e1 : ‖ω n - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi / n * 1) := by
    rw [h1]; exact sq_norm_exp_sub_one _
  have e2 : ‖ω n ^ j - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi / n * j) := by
    rw [ω_pow_eq]; exact sq_norm_exp_sub_one _
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (two_ne_zero), e1, e2]
  linarith

/-! ### The impossibility -/

/-- In the regular polygon (or a point) no partition into `k` groups, `1 < k < n`, with
proximity `< η` and separation `> 2η` exists. -/
lemma no_partition_sym [NeZero n] {k : ℕ} (hk : 1 < k) (hkn : k < n) (hdiv : k ∣ n)
    {η : ℝ} (hη : 0 < η) (q : ℂ) (g : Fin n → Fin k)
    (hsize : ∀ s, (Finset.univ.filter (fun i => g i = s)).card = n / k)
    (hprox : ∀ i j, g i = g j → dist (sym n q i) (sym n q j) < η)
    (hsep : ∀ i j, g i ≠ g j → 2 * η < dist (sym n q i) (sym n q j)) : False := by
  have hn : n ≠ 0 := NeZero.ne n
  have hk0 : 0 < k := by omega
  -- the group of robot 0 has size `n/k ≥ 2`, so it holds some `j ≠ 0`
  set s0 : Fin k := g ⟨0, Nat.pos_of_ne_zero hn⟩ with hs0
  have hm : 2 ≤ n / k := by
    obtain ⟨m, hm⟩ := hdiv
    rw [hm, Nat.mul_div_cancel_left _ hk0]
    by_contra hlt
    have : m ≤ 1 := by omega
    have : m = 1 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; omega
      · omega
    subst this; omega
  have hex : ∃ j : Fin n, (j : ℕ) ≠ 0 ∧ g j = s0 := by
    by_contra hcon
    push Not at hcon
    have hsub : Finset.univ.filter (fun i => g i = s0) ⊆ {⟨0, Nat.pos_of_ne_zero hn⟩} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hne
      have : (i : ℕ) ≠ 0 := fun h => hne (by simpa using Fin.ext h)
      exact hcon i this hi
    have := Finset.card_le_card hsub
    rw [hsize] at this
    simp at this
    omega
  obtain ⟨j, hj0, hjs⟩ := hex
  have hjn : (j : ℕ) < n := j.isLt
  have hj : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
  -- d(0,j) < η and d(a, a+1) ≤ d(0,j)
  have hd0 : dist (sym n q ⟨0, Nat.pos_of_ne_zero hn⟩) (sym n q j) < η :=
    hprox _ _ hjs.symm
  have hdist0 : dist (sym n q ⟨0, Nat.pos_of_ne_zero hn⟩) (sym n q j) =
      ‖q‖ * ‖ω n ^ (j : ℕ) - 1‖ := by
    rw [dist_eq_norm]
    simp only [sym, pow_zero, one_mul]
    rw [show q - ω n ^ (j : ℕ) * q = -((ω n ^ (j : ℕ) - 1) * q) by ring, norm_neg, norm_mul]
    ring
  have hstep : ∀ a b : Fin n, (b : ℕ) = a + 1 →
      dist (sym n q a) (sym n q b) = ‖q‖ * ‖ω n - 1‖ := by
    intro a b hab
    rw [dist_eq_norm]
    simp only [sym, hab, pow_succ]
    rw [show ω n ^ (a : ℕ) * q - ω n ^ (a : ℕ) * ω n * q
        = -(ω n ^ (a : ℕ) * ((ω n - 1) * q)) by ring, norm_neg, norm_mul, norm_mul,
      norm_pow, norm_ω hn, one_pow, one_mul]
    ring
  have hle : ‖q‖ * ‖ω n - 1‖ ≤ ‖q‖ * ‖ω n ^ (j : ℕ) - 1‖ :=
    mul_le_mul_of_nonneg_left (norm_ω_sub_one_le hj hjn) (norm_nonneg _)
  have hclose : ‖q‖ * ‖ω n - 1‖ < η := by linarith
  -- chain: every robot is in group `s0`
  have hall : ∀ a : ℕ, ∀ ha : a < n, g ⟨a, ha⟩ = s0 := by
    intro a
    induction a with
    | zero => intro ha; rfl
    | succ a ih =>
      intro ha
      have ih' := ih (by omega)
      by_contra hne
      have hne' : g ⟨a, by omega⟩ ≠ g ⟨a + 1, ha⟩ := by rw [ih']; exact fun h => hne h.symm
      have := hsep _ _ hne'
      rw [hstep ⟨a, by omega⟩ ⟨a + 1, ha⟩ rfl] at this
      linarith
  have hcard : (Finset.univ.filter (fun i => g i = s0)).card = n := by
    have : Finset.univ.filter (fun i => g i = s0) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall i i.isLt
    rw [this]; simp
  have := hsize s0
  have hlt : n / k < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hk
  omega

/-- The regular `n`-gon with distinct positions. -/
lemma sym_one_injective {n : ℕ} (hn : n ≠ 0) : Function.Injective (sym n 1) := by
  intro a b h
  simp only [sym, mul_one] at h
  exact Fin.ext ((ω_prim hn).pow_inj a.isLt b.isLt h)

/-- **Efrima–Peleg 2009, Proposition 3.3**, for every `η > 0`: no deterministic algorithm
solves `Partition(n,k)` in the no-compass FSYNC model (`k ∣ n`, `1 < k < n`). The adversary
starts the robots on the regular `n`-gon with frames rotated about the centre. -/
theorem no_compass_unsolvable_every_eta [NeZero n] {k : ℕ} (hk : 1 < k) (hkn : k < n)
    (hdiv : k ∣ n) (η : ℝ) (hη : 0 < η) (A : Algo) : ¬ Solves n k η A := by
  intro hsol
  let F : Frames n := ⟨fun i => ω n ^ (i : ℕ), fun i => pow_ne_zero _ (ω_ne_zero n)⟩
  have hF : ∀ i, F.u i = ω n ^ (i : ℕ) := fun _ => rfl
  have hgoal := hsol (sym n 1) F (sym_one_injective (NeZero.ne n)) η hη le_rfl
  obtain ⟨T, hT⟩ := hgoal
  obtain ⟨g, h1, h2, h3⟩ := hT (T + 1) (by omega)
  obtain ⟨q, hq⟩ := exec_sym A F hF 1 (T + 1)
  rw [hq] at h2 h3
  exact no_partition_sym hk hkn hdiv hη q g h1 h2 h3

/-- **Efrima–Peleg 2009, Proposition 3.3**: `Partition(n,k)` is unsolvable without compass. -/
theorem no_compass_unsolvable [NeZero n] {k : ℕ} (hk : 1 < k) (hkn : k < n) (hdiv : k ∣ n) :
    ¬ ∃ (η : ℝ) (A : Algo), 0 < η ∧ Solves n k η A := by
  rintro ⟨η, A, hη, hs⟩
  exact no_compass_unsolvable_every_eta hk hkn hdiv η hη A hs

/-! ### Non-vacuity: the goal is met by some algorithm (convergence, `k = 1`) -/

/-- Move to the centre of gravity of the snapshot. -/
noncomputable def centroid : Algo := fun ms => ms.sum / (Multiset.card ms : ℂ)

lemma centroid_step [NeZero n] (F : Frames n) (P : Config n) (i : Fin n) :
    step centroid F P i = (∑ j, P j) / n := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hu := F.u_ne i
  have hs : (view F P i).sum = ((∑ j, P j) - n * P i) / F.u i := by
    change ∑ j, (P j - P i) / F.u i = _
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp
  have hc : Multiset.card (view F P i) = n := by simp [view]
  simp only [step, centroid, hs, hc]
  field_simp
  ring

/-- Convergence (`k = 1`) is solved in the same no-compass model: after one round all robots
sit at the centre of gravity, whatever the frames. -/
theorem centroid_solves_one_group [NeZero n] : Solves n 1 1 centroid := by
  intro P0 F _ ε hε _
  refine ⟨0, fun t ht => ⟨fun _ => 0, ?_, ?_, ?_⟩⟩
  · intro s
    have : s = 0 := Subsingleton.elim _ _
    subst this
    simp [Nat.div_one]
  · -- all robots at the same point from round 1 on
    have hconst : ∀ t, ∃ c, ∀ i, exec centroid F P0 (t + 1) i = c := by
      intro t
      exact ⟨(∑ j, exec centroid F P0 t j) / n, fun i => centroid_step F _ i⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨c, hc⟩ := hconst t'
    intro i j _
    rw [hc i, hc j, dist_self]; exact hε
  · intro i j h; exact absurd (Subsingleton.elim _ _) h

end MobilityMatters.Variants.KGrouping.NoCompass
