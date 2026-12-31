module

public import MobilityMatters.Survey.Gathering.CrashMultiplicityImpossible
public import MobilityMatters.Formalization.Bound.Gathering.Crash
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

/-!
# gathering / crash: audited rows (hub task #771)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2019Crash] Thm 2 (Alg. 3), `obligation_Pattanayak2019Crash_crash_3_at_model` | `obligation_Pattanayak2019Crash_crash_3` | PROVED |
| the class of the row, `obligation_Pattanayak2019Crash_crash_3_at_model_inhabited` | `crash_3_inhabited` | PROVED |

**Declared deviations.** (1) The program is not Alg. 3 of the paper: the row asks for *some*
program, and Alg. 3 moves along circular arcs, which the model does not have. (2) Starts are the
source's legal starts (`FaultContracts.legalCrashStart`: at most one multiplicity point).
(3) A move covers at least the distance `1` (`.nonRigid 1`), the paper's fixed distance `S`.

**The program** (`destC`). The target `t` is the multiplicity point if there is one, else an
equivariant target (`target_fun`). A robot at `t` stays; a robot with nobody between it and `t` goes
to `t`; a blocked robot makes a small sidestep.

**The proof.**

* `target_exists`: a target that no robot position beats as a meeting point (`FS`), fixed by every
  symmetry: a best robot fixed by all symmetries; else the centroid, if a nontrivial rotation is a
  symmetry; else the midpoint of the closest best pair swapped by the only reflection.
* `rnd_sep`: in one round, robots at different points can only meet at `t`.
* `pairSum_step`, `pot_D`, `pot_M`: a potential drops by at least `1` whenever a free robot is
  stopped before `t`, so this happens finitely often.
* `side_strict`, `z2_sub`: a round with sidesteps and no arrival removes a quadruple from the
  finite set `Z2`, and small moves never add one.
* `arr_vv`: a lone arrival at an unoccupied `t` establishes the open condition `VV`, under which the
  target is occupied from then on. So the configuration is eventually constant (`run_gathers`), and
  then every correct robot is at the target.
* `frame_sim`, `robot_spec`, `crashAlgo_solves`: the bridge from the generated model to `ℂ`.
-/

namespace MobilityMatters.Survey.Gathering.RowsCrash

open MobilityMatters.Plane
open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

noncomputable section

section Potential

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of the distances from `y` to the robots. -/
def dsum (x : Fin k → E) (y : E) : ℝ := ∑ j, ‖y - x j‖

/-- The sum of the distances over the ordered pairs of robots: the potential. -/
def pairSum (x : Fin k → E) : ℝ := ∑ i, ∑ j, ‖x i - x j‖

omit [NormedSpace ℝ E] in
theorem pairSum_nonneg (x : Fin k → E) : 0 ≤ pairSum x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem pair_le_of_le {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) (u v t : E) :
    ‖(u + a • (t - u)) - (v + b • (t - v))‖ ≤ (1 - b) * ‖u - v‖ + (b - a) * ‖t - u‖ := by
  have e : (u + a • (t - u)) - (v + b • (t - v)) = (1 - b) • (u - v) + (b - a) • (u - t) := by
    module
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith),
    norm_sub_rev u t]

/-- Two robots that move towards `t` by the fractions `a` and `b`. -/
theorem pair_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (u v t : E) :
    ‖(u + a • (t - u)) - (v + b • (t - v))‖ ≤
      ‖u - v‖ - (a + b) * ‖u - v‖ + b * ‖t - u‖ + a * ‖t - v‖ := by
  have tri : ‖u - v‖ ≤ ‖t - u‖ + ‖t - v‖ := by
    have e : u - v = (t - v) - (t - u) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
  rcases le_total a b with h | h
  · have h1 := pair_le_of_le h hb1 u v t
    nlinarith [mul_le_mul_of_nonneg_left tri ha]
  · have h1 := pair_le_of_le h ha1 v u t
    rw [norm_sub_rev, norm_sub_rev v u] at h1
    nlinarith [mul_le_mul_of_nonneg_left tri hb]

/-- **The potential drops by the distance moved.** The robots move towards `t` by the fractions
`l j` (`0` for a robot that does not move), with the errors `e j` (the sidesteps); `t` is at least
as good a meeting point as the position of every robot that moves. -/
theorem pairSum_step (x : Fin k → E) (t : E) (l : Fin k → ℝ) (e : Fin k → E)
    (h0 : ∀ j, 0 ≤ l j) (h1 : ∀ j, l j ≤ 1) (ht : ∀ j, l j ≠ 0 → dsum x t ≤ dsum x (x j)) :
    pairSum (fun j => x j + l j • (t - x j) + e j) ≤
      pairSum x - 2 * ∑ j, l j * ‖t - x j‖ + 2 * k * ∑ j, ‖e j‖ := by
  classical
  have hp : ∀ i j, ‖(x i + l i • (t - x i) + e i) - (x j + l j • (t - x j) + e j)‖ ≤
      (‖x i - x j‖ - l i * ‖x i - x j‖ - l j * ‖x i - x j‖ + l j * ‖t - x i‖ + l i * ‖t - x j‖
        - (if i = j then 2 * (l i * ‖t - x i‖) else 0)) + (‖e i‖ + ‖e j‖) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, norm_zero, ite_true]
      have := norm_nonneg (e i)
      linarith
    · rw [show (x i + l i • (t - x i) + e i) - (x j + l j • (t - x j) + e j) =
        ((x i + l i • (t - x i)) - (x j + l j • (t - x j))) + (e i - e j) by abel]
      have b1 := pair_le (h0 i) (h0 j) (h1 i) (h1 j) (x i) (x j) t
      have b2 := norm_sub_le (e i) (e j)
      have b3 := norm_add_le ((x i + l i • (t - x i)) - (x j + l j • (t - x j))) (e i - e j)
      simp only [hij, ite_false]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hp i j
  have s1 : ∑ i, ∑ j, l i * ‖x i - x j‖ = ∑ i, l i * dsum x (x i) :=
    Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have s2 : ∑ i, ∑ j, l j * ‖x i - x j‖ = ∑ i, l i * dsum x (x i) := by
    rw [Finset.sum_comm, ← s1]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
  have s3 : ∑ i, ∑ j, l i * ‖t - x j‖ = (∑ i, l i) * dsum x t := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have s4 : ∑ i, ∑ j, l j * ‖t - x i‖ = (∑ i, l i) * dsum x t := by
    rw [Finset.sum_comm, s3]
  have s5 : ∑ i, ∑ j, (if i = j then 2 * (l i * ‖t - x i‖) else 0) =
      2 * ∑ i, l i * ‖t - x i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  have s6 : ∑ i : Fin k, ∑ j : Fin k, (‖e i‖ + ‖e j‖) = 2 * k * ∑ j, ‖e j‖ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have key : (∑ i, l i) * dsum x t ≤ ∑ i, l i * dsum x (x i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : l i = 0
    · rw [hi, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (ht i hi) (h0 i)
  have hs : ∑ i, ∑ j, ((‖x i - x j‖ - l i * ‖x i - x j‖ - l j * ‖x i - x j‖ + l j * ‖t - x i‖
        + l i * ‖t - x j‖ - (if i = j then 2 * (l i * ‖t - x i‖) else 0)) + (‖e i‖ + ‖e j‖)) =
      pairSum x - ∑ i, l i * dsum x (x i) - ∑ i, l i * dsum x (x i) + (∑ i, l i) * dsum x t
        + (∑ i, l i) * dsum x t - 2 * ∑ i, l i * ‖t - x i‖ + 2 * k * ∑ j, ‖e j‖ := by
    rw [← s6, ← s5]
    nth_rewrite 1 [← s1]
    rw [← s2]
    nth_rewrite 1 [← s4]
    rw [← s3]
    simp only [pairSum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hs] at hsum
  show ∑ i, ∑ j, ‖(x i + l i • (t - x i) + e i) - (x j + l j • (t - x j) + e j)‖ ≤ _
  linarith

/-- With a nonnegative potential that drops by `c t` in round `t`, only finitely many rounds have
`c t ≥ 1`. -/
theorem eventually_small (W c : ℕ → ℝ) (hW : ∀ t, 0 ≤ W t) (hc : ∀ t, 0 ≤ c t)
    (hd : ∀ t, W (t + 1) ≤ W t - c t) : ∃ T, ∀ t ≥ T, c t < 1 := by
  by_contra hno
  have hinf : ∀ T, ∃ t ≥ T, 1 ≤ c t := by
    intro T
    by_contra h
    exact hno ⟨T, fun t ht => lt_of_not_ge fun h' => h ⟨t, ht, h'⟩⟩
  have hanti : Antitone W := antitone_nat_of_succ_le fun t => by linarith [hd t, hc t]
  have hdrop : ∀ n : ℕ, ∃ t, W t ≤ W 0 - n := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hs, h1⟩ := hinf t
      refine ⟨s + 1, ?_⟩
      have := hanti hs
      push_cast
      linarith [hd s]
  obtain ⟨n, hn⟩ := exists_nat_gt (W 0)
  obtain ⟨t, ht⟩ := hdrop n
  linarith [hW t]

/-- `dsum` is convex. -/
theorem dsum_convexOn (x : Fin k → E) : ConvexOn ℝ Set.univ (dsum x) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
  simp only [dsum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : a • y + b • z - x j = a • (y - x j) + b • (z - x j) := by
    have : x j = (a + b) • x j := by rw [hab, one_smul]
    nth_rewrite 1 [this]
    module
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- The centroid of a nonempty set of robots is at least as good as the worst of them. -/
theorem dsum_centroid_le (x : Fin k → E) (O : Finset (Fin k)) (hO : O.Nonempty) (m : ℝ)
    (h : ∀ i ∈ O, dsum x (x i) ≤ m) : dsum x (∑ i ∈ O, (O.card : ℝ)⁻¹ • x i) ≤ m := by
  have hpos : (0 : ℝ) < O.card := by exact_mod_cast Finset.card_pos.2 hO
  have hmem := ((dsum_convexOn x).convex_le m).sum_mem (t := O) (w := fun _ => (O.card : ℝ)⁻¹)
    (z := x) (fun _ _ => (inv_pos.2 hpos).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
    (fun i hi => ⟨Set.mem_univ _, h i hi⟩)
  exact hmem.2

/-- Moves towards `t` lower `dsum` at `t` by exactly the distance moved. -/
theorem dsum_move_target (x : Fin k → E) (t : E) (l : Fin k → ℝ) (h1 : ∀ j, l j ≤ 1) :
    dsum (fun j => x j + l j • (t - x j)) t = dsum x t - ∑ j, l j * ‖t - x j‖ := by
  simp only [dsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show t - (x j + l j • (t - x j)) = (1 - l j) • (t - x j) by module, norm_smul,
    Real.norm_of_nonneg (by linarith [h1 j])]
  ring

/-- Moves towards `t` lower `dsum` at any other point by at most the distance moved, so `t` stays
at least as good as every point it was at least as good as. -/
theorem dsum_move_ge (x : Fin k → E) (t q : E) (l : Fin k → ℝ) (h0 : ∀ j, 0 ≤ l j) :
    dsum x q - ∑ j, l j * ‖t - x j‖ ≤ dsum (fun j => x j + l j • (t - x j)) q := by
  simp only [dsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : q - x j = (q - (x j + l j • (t - x j))) + l j • (t - x j) := by abel
  have := norm_add_le (q - (x j + l j • (t - x j))) (l j • (t - x j))
  rw [← e, norm_smul, Real.norm_of_nonneg (h0 j)] at this
  linarith

end Potential

/-! ## Similarities of the plane, betweenness, and the equivariant target

The plane is `ℂ` here.  A frame acts by `z ↦ a z + b` or `z ↦ a conj z + b`. -/

section Geometry

open Complex ComplexConjugate

/-- The similarities of the plane, reflections included. -/
def IsSim (φ : ℂ → ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ((∀ z, φ z = a * z + b) ∨ ∀ z, φ z = a * conj z + b)

theorem IsSim.norm {φ : ℂ → ℂ} (h : IsSim φ) :
    ∃ s : ℝ, 0 < s ∧ ∀ u v, ‖φ u - φ v‖ = s * ‖u - v‖ := by
  obtain ⟨a, b, ha, h | h⟩ := h
  · refine ⟨‖a‖, norm_pos_iff.2 ha, fun u v => ?_⟩
    rw [h, h, ← norm_mul]
    congr 1
    ring
  · refine ⟨‖a‖, norm_pos_iff.2 ha, fun u v => ?_⟩
    rw [h, h, ← Complex.norm_conj (u - v), ← norm_mul, map_sub]
    congr 1
    ring

theorem IsSim.inj {φ : ℂ → ℂ} (h : IsSim φ) : Function.Injective φ := by
  obtain ⟨s, hs, hn⟩ := h.norm
  intro u v huv
  have := hn u v
  rw [huv, sub_self, norm_zero] at this
  have h0 : ‖u - v‖ = 0 := by
    rcases mul_eq_zero.1 this.symm with h | h
    · exact absurd h hs.ne'
    · exact h
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

/-- A similarity keeps combinations of `v - u` and its quarter turn, up to the sign of the turn. -/
theorem IsSim.step {φ : ℂ → ℂ} (h : IsSim φ) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    ∀ (u v : ℂ) (k r : ℝ), φ (u + ((k : ℂ) + (r : ℂ) * I) * (v - u)) =
      φ u + ((k : ℂ) + ((e * r : ℝ) : ℂ) * I) * (φ v - φ u) := by
  obtain ⟨a, b, -, h | h⟩ := h
  · refine ⟨1, Or.inl rfl, fun u v k r => ?_⟩
    simp only [h]
    push_cast
    ring
  · refine ⟨-1, Or.inr rfl, fun u v k r => ?_⟩
    simp only [h, map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring

theorem IsSim.line {φ : ℂ → ℂ} (h : IsSim φ) (u v : ℂ) (k : ℝ) :
    φ (u + (k : ℂ) * (v - u)) = φ u + (k : ℂ) * (φ v - φ u) := by
  obtain ⟨e, -, he⟩ := h.step
  simpa using he u v k 0

theorem IsSim.mid {φ : ℂ → ℂ} (h : IsSim φ) (u v : ℂ) : φ ((u + v) / 2) = (φ u + φ v) / 2 := by
  have := h.line u v (1 / 2)
  rw [show (u + v) / 2 = u + ((1 / 2 : ℝ) : ℂ) * (v - u) by push_cast; ring, this]
  push_cast
  ring

theorem IsSim.inv {φ : ℂ → ℂ} (h : IsSim φ) :
    ∃ ψ, IsSim ψ ∧ (∀ z, ψ (φ z) = z) ∧ ∀ z, φ (ψ z) = z := by
  obtain ⟨a, b, ha, h⟩ := h
  have h1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have h2 : conj a⁻¹ * conj a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  rcases h with h | h
  · refine ⟨fun z => a⁻¹ * z + -(a⁻¹ * b), ⟨a⁻¹, _, inv_ne_zero ha, Or.inl fun _ => rfl⟩, ?_, ?_⟩
    · intro z
      simp only [h]
      linear_combination z * h1
    · intro z
      simp only [h]
      linear_combination (z - b) * h1
  · refine ⟨fun z => conj a⁻¹ * conj z + -(conj a⁻¹ * conj b),
      ⟨conj a⁻¹, _, (map_ne_zero _).2 (inv_ne_zero ha), Or.inr fun _ => rfl⟩, ?_, ?_⟩
    · intro z
      simp only [h, map_add, map_mul, Complex.conj_conj]
      linear_combination z * h2
    · intro z
      simp only [h, map_add, map_mul, map_neg, Complex.conj_conj]
      linear_combination (z - b) * h1

theorem IsSim.comp {φ ψ : ℂ → ℂ} (h : IsSim φ) (g : IsSim ψ) : IsSim (fun z => φ (ψ z)) := by
  obtain ⟨a, b, ha, h⟩ := h
  obtain ⟨c, d, hc, g⟩ := g
  have hc' : conj c ≠ 0 := (map_ne_zero _).2 hc
  rcases h with h | h <;> rcases g with g | g
  · exact ⟨a * c, a * d + b, mul_ne_zero ha hc, Or.inl fun z => by dsimp only; rw [h, g]; ring⟩
  · exact ⟨a * c, a * d + b, mul_ne_zero ha hc, Or.inr fun z => by dsimp only; rw [h, g]; ring⟩
  · exact ⟨a * conj c, a * conj d + b, mul_ne_zero ha hc', Or.inr fun z => by
      dsimp only; rw [h, g, map_add, map_mul]; ring⟩
  · exact ⟨a * conj c, a * conj d + b, mul_ne_zero ha hc', Or.inl fun z => by
      dsimp only; rw [h, g, map_add, map_mul, Complex.conj_conj]; ring⟩

/-- A similarity maps centroids to centroids. -/
theorem IsSim.avg {φ : ℂ → ℂ} (h : IsSim φ) {ι : Type*} (A : Finset ι) (hA : A.Nonempty)
    (g : ι → ℂ) : φ ((A.card : ℂ)⁻¹ * ∑ i ∈ A, g i) = (A.card : ℂ)⁻¹ * ∑ i ∈ A, φ (g i) := by
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hA).ne'
  have h1 : (A.card : ℂ)⁻¹ * A.card = 1 := inv_mul_cancel₀ hn
  obtain ⟨a, b, -, h | h⟩ := h
  · simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    linear_combination -b * h1
  · simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      map_mul, map_inv₀, map_natCast, map_sum]
    linear_combination -b * h1

/-- `q` lies on the closed segment from `u` to `p`. -/
def Btw (u q p : ℂ) : Prop := ‖u - q‖ + ‖q - p‖ = ‖u - p‖

theorem btw_iff {u q p : ℂ} : Btw u q p ↔ ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ q = u + (r : ℂ) * (p - u) := by
  constructor
  · intro h
    have h' : dist u q + dist q p = dist u p := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
      exact h
    obtain ⟨r, ⟨h0, h1⟩, hr⟩ := dist_add_dist_eq_iff.1 h'
    refine ⟨r, h0, h1, ?_⟩
    rw [← hr, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    ring
  · rintro ⟨r, h0, h1, rfl⟩
    unfold Btw
    rw [show u - (u + (r : ℂ) * (p - u)) = (r : ℂ) * (u - p) by ring,
      show u + (r : ℂ) * (p - u) - p = ((1 - r : ℝ) : ℂ) * (u - p) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
      Real.norm_of_nonneg (by linarith)]
    ring

theorem btw_sim {φ : ℂ → ℂ} (h : IsSim φ) (u q p : ℂ) :
    Btw (φ u) (φ q) (φ p) ↔ Btw u q p := by
  obtain ⟨s, hs, hn⟩ := h.norm
  unfold Btw
  rw [hn, hn, hn, ← mul_add]
  exact mul_right_inj' hs.ne'

/-- No point of `S` lies strictly between `t` and `p`. -/
def Free (S : Finset ℂ) (t p : ℂ) : Prop := ∀ q ∈ S, Btw t q p → q = t ∨ q = p

theorem free_sim {φ : ℂ → ℂ} (h : IsSim φ) (S : Finset ℂ) (t p : ℂ) :
    Free (S.image φ) (φ t) (φ p) ↔ Free S t p := by
  simp only [Free, Finset.forall_mem_image, btw_sim h, h.inj.eq_iff]

/-- The sum of the distances from `y` to the points of `S`. -/
def FS (S : Finset ℂ) (y : ℂ) : ℝ := ∑ u ∈ S, ‖y - u‖

theorem fs_image {φ : ℂ → ℂ} (h : IsSim φ) {s : ℝ} (hn : ∀ u v, ‖φ u - φ v‖ = s * ‖u - v‖)
    (S : Finset ℂ) (y : ℂ) : FS (S.image φ) (φ y) = s * FS S y := by
  unfold FS
  rw [Finset.sum_image fun _ _ _ _ e => h.inj e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => hn y u

theorem fs_line (S : Finset ℂ) (a b : ℂ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    FS S (a + (r : ℂ) * (b - a)) ≤ (1 - r) * FS S a + r * FS S b := by
  unfold FS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [show a + (r : ℂ) * (b - a) - u = ((1 - r : ℝ) : ℂ) * (a - u) + (r : ℂ) * (b - u) by
    push_cast; ring]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (by linarith)]

/-- At a point of `S` the convexity of `FS` is strict. -/
theorem fs_line_lt (S : Finset ℂ) (a b : ℂ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (hab : a ≠ b)
    (hm : a + (r : ℂ) * (b - a) ∈ S) :
    FS S (a + (r : ℂ) * (b - a)) < (1 - r) * FS S a + r * FS S b := by
  unfold FS
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun u _ => ?_) ⟨_, hm, ?_⟩
  · rw [show a + (r : ℂ) * (b - a) - u = ((1 - r : ℝ) : ℂ) * (a - u) + (r : ℂ) * (b - u) by
      push_cast; ring]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg (by linarith)]
  · rw [sub_self, norm_zero,
      show a - (a + (r : ℂ) * (b - a)) = (r : ℂ) * (a - b) by ring,
      show b - (a + (r : ℂ) * (b - a)) = ((r - 1 : ℝ) : ℂ) * (a - b) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonpos (by linarith)]
    have : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    have h2 : 0 < r * ‖a - b‖ := mul_pos h0 this
    have h3 : 0 < 1 - r := by linarith
    nlinarith [mul_pos h3 h2]

/-- Equality at a midpoint is equality in every term. -/
theorem fs_mid_eq (S : Finset ℂ) (a b : ℂ) (h : FS S a + FS S b ≤ 2 * FS S ((a + b) / 2)) :
    ∀ u ∈ S, ‖(a - u) + (b - u)‖ = ‖a - u‖ + ‖b - u‖ := by
  have hle : ∀ u ∈ S, ‖(a - u) + (b - u)‖ ≤ ‖a - u‖ + ‖b - u‖ := fun u _ => norm_add_le _ _
  have h2 : ∑ u ∈ S, ‖(a - u) + (b - u)‖ = 2 * FS S ((a + b) / 2) := by
    unfold FS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (a - u) + (b - u) = 2 * ((a + b) / 2 - u) by ring, norm_mul]
    norm_num
  have h3 : ∑ u ∈ S, (‖a - u‖ + ‖b - u‖) = FS S a + FS S b := by
    unfold FS
    rw [Finset.sum_add_distrib]
  exact (Finset.sum_eq_sum_iff_of_le hle).1
    (le_antisymm (Finset.sum_le_sum hle) (by rw [h2, h3]; exact h))

/-- The centroid of the robots. -/
def cen {n : ℕ} (x : Fin n → ℂ) : ℂ := (n : ℂ)⁻¹ * ∑ j, x j

/-- Two robots (possibly equal) beat all the others as meeting points, and no isometry of the
configuration swaps them: they have different distances to the centroid.  An open condition. -/
def VV {n : ℕ} (x : Fin n → ℂ) : Prop :=
  ∃ r s : Fin n, (∀ q, q ≠ r → q ≠ s → dsum x (x r) < dsum x (x q) ∧ dsum x (x s) < dsum x (x q)) ∧
    (r = s ∨ ‖x r - cen x‖ ≠ ‖x s - cen x‖)

theorem dsum_eq_fs {n : ℕ} {x : Fin n → ℂ} (hx : Function.Injective x) (y : ℂ) :
    dsum x y = FS (Finset.univ.image x) y := by
  unfold dsum FS
  rw [Finset.sum_image fun _ _ _ _ e => hx e]

theorem dsum_sim {n : ℕ} {φ : ℂ → ℂ} {s : ℝ} (hn : ∀ u v, ‖φ u - φ v‖ = s * ‖u - v‖)
    (x : Fin n → ℂ) (y : ℂ) : dsum (fun i => φ (x i)) (φ y) = s * dsum x y := by
  unfold dsum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => hn _ _

theorem cen_sim {n : ℕ} {φ : ℂ → ℂ} (h : IsSim φ) (x : Fin n → ℂ) (i : Fin n) :
    cen (fun i => φ (x i)) = φ (cen x) := by
  have := h.avg (Finset.univ : Finset (Fin n)) ⟨i, Finset.mem_univ i⟩ x
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem vv_sim {n : ℕ} {φ : ℂ → ℂ} (h : IsSim φ) (x : Fin n → ℂ) :
    VV (fun i => φ (x i)) ↔ VV x := by
  obtain ⟨s, hs, hn⟩ := h.norm
  unfold VV
  refine exists_congr fun r => exists_congr fun s' => and_congr ?_ ?_
  · refine forall_congr' fun q => imp_congr_right fun _ => imp_congr_right fun _ => ?_
    rw [dsum_sim hn, dsum_sim hn, dsum_sim hn, mul_lt_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs]
  · rw [cen_sim h x r, hn, hn]
    exact or_congr Iff.rfl (not_congr (mul_right_inj' hs.ne'))

/-- `φ` maps `S` onto itself. -/
def Sym (S : Finset ℂ) (φ : ℂ → ℂ) : Prop := IsSim φ ∧ S.image φ = S

/-- The properties of the target that the program uses. -/
structure Good (S : Finset ℂ) (t : ℂ) : Prop where
  g1 : ∀ p ∈ S, FS S t ≤ FS S p
  g2 : ∀ (n : ℕ) (x : Fin n → ℂ), Function.Injective x → Finset.univ.image x = S → VV x → t ∈ S
  g3 : t ∉ S → (∀ q ∈ S, FS S t < FS S q) ∨ ∀ q ∈ S, 2 * t - q ∈ S
  g4 : t ∉ S → ∀ q ∈ S, Free S t q → ∃ i ∈ S, ∃ j ∈ S, Free S t i ∧ Free S t j ∧
    ∃ c : ℝ, c < 1 ∧ (i + j) / 2 = t + (c : ℂ) * (q - t)

theorem good_sim {φ : ℂ → ℂ} (h : IsSim φ) {S : Finset ℂ} {t : ℂ} (g : Good S t) :
    Good (S.image φ) (φ t) := by
  obtain ⟨s, hs, hn⟩ := h.norm
  obtain ⟨ψ, hψ, h1, h2⟩ := h.inv
  have hmem : ∀ z, φ z ∈ S.image φ ↔ z ∈ S := fun z => h.inj.mem_finset_image
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.forall_mem_image]
    intro p hp
    rw [fs_image h hn, fs_image h hn]
    exact mul_le_mul_of_nonneg_left (g.g1 p hp) hs.le
  · intro n x hx hS hV
    rw [hmem]
    refine g.g2 n (fun i => ψ (x i)) (hψ.inj.comp hx) ?_ ((vv_sim hψ x).2 hV)
    have : Finset.univ.image (fun i => ψ (x i)) = (Finset.univ.image x).image ψ := by
      rw [Finset.image_image]; rfl
    rw [this, hS, Finset.image_image]
    ext z
    simp [h1]
  · rw [hmem]
    intro ht
    rcases g.g3 ht with h' | h'
    · left
      rw [Finset.forall_mem_image]
      intro p hp
      rw [fs_image h hn, fs_image h hn]
      exact mul_lt_mul_of_pos_left (h' p hp) hs
    · right
      rw [Finset.forall_mem_image]
      intro p hp
      have e := h.line p t 2
      rw [show p + ((2 : ℝ) : ℂ) * (t - p) = 2 * t - p by push_cast; ring] at e
      rw [show 2 * φ t - φ p = φ (2 * t - p) by rw [e]; push_cast; ring, hmem]
      exact h' p hp
  · rw [hmem]
    intro ht
    rw [Finset.forall_mem_image]
    intro q hq hf
    obtain ⟨i, hi, j, hj, fi, fj, c, hc, e⟩ := g.g4 ht q hq ((free_sim h S t q).1 hf)
    refine ⟨φ i, (hmem i).2 hi, φ j, (hmem j).2 hj, (free_sim h S t i).2 fi,
      (free_sim h S t j).2 fj, c, hc, ?_⟩
    rw [← h.mid, e, h.line]

theorem Sym.comp {S : Finset ℂ} {φ ψ : ℂ → ℂ} (h : Sym S φ) (g : Sym S ψ) :
    Sym S (fun z => φ (ψ z)) := by
  refine ⟨h.1.comp g.1, ?_⟩
  have : S.image (fun z => φ (ψ z)) = (S.image ψ).image φ := by rw [Finset.image_image]; rfl
  rw [this, g.2, h.2]

theorem Sym.mem {S : Finset ℂ} {φ : ℂ → ℂ} (h : Sym S φ) {z : ℂ} (hz : z ∈ S) : φ z ∈ S := by
  rw [← h.2]
  exact Finset.mem_image_of_mem φ hz

/-- The symmetries of a set of at least two points are isometries. -/
theorem Sym.isom {S : Finset ℂ} {φ : ℂ → ℂ} (h : Sym S φ) (hS : 2 ≤ S.card) :
    ∀ u v, ‖φ u - φ v‖ = ‖u - v‖ := by
  obtain ⟨s, hs, hn⟩ := h.1.norm
  have e : ∑ v ∈ S, FS S v = s * ∑ v ∈ S, FS S v := by
    have : ∑ v ∈ S.image φ, FS (S.image φ) v = s * ∑ v ∈ S, FS S v := by
      rw [Finset.sum_image fun _ _ _ _ e => h.1.inj e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => fs_image h.1 hn S v
    rwa [h.2] at this
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
  have hpos : 0 < ∑ v ∈ S, FS S v := by
    refine Finset.sum_pos' (fun v _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ⟨a, ha, ?_⟩
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨b, hb, norm_pos_iff.2 (sub_ne_zero.2 hab)⟩
  have h1 : s = 1 := by
    have : s * ∑ v ∈ S, FS S v = 1 * ∑ v ∈ S, FS S v := by rw [one_mul]; exact e.symm
    exact mul_right_cancel₀ hpos.ne' this
  intro u v
  rw [hn, h1, one_mul]

theorem Sym.fs {S : Finset ℂ} {φ : ℂ → ℂ} (h : Sym S φ) (hS : 2 ≤ S.card) (y : ℂ) :
    FS S (φ y) = FS S y := by
  have := fs_image h.1 (s := 1) (fun u v => by rw [h.isom hS, one_mul]) S y
  rwa [h.2, one_mul] at this

/-- The centroid of a set. -/
def cS (S : Finset ℂ) : ℂ := (S.card : ℂ)⁻¹ * ∑ u ∈ S, u

theorem cS_image {φ : ℂ → ℂ} (h : IsSim φ) {S : Finset ℂ} (hS : S.Nonempty) :
    cS (S.image φ) = φ (cS S) := by
  unfold cS
  rw [h.avg S hS (fun u => u), Finset.card_image_of_injective _ h.inj,
    Finset.sum_image fun _ _ _ _ e => h.inj e]

theorem cen_eq_cS {n : ℕ} {x : Fin n → ℂ} (hx : Function.Injective x) :
    cen x = cS (Finset.univ.image x) := by
  unfold cen cS
  rw [Finset.card_image_of_injective _ hx, Finset.sum_image fun _ _ _ _ e => hx e,
    Finset.card_univ, Fintype.card_fin]

/-- Under `VV` some best robot is fixed by every symmetry. -/
theorem vv_fix {S : Finset ℂ} (hS : 2 ≤ S.card) {n : ℕ} {x : Fin n → ℂ}
    (hx : Function.Injective x) (hi : Finset.univ.image x = S) (hV : VV x) :
    ∃ r ∈ S, (∀ p ∈ S, FS S r ≤ FS S p) ∧ ∀ φ, Sym S φ → φ r = r := by
  obtain ⟨r, s, hlt, hrs⟩ := hV
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (fun i => dsum x (x i))
    ⟨r, Finset.mem_univ r⟩
  have key : ∀ k, dsum x (x k) ≤ dsum x (x p) → k = r ∨ k = s := by
    intro k hk
    by_contra h
    have h' := not_or.1 h
    have h1 := (hlt k h'.1 h'.2).1
    have h2 := hp r (Finset.mem_univ r)
    linarith
  have hpS : x p ∈ S := hi ▸ Finset.mem_image_of_mem x (Finset.mem_univ p)
  refine ⟨x p, hpS, ?_, ?_⟩
  · rw [← hi, Finset.forall_mem_image]
    intro q _
    rw [← dsum_eq_fs hx, ← dsum_eq_fs hx]
    exact hp q (Finset.mem_univ q)
  · intro φ hφ
    have hm := hφ.mem hpS
    rw [← hi] at hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hm
    have hd : dsum x (x k) = dsum x (x p) := by
      rw [hk, dsum_eq_fs hx, dsum_eq_fs hx, hi, hφ.fs hS]
    have hc : φ (cen x) = cen x := by
      rw [cen_eq_cS hx, hi, ← cS_image hφ.1 ⟨_, hpS⟩, hφ.2]
    have hd2 : ‖x k - cen x‖ = ‖x p - cen x‖ := by
      have := hφ.isom hS (x p) (cen x)
      rwa [hc, ← hk] at this
    by_cases hkp : k = p
    · rw [← hk, hkp]
    · exfalso
      rcases key k hd.le with a | a <;> rcases key p le_rfl with b | b
      · exact hkp (a.trans b.symm)
      · rcases hrs with e | e
        · exact hkp (a.trans (e.trans b.symm))
        · rw [a, b] at hd2; exact e hd2
      · rcases hrs with e | e
        · exact hkp (a.trans (e.symm.trans b.symm))
        · rw [a, b] at hd2; exact e hd2.symm
      · exact hkp (a.trans b.symm)

/-- A configuration with a nontrivial rotation about `0`: the target `0`. -/
theorem rot_good {S : Finset ℂ} (hS : 2 ≤ S.card) {w : ℂ} (hw : Sym S (fun z => w * z))
    (h1 : w ≠ 1) : (∀ y, FS S 0 ≤ FS S y) ∧
      (0 ∉ S → (∀ q ∈ S, FS S 0 < FS S q) ∨ ∀ q ∈ S, 2 * 0 - q ∈ S) ∧
      (0 ∉ S → ∀ q ∈ S, Free S 0 q → ∃ i ∈ S, ∃ j ∈ S, Free S 0 i ∧ Free S 0 j ∧
        ∃ c : ℝ, c < 1 ∧ (i + j) / 2 = 0 + (c : ℂ) * (q - 0)) := by
  have hn : ‖w‖ = 1 := by simpa using hw.isom hS 1 0
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hn; norm_num at hn
  have hnq : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
  obtain ⟨q0, hq0, hq00⟩ : ∃ q ∈ S, q ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hS
    by_cases h : a = 0
    · exact ⟨b, hb, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, ha, h⟩
  have hpow : ∀ (k : ℕ), w ^ k * q0 ∈ S := by
    intro k
    induction k with
    | zero => simpa using hq0
    | succ k ih =>
      have := hw.mem ih
      rwa [← mul_assoc, ← pow_succ'] at this
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ w ^ m = 1 := by
    have hni := not_injective_infinite_finite (fun k : ℕ => (⟨w ^ k * q0, hpow k⟩ : S))
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hni
    have hij' : w ^ i = w ^ j := mul_right_cancel₀ hq00 (Subtype.ext_iff.1 hij)
    have aux : ∀ i j : ℕ, i < j → w ^ i = w ^ j → ∃ m : ℕ, 0 < m ∧ w ^ m = 1 := by
      intro i j h e
      refine ⟨j - i, by omega, ?_⟩
      have e2 : w ^ i * w ^ (j - i) = w ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one, e]
      exact mul_left_cancel₀ (pow_ne_zero i hw0) e2
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux i j h hij'
    · exact aux j i h hij'.symm
  have hgeo : ∑ k ∈ Finset.range m, w ^ k = 0 := by
    have := geom_sum_mul w m
    rw [hm, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have hfsw : ∀ y, FS S (w * y) = FS S y := hw.fs hS
  have hfsk : ∀ (k : ℕ) y, FS S (w ^ k * y) = FS S y := by
    intro k y
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, hfsw, ih]
  have hmin : ∀ y, FS S 0 ≤ FS S y := by
    intro y
    have h2 : (m : ℝ) * FS S 0 ≤ (m : ℝ) * FS S y := by
      have e1 : (m : ℝ) * FS S y = ∑ u ∈ S, ∑ k ∈ Finset.range m, ‖w ^ k * y - u‖ := by
        rw [Finset.sum_comm]
        have : ∀ k ∈ Finset.range m, ∑ u ∈ S, ‖w ^ k * y - u‖ = FS S y := fun k _ => hfsk k y
        rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [e1, FS, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hgeo, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, zero_mul, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul,
        Complex.norm_natCast]
    exact le_of_mul_le_mul_left h2 (by exact_mod_cast hm0)
  refine ⟨hmin, fun h0 => ?_, fun h0 q hq hf => ?_⟩
  · by_cases hw1 : w = -1
    · right
      intro q hq
      have := hw.mem hq
      rw [hw1] at this
      rwa [show 2 * 0 - q = -1 * q by ring]
    · left
      intro q hq
      by_contra hlt
      have hle := not_lt.1 hlt
      have hq' : q ≠ 0 := fun h => h0 (h ▸ hq)
      have e := fs_mid_eq S q (w * q)
        (by rw [hfsw]; linarith [hmin ((q + w * q) / 2)]) (w * (w * q)) (hw.mem (hw.mem hq))
      rw [show q - w * (w * q) + (w * q - w * (w * q)) = ((1 - w) * q) * (1 + 2 * w) by ring,
        show q - w * (w * q) = ((1 - w) * q) * (1 + w) by ring,
        show w * q - w * (w * q) = ((1 - w) * q) * w by ring, norm_mul _ (1 + 2 * w),
        norm_mul _ (1 + w), norm_mul _ w, hn, ← mul_add] at e
      have hpos : ‖(1 - w) * q‖ ≠ 0 :=
        norm_ne_zero_iff.2 (mul_ne_zero (sub_ne_zero.2 (Ne.symm h1)) hq')
      have e' := mul_left_cancel₀ hpos e
      have s1 : ‖1 + 2 * w‖ ^ 2 = 5 + 4 * w.re := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        nlinarith
      have s2 : ‖1 + w‖ ^ 2 = 2 + 2 * w.re := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp
        nlinarith
      rw [e'] at s1
      have s3 : ‖1 + w‖ * (‖1 + w‖ - 2) = 0 := by nlinarith
      have hre : w.re = 1 ∨ w.re = -1 := by
        rcases mul_eq_zero.1 s3 with h | h
        · right; rw [h] at s2; linarith
        · left
          have : ‖1 + w‖ = 2 := by linarith
          rw [this] at s2; linarith
      have him : w.im = 0 := by
        have : w.im * w.im = 0 := by rcases hre with h | h <;> rw [h] at hnq <;> linarith
        exact mul_self_eq_zero.1 this
      rcases hre with h | h
      · exact h1 (Complex.ext (by simpa using h) (by simpa using him))
      · exact hw1 (Complex.ext (by simpa using h) (by simpa using him))
  · have hwc : w * conj w = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, hn]
      norm_num
    have hq2 : conj w * q ∈ S := by
      have := hq
      rw [← hw.2] at this
      obtain ⟨z, hz, e⟩ := Finset.mem_image.1 this
      have : conj w * q = z := by
        rw [← e]
        linear_combination z * hwc
      rwa [this]
    have hF : Free S 0 (w * q) := by
      have := (free_sim hw.1 S 0 q).2 hf
      rwa [hw.2, mul_zero] at this
    have hF2 : Free S 0 (conj w * q) := by
      have := (free_sim hw.1 S 0 (conj w * q)).1
      rw [hw.2, mul_zero, show w * (conj w * q) = q by linear_combination q * hwc] at this
      exact this hf
    refine ⟨w * q, hw.mem hq, conj w * q, hq2, hF, hF2, w.re, ?_, ?_⟩
    · have hle : w.re ≤ 1 := by nlinarith [mul_self_nonneg w.im, mul_self_nonneg (w.re - 1)]
      refine lt_of_le_of_ne hle fun h => h1 ?_
      have : w.im * w.im = 0 := by rw [h] at hnq; linarith
      exact Complex.ext (by simpa using h) (by simpa using mul_self_eq_zero.1 this)
    · have := Complex.add_conj w
      push_cast at this
      linear_combination (q / 2) * this

/-- The target for a configuration whose centroid is `0`. -/
theorem target_zero (S : Finset ℂ) (hS : 2 ≤ S.card) (hc : cS S = 0) :
    ∃ t, Good S t ∧ ∀ φ, Sym S φ → φ t = t := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  by_cases B1 : ∃ r ∈ S, (∀ p ∈ S, FS S r ≤ FS S p) ∧ ∀ φ, Sym S φ → φ r = r
  · obtain ⟨r, hr, hmin, hfix⟩ := B1
    exact ⟨r, ⟨hmin, fun _ _ _ _ _ => hr, fun h => absurd hr h, fun h => absurd hr h⟩, hfix⟩
  have g2 : ∀ (t : ℂ) (n : ℕ) (x : Fin n → ℂ), Function.Injective x → Finset.univ.image x = S →
      VV x → t ∈ S := fun t n x hx hi hV => absurd (vv_fix hS hx hi hV) B1
  have zero : ∀ φ, Sym S φ → φ 0 = 0 := by
    intro φ hφ
    have := cS_image hφ.1 hne
    rw [hφ.2, hc] at this
    exact this.symm
  by_cases A : ∃ w : ℂ, w ≠ 1 ∧ Sym S (fun z => w * z)
  · obtain ⟨w, h1, hw⟩ := A
    obtain ⟨a1, a2, a3⟩ := rot_good hS hw h1
    exact ⟨0, ⟨fun p _ => a1 p, g2 0, a2, a3⟩, zero⟩
  obtain ⟨r0, hr0, hmin0⟩ := Finset.exists_min_image S (FS S) hne
  obtain ⟨g, hg, hgr⟩ : ∃ φ, Sym S φ ∧ φ r0 ≠ r0 := by
    by_contra h
    exact B1 ⟨r0, hr0, hmin0, fun φ hφ => by
      by_contra h'
      exact h ⟨φ, hφ, h'⟩⟩
  have lin : ∀ (a b : ℂ) (φ : ℂ → ℂ), Sym S φ → (∀ z, φ z = a * z + b) → ∀ z, φ z = z := by
    intro a b φ hφ h z
    have hb : b = 0 := by
      have := zero φ hφ
      rwa [h, mul_zero, zero_add] at this
    have hf : φ = fun z => a * z := by
      funext z
      rw [h, hb, add_zero]
    by_cases ha : a = 1
    · rw [hf, ha]
      exact one_mul z
    · exact absurd ⟨a, ha, hf ▸ hφ⟩ A
  obtain ⟨a, b, ha, hab⟩ := hg.1
  rcases hab with hab | hab
  · exact absurd (lin a b g hg hab r0) hgr
  have hb : b = 0 := by
    have := zero g hg
    rwa [hab, map_zero, mul_zero, zero_add] at this
  have hgf : ∀ z, g z = a * conj z := fun z => by rw [hab, hb, add_zero]
  have hgg : ∀ z, g (g z) = z := by
    refine lin (a * conj a) 0 (fun z => g (g z)) (hg.comp hg) fun z => ?_
    rw [hgf, hgf, map_mul, Complex.conj_conj]
    ring
  have haa : a * conj a = 1 := by
    have := hgg 1
    rw [hgf, hgf, map_mul, Complex.conj_conj, mul_one] at this
    exact this
  have all : ∀ φ, Sym S φ → (∀ z, φ z = z) ∨ ∀ z, φ z = g z := by
    intro φ hφ
    obtain ⟨a', b', -, h | h⟩ := hφ.1
    · exact Or.inl (lin a' b' φ hφ h)
    · right
      have hb' : b' = 0 := by
        have := zero φ hφ
        rwa [h, map_zero, mul_zero, zero_add] at this
      have h1 := lin (a * conj a') 0 (fun z => g (φ z)) (hg.comp hφ) (fun z => by
        rw [hgf, h, hb', add_zero, map_mul, Complex.conj_conj]
        ring) 1
      rw [hgf, h, hb', add_zero, map_mul, Complex.conj_conj, mul_one] at h1
      have h2 : conj a' = conj a := mul_left_cancel₀ ha (h1.trans haa.symm)
      have h3 : a' = a := by
        have := congrArg conj h2
        rwa [Complex.conj_conj, Complex.conj_conj] at this
      intro z
      rw [h, hb', add_zero, hgf, h3]
  have nofix : ∀ r ∈ S, (∀ p ∈ S, FS S r ≤ FS S p) → g r ≠ r := by
    intro r hr hm h
    refine B1 ⟨r, hr, hm, fun φ hφ => ?_⟩
    rcases all φ hφ with h' | h'
    · exact h' r
    · rw [h', h]
  obtain ⟨i, hi, himin⟩ := Finset.exists_min_image
    (S.filter fun r => ∀ p ∈ S, FS S r ≤ FS S p) (fun r => ‖r - g r‖)
    ⟨r0, Finset.mem_filter.2 ⟨hr0, hmin0⟩⟩
  obtain ⟨hiS, him⟩ := Finset.mem_filter.1 hi
  have hgi := nofix i hiS him
  have hgS := hg.mem hiS
  have hfg : FS S (g i) = FS S i := hg.fs hS i
  have hgt : g ((i + g i) / 2) = (i + g i) / 2 := by rw [hg.1.mid, hgg, add_comm]
  have hle : FS S ((i + g i) / 2) ≤ FS S i := by
    have := fs_line S i (g i) (r := 1 / 2) (by norm_num) (by norm_num)
    rw [show i + ((1 / 2 : ℝ) : ℂ) * (g i - i) = (i + g i) / 2 by push_cast; ring, hfg] at this
    linarith
  have hfree : Free S ((i + g i) / 2) i := by
    intro s hs hb
    obtain ⟨r, h0, h1, e⟩ := btw_iff.1 hb
    right
    have hs1 : FS S s ≤ FS S i := by
      rw [e]
      refine (fs_line S _ _ h0 h1).trans ?_
      nlinarith
    have hmem : s ∈ S.filter fun r => ∀ p ∈ S, FS S r ≤ FS S p :=
      Finset.mem_filter.2 ⟨hs, fun p hp => hs1.trans (him p hp)⟩
    have h2 := himin s hmem
    have e2 : g s = (i + g i) / 2 + (r : ℂ) * (g i - (i + g i) / 2) := by
      rw [e, hg.1.line, hgt]
    rw [show s - g s = (r : ℂ) * (i - g i) by rw [e2, e]; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h0] at h2
    have hpos : 0 < ‖i - g i‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hgi))
    have hr1 : r = 1 := le_antisymm h1 (by nlinarith)
    rw [e, hr1]
    push_cast
    ring
  have hfree' : Free S ((i + g i) / 2) (g i) := by
    have := (free_sim hg.1 S _ i).2 hfree
    rwa [hg.2, hgt] at this
  refine ⟨(i + g i) / 2, ⟨fun p hp => hle.trans (him p hp), g2 _, fun _ => Or.inl ?_,
    fun _ q _ _ => ⟨i, hiS, g i, hgS, hfree, hfree', 0, by norm_num, by push_cast; ring⟩⟩, ?_⟩
  · intro q hq
    by_contra hlt
    have h1 := not_lt.1 hlt
    have h2 := him q hq
    have e := fs_mid_eq S i (g i) (by rw [hfg]; linarith)
    have key : ∀ u ∈ S, u + g u = i + g i := by
      intro u hu
      rcases sameRay_iff_norm_add.2 (e u hu) with h | h | ⟨r1, r2, p1, p2, h⟩
      · rw [sub_eq_zero.1 h]
      · rw [← sub_eq_zero.1 h, hgg, add_comm]
      · rw [Complex.real_smul, Complex.real_smul] at h
        have hr : (r1 : ℂ) - r2 ≠ 0 := by
          intro h0
          have h0' : (r1 : ℂ) = r2 := sub_eq_zero.1 h0
          rw [h0'] at h
          have := mul_left_cancel₀ (by exact_mod_cast p2.ne') h
          exact hgi (sub_left_inj.1 this).symm
        have h' : (r1 : ℂ) * (g i - g u) = (r2 : ℂ) * (i - g u) := by
          have h3 := congrArg conj h
          simp only [map_mul, map_sub, Complex.conj_ofReal] at h3
          have hggi : i = a * conj (g i) := by rw [← hgf, hgg]
          have e1 : (r2 : ℂ) * (i - g u) = a * ((r2 : ℂ) * (conj (g i) - conj u)) := by
            nth_rewrite 1 [hggi]
            rw [hgf u]
            ring
          rw [e1, ← h3, hgf i, hgf u]
          ring
        refine mul_left_cancel₀ hr ?_
        linear_combination -h - h'
    have h0 : i + g i = 0 := by
      have hs1 : ∑ u ∈ S, u = 0 := by
        have hn0 : (S.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
        exact (mul_eq_zero.1 hc).resolve_left (inv_ne_zero hn0)
      have hs2 : ∑ u ∈ S, g u = 0 := by
        have : ∑ u ∈ S.image g, u = ∑ u ∈ S, g u := Finset.sum_image fun _ _ _ _ e => hg.1.inj e
        rw [← this, hg.2, hs1]
      have hs3 : ∑ u ∈ S, (u + g u) = (S.card : ℂ) * (i + g i) := by
        rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_add_distrib, hs1, hs2, add_zero] at hs3
      have hn0 : (S.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
      exact (mul_eq_zero.1 hs3.symm).resolve_left hn0
    refine A ⟨-1, by norm_num, ⟨-1, 0, by norm_num, Or.inl fun z => by ring⟩, ?_⟩
    have e3 : S.image (fun z => -1 * z) = S.image g := by
      refine Finset.image_congr fun u hu => ?_
      show -1 * u = g u
      linear_combination -(key u (Finset.mem_coe.1 hu)) - h0
    rw [e3, hg.2]
  · intro φ hφ
    rcases all φ hφ with h' | h'
    · exact h' _
    · rw [h', hgt]

theorem target_exists (S : Finset ℂ) (hS : 2 ≤ S.card) :
    ∃ t, Good S t ∧ ∀ φ, Sym S φ → φ t = t := by
  have hne : S.Nonempty := Finset.card_pos.1 (by omega)
  have h1 : IsSim (fun z => z - cS S) := ⟨1, -cS S, one_ne_zero, Or.inl fun z => by ring⟩
  have h2 : IsSim (fun z => z + cS S) := ⟨1, cS S, one_ne_zero, Or.inl fun z => by ring⟩
  have hback : (S.image fun z => z - cS S).image (fun z => z + cS S) = S := by
    rw [Finset.image_image]
    ext z
    simp
  obtain ⟨t, ht, hfix⟩ := target_zero (S.image fun z => z - cS S)
    (by rw [Finset.card_image_of_injective _ h1.inj]; exact hS)
    (by rw [cS_image h1 hne]; ring)
  refine ⟨t + cS S, ?_, ?_⟩
  · have := good_sim h2 ht
    rwa [hback] at this
  · intro φ hφ
    have := hfix (fun z => φ (z + cS S) - cS S) ⟨h1.comp (hφ.1.comp h2), by
      have e : (S.image fun z => z - cS S).image (fun z => φ (z + cS S) - cS S) =
          (((S.image fun z => z - cS S).image fun z => z + cS S).image φ).image
            (fun z => z - cS S) := by
        simp only [Finset.image_image]
        rfl
      rw [e, hback, hφ.2]⟩
    linear_combination this

/-- **The equivariant target**: one choice of target for all configurations that commutes with
every similarity. -/
theorem target_fun : ∃ T : Finset ℂ → ℂ, (∀ S, 2 ≤ S.card → Good S (T S)) ∧
    ∀ S φ, IsSim φ → 2 ≤ S.card → T (S.image φ) = φ (T S) := by
  choose! t0 ht0 using target_exists
  have hid : ∀ S : Finset ℂ, ∃ φ, IsSim φ ∧ S.image φ = S := fun S =>
    ⟨fun z => z, ⟨1, 0, one_ne_zero, Or.inl fun z => by ring⟩, by simp⟩
  have hrep : ∀ S : Finset ℂ, ∃ φ, IsSim φ ∧
      (Classical.epsilon fun R : Finset ℂ => ∃ φ, IsSim φ ∧ R.image φ = S).image φ = S :=
    fun S => Classical.epsilon_spec (p := fun R : Finset ℂ => ∃ φ, IsSim φ ∧ R.image φ = S)
      ⟨S, hid S⟩
  choose f hf hfi using hrep
  have hcard : ∀ S : Finset ℂ, 2 ≤ S.card →
      2 ≤ (Classical.epsilon fun R : Finset ℂ => ∃ φ, IsSim φ ∧ R.image φ = S).card := by
    intro S h
    rw [← hfi S, Finset.card_image_of_injective _ (hf S).inj] at h
    exact h
  refine ⟨fun S => f S (t0 (Classical.epsilon fun R : Finset ℂ =>
    ∃ φ, IsSim φ ∧ R.image φ = S)), ?_, ?_⟩
  · intro S h
    have := good_sim (hf S) (ht0 _ (hcard S h)).1
    rwa [hfi S] at this
  · intro S φ hφ h
    obtain ⟨φ', hφ', e1, e2⟩ := hφ.inv
    have hr : (fun R : Finset ℂ => ∃ ψ, IsSim ψ ∧ R.image ψ = S.image φ) =
        fun R : Finset ℂ => ∃ ψ, IsSim ψ ∧ R.image ψ = S := by
      funext R
      refine propext ⟨?_, ?_⟩
      · rintro ⟨ψ, hψ, e⟩
        refine ⟨fun z => φ' (ψ z), hφ'.comp hψ, ?_⟩
        have : R.image (fun z => φ' (ψ z)) = (R.image ψ).image φ' := by
          rw [Finset.image_image]; rfl
        rw [this, e, Finset.image_image]
        ext z
        simp [e1]
      · rintro ⟨ψ, hψ, e⟩
        refine ⟨fun z => φ (ψ z), hφ.comp hψ, ?_⟩
        have : R.image (fun z => φ (ψ z)) = (R.image ψ).image φ := by
          rw [Finset.image_image]; rfl
        rw [this, e]
    have h1 := hfi (S.image φ)
    have h2 := hfi S
    have h3 := hcard S h
    dsimp only
    rw [hr] at h1 ⊢
    generalize (Classical.epsilon fun R : Finset ℂ => ∃ φ, IsSim φ ∧ R.image φ = S) = R at *
    obtain ⟨ψ, hψ, i1, i2⟩ := (hf (S.image φ)).inv
    have := (ht0 R h3).2 (fun z => ψ (φ (f S z))) ⟨hψ.comp (hφ.comp (hf S)), by
      have : R.image (fun z => ψ (φ (f S z))) = ((R.image (f S)).image φ).image ψ := by
        simp only [Finset.image_image]; rfl
      rw [this, h2, ← h1, Finset.image_image]
      ext z
      simp [i1]⟩
    nth_rewrite 1 [← this]
    rw [i2]

end Geometry

/-! ## One round: smallness of the sidesteps, safety, the measure -/

section Round

open Complex Filter Topology

/-- A sidestep of size `η` moves a robot at distance `d` from the target by at most `bet S η * d`. -/
def bet (S : Finset ℂ) (η : ℝ) : ℝ := (2 * (S.card : ℝ) + 1) * η

/-- `η` is small enough for the configuration `S` with the target `t`. -/
structure Small (S : Finset ℂ) (t : ℂ) (η : ℝ) : Prop where
  pos : 0 < η
  le : bet S η < 1
  s1 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → bet S η * (2 * (‖t - p‖ + ‖t - q‖)) < ‖p - q‖
  s2 : ∀ p ∈ S, ∀ q ∈ S, ¬ Btw t p q → bet S η * (2 * ‖t - p‖) < ‖t - p‖ + ‖p - q‖ - ‖t - q‖
  s3 : ∀ a ∈ S, ∀ b ∈ S, ∀ q ∈ S, ∀ p ∈ S, ¬ Btw ((a + b) / 2) q p →
    bet S η * (2 * (‖t - a‖ + ‖t - b‖ + ‖t - q‖ + ‖t - p‖)) <
      ‖(a + b) / 2 - q‖ + ‖q - p‖ - ‖(a + b) / 2 - p‖
  s4 : ∀ n : ℕ, n = S.card → ∀ x : Fin n → ℂ, Finset.univ.image x = S →
    ∀ z : Fin n → ℂ, (z = x ∨ ∃ p, z = Function.update x p t) → VV z →
    ∀ y : Fin n → ℂ, (∀ i, ‖y i - z i‖ ≤ bet S η * ‖t - x i‖) → VV y

theorem vv_open {n : ℕ} {z : Fin n → ℂ} (h : VV z) : ∀ᶠ y in 𝓝 z, VV y := by
  obtain ⟨r, s, h1, h2⟩ := h
  have cd : ∀ q : Fin n, Continuous fun y : Fin n → ℂ => dsum y (y q) := by
    intro q
    unfold dsum
    fun_prop
  have cc : ∀ q : Fin n, Continuous fun y : Fin n → ℂ => ‖y q - cen y‖ := by
    intro q
    unfold cen
    fun_prop
  have e1 : ∀ q, ∀ᶠ y in 𝓝 z, q ≠ r → q ≠ s →
      dsum y (y r) < dsum y (y q) ∧ dsum y (y s) < dsum y (y q) := by
    intro q
    by_cases hr : q = r
    · exact Eventually.of_forall fun y h => absurd hr h
    by_cases hs : q = s
    · exact Eventually.of_forall fun y _ h => absurd hs h
    obtain ⟨a, b⟩ := h1 q hr hs
    filter_upwards [(isOpen_lt (cd r) (cd q)).mem_nhds a, (isOpen_lt (cd s) (cd q)).mem_nhds b]
      with y a b _ _
    exact ⟨a, b⟩
  have e2 : ∀ᶠ y in 𝓝 z, r = s ∨ ‖y r - cen y‖ ≠ ‖y s - cen y‖ := by
    rcases h2 with h | h
    · exact Eventually.of_forall fun y => Or.inl h
    · filter_upwards [(isOpen_ne_fun (cc r) (cc s)).mem_nhds h] with y hy
      exact Or.inr hy
  filter_upwards [eventually_all.2 e1, e2] with y a b
  exact ⟨r, s, a, b⟩

theorem ev_small (S : Finset ℂ) (C : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), bet S η * C < A := by
  have hc : Continuous fun η : ℝ => bet S η * C := by
    unfold bet
    fun_prop
  exact mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt hc continuous_const).mem_nhds (by simpa [bet] using hA))

theorem ev_vv (S : Finset ℂ) (t : ℂ) {n : ℕ} (x z : Fin n → ℂ) : ∀ᶠ η in 𝓝[>] (0 : ℝ),
    VV z → ∀ y : Fin n → ℂ, (∀ i, ‖y i - z i‖ ≤ bet S η * ‖t - x i‖) → VV y := by
  by_cases h : VV z
  · obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (vv_open h)
    filter_upwards [ev_small S (∑ i, ‖t - x i‖) hδ, self_mem_nhdsWithin] with η h1 h2 _ y hy
    have hβ : 0 ≤ bet S η := by
      have : (0 : ℝ) < η := h2
      unfold bet
      positivity
    refine hb ((dist_pi_lt_iff hδ).2 fun i => ?_)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((hy i).trans (mul_le_mul_of_nonneg_left ?_ hβ)) h1
    exact Finset.single_le_sum (f := fun i => ‖t - x i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  · exact Eventually.of_forall fun η h' => absurd h' h

theorem small_exists (S : Finset ℂ) (t : ℂ) : ∃ η, Small S t η := by
  have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      bet S η * (2 * (‖t - p‖ + ‖t - q‖)) < ‖p - q‖ := by
    refine (eventually_all_finset S).2 fun p _ => (eventually_all_finset S).2 fun q _ => ?_
    by_cases h : p = q
    · exact Eventually.of_forall fun η h' => absurd h h'
    · filter_upwards [ev_small S _ (norm_pos_iff.2 (sub_ne_zero.2 h))] with η h1 _
      exact h1
  have slack : ∀ u q p : ℂ, ¬ Btw u q p → 0 < ‖u - q‖ + ‖q - p‖ - ‖u - p‖ := by
    intro u q p h
    have h1 : ‖u - p‖ ≤ ‖u - q‖ + ‖q - p‖ := norm_sub_le_norm_sub_add_norm_sub u q p
    exact sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm h))
  have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ S, ∀ q ∈ S, ¬ Btw t p q →
      bet S η * (2 * ‖t - p‖) < ‖t - p‖ + ‖p - q‖ - ‖t - q‖ := by
    refine (eventually_all_finset S).2 fun p _ => (eventually_all_finset S).2 fun q _ => ?_
    by_cases h : Btw t p q
    · exact Eventually.of_forall fun η h' => absurd h h'
    · filter_upwards [ev_small S _ (slack t p q h)] with η h1 _
      exact h1
  have e3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ b ∈ S, ∀ q ∈ S, ∀ p ∈ S,
      ¬ Btw ((a + b) / 2) q p →
      bet S η * (2 * (‖t - a‖ + ‖t - b‖ + ‖t - q‖ + ‖t - p‖)) <
        ‖(a + b) / 2 - q‖ + ‖q - p‖ - ‖(a + b) / 2 - p‖ := by
    refine (eventually_all_finset S).2 fun a _ => (eventually_all_finset S).2 fun b _ =>
      (eventually_all_finset S).2 fun q _ => (eventually_all_finset S).2 fun p _ => ?_
    by_cases h : Btw ((a + b) / 2) q p
    · exact Eventually.of_forall fun η h' => absurd h h'
    · filter_upwards [ev_small S _ (slack _ q p h)] with η h1 _
      exact h1
  have e4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ {x : Fin S.card → ℂ | Finset.univ.image x = S},
      (VV x → ∀ y : Fin S.card → ℂ, (∀ i, ‖y i - x i‖ ≤ bet S η * ‖t - x i‖) → VV y) ∧
      ∀ p, VV (Function.update x p t) → ∀ y : Fin S.card → ℂ,
        (∀ i, ‖y i - Function.update x p t i‖ ≤ bet S η * ‖t - x i‖) → VV y := by
    have hfin : {x : Fin S.card → ℂ | Finset.univ.image x = S}.Finite := by
      refine (Set.Finite.pi' (t := fun _ : Fin S.card => (S : Set ℂ))
        fun _ => S.finite_toSet).subset fun x hx i => ?_
      have hx' : Finset.univ.image x = S := hx
      exact Finset.mem_coe.2 (hx' ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    refine (eventually_all_finite hfin).2 fun x _ => ?_
    exact (ev_vv S t x x).and (eventually_all.2 fun p => ev_vv S t x (Function.update x p t))
  have e0 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  obtain ⟨η, h0, hl, h1, h2, h3, h4⟩ := (e0.and ((ev_small S 1 one_pos).and (e1.and (e2.and (e3.and e4))))).exists
  refine ⟨η, h0, by rwa [mul_one] at hl, h1, h2, h3, ?_⟩
  rintro n rfl x hx z (rfl | ⟨p, rfl⟩)
  · exact (h4 _ hx).1
  · exact (h4 _ hx).2 p

theorem small_sim {φ : ℂ → ℂ} (h : IsSim φ) {S : Finset ℂ} {t : ℂ} {η : ℝ}
    (g : Small (S.image φ) (φ t) η) : Small S t η := by
  obtain ⟨s, hs, hn⟩ := h.norm
  have hc : (S.image φ).card = S.card := Finset.card_image_of_injective _ h.inj
  have hb : bet (S.image φ) η = bet S η := by unfold bet; rw [hc]
  have hm : ∀ {z}, z ∈ S → φ z ∈ S.image φ := fun hz => Finset.mem_image_of_mem φ hz
  refine ⟨g.pos, hb ▸ g.le, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    have := g.s1 _ (hm hp) _ (hm hq) (h.inj.ne hpq)
    rw [hb, hn, hn, hn] at this
    refine lt_of_mul_lt_mul_left ?_ hs.le
    linarith
  · intro p hp q hq hpq
    have := g.s2 _ (hm hp) _ (hm hq) (mt (btw_sim h t p q).1 hpq)
    rw [hb, hn, hn, hn] at this
    refine lt_of_mul_lt_mul_left ?_ hs.le
    linarith
  · intro a ha b hb' q hq p hp hpq
    have := g.s3 _ (hm ha) _ (hm hb') _ (hm hq) _ (hm hp)
      (by rw [← h.mid]; exact mt (btw_sim h _ q p).1 hpq)
    rw [hb, ← h.mid, hn, hn, hn, hn, hn, hn, hn] at this
    refine lt_of_mul_lt_mul_left ?_ hs.le
    linarith
  · intro n hnc x hx z hz hV y hy
    rw [← vv_sim h]
    refine g.s4 n (hnc.trans hc.symm) (fun i => φ (x i)) ?_ (fun i => φ (z i)) ?_
      ((vv_sim h z).2 hV) _ ?_
    · rw [← hx, Finset.image_image]; rfl
    · rcases hz with rfl | ⟨p, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, Function.comp_update φ x p t⟩
    · intro i
      rw [hn, hn, hb]
      have := mul_le_mul_of_nonneg_left (hy i) hs.le
      linarith

/-- A sidestep of a blocked robot. -/
def Side (S : Finset ℂ) (t : ℂ) (η : ℝ) (p q : ℂ) : Prop :=
  p ≠ t ∧ ¬ Free S t p ∧ ∃ h : ℝ, h ≠ 0 ∧ |h| ≤ η ∧
    q = p + (((2 * S.card * |h| : ℝ) : ℂ) + (h : ℂ) * I) * (t - p)

/-- A move of a free robot towards the target, stopped after the distance `1` or later. -/
def Go (S : Finset ℂ) (t : ℂ) (p q : ℂ) : Prop :=
  p ≠ t ∧ Free S t p ∧ ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ q = p + (l : ℂ) * (t - p) ∧ (l = 1 ∨ 1 ≤ ‖q - p‖)

/-- One round: every robot stays, goes or sidesteps. -/
def Rnd {n : ℕ} (S : Finset ℂ) (t : ℂ) (η : ℝ) (x y : Fin n → ℂ) : Prop :=
  ∀ i, y i = x i ∨ Go S t (x i) (y i) ∨ Side S t η (x i) (y i)

theorem side_le {S : Finset ℂ} {t : ℂ} {η : ℝ} {p q : ℂ} (h : Side S t η p q) :
    ‖q - p‖ ≤ bet S η * ‖t - p‖ := by
  obtain ⟨-, -, h, -, hh, rfl⟩ := h
  rw [add_sub_cancel_left, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  unfold bet
  have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  nlinarith

theorem bet_nonneg {S : Finset ℂ} {t : ℂ} {η : ℝ} (h : Small S t η) : 0 ≤ bet S η := by
  have := h.pos
  unfold bet
  positivity

/-- A free robot and any other robot do not meet outside the target. -/
theorem go_sep {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η) {p q u : ℂ} (hp : p ∈ S)
    (hq : q ∈ S) (hpq : p ≠ q) (h : Go S t p u) (g : u = q ∨ Go S t q u ∨ Side S t η q u) :
    u = t := by
  obtain ⟨hpt, fp, l, l0, l1, hu, -⟩ := h
  rcases g with g | ⟨hqt, fq, l', l0', l1', hu', -⟩ | g
  · have hb : Btw t u p := btw_iff.2 ⟨1 - l, by linarith, by linarith, by
      rw [hu]; push_cast; ring⟩
    rcases fp u (g ▸ hq) hb with h | h
    · exact h
    · exact absurd (h.symm.trans g) hpq
  · by_cases hl : l = 1
    · rw [hu, hl]; push_cast; ring
    by_cases hl' : l' = 1
    · rw [hu', hl']; push_cast; ring
    exfalso
    have a : 0 < 1 - l := sub_pos.2 (lt_of_le_of_ne l1 hl)
    have a' : 0 < 1 - l' := sub_pos.2 (lt_of_le_of_ne l1' hl')
    have ac : (1 - l : ℂ) ≠ 0 := by exact_mod_cast a.ne'
    have ac' : (1 - l' : ℂ) ≠ 0 := by exact_mod_cast a'.ne'
    have e : (1 - l : ℂ) * (p - t) = (1 - l') * (q - t) := by linear_combination hu' - hu
    rcases le_total (1 - l) (1 - l') with hh | hh
    · rcases fp q hq (btw_iff.2 ⟨(1 - l) / (1 - l'), by positivity, (div_le_one a').2 hh, by
        push_cast; field_simp; linear_combination -e⟩) with h | h
      · exact hqt h
      · exact hpq h.symm
    · rcases fq p hp (btw_iff.2 ⟨(1 - l') / (1 - l), by positivity, (div_le_one a).2 hh, by
        push_cast; field_simp; linear_combination e⟩) with h | h
      · exact hpt h
      · exact hpq h
  · exfalso
    have hnb : ¬ Btw t q p := fun hb => by
      rcases fp q hq hb with h | h
      · exact g.1 h
      · exact hpq h.symm
    have h1 := hη.s2 q hq p hp hnb
    have h2 := side_le g
    have h3 : Btw t u p := btw_iff.2 ⟨1 - l, by linarith, by linarith, by
      rw [hu]; push_cast; ring⟩
    have h4 : ‖t - q‖ ≤ ‖t - u‖ + ‖u - q‖ := norm_sub_le_norm_sub_add_norm_sub t u q
    have h5 : ‖q - p‖ ≤ ‖q - u‖ + ‖u - p‖ := norm_sub_le_norm_sub_add_norm_sub q u p
    rw [norm_sub_rev q u] at h5
    unfold Btw at h3
    linarith

/-- **Safety**: robots at different points do not meet outside the target. -/
theorem rnd_sep {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η) {x y : Fin n → ℂ}
    (hS : ∀ i, x i ∈ S) (hr : Rnd S t η x y) {i j : Fin n} (hne : x i ≠ x j) (he : y i = y j) :
    y i = t := by
  have hi := hr i
  have hj := hr j
  rw [← he] at hj
  rcases hi with hi | hi | hi
  · rcases hj with hj | hj | hj
    · exact absurd (hi.symm.trans hj) hne
    · exact go_sep hη (hS j) (hS i) hne.symm hj (Or.inl hi)
    · exfalso
      have h1 := hη.s1 _ (hS i) _ (hS j) hne
      have h2 := side_le hj
      rw [hi] at h2
      nlinarith [mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x i)),
        mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x j))]
  · exact go_sep hη (hS i) (hS j) hne hi hj
  · rcases hj with hj | hj | hj
    · exfalso
      have h1 := hη.s1 _ (hS i) _ (hS j) hne
      have h2 := side_le hi
      rw [hj, norm_sub_rev] at h2
      nlinarith [mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x i)),
        mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x j))]
    · exact go_sep hη (hS j) (hS i) hne.symm hj (Or.inr (Or.inr hi))
    · exfalso
      have h1 := hη.s1 _ (hS i) _ (hS j) hne
      have h2 := side_le hi
      have h3 := side_le hj
      have h4 : ‖x i - x j‖ ≤ ‖x i - y i‖ + ‖y i - x j‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [norm_sub_rev (x i) (y i)] at h4
      nlinarith [mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x i)),
        mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x j))]

open Classical in
/-- The measure: the quadruples `(i, j, q, p)` with robot `q` on the closed segment from the midpoint
of `i, j` to `p`.  A closed condition, so small moves only remove quadruples. -/
def Z2 {n : ℕ} (x : Fin n → ℂ) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun a => Btw ((x a.1 + x a.2.1) / 2) (x a.2.2.1) (x a.2.2.2)

theorem mem_Z2 {n : ℕ} {x : Fin n → ℂ} {i j q p : Fin n} :
    (i, j, q, p) ∈ Z2 x ↔ Btw ((x i + x j) / 2) (x q) (x p) := by
  simp [Z2]

theorem z2_sub {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η) {x y : Fin n → ℂ}
    (hS : ∀ i, x i ∈ S) (hy : ∀ i, ‖y i - x i‖ ≤ bet S η * ‖t - x i‖) : Z2 y ⊆ Z2 x := by
  rintro ⟨i, j, q, p⟩ h
  rw [mem_Z2] at h ⊢
  by_contra hn
  have h1 := hη.s3 _ (hS i) _ (hS j) _ (hS q) _ (hS p) hn
  unfold Btw at h
  set m := (x i + x j) / 2
  set m' := (y i + y j) / 2
  have hm : 2 * ‖m' - m‖ ≤ ‖y i - x i‖ + ‖y j - x j‖ := by
    have : (2 : ℂ) * (m' - m) = (y i - x i) + (y j - x j) := by
      simp only [m, m']; ring
    have h2 := norm_add_le (y i - x i) (y j - x j)
    rw [← this, norm_mul] at h2
    norm_num at h2
    exact h2
  have a1 := norm_add₃_le (a := m - m') (b := m' - y q) (c := y q - x q)
  have a2 := norm_add₃_le (a := x q - y q) (b := y q - y p) (c := y p - x p)
  have a3 := norm_add₃_le (a := m' - m) (b := m - x p) (c := x p - y p)
  rw [show m - m' + (m' - y q) + (y q - x q) = m - x q by ring, norm_sub_rev m m'] at a1
  rw [show x q - y q + (y q - y p) + (y p - x p) = x q - x p by ring, norm_sub_rev (x q) (y q)] at a2
  rw [show m' - m + (m - x p) + (x p - y p) = m' - y p by ring, norm_sub_rev (x p) (y p)] at a3
  have b1 := mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x i))
  have b2 := mul_nonneg (bet_nonneg hη) (norm_nonneg (t - x j))
  linarith [hy i, hy j, hy q, hy p]

/-- A blocked robot has a free blocker. -/
theorem free_blocker {S : Finset ℂ} {t p : ℂ} (h : ¬ Free S t p) :
    ∃ q ∈ S, q ≠ t ∧ q ≠ p ∧ Btw t q p ∧ Free S t q := by
  classical
  have h' : ∃ q ∈ S, Btw t q p ∧ q ≠ t ∧ q ≠ p := by
    by_contra hno
    refine h fun q hq hb => ?_
    by_contra h2
    have := not_or.1 h2
    exact hno ⟨q, hq, hb, this.1, this.2⟩
  obtain ⟨q0, hq0, h0⟩ := h'
  obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image (S.filter fun q => Btw t q p ∧ q ≠ t ∧ q ≠ p)
    (fun q => ‖t - q‖) ⟨q0, Finset.mem_filter.2 ⟨hq0, h0⟩⟩
  obtain ⟨hqS, hb, hqt, hqp⟩ := Finset.mem_filter.1 hq
  refine ⟨q, hqS, hqt, hqp, hb, fun u hu hbu => ?_⟩
  by_contra h2
  obtain ⟨hut, huq⟩ := not_or.1 h2
  unfold Btw at hb hbu
  have p1 : 0 < ‖u - q‖ := norm_pos_iff.2 (sub_ne_zero.2 huq)
  have p2 : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hqp)
  have t1 : ‖u - p‖ ≤ ‖u - q‖ + ‖q - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have t2 : ‖t - p‖ ≤ ‖t - u‖ + ‖u - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hup : u ≠ p := by
    rintro rfl
    linarith
  have := hmin u (Finset.mem_filter.2 ⟨hu, by unfold Btw; linarith, hut, hup⟩)
  linarith

/-- **A sidestep removes a quadruple** in a round without other moves. -/
theorem side_strict {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} {x y : Fin n → ℂ}
    (hS : Finset.univ.image x = S) (hG : t ∈ S ∨ Good S t)
    (hr : ∀ i, y i = x i ∨ Side S t η (x i) (y i)) {p : Fin n} (hp : Side S t η (x p) (y p)) :
    ∃ a ∈ Z2 x, a ∉ Z2 y := by
  obtain ⟨hpt, hnf, h, h0, -, hy⟩ := hp
  obtain ⟨q, hq, hqt, hqp, hb, hqf⟩ := free_blocker hnf
  have still : ∀ v ∈ S, (v = t ∨ Free S t v) → ∃ a, x a = v ∧ y a = v := by
    intro v hv hv'
    rw [← hS] at hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨a, rfl, ?_⟩
    rcases hr a with h | h
    · exact h
    · rcases hv' with h' | h'
      · exact absurd h' h.1
      · exact absurd h' h.2.1
  obtain ⟨i, hi, j, hj, fi, fj, c, hc, hm⟩ : ∃ i ∈ S, ∃ j ∈ S, (i = t ∨ Free S t i) ∧
      (j = t ∨ Free S t j) ∧ ∃ c : ℝ, c < 1 ∧ (i + j) / 2 = t + (c : ℂ) * (q - t) := by
    by_cases ht : t ∈ S
    · exact ⟨t, ht, t, ht, Or.inl rfl, Or.inl rfl, 0, by norm_num, by push_cast; ring⟩
    · obtain ⟨i, hi, j, hj, fi, fj, c⟩ := (hG.resolve_left ht).g4 ht q hq hqf
      exact ⟨i, hi, j, hj, Or.inr fi, Or.inr fj, c⟩
  obtain ⟨i', xi, yi⟩ := still i hi fi
  obtain ⟨j', xj, yj⟩ := still j hj fj
  obtain ⟨q', xq, yq⟩ := still q hq (Or.inr hqf)
  obtain ⟨r, r0, r1, hr'⟩ := btw_iff.1 hb
  have r0' : 0 < r := lt_of_le_of_ne r0 fun h => hqt (by rw [hr', ← h]; push_cast; ring)
  have r1' : r < 1 := lt_of_le_of_ne r1 fun h => hqp (by rw [hr', h]; push_cast; ring)
  have hd : 0 < 1 - c * r := by
    have : c * r < 1 * r := mul_lt_mul_of_pos_right hc r0'
    linarith
  have hdc : (1 - c * r : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨(i', j', q', p), mem_Z2.2 ?_, fun hz => ?_⟩
  · rw [xi, xj, xq, hm]
    refine btw_iff.2 ⟨(r - c * r) / (1 - c * r), ?_, ?_, ?_⟩
    · refine div_nonneg ?_ hd.le
      nlinarith
    · rw [div_le_one hd]
      linarith
    · have hk : (((r - c * r) / (1 - c * r) : ℝ) : ℂ) * (1 - c * r) = r - c * r := by
        push_cast
        exact div_mul_cancel₀ _ hdc
      rw [hr']
      linear_combination -(x p - t) * hk
  · have hz' := mem_Z2.1 hz
    rw [yi, yj, yq, hm] at hz'
    obtain ⟨ρ, -, -, e⟩ := btw_iff.1 hz'
    rw [hy, hr'] at e
    have e2 : ((r : ℂ)) * (x p - t) = (c * r + ρ * (1 - ((2 * S.card * |h| : ℝ) : ℂ) - h * I - c * r)) *
        (x p - t) := by
      linear_combination e
    have e3 := mul_right_cancel₀ (sub_ne_zero.2 hpt) e2
    have him := congrArg Complex.im e3
    have hre := congrArg Complex.re e3
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.one_im, Complex.I_im, Complex.I_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
      Complex.add_re] at him hre
    have hρ : ρ = 0 := by
      have : ρ * h = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right h0
    rw [hρ] at hre
    have : (1 - c) * r = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

/-- Robots at the target stay there. -/
theorem rnd_stay {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} {x y : Fin n → ℂ} (hr : Rnd S t η x y)
    {i : Fin n} (h : x i = t) : y i = t := by
  rcases hr i with h' | h' | h'
  · rw [h', h]
  · exact absurd h h'.1
  · exact absurd h h'.1

/-- A sidestep does not reach the target. -/
theorem side_ne {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η) {p q : ℂ} (h : Side S t η p q) :
    q ≠ t := by
  rintro rfl
  have h1 := side_le h
  have h2 : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.1.symm)
  nlinarith [hη.le]

/-- **The potential of a configuration without multiplicity** never grows, and drops by at least `1`
when a free robot is stopped before the target. -/
theorem pot_D {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η) {x y : Fin n → ℂ}
    (hx : Function.Injective x) (hS : Finset.univ.image x = S) (hG : ∀ p ∈ S, FS S t ≤ FS S p)
    (hr : Rnd S t η x y) : pairSum y ≤ pairSum x ∧
      ((∃ i, Go S t (x i) (y i) ∧ y i ≠ t) → pairSum y ≤ pairSum x - 1) := by
  have hn : (S.card : ℝ) = n := by
    rw [← hS, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ i, x i ∈ S := fun i => hS ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hc : ∀ i, ∃ (l : ℝ) (e : ℂ), 0 ≤ l ∧ l ≤ 1 ∧ y i = x i + l • (t - x i) + e ∧
      2 * n * ‖e‖ ≤ l * ‖t - x i‖ ∧ (Go S t (x i) (y i) ∧ y i ≠ t → 1 ≤ l * ‖t - x i‖) := by
    intro i
    rcases hr i with h | h | h
    · refine ⟨0, 0, le_rfl, zero_le_one, by rw [h]; simp, by simp, ?_⟩
      rintro ⟨⟨hne, -, l, l0, -, e, -⟩, -⟩
      rw [h] at e
      have : (l : ℂ) * (t - x i) = 0 := by linear_combination -e
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by exact_mod_cast h) l0.ne'
      · exact absurd (sub_eq_zero.1 h).symm hne
    · obtain ⟨-, -, l, l0, l1, e, h1⟩ := h
      refine ⟨l, 0, l0.le, l1, by rw [e, Complex.real_smul, add_zero], by
        rw [norm_zero, mul_zero]; positivity, ?_⟩
      rintro ⟨-, hne⟩
      rcases h1 with h1 | h1
      · exact absurd (by rw [e, h1]; push_cast; ring) hne
      · rwa [e, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg l0.le] at h1
    · have hside := h
      obtain ⟨-, hnf, h, -, hh, e⟩ := h
      refine ⟨2 * S.card * |h|, (h : ℂ) * I * (t - x i), by positivity, ?_, ?_, ?_, ?_⟩
      · have := hη.le
        unfold bet at this
        have h2 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        nlinarith [hη.pos]
      · rw [e, Complex.real_smul]
        ring
      · rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, hn]
        exact le_of_eq (by ring)
      · rintro ⟨hgo, -⟩
        exact absurd hgo.2.1 hnf
  choose l e l0 l1 hy he hp using hc
  have h1 := pairSum_step x t l e l0 l1 fun j _ => by
    rw [dsum_eq_fs hx, dsum_eq_fs hx, hS]
    exact hG _ (hmem j)
  have hy' : (fun j => x j + l j • (t - x j) + e j) = y := (funext hy).symm
  rw [hy'] at h1
  have h2 : 2 * n * ∑ j, ‖e j‖ ≤ ∑ j, l j * ‖t - x j‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => he j
  have h3 : ∀ i ∈ Finset.univ, 0 ≤ l i * ‖t - x i‖ := fun i _ => mul_nonneg (l0 i) (norm_nonneg _)
  refine ⟨by linarith [Finset.sum_nonneg h3], ?_⟩
  rintro ⟨i, hi⟩
  have := hp i hi
  have h4 := Finset.single_le_sum h3 (Finset.mem_univ i)
  linarith

/-- **The potential after the first multiplicity**: the sum of the distances to it. -/
theorem pot_M {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η) {x y : Fin n → ℂ}
    (hS : ∀ i, x i ∈ S) (hr : Rnd S t η x y) : dsum y t ≤ dsum x t ∧
      ((∃ i, Go S t (x i) (y i) ∧ y i ≠ t) → dsum y t ≤ dsum x t - 1) := by
  have hc : ∀ i, ‖t - y i‖ ≤ ‖t - x i‖ ∧
      (Go S t (x i) (y i) ∧ y i ≠ t → ‖t - y i‖ ≤ ‖t - x i‖ - 1) := by
    have hgo : ∀ i, Go S t (x i) (y i) → ‖t - y i‖ ≤ ‖t - x i‖ ∧
        (y i ≠ t → ‖t - y i‖ ≤ ‖t - x i‖ - 1) := by
      rintro i ⟨-, -, l, l0, l1, e, h1⟩
      have h2 : ‖t - y i‖ = (1 - l) * ‖t - x i‖ := by
        rw [e, show t - (x i + (l : ℂ) * (t - x i)) = ((1 - l : ℝ) : ℂ) * (t - x i) by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h3 : ‖y i - x i‖ = l * ‖t - x i‖ := by
        rw [e, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg l0.le]
      refine ⟨by rw [h2]; nlinarith [norm_nonneg (t - x i)], fun hne => ?_⟩
      rcases h1 with h1 | h1
      · exact absurd (by rw [e, h1]; push_cast; ring) hne
      · linarith
    intro i
    refine ⟨?_, fun h => (hgo i h.1).2 h.2⟩
    rcases hr i with h | h | h
    · rw [h]
    · exact (hgo i h).1
    · obtain ⟨-, -, h, -, hh, e⟩ := h
      have hk1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.2 ⟨_, hS i⟩
      have ha := abs_nonneg h
      have hk : 2 * S.card * |h| ≤ 1 := by
        have := hη.le
        unfold bet at this
        nlinarith [hη.pos]
      rw [e, show t - (x i + (((2 * S.card * |h| : ℝ) : ℂ) + (h : ℂ) * I) * (t - x i)) =
        (((1 - 2 * S.card * |h| : ℝ) : ℂ) + ((-h : ℝ) : ℂ) * I) * (t - x i) by push_cast; ring,
        norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ((norm_add_le _ _).trans ?_)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_eq_abs, abs_neg]
      nlinarith
  refine ⟨Finset.sum_le_sum fun i _ => (hc i).1, ?_⟩
  rintro ⟨i, hi⟩
  unfold dsum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ (fun j => ‖t - x j‖) (Finset.mem_univ i)]
  have := (hc i).2 hi
  have h2 : ∑ j ∈ Finset.univ.erase i, ‖t - y j‖ ≤ ∑ j ∈ Finset.univ.erase i, ‖t - x j‖ :=
    Finset.sum_le_sum fun j _ => (hc j).1
  linarith

theorem upd_sum {n : ℕ} {M : Type*} [AddCommGroup M] (x : Fin n → ℂ) (p : Fin n) (t : ℂ)
    (F : ℂ → M) : ∑ j, F (Function.update x p t j) = ∑ j, F (x j) + (F t - F (x p)) := by
  have : ∑ j, (F (Function.update x p t j) - F (x j)) = F t - F (x p) := by
    rw [Finset.sum_eq_single p]
    · rw [Function.update_self]
    · intro j _ hj
      rw [Function.update_of_ne hj, sub_self]
    · intro h
      exact absurd (Finset.mem_univ p) h
  rw [← this, Finset.sum_sub_distrib]
  abel

/-- **A lone arrival** at an unoccupied target establishes `VV`. -/
theorem arr_vv {n : ℕ} (hn : 3 ≤ n) {S : Finset ℂ} {t : ℂ} (hG : Good S t) {x : Fin n → ℂ}
    (hx : Function.Injective x) (hS : Finset.univ.image x = S) (ht : t ∉ S) {p : Fin n}
    (hf : Free S t (x p)) : VV (Function.update x p t) := by
  have hmem : ∀ i, x i ∈ S := fun i => hS ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hcard : 2 ≤ S.card := by
    rw [← hS, Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
    omega
  have hne : ∀ i, x i ≠ t := fun i h => ht (h ▸ hmem i)
  set z := Function.update x p t with hz
  have hzp : z p = t := Function.update_self _ _ _
  have hzq : ∀ q, q ≠ p → z q = x q := fun q hq => Function.update_of_ne hq _ _
  have dz : ∀ u, dsum z u = FS S u + (‖u - t‖ - ‖u - x p‖) := by
    intro u
    have := upd_sum x p t fun v => ‖u - v‖
    rw [← hS, ← dsum_eq_fs hx]
    exact this
  have hd : x p - t ≠ 0 := sub_ne_zero.2 (hne p)
  have tie : ∀ q, ¬ dsum z t < dsum z (x q) → FS S (x q) = FS S t ∧ Btw (x q) t (x p) := by
    intro q h
    rw [dz, dz, sub_self, norm_zero] at h
    have h1 := hG.g1 _ (hmem q)
    have h2 : ‖x q - x p‖ ≤ ‖x q - t‖ + ‖t - x p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    unfold Btw
    constructor <;> linarith
  by_cases h : ∃ s, s ≠ p ∧ ¬ dsum z t < dsum z (x s)
  · obtain ⟨s, hsp, hs⟩ := h
    have par : ∀ q, Btw (x q) t (x p) → ∃ α : ℝ, 0 < α ∧ x q = t + ((-α : ℝ) : ℂ) * (x p - t) := by
      intro q hb
      obtain ⟨r, r0, r1, e⟩ := btw_iff.1 hb
      have r0' : 0 < r := lt_of_le_of_ne r0 fun h => hne q (by
        rw [← h] at e; rw [e]; push_cast; ring)
      have r1' : r < 1 := lt_of_le_of_ne r1 fun h => hne p (by
        rw [h] at e; rw [e]; push_cast; ring)
      have hr : (0 : ℝ) < 1 - r := by linarith
      have hrc : (1 - r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      refine ⟨r / (1 - r), by positivity, mul_left_cancel₀ hrc ?_⟩
      have hk : (1 - r : ℂ) * ((r / (1 - r) : ℝ) : ℂ) = r := by
        push_cast
        exact mul_div_cancel₀ _ hrc
      push_cast at hk ⊢
      linear_combination -e + (x p - t) * hk
    have aux : ∀ u v : ℂ, ∀ α β : ℝ, 0 < α → α < β → u = t + ((-α : ℝ) : ℂ) * (x p - t) →
        v = t + ((-β : ℝ) : ℂ) * (x p - t) → FS S u = FS S t → FS S v = FS S t → u ∈ S → False := by
      intro u v α β h1 h2 hu hv fu fv huS
      have hβ : 0 < β := h1.trans h2
      have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      have e : t + ((α / β : ℝ) : ℂ) * (v - t) = u := by
        have hk : ((α / β : ℝ) : ℂ) * β = α := by
          push_cast
          exact div_mul_cancel₀ _ hβc
        rw [hv, hu]
        push_cast at hk ⊢
        linear_combination -(x p - t) * hk
      have := fs_line_lt S t v (r := α / β) (by positivity) ((div_lt_one hβ).2 h2) (fun h => by
        rw [← h] at hv
        have h0 : ((-β : ℝ) : ℂ) * (x p - t) = 0 := by linear_combination -hv
        rcases mul_eq_zero.1 h0 with h | h
        · push_cast at h; exact hβc (neg_eq_zero.1 h)
        · exact hd h) (by rw [e]; exact huS)
      rw [e, fu, fv] at this
      linarith
    obtain ⟨fs, bs⟩ := tie s hs
    obtain ⟨β, β0, es⟩ := par s bs
    have uniq : ∀ q, ¬ dsum z t < dsum z (x q) → q = s := by
      intro q hq
      obtain ⟨fq, bq⟩ := tie q hq
      obtain ⟨α, α0, eq⟩ := par q bq
      rcases lt_trichotomy α β with h | h | h
      · exact (aux _ _ α β α0 h eq es fq fs (hmem q)).elim
      · exact hx (by rw [eq, es, h])
      · exact (aux _ _ β α β0 h es eq fs fq (hmem s)).elim
    refine ⟨p, s, fun q hqp hqs => ?_, Or.inr ?_⟩
    · have h1 : dsum z t < dsum z (x q) := by
        by_contra h
        exact hqs (uniq q h)
      rw [hzp, hzq q hqp, hzq s hsp]
      exact ⟨h1, lt_of_le_of_lt (not_lt.1 hs) h1⟩
    · rcases hG.g3 ht with hg | hg
      · have := hg _ (hmem s)
        linarith
      have hsim : IsSim (fun u => 2 * t - u) := ⟨-1, 2 * t, by norm_num, Or.inl fun u => by ring⟩
      have hsym : Sym S (fun u => 2 * t - u) := by
        refine ⟨hsim, Finset.eq_of_subset_of_card_le ?_ ?_⟩
        · rw [Finset.image_subset_iff]
          exact hg
        · rw [Finset.card_image_of_injective _ hsim.inj]
      have hcen : cen x = t := by
        have h1 := cS_image hsim ⟨_, hmem p⟩
        rw [hsym.2] at h1
        rw [cen_eq_cS hx, hS]
        linear_combination h1 / 2
      have hv := hsym.fs hcard (x s)
      rw [fs] at hv
      have ev : 2 * t - x s = t + (β : ℂ) * (x p - t) := by
        rw [es]; push_cast; ring
      have hβ1 : β = 1 := by
        rcases lt_trichotomy β 1 with h | h | h
        · exfalso
          rcases hf _ (hg _ (hmem s)) (btw_iff.2 ⟨β, β0.le, h.le, ev⟩) with h' | h'
          · rw [ev] at h'
            have h0 : (β : ℂ) * (x p - t) = 0 := by linear_combination h'
            rcases mul_eq_zero.1 h0 with h | h
            · exact β0.ne' (by exact_mod_cast h)
            · exact hd h
          · rw [ev] at h'
            have h0 : ((β : ℂ) - 1) * (x p - t) = 0 := by linear_combination h'
            rcases mul_eq_zero.1 h0 with h1 | h1
            · exact h.ne (by exact_mod_cast sub_eq_zero.1 h1)
            · exact hd h1
        · exact h
        · exfalso
          have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast β0.ne'
          have e : t + ((1 / β : ℝ) : ℂ) * ((2 * t - x s) - t) = x p := by
            have hk : ((1 / β : ℝ) : ℂ) * β = 1 := by
              push_cast
              exact div_mul_cancel₀ _ hβc
            rw [ev]
            linear_combination (x p - t) * hk
          have h1 := fs_line_lt S t (2 * t - x s) (r := 1 / β) (by positivity)
            ((div_lt_one β0).2 h) (fun h' => hne s (by linear_combination h')) (by
              rw [e]; exact hmem p)
          rw [e] at h1
          have h2 := hG.g1 _ (hmem p)
          rw [hv] at h1
          linarith
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hcz : cen z = t + ((-(n : ℝ)⁻¹ : ℝ) : ℂ) * (x p - t) := by
        have h1 := upd_sum x p t fun v => v
        have h2 : cen z = cen x + (n : ℂ)⁻¹ * (t - x p) := by
          unfold cen
          rw [← mul_add]
          exact congrArg _ h1
        rw [h2, hcen]
        push_cast
        ring
      have a1 : z p - cen z = (((n : ℝ)⁻¹ : ℝ) : ℂ) * (x p - t) := by
        rw [hzp, hcz]; push_cast; ring
      have a2 : z s - cen z = ((-(1 - (n : ℝ)⁻¹) : ℝ) : ℂ) * (x p - t) := by
        rw [hzq s hsp, hcz, es, hβ1]; push_cast; ring
      have hi : (n : ℝ)⁻¹ ≤ 1 / 3 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn3
      have hi0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
      rw [a1, a2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hi0, Real.norm_of_nonpos (by linarith)]
      intro h'
      have := mul_right_cancel₀ (norm_ne_zero_iff.2 hd) h'
      linarith
  · refine ⟨p, p, fun q hqp _ => ?_, Or.inl rfl⟩
    have h1 : dsum z t < dsum z (x q) := by
      by_contra h'
      exact h ⟨q, hqp, h'⟩
    rw [hzp, hzq q hqp]
    exact ⟨h1, h1⟩

end Round

/-! ## The runs of the rule -/

section Run

open Complex

theorem fin_partial (W : ℕ → ℝ) (B : ℕ → Prop) (hW : ∀ s, 0 ≤ W s)
    (h : ∀ s, W (s + 1) ≤ W s ∧ (B s → W (s + 1) ≤ W s - 1)) : ∃ T, ∀ s ≥ T, ¬ B s := by
  classical
  obtain ⟨T, hT⟩ := eventually_small W (fun s => if B s then 1 else 0) hW
    (fun s => by split_ifs <;> norm_num) (fun s => by
      split_ifs with hb
      · exact (h s).2 hb
      · linarith [(h s).1])
  refine ⟨T, fun s hs hb => ?_⟩
  have := hT s hs
  simp only [hb, ite_true] at this
  exact lt_irrefl _ this

/-- A sequence that at each step stays or lowers a natural number is eventually constant. -/
theorem ev_const {α : Type*} (X : ℕ → α) (μ : α → ℕ) : ∀ (N T : ℕ), μ (X T) ≤ N →
    (∀ s ≥ T, X (s + 1) = X s ∨ μ (X (s + 1)) < μ (X s)) → ∃ T' ≥ T, ∀ s ≥ T', X s = X T' := by
  intro N
  induction N with
  | zero =>
    intro T h0 h
    refine ⟨T, le_rfl, fun s hs => ?_⟩
    induction s, hs using Nat.le_induction with
    | base => rfl
    | succ s hs ih =>
      rcases h s hs with h1 | h1
      · rw [h1, ih]
      · rw [ih] at h1; omega
  | succ N IH =>
    intro T h0 h
    by_cases hc : ∀ s ≥ T, X (s + 1) = X s
    · refine ⟨T, le_rfl, fun s hs => ?_⟩
      induction s, hs using Nat.le_induction with
      | base => rfl
      | succ s hs ih => rw [hc s hs, ih]
    · push Not at hc
      obtain ⟨s, hs, hne⟩ := hc
      have hm : ∀ u ≥ T, μ (X u) ≤ μ (X T) := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base => exact le_rfl
        | succ u hu ih =>
          rcases h u hu with h1 | h1
          · rw [h1]; exact ih
          · omega
      have h1 := (h s hs).resolve_left hne
      have h2 := hm s hs
      obtain ⟨T', hT', h3⟩ := IH (s + 1) (by omega) fun u hu => h u (by omega)
      exact ⟨T', by omega, h3⟩

open Classical in
/-- The target of a configuration: the first multiplicity, or the equivariant target. -/
def tgt (T : Finset ℂ → ℂ) {n : ℕ} (x : Fin n → ℂ) : ℂ :=
  if h : ∃ i j, i ≠ j ∧ x i = x j then x h.choose else T (Finset.univ.image x)

/-- The configuration has the multiplicity `m` and no other. -/
def Leg {n : ℕ} (m : ℂ) (x : Fin n → ℂ) : Prop :=
  (∃ i j, i ≠ j ∧ x i = m ∧ x j = m) ∧ ∀ i j, i ≠ j → x i = x j → x i = m

theorem tgt_leg (T : Finset ℂ → ℂ) {n : ℕ} {m : ℂ} {x : Fin n → ℂ} (h : Leg m x) :
    tgt T x = m := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, h2⟩ := h
  have he : ∃ i j, i ≠ j ∧ x i = x j := ⟨i, j, hij, hi.trans hj.symm⟩
  unfold tgt
  rw [dite_eq_left he]
  obtain ⟨k, hk, e⟩ := he.choose_spec
  exact h2 _ k hk e

theorem tgt_inj (T : Finset ℂ → ℂ) {n : ℕ} {x : Fin n → ℂ} (h : Function.Injective x) :
    tgt T x = T (Finset.univ.image x) := by
  unfold tgt
  rw [dite_eq_right]
  rintro ⟨i, j, hij, e⟩
  exact hij (h e)

theorem no_arrival {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} {x y : Fin n → ℂ} (hr : Rnd S t η x y)
    (hB : ¬ ∃ i, Go S t (x i) (y i) ∧ y i ≠ t) {i : Fin n} (ha : ¬ (x i ≠ t ∧ y i = t)) :
    y i = x i ∨ Side S t η (x i) (y i) := by
  rcases hr i with h | h | h
  · exact Or.inl h
  · by_cases hy : y i = t
    · exact absurd ⟨h.1, hy⟩ ha
    · exact absurd ⟨i, h, hy⟩ hB
  · exact Or.inr h

theorem still_or_strict {n : ℕ} {S : Finset ℂ} {t : ℂ} {η : ℝ} (hη : Small S t η)
    {x y : Fin n → ℂ} (hS : Finset.univ.image x = S) (hG : t ∈ S ∨ Good S t)
    (h : ∀ i, y i = x i ∨ Side S t η (x i) (y i)) :
    y = x ∨ ((Z2 y).card < (Z2 x).card ∧ ∀ i, ‖y i - x i‖ ≤ bet S η * ‖t - x i‖) := by
  have hmem : ∀ i, x i ∈ S := fun i => hS ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hle : ∀ i, ‖y i - x i‖ ≤ bet S η * ‖t - x i‖ := by
    intro i
    rcases h i with h | h
    · rw [h, sub_self, norm_zero]
      exact mul_nonneg (bet_nonneg hη) (norm_nonneg _)
    · exact side_le h
  by_cases hs : ∃ p, Side S t η (x p) (y p)
  · right
    obtain ⟨p, hp⟩ := hs
    obtain ⟨a, ha, ha'⟩ := side_strict hS hG h hp
    exact ⟨Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨z2_sub hη hmem hle, fun e => ha' (e ▸ ha)⟩), hle⟩
  · left
    funext i
    exact (h i).resolve_right fun h' => hs ⟨i, h'⟩

theorem z2_card {n : ℕ} (x : Fin n → ℂ) :
    (Z2 x).card ≤ Fintype.card (Fin n × Fin n × Fin n × Fin n) := Finset.card_le_univ _

/-- **The runs of the rule gather the correct robots `C`**, for at least three robots and at most one
multiplicity at the start. -/
theorem run_gathers {T : Finset ℂ → ℂ} (hT : ∀ S : Finset ℂ, 2 ≤ S.card → Good S (T S)) {n : ℕ}
    (hn : 3 ≤ n) (X : ℕ → Fin n → ℂ) (C : Set (Fin n))
    (hstep : ∀ s, ∃ η, Small (Finset.univ.image (X s)) (tgt T (X s)) η ∧
      Rnd (Finset.univ.image (X s)) (tgt T (X s)) η (X s) (X (s + 1)))
    (hact : ∀ i ∈ C, ∀ N, ∃ s ≥ N, X s i = tgt T (X s) ∨ X (s + 1) i ≠ X s i)
    (h0 : ∀ i j k l, i ≠ j → X 0 i = X 0 j → k ≠ l → X 0 k = X 0 l → X 0 i = X 0 k) :
    ∃ N p, ∀ s ≥ N, ∀ i ∈ C, X s i = p := by
  have hmem : ∀ s i, X s i ∈ Finset.univ.image (X s) := fun s i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have fin : (∃ N, ∀ s ≥ N, X s = X N) → ∃ N p, ∀ s ≥ N, ∀ i ∈ C, X s i = p := by
    rintro ⟨N, hN⟩
    refine ⟨N, tgt T (X N), fun s hs i hi => ?_⟩
    obtain ⟨u, hu, h⟩ := hact i hi N
    rw [hN u hu, hN (u + 1) (by omega)] at h
    rw [hN s hs]
    exact h.resolve_right fun h' => h' rfl
  set K := Fintype.card (Fin n × Fin n × Fin n × Fin n) with hK
  -- after the first multiplicity
  have hM : ∀ s0 m, Leg m (X s0) → ∃ N p, ∀ s ≥ N, ∀ i ∈ C, X s i = p := by
    intro s0 m hm
    have hl : ∀ s ≥ s0, Leg m (X s) := by
      intro s hs
      induction s, hs using Nat.le_induction with
      | base => exact hm
      | succ s hs ih =>
        obtain ⟨η, hη, hr⟩ := hstep s
        rw [tgt_leg T ih] at hη hr
        obtain ⟨⟨i, j, hij, hi, hj⟩, h2⟩ := ih
        refine ⟨⟨i, j, hij, rnd_stay hr hi, rnd_stay hr hj⟩, fun a b hab e => ?_⟩
        by_cases hx : X s a = X s b
        · exact rnd_stay hr (h2 a b hab hx)
        · exact rnd_sep hη (hmem s) hr hx e
    obtain ⟨N1, hN1⟩ := fin_partial (fun s => dsum (X (s0 + s)) m)
      (fun s => ∃ i, Go (Finset.univ.image (X (s0 + s))) m (X (s0 + s) i) (X (s0 + s + 1) i) ∧
        X (s0 + s + 1) i ≠ m)
      (fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _) (fun s => by
        obtain ⟨η, hη, hr⟩ := hstep (s0 + s)
        rw [tgt_leg T (hl _ (by omega))] at hη hr
        exact pot_M hη (hmem _) hr)
    classical
    refine fin ?_
    obtain ⟨N, -, hN⟩ := ev_const X
      (fun x => (Finset.univ.filter fun i => x i ≠ m).card * (K + 1) + (Z2 x).card) _ (s0 + N1) le_rfl
      (fun s hs => by
        obtain ⟨η, hη, hr⟩ := hstep s
        have hls := hl s (by omega)
        rw [tgt_leg T hls] at hη hr
        have hB := hN1 (s - s0) (by omega)
        rw [show s0 + (s - s0) = s by omega] at hB
        have hsub : (Finset.univ.filter fun i => X (s + 1) i ≠ m) ⊆
            Finset.univ.filter fun i => X s i ≠ m := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, fun h => hi.2 (rnd_stay hr h)⟩
        by_cases ha : ∃ i, X s i ≠ m ∧ X (s + 1) i = m
        · right
          obtain ⟨i, hi, hi'⟩ := ha
          have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e => by
            have : i ∈ Finset.univ.filter fun i => X s i ≠ m := Finset.mem_filter.2
              ⟨Finset.mem_univ i, hi⟩
            rw [← e, Finset.mem_filter] at this
            exact this.2 hi'⟩)
          have h2 := z2_card (X (s + 1))
          nlinarith
        · have hmS : m ∈ Finset.univ.image (X s) := by
            obtain ⟨⟨i, -, -, hi, -⟩, -⟩ := hls
            exact hi ▸ hmem s i
          rcases still_or_strict (y := X (s + 1)) hη rfl (Or.inl hmS)
            (fun i => no_arrival hr hB fun h => ha ⟨i, h⟩) with h | ⟨h, -⟩
          · exact Or.inl h
          · right
            have h1 := Finset.card_le_card hsub
            nlinarith)
    exact ⟨N, hN⟩
  -- a multiplicity appears at some time
  by_cases hinj : ∀ s, Function.Injective (X s)
  · have hcard : ∀ s, (Finset.univ.image (X s)).card = n := fun s => by
      rw [Finset.card_image_of_injective _ (hinj s), Finset.card_univ, Fintype.card_fin]
    have hG : ∀ s, Good (Finset.univ.image (X s)) (tgt T (X s)) := fun s => by
      rw [tgt_inj T (hinj s)]
      exact hT _ (by rw [hcard]; omega)
    obtain ⟨N1, hN1⟩ := fin_partial (fun s => pairSum (X s))
      (fun s => ∃ i, Go (Finset.univ.image (X s)) (tgt T (X s)) (X s i) (X (s + 1) i) ∧
        X (s + 1) i ≠ tgt T (X s))
      (fun s => pairSum_nonneg _) (fun s => by
        obtain ⟨η, hη, hr⟩ := hstep s
        exact pot_D hη (hinj s) rfl (hG s).g1 hr)
    classical
    refine fin ?_
    obtain ⟨N, -, hN⟩ := ev_const X
      (fun x => (if VV x then 0 else 1) * (K + 1) + (Z2 x).card) _ N1 le_rfl
      (fun s hs => by
        obtain ⟨η, hη, hr⟩ := hstep s
        have hB := hN1 s hs
        have g := hG s
        set t := tgt T (X s)
        by_cases ha : ∃ i, X s i ≠ t ∧ X (s + 1) i = t
        · right
          obtain ⟨i, hi, hi'⟩ := ha
          have htS : t ∉ Finset.univ.image (X s) := by
            intro h
            obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
            have h1 := hinj (s + 1) ((rnd_stay hr hj).trans hi'.symm)
            exact hi (h1 ▸ hj)
          have hnV : ¬ VV (X s) := fun h => htS (g.g2 n _ (hinj s) rfl h)
          have hfree : Free (Finset.univ.image (X s)) t (X s i) := by
            rcases hr i with h | h | h
            · exact absurd (h.symm.trans hi') hi
            · exact h.2.1
            · exact absurd hi' (side_ne hη h)
          have hV : VV (X (s + 1)) := by
            refine hη.s4 n (hcard s).symm (X s) rfl _ (Or.inr ⟨i, rfl⟩)
              (arr_vv hn g (hinj s) rfl htS hfree) _ fun k => ?_
            by_cases hk : k = i
            · rw [hk, Function.update_self, hi', sub_self, norm_zero]
              exact mul_nonneg (bet_nonneg hη) (norm_nonneg _)
            · rw [Function.update_of_ne hk]
              rcases no_arrival hr hB (i := k) (fun h => hk (hinj (s + 1) (h.2.trans hi'.symm)))
                with h | h
              · rw [h, sub_self, norm_zero]
                exact mul_nonneg (bet_nonneg hη) (norm_nonneg _)
              · exact side_le h
          have h2 := z2_card (X (s + 1))
          simp only [hV, hnV, ite_true, ite_false]
          omega
        · rcases still_or_strict (y := X (s + 1)) hη rfl (Or.inr g)
            (fun i => no_arrival hr hB fun h => ha ⟨i, h⟩) with h | ⟨h, hle⟩
          · exact Or.inl h
          · right
            have hV : VV (X s) → VV (X (s + 1)) := fun h =>
              hη.s4 n (hcard s).symm (X s) rfl _ (Or.inl rfl) h _ hle
            by_cases h1 : VV (X s)
            · simp only [h1, hV h1, ite_true]
              omega
            · simp only [h1, ite_false]
              split_ifs <;> omega)
    exact ⟨N, hN⟩
  · classical
    have hex : ∃ s, ¬ Function.Injective (X s) := not_forall.1 hinj
    have hs := Nat.find_spec hex
    have hmin := fun u => Nat.find_min hex (m := u)
    generalize Nat.find hex = s at hs hmin
    obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 hs
    refine hM s (X s i) ⟨⟨i, j, hij, rfl, e.symm⟩, fun a b hab e' => ?_⟩
    rcases s with _ | s
    · exact h0 a b i j hab e' hij e
    · have hi := not_not.1 (hmin s (by omega))
      obtain ⟨η, hη, hr⟩ := hstep s
      rw [rnd_sep hη (hmem s) hr (hi.ne hab) e', rnd_sep hη (hmem s) hr (hi.ne hij) e]

/-- No multiplicity, or exactly one. -/
def Legal {n : ℕ} (x : Fin n → ℂ) : Prop := Function.Injective x ∨ ∃ m, Leg m x

/-- A round keeps the configuration legal. -/
theorem rnd_legal (T : Finset ℂ → ℂ) {n : ℕ} {x y : Fin n → ℂ} {η : ℝ} (hx : Legal x)
    (hη : Small (Finset.univ.image x) (tgt T x) η)
    (hr : Rnd (Finset.univ.image x) (tgt T x) η x y) : Legal y := by
  have hmem : ∀ i, x i ∈ Finset.univ.image x := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases hx with hx | ⟨m, hm⟩
  · by_cases hy : Function.Injective y
    · exact Or.inl hy
    · obtain ⟨i, j, e, hij⟩ := Function.not_injective_iff.1 hy
      have h1 := rnd_sep hη hmem hr (hx.ne hij) e
      exact Or.inr ⟨tgt T x, ⟨i, j, hij, h1, e ▸ h1⟩, fun a b hab e' =>
        rnd_sep hη hmem hr (hx.ne hab) e'⟩
  · rw [tgt_leg T hm] at hη hr
    obtain ⟨⟨i, j, hij, hi, hj⟩, h2⟩ := hm
    refine Or.inr ⟨m, ⟨i, j, hij, rnd_stay hr hi, rnd_stay hr hj⟩, fun a b hab e => ?_⟩
    by_cases hx : x a = x b
    · exact rnd_stay hr (h2 a b hab hx)
    · exact rnd_sep hη hmem hr hx e

/-- One size of sidesteps for the whole round. -/
theorem rnd_of {n : ℕ} (hn : 0 < n) {S : Finset ℂ} {t : ℂ} {x y : Fin n → ℂ}
    (h : ∀ i, y i = x i ∨ Go S t (x i) (y i) ∨ ∃ η, Small S t η ∧ Side S t η (x i) (y i)) :
    ∃ η, Small S t η ∧ Rnd S t η x y := by
  have h' : ∀ i, ∃ η, Small S t η ∧ (y i = x i ∨ Go S t (x i) (y i) ∨ Side S t η (x i) (y i)) := by
    intro i
    obtain ⟨η0, h0⟩ := small_exists S t
    rcases h i with h | h | ⟨η, h1, h2⟩
    · exact ⟨η0, h0, Or.inl h⟩
    · exact ⟨η0, h0, Or.inr (Or.inl h)⟩
    · exact ⟨η, h1, Or.inr (Or.inr h2)⟩
  choose η h1 h2 using h'
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ η ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨η k, h1 k, fun i => ?_⟩
  rcases h2 i with h | h | ⟨a, b, c, d, e, f⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, b, c, d, e.trans (hk i (Finset.mem_univ i)), f⟩)

end Run

/-! ## The program -/

section Program

open Complex

/-- The equivariant target function. -/
def TT : Finset ℂ → ℂ := target_fun.choose

theorem TT_good (S : Finset ℂ) (h : 2 ≤ S.card) : Good S (TT S) := target_fun.choose_spec.1 S h

theorem TT_sim (S : Finset ℂ) (φ : ℂ → ℂ) (h : IsSim φ) (hS : 2 ≤ S.card) :
    TT (S.image φ) = φ (TT S) := target_fun.choose_spec.2 S φ h hS

open Classical in
/-- The target a robot computes from the points `S` and the multiplicities `Mu` it sees. -/
def tS (S Mu : Finset ℂ) : ℂ := if h : Mu.Nonempty then h.choose else TT S

/-- A size for the sidesteps that is small enough. -/
def etaF (S : Finset ℂ) (t : ℂ) : ℝ := (small_exists S t).choose

open Classical in
/-- The destination of the robot at `p`: the target if nobody is in between, else a sidestep. -/
def destC (S Mu : Finset ℂ) (p : ℂ) : ℂ :=
  if p = tS S Mu ∨ Free S (tS S Mu) p then tS S Mu
  else p + (((2 * S.card * etaF S (tS S Mu) : ℝ) : ℂ) + (etaF S (tS S Mu) : ℂ) * I) * (tS S Mu - p)

theorem tS_eq {n : ℕ} (hn : 2 ≤ n) {φ : ℂ → ℂ} (hφ : IsSim φ) {x : Fin n → ℂ} (hx : Legal x)
    {Mu : Finset ℂ} (hMu : ∀ z, z ∈ Mu ↔ ∃ i j, i ≠ j ∧ φ (x i) = z ∧ φ (x j) = z) :
    tS ((Finset.univ.image x).image φ) Mu = φ (tgt TT x) := by
  unfold tS
  rcases hx with hx | ⟨m, hm⟩
  · rw [dite_eq_right, tgt_inj TT hx, TT_sim _ _ hφ]
    · rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
      exact hn
    · rintro ⟨z, hz⟩
      obtain ⟨i, j, hij, h1, h2⟩ := (hMu z).1 hz
      exact hij (hx (hφ.inj (h1.trans h2.symm)))
  · rw [tgt_leg TT hm]
    have hne : Mu.Nonempty := by
      obtain ⟨⟨i, j, hij, h1, h2⟩, -⟩ := hm
      exact ⟨φ m, (hMu _).2 ⟨i, j, hij, by rw [h1], by rw [h2]⟩⟩
    rw [dite_eq_left hne]
    obtain ⟨i, j, hij, h1, h2⟩ := (hMu _).1 hne.choose_spec
    rw [← h1, hm.2 i j hij (hφ.inj (h1.trans h2.symm))]

/-- **One move of the program**, seen from the global plane. -/
theorem move_spec {S Mu : Finset ℂ} {t : ℂ} {φ : ℂ → ℂ} (hφ : IsSim φ) {D p y : ℂ}
    (ht : tS (S.image φ) Mu = φ t) (hD : φ D = destC (S.image φ) Mu (φ p)) {l : ℝ} (l0 : 0 ≤ l)
    (l1 : l ≤ 1) (hy : y = p + (l : ℂ) * (D - p)) (hf : y = D ∨ 1 ≤ ‖y - p‖) :
    (p = t ∧ y = p) ∨ (y ≠ p ∧ (Go S t p y ∨ ∃ η, Small S t η ∧ Side S t η p y)) := by
  obtain ⟨l, l0, l1, hy, hf⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ y = p + (l : ℂ) * (D - p) ∧
      (l = 1 ∨ 1 ≤ ‖y - p‖) := by
    rcases hf with h | h
    · exact ⟨1, one_pos, le_rfl, by rw [h]; push_cast; ring, Or.inl rfl⟩
    · refine ⟨l, lt_of_le_of_ne l0 fun h0 => ?_, l1, hy, Or.inr h⟩
      rw [hy, ← h0] at h
      norm_num at h
  have l0c : (l : ℂ) ≠ 0 := by exact_mod_cast l0.ne'
  unfold destC at hD
  rw [ht] at hD
  by_cases hc : p = t ∨ Free S t p
  · rw [ite_eq_left (by rwa [hφ.inj.eq_iff, free_sim hφ])] at hD
    have hDt := hφ.inj hD
    by_cases hp : p = t
    · left
      refine ⟨hp, ?_⟩
      rw [hy, hDt, hp, sub_self, mul_zero, add_zero]
    · right
      rw [hDt] at hy
      refine ⟨fun h => ?_, Or.inl ⟨hp, hc.resolve_left hp, l, l0, l1, hy, hf⟩⟩
      rw [h] at hy
      have : (l : ℂ) * (t - p) = 0 := by linear_combination -hy
      exact hp (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left l0c)).symm
  · right
    rw [ite_eq_right (by rwa [hφ.inj.eq_iff, free_sim hφ])] at hD
    obtain ⟨hp, hnf⟩ := not_or.1 hc
    have hs : Small (S.image φ) (φ t) (etaF (S.image φ) (φ t)) := (small_exists _ _).choose_spec
    generalize etaF (S.image φ) (φ t) = η at hs hD
    rw [Finset.card_image_of_injective _ hφ.inj] at hD
    have hη := small_sim hφ hs
    obtain ⟨e, he, hstep⟩ := hφ.step
    have hee : e * (e * η) = η := by rcases he with rfl | rfl <;> ring
    have habs : |e| = 1 := by rcases he with rfl | rfl <;> simp
    have hDe : D = p + (((2 * S.card * η : ℝ) : ℂ) + ((e * η : ℝ) : ℂ) * I) * (t - p) := by
      refine hφ.inj ?_
      rw [hstep, hee, hD]
    have hh : l * (e * η) ≠ 0 := by
      refine mul_ne_zero l0.ne' (mul_ne_zero ?_ hη.pos.ne')
      rcases he with rfl | rfl <;> norm_num
    have hha : |l * (e * η)| = l * η := by
      rw [abs_mul, abs_mul, habs, one_mul, abs_of_pos l0, abs_of_pos hη.pos]
    have hside : Side S t η p y := by
      refine ⟨hp, hnf, l * (e * η), hh, ?_, ?_⟩
      · rw [hha]
        nlinarith [hη.pos]
      · rw [hha, hy, hDe]
        push_cast
        ring
    refine ⟨fun h => ?_, Or.inr ⟨η, hη, hside⟩⟩
    obtain ⟨-, -, h', h0, -, e1⟩ := hside
    rw [h] at e1
    have h2 : (((2 * S.card * |h'| : ℝ) : ℂ) + (h' : ℂ) * I) * (t - p) = 0 := by
      linear_combination -e1
    have h3 := (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 (Ne.symm hp))
    have h4 := congrArg Complex.im h3
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, Complex.zero_im] at h4
    exact h0 (by linarith)

end Program

/-! ## The bridge to the model -/

section Bridge

open Complex ComplexConjugate MobilityMatters MobilityMatters.Common MobilityMatters.Assemble.Plane

/-- The plane of the model as `ℂ`. -/
def toC (p : P) : ℂ := ⟨p 0, p 1⟩

def ofC (z : ℂ) : P := !₂[z.re, z.im]

theorem toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

theorem toC_injective : Function.Injective toC := by
  intro p q h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem toC_line (p q : P) (r : ℝ) : toC (p + r • (q - p)) = toC p + (r : ℂ) * (toC q - toC p) := by
  apply Complex.ext <;> simp [toC]

theorem toC_dist (p q : P) : dist p q = ‖toC p - toC q‖ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp only [toC, Complex.sub_re, Complex.sub_im]
  ring

/-- Every frame acts on `ℂ` as a similarity. -/
theorem frame_sim (F : Frame) : ∃ φ, IsSim φ ∧ (∀ p, toC (F.toLocal p) = φ (toC p)) ∧
    ∀ u, φ (toC (F.toGlobal u)) = toC u := by
  have hx : ∀ x : P, F.toLocal x 0 =
      F.scale * (F.R 0 0 * (x 0 - F.origin 0) + F.R 0 1 * (x 1 - F.origin 1)) := by
    intro x
    simp [Frame.toLocal]
  have hy : ∀ x : P, F.toLocal x 1 =
      F.scale * (F.R 1 0 * (x 0 - F.origin 0) + F.R 1 1 * (x 1 - F.origin 1)) := by
    intro x
    simp [Frame.toLocal]
  have e00 := congrFun (congrFun F.orthogonal 0) 0
  have e01 := congrFun (congrFun F.orthogonal 0) 1
  have e11 := congrFun (congrFun F.orthogonal 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  have hs := F.scale_pos
  generalize F.R 0 0 = a at *
  generalize F.R 0 1 = b at *
  generalize F.R 1 0 = c at *
  generalize F.R 1 1 = d at *
  have hd : d = (a * d - b * c) * a := by linear_combination -d * e00 + c * e01
  have hb : b = -((a * d - b * c) * c) := by linear_combination -b * e00 + a * e01
  have hdet : (a * d - b * c - 1) * (a * d - b * c + 1) = 0 := by
    linear_combination (b * b + d * d) * e00 + e11 - (a * b + c * d) * e01
  have hne : (F.scale : ℂ) * ((a : ℂ) + (c : ℂ) * I) ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hs.ne') fun h => ?_
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    rw [h0, h1] at e00
    norm_num at e00
  have key : ∃ φ, IsSim φ ∧ ∀ p, toC (F.toLocal p) = φ (toC p) := by
    rcases mul_eq_zero.1 hdet with h | h
    · have h1 : a * d - b * c = 1 := by linarith
      rw [h1] at hd hb
      refine ⟨fun z => (F.scale : ℂ) * ((a : ℂ) + (c : ℂ) * I) * z +
        -((F.scale : ℂ) * ((a : ℂ) + (c : ℂ) * I) * toC F.origin),
        ⟨_, _, hne, Or.inl fun _ => rfl⟩, fun p => ?_⟩
      apply Complex.ext
      · show F.toLocal p 0 = _
        rw [hx, hb]
        simp [toC]
        ring
      · show F.toLocal p 1 = _
        rw [hy, hd]
        simp [toC]
        ring
    · have h1 : a * d - b * c = -1 := by linarith
      rw [h1] at hd hb
      refine ⟨fun z => (F.scale : ℂ) * ((a : ℂ) + (c : ℂ) * I) * conj z +
        -((F.scale : ℂ) * ((a : ℂ) + (c : ℂ) * I) * conj (toC F.origin)),
        ⟨_, _, hne, Or.inr fun _ => rfl⟩, fun p => ?_⟩
      apply Complex.ext
      · show F.toLocal p 0 = _
        rw [hx, hb]
        simp [toC]
        ring
      · show F.toLocal p 1 = _
        rw [hy, hd]
        simp [toC]
        ring
  obtain ⟨φ, h1, h2⟩ := key
  exact ⟨φ, h1, h2, fun u => by rw [← h2, F.toLocal_toGlobal]⟩

open Classical in
/-- The program in the plane of the model: own point and the seen points with their occupancy. -/
def destP (own : P) (seen : Finset (P × Occupancy)) : P :=
  ofC (destC (seen.image fun q => toC q.1)
    ((seen.filter fun q => q.2 = Occupancy.multiple).image fun q => toC q.1) (toC own))

/-- The program of the row: no state, no light. -/
def crashCompute (v : planeView .weak .none 1 0) : Unit × Unit × P := ((), (), destP v.own v.seen)

def crashAlgo0 : PlaneAlgo axes_crash 0 where
  c := 1 -- one light state, i.e. no colour (`crashAlgo_colours`: `coloursAt = 0`)
  init := ()
  initLight := ()
  compute := crashCompute

def crashUniform : PlaneUniformProgram axes_crash :=
  PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo crashAlgo0)

def crashAlgo : model_crash.Algo :=
  ⟨crashUniform, Compose.Parts.uniform_admissible parts_crash axes_crash goal_crash rfl
    crashUniform⟩

theorem look_S {n : ℕ} (F : Frame) {φ : ℂ → ℂ} (h : ∀ p, toC (F.toLocal p) = φ (toC p))
    (pos : Config n) (i : Fin n) :
    ((Multiplicity.observe .weak (visiblePositions .unlimited F pos i) : Finset (P × Occupancy)).image
      fun q => toC q.1) = (Finset.univ.image fun j => toC (pos j)).image φ := by
  rw [CrashMultiplicityImpossible.visiblePositions_unlimited]
  change ((Finset.univ.val.map fun j => F.toLocal (pos j)).toFinset.image _).image _ = _
  ext z
  simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, (h _).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, h _⟩

open Classical in
theorem look_M {n : ℕ} (F : Frame) {φ : ℂ → ℂ} (h : ∀ p, toC (F.toLocal p) = φ (toC p))
    (pos : Config n) (i : Fin n) (z : ℂ) :
    z ∈ (((Multiplicity.observe .weak (visiblePositions .unlimited F pos i) :
      Finset (P × Occupancy)).filter fun q => q.2 = Occupancy.multiple).image fun q => toC q.1) ↔
      ∃ a b, a ≠ b ∧ φ (toC (pos a)) = z ∧ φ (toC (pos b)) = z := by
  rw [CrashMultiplicityImpossible.visiblePositions_unlimited]
  set m := Finset.univ.val.map fun j => F.toLocal (pos j) with hm
  have hcount : ∀ p, m.count p = (Finset.univ.filter fun j => p = F.toLocal (pos j)).card := by
    intro p
    rw [hm, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  have hocc : ∀ k, Occupancy.ofCount k = Occupancy.multiple ↔ k ≠ 1 := by
    intro k
    unfold Occupancy.ofCount
    by_cases hk : k = 1 <;> simp [hk]
  change z ∈ ((m.toFinset.image fun p => (p, Occupancy.ofCount (m.count p))).filter _).image _ ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, h2⟩, rfl⟩
    have h3 := (hocc _).1 h2
    have h4 : 0 < m.count p := Multiset.count_pos.2 hp
    rw [hcount] at h3 h4
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1
      (show 1 < (Finset.univ.filter fun j => p = F.toLocal (pos j)).card by omega)
    refine ⟨a, b, hab, ?_, ?_⟩
    · rw [← h, ← (Finset.mem_filter.1 ha).2]
    · rw [← h, ← (Finset.mem_filter.1 hb).2]
  · rintro ⟨a, b, hab, h1, h2⟩
    rw [← h] at h1 h2
    have h3 : F.toLocal (pos a) = F.toLocal (pos b) := toC_injective (h1.trans h2.symm)
    refine ⟨_, ⟨⟨F.toLocal (pos a), Multiset.mem_map.2 ⟨a, Finset.mem_univ_val a, rfl⟩, rfl⟩, ?_⟩, h1⟩
    refine (hocc _).2 ?_
    rw [hcount]
    have : 1 < (Finset.univ.filter fun j => F.toLocal (pos a) = F.toLocal (pos j)).card :=
      Finset.one_lt_card.2 ⟨a, by simp, b, by simp [h3], hab⟩
    omega

theorem step_position {k : ℕ} {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes_crash ((crashUniform.run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system axes_crash ((crashUniform.run k).at pat))
      (planeState axes_crash.memory)) (i : Fin k) (hi : i ∈ A) :
    (step _ (PlaneAlgo.algorithm axes_crash ((crashUniform.run k).at pat)) A adv c i).1.1 =
      stopPoint (c i).1.1 ((adv.frames i).toGlobal (destP ((adv.frames i).toLocal (c i).1.1)
        (Multiplicity.observe .weak
          (visiblePositions .unlimited (adv.frames i) (fun j => (c j).1.1) i))))
        (adv.travel i) 1 := by
  rw [step_active_position _ _ A adv c hi]
  rfl

/-- One robot that the program moves. -/
theorem robot_spec {n : ℕ} (hn : 2 ≤ n) (F : Frame) (pos : Config n) (i : Fin n) (τ : ℝ)
    (hx : Legal fun j => toC (pos j)) {y : P}
    (hy : y = stopPoint (pos i) (F.toGlobal (destP (F.toLocal (pos i))
      (Multiplicity.observe .weak (visiblePositions .unlimited F pos i)))) τ 1) :
    (toC (pos i) = tgt TT (fun j => toC (pos j)) ∧ toC y = toC (pos i)) ∨
      (toC y ≠ toC (pos i) ∧
        (Go (Finset.univ.image fun j => toC (pos j)) (tgt TT fun j => toC (pos j))
          (toC (pos i)) (toC y) ∨
        ∃ η, Small (Finset.univ.image fun j => toC (pos j)) (tgt TT fun j => toC (pos j)) η ∧
          Side (Finset.univ.image fun j => toC (pos j)) (tgt TT fun j => toC (pos j)) η
            (toC (pos i)) (toC y))) := by
  obtain ⟨φ, hφ, h1, h2⟩ := frame_sim F
  set D := F.toGlobal (destP (F.toLocal (pos i))
      (Multiplicity.observe .weak (visiblePositions .unlimited F pos i))) with hD
  have hseg := stopPoint_mem_segment (pos i) D τ 1
  have hfar := stopPoint_reaches_or_far (pos i) D τ 1
  rw [← hy] at hseg hfar
  rw [segment_eq_image'] at hseg
  obtain ⟨l, ⟨l0, l1⟩, hl⟩ := hseg
  refine move_spec hφ (tS_eq hn hφ hx (look_M F h1 pos i)) (D := toC D) ?_ l0 l1 ?_ ?_
  · rw [hD, h2, destP, toC_ofC, look_S F h1, h1]
  · rw [← hl, toC_line]
  · rcases hfar with h | h
    · exact Or.inl (by rw [h])
    · right
      rwa [toC_dist, norm_sub_rev] at h

theorem crashAlgo_solves (w : model_crash.World) (hw : FaultContracts.legalCrashStart w.1.2.start) :
    model_crash.Solves crashAlgo w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hk : TeamOk goal_crash.team k := hwf.1
  have hk3 : 3 ≤ k := hk
  change (Compose.compose axes_crash goal_crash parts_crash).Solves
    (Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) crashAlgo () k) ⟨⟨k, inst⟩, hwf⟩
  have hrun : Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) crashAlgo () k =
        ⟨k, crashAlgo.1.run k, crashAlgo.2 k hk⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hk
  rw [hrun]
  refine ⟨rfl, ?_⟩
  intro h e he0 hsched _hframes _hfaults
  have hs : Schedule.IsSSync e.sched := hsched
  change ∀ d : CrashData e, AtMostFaulty _ d.crashed →
    Survey.Gathering.CorrectGathers (correctRobots d.crashed) (fun t i => (e.conf t i).1.1)
  intro d _hd
  set X : ℕ → Fin k → ℂ := fun s i => toC (e.conf s i).1.1 with hX
  have hrob : ∀ s i, (e.conf (s + 1) i = e.conf s i ∧ (i ∉ d.crashed → i ∉ e.sched s)) ∨
      (e.FollowsStep s i ∧ i ∈ e.sched s) := by
    intro s i
    by_cases hf : e.FollowsStep s i
    · by_cases ha : i ∈ e.sched s
      · exact Or.inr ⟨hf, ha⟩
      · exact Or.inl ⟨e.inactive_unchanged hf ha, fun _ => ha⟩
    · by_cases hc : i ∈ d.crashed
      · refine Or.inl ⟨(d.crashes i hc).2 s ?_, fun h => absurd hc h⟩
        by_contra hlt
        exact hf ((d.crashes i hc).1 s (not_le.1 hlt))
      · exact absurd (d.correct s i hc) hf
  have hround : ∀ s, Legal (X s) → ∀ i, e.FollowsStep s i ∧ i ∈ e.sched s →
      (X s i = tgt TT (X s) ∧ X (s + 1) i = X s i) ∨ (X (s + 1) i ≠ X s i ∧
        (Go (Finset.univ.image (X s)) (tgt TT (X s)) (X s i) (X (s + 1) i) ∨
        ∃ η, Small (Finset.univ.image (X s)) (tgt TT (X s)) η ∧
          Side (Finset.univ.image (X s)) (tgt TT (X s)) η (X s i) (X (s + 1) i))) := by
    intro s hl i hi
    have h1 := congrArg (fun c => c.1.1) hi.1
    exact robot_spec (n := k) (show 2 ≤ k by omega) ((e.adv s).frames i) (fun j => (e.conf s j).1.1) i
      ((e.adv s).travel i) hl (h1.trans (step_position (e.sched s) (e.adv s) (e.conf s) i hi.2))
  have hstep : ∀ s, Legal (X s) → ∃ η, Small (Finset.univ.image (X s)) (tgt TT (X s)) η ∧
      Rnd (Finset.univ.image (X s)) (tgt TT (X s)) η (X s) (X (s + 1)) := by
    intro s hl
    refine rnd_of (by omega) fun i => ?_
    rcases hrob s i with h | h
    · left
      show toC (e.conf (s + 1) i).1.1 = toC (e.conf s i).1.1
      rw [h.1]
    · rcases hround s hl i h with h | h
      · exact Or.inl h.2
      · exact Or.inr h.2
  have hstart : ∀ i, X 0 i = toC (inst.start i) := by
    intro i
    have := congrFun he0 i
    exact congrArg toC (congrArg (fun c => c.1.1) this)
  have h0 : ∀ i j a b, i ≠ j → X 0 i = X 0 j → a ≠ b → X 0 a = X 0 b → X 0 i = X 0 a := by
    intro i j a b hij h1 hab h2
    rw [hstart, hstart] at h1 h2
    rw [hstart, hstart]
    have hmem : ∀ u v, u ≠ v → inst.start u = inst.start v →
        inst.start u ∈ FaultContracts.multiplicitySites inst.start := by
      intro u v huv e
      unfold FaultContracts.multiplicitySites
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u), u, v, huv, rfl, e.symm⟩
    exact congrArg toC (Finset.card_le_one.1 hw _ (hmem i j hij (toC_injective h1)) _
      (hmem a b hab (toC_injective h2)))
  have hleg : ∀ s, Legal (X s) := by
    intro s
    induction s with
    | zero =>
      by_cases hi : Function.Injective (X 0)
      · exact Or.inl hi
      · obtain ⟨i, j, e', hij⟩ := Function.not_injective_iff.1 hi
        exact Or.inr ⟨X 0 i, ⟨i, j, hij, rfl, e'.symm⟩, fun a b hab h => h0 a b i j hab h hij e'⟩
    | succ s ih =>
      obtain ⟨η, h1, h2⟩ := hstep s ih
      exact rnd_legal TT ih h1 h2
  obtain ⟨N, p, hp⟩ := run_gathers TT_good hk3 X {i | i ∉ d.crashed} (fun s => hstep s (hleg s))
    (fun i hi N => by
      obtain ⟨s, hsN, ha⟩ := hs.2 i N
      refine ⟨s, hsN, ?_⟩
      rcases hrob s i with h | h
      · exact absurd ha (h.2 hi)
      · rcases hround s (hleg s) i h with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1) h0
  refine ⟨N, ofC p, fun s hsN i hi => ?_⟩
  refine toC_injective ?_
  rw [toC_ofC]
  exact hp s hsN i (by simpa [correctRobots] using hi)

theorem crashAlgo_colours (w : model_crash.World) : model_crash.coloursAt crashAlgo w ≤ 0 := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change (Compose.compose axes_crash goal_crash parts_crash).colours
    (Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) crashAlgo () k) ≤ 0
  have hk : TeamOk goal_crash.team k := hwf.1
  have hrun : Compose.uniformRun axes_crash goal_crash (parts_crash.readings axes_crash goal_crash)
      (parts_crash.admitsIdle axes_crash goal_crash rfl) crashAlgo () k =
        ⟨k, crashAlgo.1.run k, crashAlgo.2 k hk⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hk
  rw [hrun]
  exact le_of_eq rfl

end Bridge

/-! ## The class of the row is inhabited -/

/-- Three robots at three distinct points of a line. -/
def start3 : Fin 3 → P := fun i => !₂[(i : ℝ), 0]

theorem start3_injective : Function.Injective start3 := by
  intro i j h
  have h0 := congrArg (fun v : P => v 0) h
  simpa [start3, Fin.ext_iff] using h0

theorem start3_legal : FaultContracts.legalCrashStart start3 := by
  classical
  unfold FaultContracts.legalCrashStart FaultContracts.multiplicitySites
  rw [Finset.card_eq_zero.2]
  · exact Nat.zero_le _
  · refine Finset.filter_eq_empty_iff.2 ?_
    rintro p - ⟨i, j, hij, hi, hj⟩
    exact hij (start3_injective (hi.trans hj.symm))

/-- The instance of three robots at `start3`. -/
def world3 : model_crash.World :=
  ⟨⟨3, ⟨start3, 0⟩⟩, by
    refine ⟨show 3 ≤ 3 by norm_num, trivial, ?_⟩
    show (MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning goal_crash).start
      axes_crash _ _
    simp [MobilityMatters.Assemble.Plane.Assumptions.Family.Gathering.Goal.meaning, axes_crash]⟩

/-- **The class of the row is inhabited**: the model admits three robots at three distinct points,
a legal start. -/
theorem crash_3_inhabited : Claims.gathering.obligation_Pattanayak2019Crash_crash_3_at_model_inhabited :=
  ⟨CrashMultiplicityImpossible.idleUniform, world3,
    MobilityMatters.Assemble.Plane.Compose.composeT_admits parts_crash rfl _ world3, start3_legal⟩

/-- **Row `obligation_Pattanayak2019Crash_crash_3`**: one program with no colour gathers the correct
robots from every start with at most one multiplicity point, for every team of at least three
robots, any number of crashes up to `k - 1`, SSYNC, non-rigid moves, weak multiplicity detection and
no agreement on the frames.  The class is inhabited by `world3`. -/
theorem obligation_Pattanayak2019Crash_crash_3 :
    Claims.gathering.obligation_Pattanayak2019Crash_crash_3_at_model :=
  ⟨crashAlgo, 0, ⟨world3,
    ⟨MobilityMatters.Assemble.Plane.Compose.composeT_admits parts_crash rfl crashAlgo world3,
      trivial⟩, start3_legal⟩, fun w _ => crashAlgo_colours w, trivial, trivial,
    fun w hw => crashAlgo_solves w hw.2⟩

end

end MobilityMatters.Survey.Gathering.RowsCrash
