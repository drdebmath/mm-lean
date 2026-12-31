module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkConcordance

@[expose] public section

/-!
# Uniform circle formation: a regular polygon has one analogy class

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, §4.1 | `regular_numClasses_one` | PROVED |

Proof: `SED(S)` is the circumscribed disk (`acc_poly_center`), the `k`-th clockwise successor of
vertex `a` is vertex `(a + n - k) % n` (`rgc_poly_seq`, copy of `hxt_poly_seq`), and the angle
at the centre between consecutive vertices is `arccos (cos (2π/n))` (`rgc_theta`). Hence every
clockwise angle sequence is the same constant list, all `μ`-sequences coincide and
`numClasses S = 1`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- The coordinate `0` of the planar point `!₂[x, y]` is `x`. -/
theorem rgc_vec0 (x y : ℝ) : (!₂[x, y] : P).ofLp 0 = x := by simp

/-- The coordinate `1` of the planar point `!₂[x, y]` is `y`. -/
theorem rgc_vec1 (x y : ℝ) : (!₂[x, y] : P).ofLp 1 = y := by simp

/-- Inner product of two vertex vectors of a regular polygon. -/
theorem rgc_inner (o : P) (ρ φ : ℝ) (n i j : ℕ) :
    inner ℝ (polyVertex o ρ φ n i - o) (polyVertex o ρ φ n j - o) =
      ρ ^ 2 * Real.cos ((φ + 2 * Real.pi * i / n) - (φ + 2 * Real.pi * j / n)) := by
  rw [inner_eq_dot, Real.cos_sub]
  simp only [dot, polyVertex, add_sub_cancel_left, rgc_vec0, rgc_vec1]
  ring

/-- Consecutive vertices are `2π/n` apart (up to a full turn). -/
theorem rgc_cos_step (φ : ℝ) {n b : ℕ} (hn : 0 < n) (hb : b < n) :
    Real.cos ((φ + 2 * Real.pi * (b : ℝ) / n) -
      (φ + 2 * Real.pi * (((b + n - 1) % n : ℕ) : ℝ) / n)) = Real.cos (2 * Real.pi / n) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnn : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · have hm : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hc : (((0 + n - 1) % n : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [hm, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hc, show φ + 2 * Real.pi * ((0 : ℕ) : ℝ) / n - (φ + 2 * Real.pi * ((n : ℝ) - 1) / n) =
        2 * Real.pi / n - 2 * Real.pi by
      push_cast
      linear_combination (-2 * Real.pi) * hnn]
    exact Real.cos_sub_two_pi _
  · have hm : (b + n - 1) % n = b - 1 := by
      rw [show b + n - 1 = (b - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hc : (((b + n - 1) % n : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [hm, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    rw [hc]
    congr 1
    ring

/-- The `k`-th clockwise successor of a vertex of a regular polygon (copy of `hxt_poly_seq`). -/
theorem rgc_poly_seq (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n)
    {a k : ℕ} (ha : a < n) (hk : k < n) :
    cwSeq ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n a) k =
      polyVertex o ρ φ n ((a + n - k) % n) := by
  apply acc_seq_rank_eq (acc_poly_noCoRad o hρ φ hn)
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 ha))
    (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega))))
  rw [(acc_poly_center o hρ φ hn).1, acc_poly_w o hρ φ (by omega) a hk]
  exact acc_poly_card_lt o hρ φ (by omega) a hk.le

/-- The angle at the centre between a vertex and its clockwise successor. -/
theorem rgc_theta (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) {b : ℕ}
    (hb : b < n) :
    theta ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n b)
      (polyVertex o ρ φ n ((b + n - 1) % n)) = Real.arccos (Real.cos (2 * Real.pi / n)) := by
  unfold theta
  rw [(acc_poly_center o hρ φ hn).1]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  simp only [vsub_eq_sub]
  rw [rgc_inner, acc_poly_norm o hρ.le, acc_poly_norm o hρ.le, rgc_cos_step φ (by omega) hb]
  have hρ2 : ρ * ρ ≠ 0 := by positivity
  congr 1
  rw [div_eq_iff hρ2]
  ring

/-- Every entry of every clockwise angle sequence of a regular polygon. -/
theorem rgc_entry (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) {a i : ℕ}
    (ha : a < n) (hi : i < n) :
    theta ((Finset.range n).image (polyVertex o ρ φ n))
      (cwSeq ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n a) i)
      (cwSeq ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n a) (i + 1)) =
      Real.arccos (Real.cos (2 * Real.pi / n)) := by
  have hs : cwSeq ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n a) (i + 1) =
      cwSeq ((Finset.range n).image (polyVertex o ρ φ n))
        (cwSeq ((Finset.range n).image (polyVertex o ρ φ n)) (polyVertex o ρ φ n a) i) 1 := by
    exact Function.iterate_succ_apply' _ _ _
  have hb : (a + n - i) % n < n := Nat.mod_lt _ (by omega)
  rw [hs, rgc_poly_seq o hρ φ hn ha hi, rgc_poly_seq o hρ φ hn hb (by omega : 1 < n)]
  exact rgc_theta o hρ φ hn hb

/-- A regular `n`-gon (`n ≥ 2`) has a single analogy class. -/
theorem rgc_numClasses (o : P) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    numClasses ((Finset.range n).image (polyVertex o ρ φ n)) = 1 := by
  have hcard : ((Finset.range n).image (polyVertex o ρ φ n)).card = n :=
    acc_poly_card o hρ φ (by omega)
  have hα : ∀ x ∈ (Finset.range n).image (polyVertex o ρ φ n),
      alphaSeq ((Finset.range n).image (polyVertex o ρ φ n)) x =
        List.ofFn (fun _ : Fin ((Finset.range n).image (polyVertex o ρ φ n)).card =>
          Real.arccos (Real.cos (2 * Real.pi / n))) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    unfold alphaSeq
    exact congrArg List.ofFn (funext fun i =>
      rgc_entry o hρ φ hn (Finset.mem_range.1 ha) (by have := i.isLt; omega))
  obtain ⟨x0, hx0⟩ : ((Finset.range n).image (polyVertex o ρ φ n)).Nonempty :=
    (Finset.nonempty_range_iff.2 (by omega)).image _
  unfold numClasses
  rw [Finset.card_eq_one]
  refine ⟨mu ((Finset.range n).image (polyVertex o ρ φ n)) x0, ?_⟩
  ext l
  rw [Finset.mem_singleton]
  constructor
  · intro hl
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hl
    simp only [mu, betaSeq, hα y hy, hα x0 hx0]
  · rintro rfl
    exact Finset.mem_image_of_mem _ hx0

/-- A regular configuration `S` (`IsRegular S`) with at least three robots has exactly one analogy class: `numClasses S = 1`. Obtained from `rgc_numClasses` after unfolding regularity into a polygon `polyVertex o ρ φ n`. -/
theorem regular_numClasses_one {S : Finset P} (hS : IsRegular S) (hn : 3 ≤ S.card) :
    numClasses S = 1 := by
  obtain ⟨o, ρ, φ, hρ, hSeq⟩ := hS
  rw [hSeq]
  exact rgc_numClasses o hρ φ (by omega)

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
