module

public import MobilityMatters.Assemble.Plane.ProbabilisticGoal
public import MobilityMatters.Formalization.Bound.Scattering.SsyncRandomized
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

/-!
# Scattering with coins, SSYNC: every team scatters with probability 1 (hub task #6294)

Two rows of the variant `ssync_randomized` of the family `scattering`, on the coin runs of
`Assemble/Plane/ProbabilisticGoal.lean` (`CoinRuns.SolvesAS`: non-rigid moves with `δ = 1`,
unlimited visibility, strong multiplicity detection, no crash, every start, every team size,
adaptive adversary, frames re-chosen in every round, reflections included).

| Source | Lean name | Status |
|---|---|---|
| [Dieudonne2009Scatter] Thm 5, p. 5 (Procedure SP scatters in SSM with probability 1) | `obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model` | PROVED (the row: some program scatters with probability 1), by `prog`, not by Procedure SP |
| survey optimality, `0` colours (upper half, `TightnessLedger.json`) | `obligation_optimal_colours_ssync_randomized_at_model` | PROVED, by the same program |
| Procedure SP itself (one coin per activation) scatters with probability 1 | - | NOT STATED here (see "Deviation") |
| no two points merge | `round_no_merge` | PROVED |
| a scattered configuration does not change | `round_scattered` | PROVED |

## The program

`prog`: a robot that is alone on its point stays. A robot on a multiplicity point reads a number
`num coin ∈ [0, 1]` from its fresh tape and moves inside its Voronoi cell: a short step towards
another occupied point, tilted by the slope `num coin / (m + 1)`, where `m` is so large that such
tilts cannot confuse the directions of two occupied points (`Fine`). If it sees no other occupied
point it goes in the direction `(1, num coin)`.

## The proof

* A robot moves less than half of the distance to every other occupied point (`round_short`), so
  no two points merge (`round_no_merge`).
* With probability 1 the numbers of two robots never give the same slope, in any round
  (`ae_apart`), and their first directions, in the frames of round `0`, are not aligned
  (`ae_cross`). These events do not mention the later choices of the adversary.
* On these coins round `0` leaves at least two occupied points (`round_splits`). From then on
  every round in which one of two co-located robots is active separates them, whatever the frames
  and the stops are (`round_separates`). Fairness gives such a round for every pair.

## Deviation from the source and from the brief

The brief's plan was one coin per robot and a uniform lower bound on the probability that a round
separates two robots. The program here reads the whole tape (infinitely many fair bits) instead.
Reason: `AdaptAdv` does not ask the schedule to be a measurable function of the past coins, and
`ProbOne` asks for a measurable set of measure 1. The one-coin argument conditions on the past, so
it needs a measurable schedule. ARGUED, not proved in Lean: with the axiom of choice a schedule
that is not measurable can encode the later coins in the coins of round `0` on a set of outer
measure 1, and it then keeps two co-located robots together against one coin per activation. The
program here separates them on a fixed set of coins of measure 1, for every adversary.
Procedure SP needs no multiplicity detection (p. 5); `prog` uses it only to let the robots stop,
as the paper suggests (section 4, p. 6).
-/

namespace MobilityMatters.Survey.Scattering.Rows.SsyncRandomizedCoins

open MeasureTheory Filter
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.Scattering
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.CoinRuns
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract

noncomputable section

/-! ## Plane vectors: cross product, dot product, quarter turn -/

/-- The cross product of two plane vectors. -/
def cr (x y : P) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The dot product of two plane vectors. -/
def dt (x y : P) : ℝ := x 0 * y 0 + x 1 * y 1

/-- The plane vector with the given coordinates. -/
def vec (a b : ℝ) : P := WithLp.toLp (2 : ℝ≥0∞) ![a, b]

/-- The `0`-coordinate of `vec a b` is `a`. -/
@[simp] theorem vec_zero (a b : ℝ) : vec a b 0 = a := rfl
@[simp] theorem vec_one (a b : ℝ) : vec a b 1 = b := rfl

/-- The quarter turn. -/
def turn (x : P) : P := vec (-x 1) (x 0)

/-- The vector `w` tilted by the slope `a`: its direction makes the angle `arctan a` with `w`. -/
def tilt (w : P) (a : ℝ) : P := w + a • turn w

/-- Two vectors point in the same direction (both nonzero, on one ray from the origin). -/
def Aligned (x y : P) : Prop := cr x y = 0 ∧ 0 < dt x y

/-- Two plane vectors with equal `0`- and `1`-coordinates are equal. -/
theorem ext2 {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- The `0`-coordinate of the tilt of `w` by slope `a`: the `0`-coordinate of `w` minus `a` times its `1`-coordinate. -/
@[simp] theorem tilt_zero (w : P) (a : ℝ) : tilt w a 0 = w 0 - a * w 1 := by
  simp [tilt, turn]; ring

/-- The `1`-coordinate of the tilt of `w` by slope `a`: the `1`-coordinate of `w` plus `a` times its `0`-coordinate. -/
@[simp] theorem tilt_one (w : P) (a : ℝ) : tilt w a 1 = w 1 + a * w 0 := by
  simp [tilt, turn]

/-- A nonzero vector `x` has positive squared length: `0 < dt x x`. -/
theorem dt_self_pos {x : P} (h : x ≠ 0) : 0 < dt x x := by
  by_contra hn
  apply h
  unfold dt at hn
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact ext2 (by simpa using h0) (by simpa using h1)

/-- The cross product of the tilt of `x` by slope `a` and the tilt of `y` by slope `b`, expanded in terms of `cr x y` and `dt x y`. -/
theorem cr_tilt (x y : P) (a b : ℝ) :
    cr (tilt x a) (tilt y b) = cr x y * (1 + a * b) + (b - a) * dt x y := by
  simp only [cr, dt, tilt_zero, tilt_one]; ring

/-- The dot product of the tilt of `x` by slope `a` and the tilt of `y` by slope `b`, expanded in terms of `dt x y` and `cr x y`. -/
theorem dt_tilt (x y : P) (a b : ℝ) :
    dt (tilt x a) (tilt y b) = dt x y * (1 + a * b) + (a - b) * cr x y := by
  simp only [cr, dt, tilt_zero, tilt_one]; ring

/-- A nonzero vector stays nonzero when it is tilted. -/
theorem tilt_ne {w : P} (h : w ≠ 0) (a : ℝ) : tilt w a ≠ 0 := by
  intro h0
  have h1 := dt_tilt w w a a
  rw [h0] at h1
  have h2 := dt_self_pos h
  have h3 : dt (0 : P) 0 = 0 := by simp [dt]
  rw [h3] at h1
  nlinarith [mul_pos h2 (show 0 < 1 + a * a by nlinarith [mul_self_nonneg a])]

/-- Positive multiples of two vectors that are the same nonzero vector: the vectors are aligned. -/
theorem aligned_of_smul_eq {x y : P} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx : x ≠ 0)
    (h : s • x = t • y) : Aligned x y := by
  have h0 : s * x 0 = t * y 0 := by simpa using congrArg (fun z : P => z 0) h
  have h1 : s * x 1 = t * y 1 := by simpa using congrArg (fun z : P => z 1) h
  have e0 : y 0 = s / t * x 0 := by field_simp; linarith
  have e1 : y 1 = s / t * x 1 := by field_simp; linarith
  refine ⟨by simp only [cr, e0, e1]; ring, ?_⟩
  have : dt x y = s / t * dt x x := by simp only [dt, e0, e1]; ring
  rw [this]
  exact mul_pos (div_pos hs ht) (dt_self_pos hx)

/-! ## Tilts too small to confuse two directions -/

/-- Tilts of slope at most `1 / (m + 1)` align two vectors of `W` only if they are already
aligned. -/
def Fine (W : Set P) (m : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ a b : ℝ, |a| ≤ 1 / ((m : ℝ) + 1) → |b| ≤ 1 / ((m : ℝ) + 1) →
    Aligned (tilt x a) (tilt y b) → Aligned x y

/-- For all sufficiently large `m`, tilts of `x` and `y` by slopes `a` and `b` bounded by `1 / (m + 1)` that come out aligned (`Aligned (tilt x a) (tilt y b)`) imply that `x` and `y` are already aligned. -/
theorem fine_pair (x y : P) : ∀ᶠ m : ℕ in atTop, ∀ a b : ℝ, |a| ≤ 1 / ((m : ℝ) + 1) →
    |b| ≤ 1 / ((m : ℝ) + 1) → Aligned (tilt x a) (tilt y b) → Aligned x y := by
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * |dt x y| / |cr x y|)
  filter_upwards [eventually_ge_atTop (N + 1)] with m hm a b ha hb hal
  have hmR : (N : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hhalf : 1 / ((m : ℝ) + 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hab : |a * b| ≤ 1 / 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b, ha.trans hhalf, hb.trans hhalf]
  have hab' := (abs_le.1 hab).1
  obtain ⟨h1, h2⟩ := hal
  rw [cr_tilt] at h1
  rw [dt_tilt] at h2
  by_cases hc : cr x y = 0
  · refine ⟨hc, ?_⟩
    rw [hc, mul_zero, add_zero] at h2
    exact (mul_pos_iff_of_pos_right (by linarith)).1 h2
  · exfalso
    have hcp : 0 < |cr x y| := abs_pos.2 hc
    have e1 : |cr x y| * (1 + a * b) = |b - a| * |dt x y| := by
      rw [← abs_of_pos (show 0 < 1 + a * b by linarith), ← abs_mul, ← abs_mul,
        ← abs_neg ((b - a) * dt x y)]
      congr 1
      linarith
    have e2 : |b - a| ≤ 2 * (1 / ((m : ℝ) + 1)) := by
      have := abs_sub b a
      have h3 := abs_sub_abs_le_abs_sub b a
      calc |b - a| ≤ |b| + |a| := by simpa [sub_eq_add_neg] using abs_add_le b (-a)
        _ ≤ _ := by linarith
    have e3 : |cr x y| * (3 / 4) ≤ 2 * (1 / ((m : ℝ) + 1)) * |dt x y| := by
      have l1 : |cr x y| * (3 / 4) ≤ |cr x y| * (1 + a * b) :=
        mul_le_mul_of_nonneg_left (by linarith) hcp.le
      have l2 := mul_le_mul_of_nonneg_right e2 (abs_nonneg (dt x y))
      linarith
    have e4 : 4 * |dt x y| < (N : ℝ) * |cr x y| := (div_lt_iff₀ hcp).1 hN
    have e5 : |cr x y| * (3 / 4) * ((m : ℝ) + 1) ≤ 2 * |dt x y| := by
      have := mul_le_mul_of_nonneg_right e3 hpos.le
      have e6 : 2 * (1 / ((m : ℝ) + 1)) * |dt x y| * ((m : ℝ) + 1) = 2 * |dt x y| := by
        field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hmR hcp.le]

/-- A finite set `W` of vectors admits a `Fine W m`: some bound `m` makes tilts of slopes at most `1 / (m + 1)` preserve alignedness, in the sense of `Fine`. -/
theorem exists_fine {W : Set P} (hW : W.Finite) : ∃ m, Fine W m := by
  have h : ∀ᶠ m : ℕ in atTop, Fine W m := by
    unfold Fine
    rw [eventually_all_finite hW]
    intro x _
    rw [eventually_all_finite hW]
    intro y _
    exact fine_pair x y
  exact h.exists

/-- A step `ε` along `w` that is short against every vector of `W`. -/
def Short (W : Set P) (w : P) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ y ∈ W, 16 * (ε ^ 2 * dt w w) < dt y y

/-- For a finite set `W` of nonzero vectors and any direction `w`, there is a positive step `ε` that is `Short W w ε`: `16 * (ε ^ 2 * dt w w) < dt y y` for every `y ∈ W`. -/
theorem exists_short {W : Set P} (hW : W.Finite) (h0 : ∀ y ∈ W, y ≠ 0) (w : P) :
    ∃ ε, Short W w ε := by
  have h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ W, 16 * (ε ^ 2 * dt w w) < dt y y := by
    rw [eventually_all_finite hW]
    intro y hy
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    have hc : Continuous fun ε : ℝ => 16 * (ε ^ 2 * dt w w) := by fun_prop
    have := hc.tendsto 0
    apply this.eventually_lt_const
    simpa using dt_self_pos (h0 y hy)
  obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-! ## The number read from a coin tape -/

/-- The number in `[0, 1]` that a robot reads from its coin tape: an injective measurable
function of the tape. -/
def num (x : Coin) : ℝ := (unitInterval.sigmoid (embeddingReal Coin x) : ℝ)

/-- The number `num x` read from a coin tape `x` is nonnegative. -/
theorem num_nonneg (x : Coin) : 0 ≤ num x := (unitInterval.sigmoid (embeddingReal Coin x)).2.1

/-- The number `num x` read from a coin tape `x` is at most `1`. -/
theorem num_le_one (x : Coin) : num x ≤ 1 := (unitInterval.sigmoid (embeddingReal Coin x)).2.2

/-- The number `num` read from a coin tape is injective: distinct tapes give distinct numbers, so `num x = num y` implies `x = y`. -/
theorem num_injective : Function.Injective num := by
  intro x y h
  exact (measurableEmbedding_sigmoid_comp_embeddingReal Coin).injective (Subtype.ext h)

/-- The function `num`, reading the number in `[0, 1]` from a coin tape, is measurable. -/
theorem num_measurable : Measurable num :=
  measurable_subtype_coe.comp (measurableEmbedding_sigmoid_comp_embeddingReal Coin).measurable

/-- For either Boolean value `b`, the fair coin assigns probability at most `1 / 2` to the singleton `{b}`. -/
theorem fairCoin_singleton_le (b : Bool) : fairCoin {b} ≤ 1 / 2 := by
  cases b with
  | true => exact fairCoin_true.le
  | false =>
    have h : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [h, prob_compl_eq_one_sub (measurableSet_singleton true), fairCoin_true]
    simp

/-- One tape has probability zero. -/
theorem tape_null (x : Coin) : Measure.infinitePi (fun _ : ℕ => fairCoin) {x} = 0 := by
  have h : ∀ n : ℕ, Measure.infinitePi (fun _ : ℕ => fairCoin) {x} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    calc Measure.infinitePi (fun _ : ℕ => fairCoin) {x}
        ≤ Measure.infinitePi (fun _ : ℕ => fairCoin)
            (Set.pi (Finset.range n : Set ℕ) fun b => {x b}) := by
          apply measure_mono
          rintro y rfl b _
          rfl
      _ = ∏ b ∈ Finset.range n, fairCoin {x b} :=
          Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)
      _ ≤ ∏ _b ∈ Finset.range n, (1 / 2 : ℝ≥0∞) :=
          Finset.prod_le_prod fun b _ => fairCoin_singleton_le _
      _ = _ := by simp
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  exact le_antisymm (ge_of_tendsto' ht h) (zero_le)

/-- The tapes of two robots in one round are two independent sequences of fair coins. -/
theorem tape_pair_law {k : ℕ} (t : ℕ) {i j : Fin k} (hij : i ≠ j) :
    (coinLaw k).map (fun ω => (ω.tape t i, ω.tape t j)) =
      (Measure.infinitePi (fun _ : ℕ => fairCoin)).prod
        (Measure.infinitePi (fun _ : ℕ => fairCoin)) := by
  let f : Bool × ℕ → ℕ × Fin k × ℕ := fun p => (t, (if p.1 then i else j), p.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    cases a <;> cases a' <;> simp_all [f]
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ × Fin k × ℕ => fairCoin) hf
  have h2 := Measure.infinitePi_map_curry (X := Bool) (fun (_ : Bool) (_ : ℕ) => fairCoin)
  have h3 := Measure.infinitePi_map_eval_prod
    (P := fun _ : Bool => Measure.infinitePi (fun _ : ℕ => fairCoin))
    (i := true) (j := false) (by decide)
  rw [← h3, ← h2, ← h1, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Two tapes avoid a thin set**: a measurable set of pairs of tapes, each of whose sections has
at most one tape, is hit with probability zero. -/
theorem pair_null {k : ℕ} (t : ℕ) {i j : Fin k} (hij : i ≠ j) {S : Set (Coin × Coin)}
    (hS : MeasurableSet S) (hs : ∀ x y y', (x, y) ∈ S → (x, y') ∈ S → y = y') :
    ∀ᵐ ω ∂(coinLaw k), (ω.tape t i, ω.tape t j) ∉ S := by
  have hm : Measurable (fun ω : CoinOutcome k => (ω.tape t i, ω.tape t j)) := by
    unfold CoinOutcome.tape
    fun_prop
  have h0 : (coinLaw k).map (fun ω => (ω.tape t i, ω.tape t j)) S = 0 := by
    rw [tape_pair_law t hij, Measure.measure_prod_null hS]
    refine Filter.Eventually.of_forall fun x => ?_
    have hsub : (Prod.mk x ⁻¹' S).Subsingleton := fun y hy y' hy' => hs x y y' hy hy'
    rcases hsub.eq_empty_or_singleton with h | ⟨y, h⟩
    · simp [h]
    · simp only [h, Pi.zero_apply]
      exact tape_null y
  rw [Measure.map_apply hm hS] at h0
  rw [ae_iff]
  simp only [not_not]
  exact h0

/-! ## The linear part of a frame -/

/-- The global displacement of the local displacement `v`. -/
def lin (F : Frame) (v : P) : P :=
  WithLp.toLp (2 : ℝ≥0∞) (F.scale⁻¹ • (F.R.transpose.mulVec (WithLp.ofLp v)))

/-- The `0`-coordinate of `lin F v` is `F.scale⁻¹ * (F.R 0 0 * v 0 + F.R 1 0 * v 1)`: the first component of the transposed matrix `F.R` applied to `v`, scaled by `F.scale⁻¹`. -/
theorem lin_zero' (F : Frame) (v : P) :
    lin F v 0 = F.scale⁻¹ * (F.R 0 0 * v 0 + F.R 1 0 * v 1) := by
  simp [lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The `1`-coordinate of `lin F v` is `F.scale⁻¹ * (F.R 0 1 * v 0 + F.R 1 1 * v 1)`: the second component of the transposed matrix `F.R` applied to `v`, scaled by `F.scale⁻¹`. -/
theorem lin_one' (F : Frame) (v : P) :
    lin F v 1 = F.scale⁻¹ * (F.R 0 1 * v 0 + F.R 1 1 * v 1) := by
  simp [lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `F.toGlobal v` is the origin `F.origin` plus the linear part `lin F v` of the local displacement `v`; this holds definitionally. -/
theorem toGlobal_eq (F : Frame) (v : P) : F.toGlobal v = F.origin + lin F v := rfl

/-- The entries of the matrix of a frame. -/
theorem frame_entries (F : Frame) :
    F.R 0 0 * F.R 0 0 + F.R 1 0 * F.R 1 0 = 1 ∧ F.R 0 1 * F.R 0 1 + F.R 1 1 * F.R 1 1 = 1 ∧
      F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1 = 0 := by
  have h := F.orthogonal
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  exact ⟨h00, h11, h01⟩

/-- The same for the rows. -/
theorem frame_rows (F : Frame) :
    F.R 0 0 * F.R 0 0 + F.R 0 1 * F.R 0 1 = 1 ∧ F.R 1 0 * F.R 1 0 + F.R 1 1 * F.R 1 1 = 1 ∧
      F.R 0 0 * F.R 1 0 + F.R 0 1 * F.R 1 1 = 0 := by
  have h := F.rot_mul_transpose
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  exact ⟨h00, h11, h01⟩

/-- The orientation of a frame: `1`, or `-1` for a mirrored one. -/
def ori (F : Frame) : ℝ := F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0

/-- The orientation `ori F` of a frame squares to `1`: `ori F * ori F = 1`, using the orthogonality of `F.R`. -/
theorem ori_sq (F : Frame) : ori F * ori F = 1 := by
  obtain ⟨h1, h2, h3⟩ := frame_entries F
  unfold ori
  have : (F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0) * (F.R 0 0 * F.R 1 1 - F.R 0 1 * F.R 1 0) =
      (F.R 0 0 * F.R 0 0 + F.R 1 0 * F.R 1 0) * (F.R 0 1 * F.R 0 1 + F.R 1 1 * F.R 1 1) -
        (F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1) * (F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1) := by
    ring
  rw [this, h1, h2, h3]
  ring

/-- The absolute value of the orientation `ori F` is `1`, from `ori_sq`. -/
theorem abs_ori (F : Frame) : |ori F| = 1 := by
  rcases mul_self_eq_one_iff.1 (ori_sq F) with h | h <;> simp [h]

/-- The orientation `ori F` is either `1` (unmirrored) or `-1` (mirrored), from `ori_sq`. -/
theorem ori_cases (F : Frame) : ori F = 1 ∨ ori F = -1 := mul_self_eq_one_iff.1 (ori_sq F)

/-- The dot product is preserved by the linear part of a frame up to the squared inverse scale: `dt (lin F x) (lin F y) = F.scale⁻¹ ^ 2 * dt x y`; the rotation and orientation of `F.R` cancel. -/
theorem dt_lin (F : Frame) (x y : P) : dt (lin F x) (lin F y) = F.scale⁻¹ ^ 2 * dt x y := by
  obtain ⟨h1, h2, h3⟩ := frame_rows F
  simp only [dt, lin_zero', lin_one']
  linear_combination (F.scale⁻¹ ^ 2 * (x 0 * y 0)) * h1 + (F.scale⁻¹ ^ 2 * (x 1 * y 1)) * h2 +
    (F.scale⁻¹ ^ 2 * (x 0 * y 1 + x 1 * y 0)) * h3

/-- The cross product under the linear part of a frame scales by `F.scale⁻¹ ^ 2 * ori F`: `cr (lin F x) (lin F y) = F.scale⁻¹ ^ 2 * ori F * cr x y`, so a mirrored frame (`ori F = -1`) flips the sign. -/
theorem cr_lin (F : Frame) (x y : P) :
    cr (lin F x) (lin F y) = F.scale⁻¹ ^ 2 * ori F * cr x y := by
  simp only [cr, ori, lin_zero', lin_one']
  ring

/-- **A frame carries a tilt to a tilt** of the same slope, up to the orientation. -/
theorem lin_tilt (F : Frame) (v : P) (a : ℝ) : lin F (tilt v a) = tilt (lin F v) (ori F * a) := by
  obtain ⟨h1, h2, h3⟩ := frame_rows F
  obtain ⟨e1, e2, e3⟩ := frame_entries F
  have k1 : ori F * F.R 0 1 = -F.R 1 0 := by
    unfold ori
    linear_combination (F.R 1 1) * e3 - (F.R 1 0) * e2
  have k2 : ori F * F.R 1 1 = F.R 0 0 := by
    unfold ori
    linear_combination (F.R 0 0) * e2 - (F.R 0 1) * e3
  have k3 : ori F * F.R 0 0 = F.R 1 1 := by
    unfold ori
    linear_combination (F.R 1 1) * e1 - (F.R 1 0) * e3
  have k4 : ori F * F.R 1 0 = -F.R 0 1 := by
    unfold ori
    linear_combination (F.R 0 0) * e3 - (F.R 0 1) * e1
  apply ext2
  · simp only [lin_zero', tilt_zero, tilt_one, lin_one']
    linear_combination (F.scale⁻¹ * a * v 0) * k1 + (F.scale⁻¹ * a * v 1) * k2
  · simp only [lin_zero', tilt_zero, tilt_one, lin_one']
    linear_combination (-F.scale⁻¹ * a * v 0) * k3 - (F.scale⁻¹ * a * v 1) * k4

/-- The linear part `lin F` is homogeneous: for every real scalar `a` and vector `v`, `lin F (a • v) = a • lin F v`, with no restriction on `a`. -/
theorem lin_smul (F : Frame) (a : ℝ) (v : P) : lin F (a • v) = a • lin F v := by
  apply ext2 <;> simp only [lin_zero', lin_one', PiLp.smul_apply, smul_eq_mul] <;> ring

/-- The linear part `lin F` sends a nonzero vector to a nonzero vector: if `h : v ≠ 0`, then `lin F v ≠ 0`. -/
theorem lin_ne (F : Frame) {v : P} (h : v ≠ 0) : lin F v ≠ 0 := by
  intro h0
  have h1 := dt_lin F v v
  have h2 : dt (0 : P) 0 = 0 := by simp [dt]
  rw [h0, h2] at h1
  have := mul_pos (pow_pos (inv_pos.2 F.scale_pos) 2) (dt_self_pos h)
  linarith

/-- The linear part `lin F` sends `0` to `0`. -/
theorem lin_zero (F : Frame) : lin F 0 = 0 := by
  apply ext2 <;> simp [lin_zero', lin_one']

/-- Alignment is preserved by the linear part of a frame: `Aligned (lin F x) (lin F y)` if and only if `Aligned x y`, for any `x y : P`. -/
theorem aligned_lin (F : Frame) {x y : P} : Aligned (lin F x) (lin F y) ↔ Aligned x y := by
  have hs : 0 < F.scale⁻¹ ^ 2 := pow_pos (inv_pos.2 F.scale_pos) 2
  have ho : ori F ≠ 0 := by
    intro h
    have := ori_sq F
    rw [h] at this
    norm_num at this
  unfold Aligned
  rw [cr_lin, dt_lin, mul_pos_iff_of_pos_left hs]
  simp [ho, F.scale_pos.ne']

/-- Fineness is preserved under `lin F`: if `h : Fine W m`, then `Fine (lin F '' W) m`, with the same bound `m`. -/
theorem fine_lin (F : Frame) {W : Set P} {m : ℕ} (h : Fine W m) : Fine (lin F '' W) m := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hal
  have e : ∀ (v : P) (c : ℝ), tilt (lin F v) c = lin F (tilt v (ori F * c)) := by
    intro v c
    rw [lin_tilt, ← mul_assoc, ori_sq, one_mul]
  rw [e, e, aligned_lin] at hal
  rw [aligned_lin]
  refine h x hx y hy _ _ ?_ ?_ hal
  · rw [abs_mul, abs_ori, one_mul]; exact ha
  · rw [abs_mul, abs_ori, one_mul]; exact hb

/-- Shortness is preserved under `lin F`: if `h : Short W w ε`, then `Short (lin F '' W) (lin F w) ε`, with the same step `ε`. -/
theorem short_lin (F : Frame) {W : Set P} {w : P} {ε : ℝ} (h : Short W w ε) :
    Short (lin F '' W) (lin F w) ε := by
  refine ⟨h.1, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hs : 0 < F.scale⁻¹ ^ 2 := pow_pos (inv_pos.2 F.scale_pos) 2
  rw [dt_lin, dt_lin]
  have := mul_lt_mul_of_pos_left (h.2 y hy) hs
  linarith

/-! ## The program -/

/-- The displacements from the robot's own point to the other occupied points it sees. -/
def others (v : Plane.View .strong) : Set P := {w | w ≠ 0 ∧ v.seen (v.own + w) ≠ 0}

/-- A choice of the program: an occupied point `w`, a tilt bound and a step length. -/
def Pick (W : Set P) (x : P × ℕ × ℝ) : Prop := x.1 ∈ W ∧ Fine W x.2.1 ∧ Short W x.1 x.2.2

open Classical in
/-- **The program.**  A robot that is alone on its point stays.  A robot on a multiplicity point
reads a number `num coin ∈ [0, 1]` from its fresh tape and moves inside its Voronoi cell: towards
some other occupied point, tilted by a small slope proportional to that number; if it sees no
other occupied point, in the direction `(1, num coin)`. -/
def prog : CoinProgram .strong := fun v coin =>
  if 2 ≤ v.seen v.own then
    if h : ∃ x, Pick (others v) x then
      v.own + h.choose.2.2 • tilt h.choose.1 (num coin / ((h.choose.2.1 : ℝ) + 1))
    else v.own + vec 1 (num coin)
  else v.own

/-- The displacements from the point `p` to the other occupied points of the configuration. -/
def around {k : ℕ} (c : Config k) (p : P) : Set P := {w | w ≠ 0 ∧ ∃ l, c l = p + w}

/-- The set `around c p` of nonzero displacements from `p` to occupied points of the configuration `c` is finite. -/
theorem around_finite {k : ℕ} (c : Config k) (p : P) : (around c p).Finite := by
  apply (Set.finite_range fun l => c l - p).subset
  rintro w ⟨-, l, hl⟩
  exact ⟨l, by simp [hl]⟩

/-- The strong multiplicity observation at `q` in frame `F`, seen by robot `i` in configuration `c` with unlimited visibility, is nonzero if and only if some robot `l` satisfies `F.toLocal (c l) = q`. -/
theorem seen_ne_zero {k : ℕ} (c : Config k) (F : Frame) (i : Fin k) (q : P) :
    (Multiplicity.observe .strong (visiblePositions .unlimited F c i)) q ≠ 0 ↔
      ∃ l, F.toLocal (c l) = q := by
  have h : (Multiplicity.observe .strong (visiblePositions .unlimited F c i)) q =
      (visiblePositions .unlimited F c i).count q := by
    simp [Multiplicity.observe]
  rw [h, Multiset.count_ne_zero]
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map,
    Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨l, -, h⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨l, h⟩
  · rintro ⟨l, h⟩
    by_cases hl : l = i
    · left; rw [← h, hl]
    · exact Or.inr ⟨l, ⟨hl, trivial⟩, h⟩

/-- `F.toLocal` is injective: distinct global points have distinct local coordinates in the frame `F`. -/
theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal :=
  Function.LeftInverse.injective F.toGlobal_toLocal

/-- The strong multiplicity observation at `F.toLocal (c i)`, seen by robot `i` in configuration `c` with unlimited visibility, is at least `2` if and only if some `j ≠ i` satisfies `c j = c i`, i.e. robot `i` shares its point with another robot. -/
theorem two_le_seen {k : ℕ} (c : Config k) (F : Frame) (i : Fin k) :
    2 ≤ (Multiplicity.observe .strong (visiblePositions .unlimited F c i)) (F.toLocal (c i)) ↔
      ∃ j, j ≠ i ∧ c j = c i := by
  have h : (Multiplicity.observe .strong (visiblePositions .unlimited F c i)) (F.toLocal (c i)) =
      (visiblePositions .unlimited F c i).count (F.toLocal (c i)) := by
    simp [Multiplicity.observe]
  rw [h, visiblePositions, Multiset.count_cons_self,
    show ∀ n : ℕ, 2 ≤ n + 1 ↔ 1 ≤ n from fun n => by omega, Multiset.one_le_count_iff_mem]
  simp only [visibleRobots, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hj, -⟩, e⟩
    exact ⟨j, hj, toLocal_injective F e⟩
  · rintro ⟨j, hj, e⟩
    exact ⟨j, ⟨hj, trivial⟩, by rw [e]⟩

/-- The frame's origin `F.origin` has local coordinate `0`. -/
theorem toLocal_origin (F : Frame) : F.toLocal F.origin = 0 := by
  apply ext2 <;> simp [Frame.toLocal]

/-- The view's other points, in global coordinates. -/
theorem lin_others {k : ℕ} (c : Config k) (F : Frame) (i : Fin k) (hF : F.origin = c i) :
    lin F '' others ⟨F.toLocal (c i),
      Multiplicity.observe .strong (visiblePositions .unlimited F c i)⟩ = around c (c i) := by
  have ho : F.toLocal (c i) = 0 := by rw [← hF]; exact toLocal_origin F
  have hg : ∀ l, c l = c i + lin F (F.toLocal (c l)) := by
    intro l
    conv_lhs => rw [← F.toGlobal_toLocal (c l), toGlobal_eq, hF]
  ext w
  constructor
  · rintro ⟨v, ⟨hv, hs⟩, rfl⟩
    refine ⟨lin_ne F hv, ?_⟩
    obtain ⟨l, hl⟩ := (seen_ne_zero c F i _).1 hs
    refine ⟨l, ?_⟩
    rw [hg l, hl]
    simp only [ho, zero_add]
  · rintro ⟨hw, l, hl⟩
    have e : lin F (F.toLocal (c l)) = w := by
      have := hg l
      conv_lhs at this => rw [hl]
      exact (add_left_cancel this).symm
    refine ⟨F.toLocal (c l), ⟨?_, ?_⟩, e⟩
    · intro h0
      rw [h0, lin_zero] at e
      exact hw e.symm
    · refine (seen_ne_zero c F i _).2 ⟨l, ?_⟩
      simp only [ho, zero_add]

/-- **The destination of a robot**, in global coordinates. -/
theorem dest_spec {k : ℕ} (c : Config k) (F : Frame) (i : Fin k) (hF : F.origin = c i)
    (x : Coin) (D : P)
    (hD : D = F.toGlobal (prog ⟨F.toLocal (c i),
      Multiplicity.observe .strong (visiblePositions .unlimited F c i)⟩ x)) :
    ((¬ ∃ j, j ≠ i ∧ c j = c i) ∧ D = c i) ∨
    ((∃ j, j ≠ i ∧ c j = c i) ∧ ∃ w ∈ around c (c i), ∃ (m : ℕ) (ε a : ℝ),
      Fine (around c (c i)) m ∧ Short (around c (c i)) w ε ∧ |a| = num x / ((m : ℝ) + 1) ∧
        D = c i + ε • tilt w a) ∨
    ((∃ j, j ≠ i ∧ c j = c i) ∧ around c (c i) = ∅ ∧ D = c i + lin F (vec 1 (num x))) := by
  have ho : F.toLocal (c i) = 0 := by rw [← hF]; exact toLocal_origin F
  have hl := lin_others c F i hF
  have h2 := two_le_seen c F i
  by_cases hm : ∃ j, j ≠ i ∧ c j = c i
  · right
    have h2' := h2.2 hm
    generalize hv : (⟨F.toLocal (c i),
      Multiplicity.observe .strong (visiblePositions .unlimited F c i)⟩ :
        Plane.View .strong) = v at hl hD
    have hown : v.own = 0 := by rw [← hv]; exact ho
    have h2v : 2 ≤ v.seen v.own := by rw [← hv]; exact h2'
    by_cases h : ∃ y, Pick (others v) y
    · left
      refine ⟨hm, ?_⟩
      rw [prog, ite_eq_left h2v, dite_eq_left h, hown, zero_add, toGlobal_eq, hF, lin_smul, lin_tilt] at hD
      obtain ⟨p1, p2, p3⟩ := h.choose_spec
      refine ⟨lin F h.choose.1, hl ▸ ⟨_, p1, rfl⟩, h.choose.2.1, h.choose.2.2, _,
        hl ▸ fine_lin F p2, hl ▸ short_lin F p3, ?_, hD⟩
      rw [abs_mul, abs_ori, one_mul, abs_of_nonneg]
      exact div_nonneg (num_nonneg x) (by positivity)
    · right
      rw [prog, ite_eq_left h2v, dite_eq_right h, hown, zero_add, toGlobal_eq, hF] at hD
      refine ⟨hm, ?_, hD⟩
      rw [← hl, Set.image_eq_empty]
      by_contra hne
      obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 hne
      have hfin : (others v).Finite := by
        have hf := around_finite c (c i)
        rw [← hl] at hf
        refine Set.Finite.of_finite_image hf ?_
        intro a _ b _ hab
        have e : F.toGlobal a = F.toGlobal b := by rw [toGlobal_eq, toGlobal_eq, hab]
        rw [← F.toLocal_toGlobal a, e, F.toLocal_toGlobal]
      obtain ⟨m, hm'⟩ := exists_fine hfin
      obtain ⟨ε, hε⟩ := exists_short hfin (fun y hy => hy.1) w
      exact h ⟨(w, m, ε), hw, hm', hε⟩
  · left
    refine ⟨hm, ?_⟩
    have h2n := fun h => hm (h2.1 h)
    rw [hD, prog, ite_eq_right h2n, F.toGlobal_toLocal]

/-! ## One round -/

/-- A non-rigid move covers a positive fraction of the way. -/
theorem stopPoint_frac (p z : P) (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ stopPoint p (p + z) τ δ = p + s • z := by
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact ⟨1, one_pos, le_rfl, by simp⟩
  · refine ⟨τ, ?_, (not_le.1 h1).le, by simp⟩
    rcases h2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2
      linarith [h2.2]
  · have hd := h3.1.trans_le h3.2
    exact ⟨_, div_pos h3.1 hd, (div_le_one hd).2 h3.2, by simp⟩
  · exact ⟨1, one_pos, le_rfl, by simp⟩

/-- The round of the row's model. -/
abbrev round {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin) (c : Config k) :
    Config k := coinStep .unlimited (.nonRigid 1) prog S adv x c

/-- **Where a robot is after a round.** -/
theorem round_spec {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin)
    (c : Config k) (hF : ∀ i, (adv.frames i).origin = c i) (i : Fin k) :
    ((i ∉ S ∨ ¬ ∃ j, j ≠ i ∧ c j = c i) ∧ round S adv x c i = c i) ∨
    (i ∈ S ∧ ∃ w ∈ around c (c i), ∃ (m : ℕ) (ε a s : ℝ),
      Fine (around c (c i)) m ∧ Short (around c (c i)) w ε ∧ |a| = num (x i) / ((m : ℝ) + 1) ∧
        0 < s ∧ s ≤ 1 ∧ round S adv x c i = c i + (s * ε) • tilt w a) ∨
    (i ∈ S ∧ around c (c i) = ∅ ∧ ∃ s : ℝ, 0 < s ∧
      round S adv x c i = c i + s • lin (adv.frames i) (vec 1 (num (x i)))) := by
  by_cases hi : i ∈ S
  · have hr := coinStep_active .unlimited (.nonRigid 1) prog adv x c hi
    simp only [planeMove] at hr
    rcases dest_spec c (adv.frames i) i (hF i) (x i) _ rfl with
      ⟨h1, h2⟩ | ⟨-, w, hw, m, ε, a, h1, h2, h3, h4⟩ | ⟨-, h1, h2⟩
    · left
      refine ⟨Or.inr h1, ?_⟩
      rw [h2, stopPoint_self] at hr
      exact hr
    · right; left
      obtain ⟨s, s1, s2, s3⟩ := stopPoint_frac (c i) (ε • tilt w a) (adv.travel i) 1 one_pos
      refine ⟨hi, w, hw, m, ε, a, s, h1, h2, h3, s1, s2, ?_⟩
      rw [h4, s3, smul_smul] at hr
      exact hr
    · right; right
      obtain ⟨s, s1, -, s3⟩ := stopPoint_frac (c i) (lin (adv.frames i) (vec 1 (num (x i))))
        (adv.travel i) 1 one_pos
      refine ⟨hi, h1, s, s1, ?_⟩
      rw [h2, s3] at hr
      exact hr
  · exact Or.inl ⟨Or.inl hi, coinStep_inactive .unlimited (.nonRigid 1) prog adv x c hi⟩

/-- A robot moves less than half of the distance to every other occupied point. -/
theorem round_short {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin)
    (c : Config k) (hF : ∀ i, (adv.frames i).origin = c i) (i : Fin k) {y : P}
    (hy : y ∈ around c (c i)) : ∃ z, round S adv x c i = c i + z ∧ 8 * dt z z < dt y y := by
  rcases round_spec S adv x c hF i with ⟨-, h⟩ | ⟨-, w, hw, m, ε, a, s, -, h2, h3, s1, s2, h⟩ |
    ⟨-, h, -⟩
  · exact ⟨0, by simpa using h, by simpa [dt] using dt_self_pos hy.1⟩
  · refine ⟨_, h, ?_⟩
    have hb := h2.2 y hy
    have ha : |a| ≤ 1 := by
      rw [h3, div_le_one (by positivity)]
      have := num_le_one (x i)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have ha2 : a * a ≤ 1 := by
      have := abs_mul_abs_self a
      nlinarith [abs_nonneg a]
    have e : dt ((s * ε) • tilt w a) ((s * ε) • tilt w a) =
        s ^ 2 * (1 + a * a) * (ε ^ 2 * dt w w) := by
      simp only [dt, PiLp.smul_apply, smul_eq_mul, tilt_zero, tilt_one]
      ring
    have hq : 0 ≤ ε ^ 2 * dt w w := mul_nonneg (sq_nonneg _) (dt_self_pos hw.1).le
    have hs2 : s ^ 2 * (1 + a * a) ≤ 2 := by
      have : s ^ 2 ≤ 1 := pow_le_one₀ s1.le s2
      nlinarith [mul_self_nonneg a, sq_nonneg s]
    rw [e]
    have := mul_le_mul_of_nonneg_right hs2 hq
    linarith
  · rw [h] at hy
    exact absurd hy (Set.notMem_empty y)

/-- **No two points merge.** -/
theorem round_no_merge {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin)
    (c : Config k) (hF : ∀ i, (adv.frames i).origin = c i) {i j : Fin k} (h : c i ≠ c j) :
    round S adv x c i ≠ round S adv x c j := by
  intro he
  have h1 : c j - c i ∈ around c (c i) := ⟨sub_ne_zero.2 h.symm, j, by simp⟩
  have h2 : c i - c j ∈ around c (c j) := ⟨sub_ne_zero.2 h, i, by simp⟩
  obtain ⟨z, e1, l1⟩ := round_short S adv x c hF i h1
  obtain ⟨z', e2, l2⟩ := round_short S adv x c hF j h2
  rw [e1, e2] at he
  have k0 : c i 0 + z 0 = c j 0 + z' 0 := by simpa using congrArg (fun p : P => p 0) he
  have k1 : c i 1 + z 1 = c j 1 + z' 1 := by simpa using congrArg (fun p : P => p 1) he
  simp only [dt, PiLp.sub_apply] at l1 l2
  have g0 : c j 0 - c i 0 = z 0 - z' 0 := by linarith
  have g1 : c j 1 - c i 1 = z 1 - z' 1 := by linarith
  have g0' : c i 0 - c j 0 = -(z 0 - z' 0) := by linarith
  have g1' : c i 1 - c j 1 = -(z 1 - z' 1) := by linarith
  rw [g0, g1] at l1
  rw [g0', g1'] at l2
  nlinarith [sq_nonneg (z 0 + z' 0), sq_nonneg (z 1 + z' 1), sq_nonneg (z 0 - z' 0),
    sq_nonneg (z 1 - z' 1)]

/-- Aligned small tilts of two vectors of `W` have equal slopes. -/
theorem slope_eq {W : Set P} {m m' : ℕ} (hm : Fine W m) (hm' : Fine W m') {w w' : P}
    (hw : w ∈ W) (hw' : w' ∈ W) {a b : ℝ} (ha : |a| ≤ 1 / ((m : ℝ) + 1))
    (hb : |b| ≤ 1 / ((m' : ℝ) + 1)) (h : Aligned (tilt w a) (tilt w' b)) : a = b := by
  have hal : Aligned w w' := by
    rcases le_total m m' with hle | hle
    · have : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
      exact hm w hw w' hw' a b ha (hb.trans this) h
    · have : 1 / ((m : ℝ) + 1) ≤ 1 / ((m' : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hle)
      exact hm' w hw w' hw' a b (ha.trans this) hb h
  have h1 := h.1
  rw [cr_tilt, hal.1, zero_mul, zero_add] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · linarith
  · exact absurd h2 hal.2.ne'

/-- The numbers of two robots never give the same slope. -/
def Apart (x y : Coin) : Prop :=
  ∀ m n : ℕ, num x / ((m : ℝ) + 1) ≠ num y / ((n : ℝ) + 1)

/-- **A round separates two co-located robots** when one of them is active, some other point is
occupied, and their numbers are apart, whatever the frames and the stops are. -/
theorem round_separates {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin)
    (c : Config k) (hF : ∀ i, (adv.frames i).origin = c i) {i j : Fin k} (hij : i ≠ j)
    (h : c i = c j) (hi : i ∈ S) (hne : around c (c i) ≠ ∅) (hx : Apart (x i) (x j)) :
    round S adv x c i ≠ round S adv x c j := by
  have hb : ∀ (l : Fin k) (m : ℕ) (a : ℝ), |a| = num (x l) / ((m : ℝ) + 1) →
      |a| ≤ 1 / ((m : ℝ) + 1) := by
    intro l m a ha
    rw [ha]
    exact div_le_div_of_nonneg_right (num_le_one _) (by positivity)
  rcases round_spec S adv x c hF i with ⟨h1 | h1, -⟩ |
    ⟨-, w, hw, m, ε, a, s, f1, f2, f3, s1, -, e⟩ | ⟨-, h1, -⟩
  · exact absurd hi h1
  · exact absurd ⟨j, hij.symm, h.symm⟩ h1
  · have hpos : 0 < s * ε := mul_pos s1 f2.1
    have htw := tilt_ne hw.1 a
    rcases round_spec S adv x c hF j with ⟨-, e'⟩ |
      ⟨-, w', hw', m', ε', a', s', f1', f2', f3', s1', -, e'⟩ | ⟨-, h1, -⟩
    · rw [e, e', ← h]
      intro h0
      have : (s * ε) • tilt w a = 0 := by simpa using h0
      rcases smul_eq_zero.1 this with h1 | h1
      · exact hpos.ne' h1
      · exact htw h1
    · rw [e, e', ← h]
      rw [← h] at hw' f1'
      intro h0
      have hal := aligned_of_smul_eq hpos (mul_pos s1' f2'.1) htw (add_left_cancel h0)
      have := slope_eq f1 f1' hw hw' (hb i m a f3) (hb j m' a' f3') hal
      apply hx m m'
      rw [← f3, ← f3', this]
    · rw [← h] at h1
      exact absurd h1 hne
  · exact absurd h1 hne

/-- **A round splits a gathered team** when some robot is active and the first directions of the
robots are pairwise not aligned. -/
theorem round_splits {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin)
    (c : Config k) (hF : ∀ i, (adv.frames i).origin = c i) {i j : Fin k} (hij : i ≠ j)
    (h : c i = c j) (hi : i ∈ S) (hg : around c (c i) = ∅)
    (hx : cr (lin (adv.frames i) (vec 1 (num (x i)))) (lin (adv.frames j) (vec 1 (num (x j)))) ≠ 0) :
    round S adv x c i ≠ round S adv x c j := by
  have hv : ∀ l, lin (adv.frames l) (vec 1 (num (x l))) ≠ 0 := by
    intro l
    apply lin_ne
    intro h0
    have := congrArg (fun p : P => p 0) h0
    simp at this
  rcases round_spec S adv x c hF i with ⟨h1 | h1, -⟩ | ⟨-, w, hw, -⟩ | ⟨-, -, s, s1, e⟩
  · exact absurd hi h1
  · exact absurd ⟨j, hij.symm, h.symm⟩ h1
  · rw [hg] at hw
    exact absurd hw (Set.notMem_empty w)
  · rcases round_spec S adv x c hF j with ⟨-, e'⟩ | ⟨-, w, hw, -⟩ | ⟨-, -, s', s1', e'⟩
    · rw [e, e', ← h]
      intro h0
      have : s • lin (adv.frames i) (vec 1 (num (x i))) = 0 := by simpa using h0
      rcases smul_eq_zero.1 this with h1 | h1
      · exact s1.ne' h1
      · exact hv i h1
    · rw [← h, hg] at hw
      exact absurd hw (Set.notMem_empty w)
    · rw [e, e', ← h]
      intro h0
      exact hx (aligned_of_smul_eq s1 s1' (hv i) (add_left_cancel h0)).1

/-- A scattered configuration does not change. -/
theorem round_scattered {k : ℕ} (S : Set (Fin k)) (adv : PlaneAdv k) (x : Fin k → Coin)
    (c : Config k) (hF : ∀ i, (adv.frames i).origin = c i) (hc : IsScattered c) :
    round S adv x c = c := by
  funext i
  by_cases hi : i ∈ S
  · have hr := coinStep_active .unlimited (.nonRigid 1) prog adv x c hi
    simp only [planeMove] at hr
    have hno : ¬ ∃ j, j ≠ i ∧ c j = c i := fun ⟨j, hj, e⟩ => hj (hc e)
    rcases dest_spec c (adv.frames i) i (hF i) (x i) _ rfl with ⟨-, h2⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h2, stopPoint_self] at hr
      exact hr
    · exact absurd h hno
    · exact absurd h hno
  · exact coinStep_inactive .unlimited (.nonRigid 1) prog adv x c hi

/-! ## The coins are good with probability 1 -/

/-- For distinct robots `i ≠ j`, at round `t`, almost every coin run `ω` under `coinLaw k` has `Apart (ω.tape t i) (ω.tape t j)`: no numbers `num (ω.tape t i) / ((m : ℝ) + 1)` and `num (ω.tape t j) / ((n : ℝ) + 1)` coincide, for any `m n : ℕ`. -/
theorem ae_apart {k : ℕ} (t : ℕ) {i j : Fin k} (hij : i ≠ j) :
    ∀ᵐ ω ∂(coinLaw k), Apart (ω.tape t i) (ω.tape t j) := by
  unfold Apart
  rw [ae_all_iff]
  intro m
  rw [ae_all_iff]
  intro n
  refine pair_null t hij
    (S := {q | num q.1 / ((m : ℝ) + 1) = num q.2 / ((n : ℝ) + 1)}) ?_ ?_
  · exact measurableSet_eq_fun ((num_measurable.comp measurable_fst).div_const _)
      ((num_measurable.comp measurable_snd).div_const _)
  · intro x y y' h h'
    apply num_injective
    have h1 : num x / ((m : ℝ) + 1) = num y / ((n : ℝ) + 1) := h
    have h2 : num x / ((m : ℝ) + 1) = num y' / ((n : ℝ) + 1) := h'
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact (div_left_inj' hn).1 (h1.symm.trans h2)

/-- For two frames fixed before the coins, the first directions are almost surely not aligned. -/
theorem ae_cross {k : ℕ} (F G : Frame) (t : ℕ) {i j : Fin k} (hij : i ≠ j) :
    ∀ᵐ ω ∂(coinLaw k),
      cr (lin F (vec 1 (num (ω.tape t i)))) (lin G (vec 1 (num (ω.tape t j)))) ≠ 0 := by
  refine pair_null t hij
    (S := {q | cr (lin F (vec 1 (num q.1))) (lin G (vec 1 (num q.2))) = 0}) ?_ ?_
  · refine measurableSet_eq_fun ?_ measurable_const
    have h1 : Measurable fun q : Coin × Coin => num q.1 := num_measurable.comp measurable_fst
    have h2 : Measurable fun q : Coin × Coin => num q.2 := num_measurable.comp measurable_snd
    simp only [cr, lin_zero', lin_one', vec_zero, vec_one]
    fun_prop
  · intro x y y' h h'
    have h1 : cr (lin F (vec 1 (num x))) (lin G (vec 1 (num y))) = 0 := h
    have h2 : cr (lin F (vec 1 (num x))) (lin G (vec 1 (num y'))) = 0 := h'
    apply num_injective
    by_contra hne
    set V := lin F (vec 1 (num x)) with hV
    have hV0 : V ≠ 0 := by
      apply lin_ne
      intro h0
      have := congrArg (fun p : P => p 0) h0
      simp at this
    have hs : G.scale⁻¹ ≠ 0 := (inv_pos.2 G.scale_pos).ne'
    simp only [cr, lin_zero', lin_one', vec_zero, vec_one] at h1 h2
    have g1 : V 0 * (G.R 0 1 + G.R 1 1 * num y) - V 1 * (G.R 0 0 + G.R 1 0 * num y) = 0 := by
      apply mul_left_cancel₀ hs
      linear_combination h1
    have g2 : V 0 * (G.R 0 1 + G.R 1 1 * num y') - V 1 * (G.R 0 0 + G.R 1 0 * num y') = 0 := by
      apply mul_left_cancel₀ hs
      linear_combination h2
    have g3 : V 0 * G.R 1 1 - V 1 * G.R 1 0 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.2 hne)
      linear_combination g1 - g2
    have g4 : V 0 * G.R 0 1 - V 1 * G.R 0 0 = 0 := by linear_combination g1 - num y * g3
    have ho := ori_sq G
    have q0 : V 0 * ori G = 0 := by
      unfold ori
      linear_combination G.R 0 0 * g3 - G.R 1 0 * g4
    have q1 : V 1 * ori G = 0 := by
      unfold ori
      linear_combination G.R 0 1 * g3 - G.R 1 1 * g4
    have ho' : ori G ≠ 0 := by
      intro h0
      rw [h0] at ho
      norm_num at ho
    exact hV0 (ext2 (by simpa [ho'] using q0) (by simpa [ho'] using q1))

/-- An event that holds almost surely holds on a measurable set of measure one. -/
theorem probOne_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → Prop} (h : ∀ᵐ ω ∂μ, G ω) : ProbOne μ G := by
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Tᶜ, hTm.compl, (prob_compl_eq_one_iff hTm).2 hT0, fun ω hω => ?_⟩
  by_contra hG
  exact hω (hT hG)

/-! ## The run -/

/-- **The program scatters every team with probability 1**, from every start, against every fair
adaptive adversary without crashes. -/
theorem prog_scatters {k : ℕ} (s : Config k) (adv : AdaptAdv k) (hfair : adv.Fair)
    (hcr : CrashBound (fun _ => 0) adv) :
    ProbOne (coinLaw k) (fun ω => ∃ T, ∀ t ≥ T,
      IsScattered (adaptRun .unlimited (.nonRigid 1) prog s adv ω t)) := by
  let ω₀ : CoinOutcome k := fun _ => false
  have hfr : ∀ ω, adv.frames ω 0 = adv.frames ω₀ 0 := fun ω =>
    adv.frames_before 0 ω ω₀ (fun r hr => absurd hr (Nat.not_lt_zero r))
  have hae : ∀ᵐ ω ∂(coinLaw k), ∀ i j : Fin k, i ≠ j →
      (∀ t, Apart (ω.tape t i) (ω.tape t j)) ∧
      cr (lin { adv.frames ω₀ 0 i with origin := s i } (vec 1 (num (ω.tape 0 i))))
        (lin { adv.frames ω₀ 0 j with origin := s j } (vec 1 (num (ω.tape 0 j)))) ≠ 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun ω h => absurd hij h
    · filter_upwards [ae_all_iff.2 fun t => ae_apart t hij, ae_cross
        { adv.frames ω₀ 0 i with origin := s i } { adv.frames ω₀ 0 j with origin := s j } 0 hij]
        with ω h1 h2 _
      exact ⟨h1, h2⟩
  refine probOne_of_ae (hae.mono fun ω hω => ?_)
  set c := adaptRun .unlimited (.nonRigid 1) prog s adv ω with hc
  have hact : ∀ t, adv.active ω t = adv.sched ω t := by
    intro t
    have h0 : adv.crashed ω t = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 (hcr ω t))
    unfold AdaptAdv.active
    rw [h0, Set.sdiff_empty]
  have hstep : ∀ t, c (t + 1) =
      round (adv.sched ω t) (adv.planeAdv ω t (c t)) (ω.tape t) (c t) := by
    intro t
    rw [← hact t]
    exact adaptRun_succ _ _ _ _ _ _ _
  have hF : ∀ t i, ((adv.planeAdv ω t (c t)).frames i).origin = c t i := fun _ _ => rfl
  have hkeep : ∀ (i j : Fin k) (t t' : ℕ), t ≤ t' → c t i ≠ c t j → c t' i ≠ c t' j := by
    intro i j t t' hle h
    induction t', hle using Nat.le_induction with
    | base => exact h
    | succ n _ ih =>
      rw [hstep n]
      exact round_no_merge _ _ _ _ (hF n) ih
  -- after the first round two points are occupied
  have hsplit : ∀ i j : Fin k, i ≠ j → ∃ a b : Fin k, c 1 a ≠ c 1 b := by
    intro i j hij
    by_contra hall
    push Not at hall
    have hall0 : ∀ a b, c 0 a = c 0 b := by
      intro a b
      by_contra h
      exact hkeep a b 0 1 (Nat.zero_le 1) h (hall a b)
    obtain ⟨a, ha⟩ := (hfair ω).2 0
    obtain ⟨b, hb⟩ : ∃ b, a ≠ b := by
      by_cases h : a = i
      · exact ⟨j, h ▸ hij⟩
      · exact ⟨i, h⟩
    have hg : around (c 0) (c 0 a) = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw, l, hl⟩
      apply hw
      rw [hall0 l a] at hl
      simpa using hl
    have hx := (hω a b hb).2
    rw [← hfr ω] at hx
    have := round_splits (adv.sched ω 0) (adv.planeAdv ω 0 (c 0)) (ω.tape 0) (c 0) (hF 0) hb
      (hall0 a b) ha hg hx
    rw [← hstep 0] at this
    exact this (hall a b)
  have hpair : ∀ i j : Fin k, ∀ᶠ t in atTop, i ≠ j → c t i ≠ c t j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun t h => absurd hij h
    obtain ⟨a, b, hab⟩ := hsplit i j hij
    obtain ⟨t, ht, hi⟩ := (hfair ω).1 i 1
    have hsep : c (t + 1) i ≠ c (t + 1) j := by
      by_cases h : c t i = c t j
      · have hne : around (c t) (c t i) ≠ ∅ := by
          have hab' := hkeep a b 1 t ht hab
          rw [← Set.nonempty_iff_ne_empty]
          by_cases ha : c t a = c t i
          · exact ⟨c t b - c t i, sub_ne_zero.2 (fun h => hab' (ha.trans h.symm)), b, by simp⟩
          · exact ⟨c t a - c t i, sub_ne_zero.2 ha, a, by simp⟩
        rw [hstep t]
        exact round_separates _ _ _ _ (hF t) hij h hi hne ((hω i j hij).1 t)
      · exact hkeep i j t (t + 1) (Nat.le_succ t) h
    filter_upwards [eventually_ge_atTop (t + 1)] with t' ht' _
    exact hkeep i j (t + 1) t' ht' hsep
  have hall : ∀ᶠ t in atTop, ∀ i j : Fin k, i ≠ j → c t i ≠ c t j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    exact hpair i
  obtain ⟨T, hT⟩ := eventually_atTop.1 hall
  refine ⟨T, fun t ht i j h => ?_⟩
  by_contra hij
  exact hT t ht i j hij h

/-! ## The rows -/

/-- The program `prog` solves scattering on coin runs in the model `SolvesAS .strong .unlimited (.nonRigid 1) (fun _ => 0) (fun _ _ => True) (fun _ _ c => ∃ T, ∀ t ≥ T, IsScattered (c t))`: strong multiplicity detection, unlimited visibility, non-rigid moves with `δ = 1`, and the goal that the configuration is eventually always scattered. -/
theorem solvesAS : SolvesAS .strong .unlimited (.nonRigid 1) (fun _ => 0) (fun _ _ => True)
    (fun _ _ c => ∃ T, ∀ t ≥ T, IsScattered (c t)) :=
  ⟨prog, fun _ s _ adv hfair hcr => prog_scatters s adv hfair hcr⟩

/-- **[Dieudonne2009Scatter] Theorem 5, p. 5**, on the coin runs: robots with coins scatter with
probability 1. -/
theorem obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model :
    Claims.scattering.obligation_Dieudonne2009Scatter_ssync_randomized_0_at_model := solvesAS

/-- **Zero colours suffice** for scattering with coins. -/
theorem obligation_optimal_colours_ssync_randomized_at_model :
    Claims.scattering.obligation_optimal_colours_ssync_randomized_at_model := solvesAS

end

end MobilityMatters.Survey.Scattering.Rows.SsyncRandomizedCoins
