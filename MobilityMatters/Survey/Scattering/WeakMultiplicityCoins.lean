module

public import MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel
public import MobilityMatters.Plane.FrameDist

@[expose] public section

/-!
# Scattering with weak multiplicity detection: `O(log log n)` expected epochs (hub task #7061)

The upper bound of [Bramas2017RandomBit] (arXiv version, printed pages), Theorem 4.2 for
`f = log ∘ log` and the upper half of Corollary 4.1, over `model_weak_multiplicity_coins`
(`WeakMultiplicityCoinModel.lean`). One program, which does not know `n`, scatters every team from
every start, common points allowed, within `2 (f n + 1)` expected epochs. The bound is proved in
SSYNC against every allowed adversary, in epochs; the paper analyses FSYNC (p. 4), a special case.

| Source | Lean name | Status |
|---|---|---|
| Algorithm 2, p. 16, for `f = log log` | `saLog` | DEFINED (our version: D1 to D3) |
| Lemmas 4.1 to 4.4, pp. 15-16 | `pairs_start`, `pairs_step`, `pairs_fail` | replaced by a pair count, PROVED |
| Theorem 4.2, p. 17, for `f = log log` | `saLog_expTime`, `saLog_solves` | PROVED, for `saLog` |
| Theorem 4.2 for every `f` in `F` | - | NOT STATED |
| Corollary 4.1, p. 19, upper bound | `obligation_Bramas2017RandomBit_weak_multiplicity_0_at_model` | PROVED |
| survey optimality, 0 colours | `obligation_optimal_colours_weak_multiplicity_at_model` | PROVED |
| Theorem 4.5 and the optimal time | `WeakMultiplicityCoinBits.lean` | see there |

The lower half of the colour row says nothing: at least 0 colours. The model has no colours.

## Deviations of the program from Algorithm 2

* D1: `k` is rounded up to a power of two, since finitely many fair bits cannot choose uniformly
  among other numbers of points. `N` is a parameter; no lower bound on it is needed.
* D2: a robot alone on its point stays. Algorithm 2 uses no detection and never stops; p. 4
  describes this rule, and the goal of the variant needs it.
* D3: the `k` points lie on `k` different rays inside the Voronoi cell, not at the robot's own
  point. Algorithm 2 allows any `k` points of the cell. Different rays keep the robots apart when
  the adversary cuts a move short, a case that pp. 15-17 do not discuss.

## The proof

* No two points merge (`round_no_merge`): a move is shorter than half of the distance to every other
  occupied point.
* Two robots on one point that are active in the same round meet again with probability at most
  `1 / k` (`slope_of_meet`, `meet_prob`), whatever their frames and stops are. If only one of them
  is active they separate (`round_separates`).
* `pairs` adds the weights `2 x² / m²` of the pairs that are still together. It is at most `1 / 2`
  at the start of an epoch, does not grow in expectation, and is at least 1 if the epoch ends with
  fewer than `x = f⁻¹ (f u + 1)` points and not scattered.
* Epochs finished, plus twice the levels to go, plus `2 pairs`, does not grow in expectation in
  any round (`total_step`). This gives the bound for every schedule, and probability 1.
* Everything before round `t` is a function of finitely many coins (`run_sameBits`), so all
  integrands are measurable without a premise on the adversary beyond `SeesChoices`.

## Finding on the source

G1. Theorem 4.2, p. 17: the sum `E(X₁ + … + X_imax) ≤ 2 f(n)` leaves out the state 0, which is a
state of the execution. The argument gives `2 (f n + 1)`, the bound proved here; the order is the
same.
-/

namespace MobilityMatters.Survey.Scattering.WeakMultiplicityCoins

open MeasureTheory Filter
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract
open MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel
open MobilityMatters.Survey.PatternFormation.Shared (frame_dist_toLocal)

noncomputable section

/-! ## The view of a robot -/

/-- The view of robot `i` in the configuration `c`, through the frame `F`. -/
abbrev look {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) : Plane.View .weak :=
  ⟨F.toLocal (c i), Multiplicity.observe .weak (visiblePositions .unlimited F c i)⟩

open Classical in
/-- The number of occupied points. -/
def occ {n : ℕ} (c : Config n) : ℕ := (Finset.univ.image c).card

/-- With unlimited visibility a robot sees every other robot. -/
theorem visibleRobots_all {n : ℕ} (c : Config n) (i j : Fin n) :
    j ∈ visibleRobots .unlimited c i ↔ j ≠ i := by
  unfold visibleRobots
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2.1, fun h => ⟨Finset.mem_univ _, h, trivial⟩⟩

/-- With unlimited visibility a robot sees the positions of all robots. -/
theorem visiblePositions_all {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    visiblePositions .unlimited F c i = Finset.univ.val.map fun j => F.toLocal (c j) := by
  classical
  have h : (Finset.univ : Finset (Fin n)) =
      Finset.cons i (Finset.univ.filter fun j => j ≠ i) (by simp) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  have h2 : visibleRobots .unlimited c i = Finset.univ.filter fun j => j ≠ i := by
    ext j; rw [visibleRobots_all]; simp
  rw [visiblePositions, h2]
  conv_rhs => rw [h, Finset.cons_val, Multiset.map_cons]

/-- Local coordinates are injective. -/
theorem toLocal_inj (F : Frame) : Function.Injective F.toLocal :=
  Function.LeftInverse.injective F.toGlobal_toLocal

/-- What a weak observation contains. -/
theorem mem_weak {m : Multiset P} {q : P} {o : Occupancy} :
    (q, o) ∈ (Multiplicity.observe .weak m : Finset (P × Occupancy)) ↔
      q ∈ m ∧ Occupancy.ofCount (m.count q) = o := by
  simp only [Multiplicity.observe, Finset.mem_image, Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨p, hp, rfl, h⟩; exact ⟨hp, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨q, h1, rfl, h2⟩

/-- A robot sees whether it shares its point. -/
theorem multiple_iff {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    ((F.toLocal (c i), Occupancy.multiple) ∈
      (Multiplicity.observe .weak (visiblePositions .unlimited F c i) :
        Finset (P × Occupancy))) ↔ ∃ j ≠ i, c j = c i := by
  classical
  rw [mem_weak, Occupancy.ofCount_multiple]
  have hc : (visiblePositions .unlimited F c i).count (F.toLocal (c i)) =
      ((visibleRobots .unlimited c i).val.map fun j => F.toLocal (c j)).count (F.toLocal (c i))
        + 1 := by rw [visiblePositions, Multiset.count_cons_self]
  rw [hc]
  constructor
  · rintro ⟨-, h⟩
    have h1 : 1 ≤ ((visibleRobots .unlimited c i).val.map fun j => F.toLocal (c j)).count
      (F.toLocal (c i)) := by omega
    rw [Multiset.one_le_count_iff_mem, Multiset.mem_map] at h1
    obtain ⟨j, hj, e⟩ := h1
    exact ⟨j, (visibleRobots_all c i j).1 hj, toLocal_inj F e⟩
  · rintro ⟨j, hj, e⟩
    have h1 : 1 ≤ ((visibleRobots .unlimited c i).val.map fun j => F.toLocal (c j)).count
        (F.toLocal (c i)) := by
      rw [Multiset.one_le_count_iff_mem, Multiset.mem_map]
      exact ⟨j, (visibleRobots_all c i j).2 hj, by rw [e]⟩
    exact ⟨by simp [visiblePositions], by omega⟩

/-- A weak view has one entry for each occupied point. -/
theorem card_seen {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    (Multiplicity.observe .weak (visiblePositions .unlimited F c i) :
      Finset (P × Occupancy)).card = occ c := by
  classical
  simp only [Multiplicity.observe]
  rw [Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, visiblePositions_all]
  have : (Finset.univ.val.map fun j => F.toLocal (c j)).toFinset =
      (Finset.univ.image c).image F.toLocal := by
    ext q; simp
  rw [this, Finset.card_image_of_injective _ (toLocal_inj F), occ]

/-- There are at most `n` occupied points. -/
theorem occ_le {n : ℕ} (c : Config n) : occ c ≤ n := by
  classical
  exact Finset.card_image_le.trans (by simp)

/-- Some point is occupied. -/
theorem occ_pos {n : ℕ} (hn : 1 ≤ n) (c : Config n) : 1 ≤ occ c := by
  classical
  exact Finset.card_pos.2 ⟨c ⟨0, hn⟩, by simp⟩

/-- `n` occupied points: the robots are scattered. -/
theorem scattered_of_occ {n : ℕ} {c : Config n} (h : n ≤ occ c) : IsScattered c := by
  classical
  have h1 : (Finset.univ.image c).card = (Finset.univ : Finset (Fin n)).card :=
    le_antisymm Finset.card_image_le (by simpa [occ] using h)
  have := Finset.card_image_iff.1 h1
  exact fun a b e => this (by simp) (by simp) e

/-- A scattered team occupies `n` points. -/
theorem occ_scattered {n : ℕ} {c : Config n} (h : IsScattered c) : occ c = n := by
  classical
  rw [occ, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-! ## The program -/

/-- The vector `(1, a)`. -/
def ray (a : ℝ) : P := WithLp.toLp (2 : ℝ≥0∞) ![1, a]

/-- The first coordinate is 1. -/
@[simp] theorem ray_zero (a : ℝ) : ray a 0 = 1 := rfl
/-- The second coordinate is the slope. -/
@[simp] theorem ray_one (a : ℝ) : ray a 1 = a := rfl

/-- A ray vector with slope in `[0, 1]` has length at most 2. -/
theorem norm_ray_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ‖ray a‖ ≤ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, ray_zero, ray_one]
  rw [Real.sqrt_le_left (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith

/-- A step length below a quarter of the distance to every other occupied point. -/
theorem exists_step (v : Plane.View .weak) : ∃ ε : ℝ, 0 < ε ∧
    ∀ q ∈ (v.seen : Finset (P × Occupancy)), q.1 ≠ v.own → 4 * ε < dist q.1 v.own := by
  have h : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ q ∈ (v.seen : Finset (P × Occupancy)),
      q.1 ≠ v.own → 4 * ε < dist q.1 v.own := by
    rw [Filter.eventually_all_finset]
    intro q _
    by_cases hq : q.1 = v.own
    · exact Eventually.of_forall fun _ h => absurd hq h
    · apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      have hc : Continuous fun ε : ℝ => 4 * ε := by fun_prop
      have h2 := (hc.tendsto 0).eventually_lt_const (u := dist q.1 v.own)
        (by simpa using dist_pos.2 hq)
      exact h2.mono fun _ h _ => h
  obtain ⟨ε, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- The step length of the program on the view `v`. -/
def stepLen (v : Plane.View .weak) : ℝ := (exists_step v).choose

/-- The number in `{0, …, 2 ^ b - 1}` written by the first `b` coins. -/
def num (b : ℕ) (x : Coin) : ℕ := Nat.ofBits fun l : Fin b => x l

/-- The number is below `2 ^ b`. -/
theorem num_lt (b : ℕ) (x : Coin) : num b x < 2 ^ b := Nat.ofBits_lt_two_pow _

/-- The number depends on the first `b` coins only. -/
theorem num_congr {b : ℕ} {x y : Coin} (h : ∀ l < b, x l = y l) : num b x = num b y := by
  unfold num
  congr 1
  funext l
  exact h l l.2

/-- The number determines the first `b` coins. -/
theorem num_inj {b : ℕ} {x y : Coin} (h : num b x = num b y) : ∀ l < b, x l = y l := by
  intro l hl
  have h1 := Nat.testBit_ofBits_lt (fun l : Fin b => x l) l hl
  have h2 := Nat.testBit_ofBits_lt (fun l : Fin b => y l) l hl
  rw [← h1, ← h2]
  exact congrArg (fun z => z.testBit l) h

/-- The slope of the ray that a robot takes: `j / 2 ^ b`. -/
def slope (b : ℕ) (x : Coin) : ℝ := (num b x : ℝ) / (2 ^ b : ℕ)

/-- Slopes are nonnegative. -/
theorem slope_nonneg (b : ℕ) (x : Coin) : 0 ≤ slope b x := by unfold slope; positivity

/-- Slopes are at most 1. -/
theorem slope_le_one (b : ℕ) (x : Coin) : slope b x ≤ 1 := by
  unfold slope
  rw [div_le_one (by positivity)]
  exact_mod_cast (num_lt b x).le

/-- The slope determines the number. -/
theorem slope_inj {b : ℕ} {x y : Coin} (h : slope b x = slope b y) : num b x = num b y := by
  unfold slope at h
  have h2 : ((2 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
  exact_mod_cast (div_left_inj' h2).1 h

open Classical in
/-- **The program `SA_f` with `f = log ∘ log`**, our version of Algorithm 2, p. 16. A robot alone on
its point stays. A robot on a multiplicity point that sees `u` occupied points draws `bitsFor N u`
random bits and goes to one of `2 ^ bitsFor N u` points of its Voronoi cell, on different rays. -/
def saLog (N : ℕ) : BitProgram where
  prog v x := if (v.own, Occupancy.multiple) ∈ (v.seen : Finset (P × Occupancy)) then
      v.own + stepLen v • ray (slope (bitsFor N (v.seen : Finset (P × Occupancy)).card) x)
    else v.own
  bits v := if (v.own, Occupancy.multiple) ∈ (v.seen : Finset (P × Occupancy)) then
      bitsFor N (v.seen : Finset (P × Occupancy)).card else 0
  reads v x y h := by
    by_cases hm : (v.own, Occupancy.multiple) ∈ (v.seen : Finset (P × Occupancy))
    · simp only [hm, ite_true] at h ⊢
      unfold slope
      rw [num_congr h]
    · simp only [hm, ite_false]

/-- The program draws at most `bitsFor N u` bits when `u` points are occupied. -/
theorem saLog_bits_le (N : ℕ) {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    (saLog N).bits (look F c i) ≤ bitsFor N (occ c) := by
  classical
  simp only [saLog, card_seen]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-! ## One round -/

/-- The origin of a frame has local coordinates 0. -/
theorem toLocal_origin (F : Frame) : F.toLocal F.origin = 0 := by
  ext i; simp [Frame.toLocal]

/-- Local coordinates are linear along the rays from the origin of the frame. -/
theorem toLocal_ray (F : Frame) (s : ℝ) (z : P) :
    F.toLocal (F.origin + s • z) = s • F.toLocal (F.origin + z) := by
  ext i
  simp [Frame.toLocal, Matrix.mulVec_smul]
  ring

/-- A non-rigid move covers a positive fraction of the way. -/
theorem stopPoint_part (p D : P) (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ stopPoint p D τ δ = p + s • (D - p) := by
  unfold stopPoint
  split_ifs with h1 h2 h3
  · exact ⟨1, one_pos, le_rfl, by simp⟩
  · refine ⟨τ, ?_, (not_le.1 h1).le, rfl⟩
    rcases h2.1.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2
      linarith [h2.2]
  · have hd := h3.1.trans_le h3.2
    exact ⟨_, div_pos h3.1 hd, (div_le_one hd).2 h3.2, rfl⟩
  · exact ⟨1, one_pos, le_rfl, by simp⟩

/-- The destination of robot `i`, in global coordinates. -/
def dest (N : ℕ) {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) (x : Coin) : P :=
  F.toGlobal ((saLog N).prog (look F c i) x)

/-- A round of the program. -/
abbrev round (N : ℕ) {n : ℕ} (S : Set (Fin n)) (adv : PlaneAdv n) (x : Fin n → Coin)
    (c : Config n) : Config n := coinStep .unlimited (.nonRigid 1) (saLog N).prog S adv x c

variable {N n : ℕ} {S : Set (Fin n)} {adv : PlaneAdv n} {x : Fin n → Coin} {c : Config n}

/-- An inactive robot, or one alone on its point, stays. -/
theorem round_stay {i : Fin n} (h : i ∉ S ∨ ¬ ∃ j ≠ i, c j = c i) : round N S adv x c i = c i := by
  classical
  by_cases hi : i ∈ S
  · have h2 := h.resolve_left (not_not.2 hi)
    rw [← multiple_iff (adv.frames i) c i] at h2
    rw [round, coinStep_active .unlimited (.nonRigid 1) _ adv x c hi]
    simp only [planeMove, saLog, ite_eq_right h2, Frame.toGlobal_toLocal]
    exact CoinRuns.stopPoint_self _ _ _
  · exact coinStep_inactive .unlimited (.nonRigid 1) _ adv x c hi

/-- An active robot goes a positive part of the way to its destination. -/
theorem round_go {i : Fin n} (hi : i ∈ S) : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    round N S adv x c i = c i + s • (dest N (adv.frames i) c i (x i) - c i) := by
  rw [round, coinStep_active .unlimited (.nonRigid 1) _ adv x c hi]
  exact stopPoint_part _ _ _ _ one_pos

/-- The local displacement of a robot on a multiplicity point. -/
theorem toLocal_dest {F : Frame} {i : Fin n} (hF : F.origin = c i) (hm : ∃ j ≠ i, c j = c i)
    (y : Coin) : F.toLocal (dest N F c i y) =
      stepLen (look F c i) • ray (slope (bitsFor N (occ c)) y) := by
  classical
  rw [← multiple_iff F c i] at hm
  simp only [dest, saLog, ite_eq_left hm, Frame.toLocal_toGlobal, card_seen]
  rw [← hF, toLocal_origin, zero_add]

/-- The destination is closer than half of the distance to every other occupied point. -/
theorem dest_near {F : Frame} {i l : Fin n} (hF : F.origin = c i) (hm : ∃ j ≠ i, c j = c i)
    (y : Coin) (hl : c l ≠ c i) : 2 * dist (dest N F c i y) (c i) < dist (c l) (c i) := by
  classical
  have hs := F.scale_pos
  have h1 : 0 < stepLen (look F c i) := (exists_step (look F c i)).choose_spec.1
  have h2 := (exists_step (look F c i)).choose_spec.2
  have hmem : (F.toLocal (c l), Occupancy.ofCount
      ((visiblePositions .unlimited F c i).count (F.toLocal (c l)))) ∈
      ((look F c i).seen : Finset (P × Occupancy)) := by
    refine mem_weak.2 ⟨?_, rfl⟩
    rw [visiblePositions_all]
    exact Multiset.mem_map.2 ⟨l, by simp, rfl⟩
  have h3 := h2 _ hmem fun e => hl (toLocal_inj F e)
  have h4 : dist (F.toLocal (dest N F c i y)) (F.toLocal (c i)) ≤ 2 * stepLen (look F c i) := by
    have h0 : F.toLocal (c i) = 0 := by rw [← hF, toLocal_origin]
    rw [toLocal_dest hF hm, h0, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos h1]
    have := norm_ray_le (slope_nonneg (bitsFor N (occ c)) y) (slope_le_one _ y)
    have := mul_le_mul_of_nonneg_left this h1.le
    linarith
  change 4 * stepLen (look F c i) < dist (F.toLocal (c l)) (F.toLocal (c i)) at h3
  rw [frame_dist_toLocal] at h3 h4
  have h5 : F.scale * (2 * dist (dest N F c i y) (c i)) < F.scale * dist (c l) (c i) := by
    linarith
  exact lt_of_mul_lt_mul_left h5 hs.le

/-- A robot moves less than half of the distance to every other occupied point. -/
theorem round_near (hF : ∀ i, (adv.frames i).origin = c i) {i l : Fin n} (hl : c l ≠ c i) :
    2 * dist (round N S adv x c i) (c i) < dist (c l) (c i) := by
  by_cases h : i ∉ S ∨ ¬ ∃ j ≠ i, c j = c i
  · rw [round_stay h, dist_self, mul_zero]
    exact dist_pos.2 hl
  · push Not at h
    obtain ⟨s, s0, s1, e⟩ := round_go (N := N) (adv := adv) (x := x) (c := c) h.1
    have h1 := dest_near (N := N) (hF i) h.2 (x i) hl
    have h2 : dist (round N S adv x c i) (c i) ≤ dist (dest N (adv.frames i) c i (x i)) (c i) := by
      rw [e, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos s0]
      exact mul_le_of_le_one_left (norm_nonneg _) s1
    linarith

/-- **No two points merge.** -/
theorem round_no_merge (hF : ∀ i, (adv.frames i).origin = c i) {i j : Fin n} (h : c i ≠ c j) :
    round N S adv x c i ≠ round N S adv x c j := by
  intro he
  have h1 := round_near (N := N) (S := S) (x := x) hF h.symm
  have h2 := round_near (N := N) (S := S) (x := x) hF h
  have h3 := dist_triangle_left (c i) (c j) (round N S adv x c i)
  rw [dist_comm (c j) (c i)] at h1
  rw [← he] at h2
  linarith

/-- A scattered configuration does not change. -/
theorem round_scattered (hc : IsScattered c) : round N S adv x c = c :=
  funext fun _ => round_stay (Or.inr fun ⟨_, hj, e⟩ => hj (hc e))

/-- The first coordinate of the local displacement is positive. -/
theorem stepLen_pos (v : Plane.View .weak) : 0 < stepLen v := (exists_step v).choose_spec.1

/-- Only one of two co-located robots is active: they separate. -/
theorem round_separates (hF : ∀ i, (adv.frames i).origin = c i) {i j : Fin n} (hij : i ≠ j)
    (h : c i = c j) (hi : i ∈ S) (hj : j ∉ S) : round N S adv x c i ≠ round N S adv x c j := by
  obtain ⟨s, s0, -, e⟩ := round_go (N := N) (adv := adv) (x := x) (c := c) hi
  rw [round_stay (Or.inl hj), ← h, e]
  intro h0
  have h1 : dest N (adv.frames i) c i (x i) - c i = 0 := by
    rcases smul_eq_zero.1 (add_eq_left.1 h0) with h2 | h2
    · exact absurd h2 s0.ne'
    · exact h2
  have h2 := toLocal_dest (N := N) (hF i) ⟨j, hij.symm, h.symm⟩ (x i)
  rw [sub_eq_zero.1 h1, ← hF i, toLocal_origin] at h2
  have h3 := congrArg (fun p : P => p 0) h2
  simp at h3
  exact (stepLen_pos _).ne h3

/-- **Two co-located robots that meet again chose the same ray**: the slope of the second one is a
function of the destination of the first one. -/
theorem slope_of_meet (hF : ∀ i, (adv.frames i).origin = c i) {i j : Fin n} (hij : i ≠ j)
    (h : c i = c j) (hi : i ∈ S) (hj : j ∈ S)
    (hm : round N S adv x c i = round N S adv x c j) :
    slope (bitsFor N (occ c)) (x j) =
      (adv.frames j).toLocal (dest N (adv.frames i) c i (x i)) 1 /
        (adv.frames j).toLocal (dest N (adv.frames i) c i (x i)) 0 := by
  obtain ⟨s, s0, -, e⟩ := round_go (N := N) (adv := adv) (x := x) (c := c) hi
  obtain ⟨t, t0, -, e'⟩ := round_go (N := N) (adv := adv) (x := x) (c := c) hj
  rw [e, e', h] at hm
  have h1 := congrArg (adv.frames j).toLocal hm
  rw [← hF j, toLocal_ray, toLocal_ray, add_sub_cancel, add_sub_cancel,
    toLocal_dest (hF j) ⟨i, hij, h⟩] at h1
  set g := (adv.frames j).toLocal (dest N (adv.frames i) c i (x i))
  have p0 := congrArg (fun p : P => p 0) h1
  have p1 := congrArg (fun p : P => p 1) h1
  simp only [PiLp.smul_apply, smul_eq_mul, ray_zero, ray_one, mul_one] at p0 p1
  have hpos : 0 < t * stepLen (look (adv.frames j) c j) := mul_pos t0 (stepLen_pos _)
  have hg : g 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at p0
    exact hpos.ne p0
  rw [eq_div_iff hg]
  apply mul_left_cancel₀ s0.ne'
  calc s * (slope (bitsFor N (occ c)) (x j) * g 0)
      = (s * g 0) * slope (bitsFor N (occ c)) (x j) := by ring
    _ = s * g 1 := by rw [p0, p1]; ring

/-! ## Everything before a round is a function of finitely many coins -/

/-- The first `B` coins of every robot in the rounds before `t` agree. -/
def SameBits {k : ℕ} (B t : ℕ) (ω ω' : CoinOutcome k) : Prop :=
  ∀ r < t, ∀ (i : Fin k), ∀ b < B, ω (r, i, b) = ω' (r, i, b)

/-- Fewer rounds agree as well. -/
theorem SameBits.mono {k B t r : ℕ} {ω ω' : CoinOutcome k} (h : SameBits B t ω ω') (hr : r ≤ t) :
    SameBits B r ω ω' := fun q hq => h q (hq.trans_le hr)

/-- A function of finitely many coins is measurable. -/
theorem measurable_of_sameBits {k B t : ℕ} {α : Type*} [MeasurableSpace α]
    {f : CoinOutcome k → α} (h : ∀ ω ω', SameBits B t ω ω' → f ω = f ω') : Measurable f := by
  classical
  let π : CoinOutcome k → (Fin t × Fin k × Fin B → Bool) := fun ω q => ω (q.1, q.2.1, q.2.2)
  have hπ : Measurable π := by fun_prop
  let g : (Fin t × Fin k × Fin B → Bool) → α := fun y => f fun q =>
    if h : q.1 < t ∧ q.2.2 < B then y (⟨q.1, h.1⟩, q.2.1, ⟨q.2.2, h.2⟩) else false
  have e : f = g ∘ π := by
    funext ω
    refine h _ _ fun r hr i b hb => ?_
    simp [π, hr, hb]
  rw [e]
  exact (measurable_of_finite g).comp hπ

/-- One round of the run. -/
theorem run_succ (A : BitProgram) (w : ScatterWorld) (adv : AdaptAdv w.n) (ω : CoinOutcome w.n)
    (t : ℕ) : runOf A w adv ω (t + 1) = coinStep .unlimited (.nonRigid 1) A.prog
      (adv.active ω t) (adv.planeAdv ω t (runOf A w adv ω t)) (ω.tape t) (runOf A w adv ω t) := rfl

/-- **What the adversary sees is a function of the coins used**: `run_bitPast` for a program that
draws at most `B` bits on every view of `n` robots. -/
theorem run_sameBits {A : BitProgram} {w : ScatterWorld} {adv : AdaptAdv w.n} {B : ℕ}
    (hB : ∀ F (c : Config w.n) i, A.bits (look F c i) ≤ B)
    (hv : SeesChoices .unlimited (.nonRigid 1) A.prog w.start adv)
    (t : ℕ) (ω ω' : CoinOutcome w.n) (h : SameBits B t ω ω') :
    runOf A w adv ω t = runOf A w adv ω' t ∧
    adv.sched ω t = adv.sched ω' t ∧ adv.frames ω t = adv.frames ω' t ∧
    ∀ r < t, choice .unlimited (.nonRigid 1) A.prog w.start adv ω r =
        choice .unlimited (.nonRigid 1) A.prog w.start adv ω' r ∧
      adv.crashed ω r = adv.crashed ω' r := by
  induction t with
  | zero =>
    have := hv 0 ω ω' (fun r hr => absurd hr (Nat.not_lt_zero r))
    exact ⟨rfl, this.1, this.2.1, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ t ih =>
    obtain ⟨hc, hs, hf, hr⟩ := ih (h.mono (Nat.le_succ t))
    have hb : ∀ F (c : Config w.n) i,
        A.prog (look F c i) (ω.tape t i) = A.prog (look F c i) (ω'.tape t i) := fun F c i =>
      A.reads _ _ _ fun b hb => h t (Nat.lt_succ_self t) i b (hb.trans_le (hB F c i))
    have hch : choice .unlimited (.nonRigid 1) A.prog w.start adv ω t =
        choice .unlimited (.nonRigid 1) A.prog w.start adv ω' t := by
      funext i
      simp only [choice, AdaptAdv.planeAdv, hc, hf]
      exact hb _ _ _
    obtain ⟨htr, hcr⟩ := (hv t ω ω' fun r h' => (hr r h').1).2.2 hch
    have hr' : ∀ r < t + 1, choice .unlimited (.nonRigid 1) A.prog w.start adv ω r =
        choice .unlimited (.nonRigid 1) A.prog w.start adv ω' r ∧
        adv.crashed ω r = adv.crashed ω' r := by
      intro r h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | rfl
      · exact hr r h'
      · exact ⟨hch, hcr⟩
    have hn := hv (t + 1) ω ω' fun r h' => (hr' r h').1
    refine ⟨?_, hn.1, hn.2.1, hr'⟩
    have hact : adv.active ω t = adv.active ω' t := by unfold AdaptAdv.active; rw [hs, hcr]
    have hpa : ∀ c, adv.planeAdv ω t c = adv.planeAdv ω' t c := by
      intro c; unfold AdaptAdv.planeAdv; rw [hf, htr]
    rw [run_succ, run_succ]
    rw [hc, hact, hpa]
    funext i
    by_cases hi : i ∈ adv.active ω' t
    · have e := hb ((adv.planeAdv ω' t (runOf A w adv ω' t)).frames i) (runOf A w adv ω' t) i
      dsimp only [look] at e
      rw [coinStep_active .unlimited (.nonRigid 1) _ _ _ _ hi,
        coinStep_active .unlimited (.nonRigid 1) _ _ _ _ hi, e]
    · rw [coinStep_inactive .unlimited (.nonRigid 1) _ _ _ _ hi,
        coinStep_inactive .unlimited (.nonRigid 1) _ _ _ _ hi]

/-! ## Drawing some coins again -/

open Classical in
/-- The coins `ω`, where those of `S` are replaced by the coins `ω'`. -/
def redraw {k : ℕ} (S : Set (ℕ × Fin k × ℕ)) (ω ω' : CoinOutcome k) : CoinOutcome k :=
  fun q => if q ∈ S then ω' q else ω q

/-- Drawing coins again is measurable. -/
theorem measurable_redraw {k : ℕ} (S : Set (ℕ × Fin k × ℕ)) :
    Measurable fun p : CoinOutcome k × CoinOutcome k => redraw S p.1 p.2 := by
  refine Measurable.of_eval fun q => ?_
  by_cases h : q ∈ S
  · simp only [redraw, ite_eq_left h]; fun_prop
  · simp only [redraw, ite_eq_right h]; fun_prop

/-- Coins drawn again have the same law. -/
theorem map_redraw {k : ℕ} (S : Set (ℕ × Fin k × ℕ)) :
    ((coinLaw k).prod (coinLaw k)).map (fun p => redraw S p.1 p.2) = coinLaw k := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have ht' : ∀ q ∈ s, MeasurableSet (t q) := fun q _ => MeasurableSet.of_discrete
  rw [Measure.map_apply (measurable_redraw S) (MeasurableSet.pi s.countable_toSet ht')]
  have e : (fun p : CoinOutcome k × CoinOutcome k => redraw S p.1 p.2) ⁻¹' Set.pi (s : Set _) t =
      Set.pi ((s.filter (· ∉ S) : Finset _) : Set (ℕ × Fin k × ℕ)) t ×ˢ
        Set.pi ((s.filter (· ∈ S) : Finset _) : Set (ℕ × Fin k × ℕ)) t := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun q hq => by simpa [redraw, hq.2] using h q hq.1,
        fun q hq => by simpa [redraw, hq.2] using h q hq.1⟩
    · rintro ⟨h1, h2⟩ q hq
      by_cases hS : q ∈ S
      · simpa [redraw, hS] using h2 q ⟨hq, hS⟩
      · simpa [redraw, hS] using h1 q ⟨hq, hS⟩
  rw [e, Measure.prod_prod]
  have h1 := Measure.infinitePi_pi (fun _ : ℕ × Fin k × ℕ => fairCoin) (s := s.filter (· ∉ S))
    (t := t) fun q _ => MeasurableSet.of_discrete
  have h2 := Measure.infinitePi_pi (fun _ : ℕ × Fin k × ℕ => fairCoin) (s := s.filter (· ∈ S))
    (t := t) fun q _ => MeasurableSet.of_discrete
  unfold coinLaw
  rw [h1, h2, mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ S) _

/-- An expectation is the mean, over the old coins, of the expectation over the new ones. -/
theorem lintegral_redraw {k : ℕ} (S : Set (ℕ × Fin k × ℕ)) {g : CoinOutcome k → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(coinLaw k) = ∫⁻ ω, ∫⁻ ω', g (redraw S ω ω') ∂(coinLaw k) ∂(coinLaw k) := by
  conv_lhs => rw [← map_redraw S, lintegral_map hg (measurable_redraw S)]
  exact lintegral_prod _ (hg.comp (measurable_redraw S)).aemeasurable

/-- `b` given coins have probability `2⁻ᵇ`. -/
theorem cylinder_law {k : ℕ} (t : ℕ) (j : Fin k) (b : ℕ) (v : ℕ → Bool) :
    coinLaw k {ω | ∀ l < b, ω (t, j, l) = v l} = ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hinj : Function.Injective (fun l : ℕ => ((t, j, l) : ℕ × Fin k × ℕ)) := by
    intro a b h; simpa using h
  have e : {ω : CoinOutcome k | ∀ l < b, ω (t, j, l) = v l} =
      Set.pi (((Finset.range b).image fun l : ℕ => ((t, j, l) : ℕ × Fin k × ℕ) : Finset _) :
        Set (ℕ × Fin k × ℕ)) fun q => {v q.2.2} := by
    ext ω
    simp [Set.mem_pi]
  rw [e]
  refine (Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)).trans ?_
  simp [fairCoin_face, Finset.card_image_of_injective _ hinj, ENNReal.inv_pow]

/-- **Two robots choose matching rays with probability at most `1 / k`**, `k = 2 ^ b`: for every
function `H` of the first robot's coins. -/
theorem meet_prob {k : ℕ} (t : ℕ) {i j : Fin k} (hij : i ≠ j) (b : ℕ) (H : Coin → ℝ)
    (hH : ∀ x y : Coin, (∀ l < b, x l = y l) → H x = H y) :
    coinLaw k {ω | slope b (ω.tape t j) = H (ω.tape t i)} ≤ ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  have hm : MeasurableSet {ω : CoinOutcome k | slope b (ω.tape t j) = H (ω.tape t i)} := by
    refine measurableSet_setOfPred.2 (measurable_of_sameBits (B := b) (t := t + 1) ?_)
    intro ω ω' h
    have h1 : slope b (ω.tape t j) = slope b (ω'.tape t j) := by
      unfold slope
      rw [num_congr (x := ω.tape t j) (y := ω'.tape t j) fun l hl =>
        h t (Nat.lt_succ_self t) j l hl]
    rw [h1, hH (ω.tape t i) (ω'.tape t i) fun l hl => h t (Nat.lt_succ_self t) i l hl]
  set S : Set (ℕ × Fin k × ℕ) := {q | q.2.1 = j}
  rw [← lintegral_indicator_one hm,
    lintegral_redraw S (measurable_one.indicator hm)]
  refine (lintegral_mono (g := fun _ => ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹) fun ω => ?_).trans (by simp)
  have e : ∀ ω', (redraw S ω ω').tape t j = ω'.tape t j ∧
      (redraw S ω ω').tape t i = ω.tape t i := by
    intro ω'
    constructor <;> funext l
    · simp [CoinOutcome.tape, redraw, S]
    · simp [CoinOutcome.tape, redraw, S, hij]
  have hle : ∀ ω', Set.indicator {ω : CoinOutcome k | slope b (ω.tape t j) = H (ω.tape t i)} 1
      (redraw S ω ω') = Set.indicator {ω' : CoinOutcome k | slope b (ω'.tape t j) =
        H (ω.tape t i)} (1 : CoinOutcome k → ℝ≥0∞) ω' := by
    intro ω'
    simp only [Set.indicator, Set.mem_ofPred_eq, (e ω').1, (e ω').2, Pi.one_apply]
  simp only [hle]
  refine (lintegral_indicator_one_le _).trans ?_
  by_cases hne : ∃ ω₀ : CoinOutcome k, slope b (ω₀.tape t j) = H (ω.tape t i)
  · obtain ⟨ω₀, h0⟩ := hne
    rw [← cylinder_law t j b (ω₀.tape t j)]
    exact measure_mono fun ω' h' => num_inj (slope_inj (Eq.trans h' h0.symm))
  · have : {ω' : CoinOutcome k | slope b (ω'.tape t j) = H (ω.tape t i)} = ∅ := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨ω', h⟩
    rw [this]; simp

/-! ## Greedy epochs -/

/-- The robots activated in the rounds `a, …, t - 1`. -/
def doneIn {n : ℕ} (σ : RoundSchedule (Fin n)) (a t : ℕ) : Set (Fin n) :=
  {i | ∃ r, a ≤ r ∧ r < t ∧ i ∈ σ r}

open Classical in
/-- The first round of the current epoch and the number of finished epochs, before round `t`. Both
stop when the robots are scattered. -/
def ep {n : ℕ} (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => if IsScattered (c t) then ep σ c t
      else if doneIn σ (ep σ c t).1 (t + 1) = Set.univ then (t + 1, (ep σ c t).2 + 1)
      else ep σ c t

section Epochs

variable {n : ℕ} {σ : RoundSchedule (Fin n)} {c : ℕ → Config n}

/-- No robot is active in an empty interval. -/
theorem doneIn_self (a : ℕ) : doneIn σ a a = ∅ := by
  ext i
  simp only [doneIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨r, h1, h2, -⟩
  omega

/-- One more round. -/
theorem doneIn_succ {a t : ℕ} (h : a ≤ t) : doneIn σ a (t + 1) = doneIn σ a t ∪ σ t := by
  ext i
  simp only [doneIn, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r, h1, h2, h3⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
    · exact Or.inl ⟨r, h1, h2, h3⟩
    · exact Or.inr h3
  · rintro (⟨r, h1, h2, h3⟩ | h3)
    · exact ⟨r, h1, by omega, h3⟩
    · exact ⟨t, h, by omega, h3⟩

/-- The current epoch has started. -/
theorem ep_fst_le (t : ℕ) : (ep σ c t).1 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => simp only [ep]; split_ifs <;> omega

/-- The number of finished epochs does not fall. -/
theorem ep_mono : Monotone fun t => (ep σ c t).2 := by
  refine monotone_nat_of_le_succ fun t => ?_
  simp only [ep]; split_ifs <;> first | exact le_rfl | exact Nat.le_succ _

/-- The epochs before round `t` depend on the earlier rounds only. -/
theorem ep_congr {σ' : RoundSchedule (Fin n)} {c' : ℕ → Config n} {t : ℕ}
    (h : ∀ r < t, σ r = σ' r ∧ c r = c' r) : ep σ c t = ep σ' c' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 := ih fun r hr => h r (Nat.lt_succ_of_lt hr)
    have h2 : ∀ a, doneIn σ a (t + 1) = doneIn σ' a (t + 1) := by
      intro a; ext i
      simp only [doneIn, Set.mem_ofPred_eq]
      exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun hr => by
        rw [(h r hr).1]
    simp only [ep, h1, h2]
    rw [(h t (Nat.lt_succ_self t)).2]

/-- The last of `m + 1` epochs. -/
theorem epochsBetween_last {m : ℕ} : ∀ {s t : ℕ}, EpochsBetween σ (m + 1) s t →
    ∃ v u, EpochsBetween σ m s v ∧ RoundEpoch σ v u ∧ u ≤ t := by
  induction m with
  | zero => rintro s t ⟨u, hu, h⟩; exact ⟨s, u, le_refl s, hu, h⟩
  | succ m ih =>
    rintro s t ⟨u, hu, h⟩
    obtain ⟨v, u', h1, h2, h3⟩ := ih h
    exact ⟨v, u', ⟨u, hu, h1⟩, h2, h3⟩

/-- An interval that contains an epoch activates every robot. -/
theorem doneIn_of_epoch {a v u t : ℕ} (h : RoundEpoch σ v u) (ha : a ≤ v) (hu : u ≤ t) :
    doneIn σ a t = Set.univ := by
  ext i
  obtain ⟨r, h1, h2, h3⟩ := h.2 i
  exact ⟨fun _ => trivial, fun _ => ⟨r, ha.trans h1, h2.trans_le hu, h3⟩⟩

/-- The greedy epochs are the earliest ones, and the current one is not finished. -/
theorem ep_greedy (hn : 1 ≤ n) {t : ℕ} (h : ∀ r < t, ¬ IsScattered (c r)) :
    doneIn σ (ep σ c t).1 t ≠ Set.univ ∧
      ∀ u, EpochsBetween σ (ep σ c t).2 0 u → (ep σ c t).1 ≤ u := by
  have hne : (∅ : Set (Fin n)) ≠ Set.univ := by
    intro h; exact (h.symm ▸ Set.mem_univ (⟨0, hn⟩ : Fin n) : (⟨0, hn⟩ : Fin n) ∈ (∅ : Set _))
  induction t with
  | zero => exact ⟨by simpa [ep, doneIn_self] using hne, fun u _ => Nat.zero_le u⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (Nat.lt_succ_of_lt hr)
    have h0 := h t (Nat.lt_succ_self t)
    by_cases hd : doneIn σ (ep σ c t).1 (t + 1) = Set.univ
    · simp only [ep, ite_eq_right h0, ite_eq_left hd]
      refine ⟨by simpa [doneIn_self] using hne, fun u hu => ?_⟩
      obtain ⟨v, u', k1, k2, k3⟩ := epochsBetween_last hu
      by_contra hlt
      exact h1 (doneIn_of_epoch k2 (h2 v k1) (by omega))
    · simp only [ep, ite_eq_right h0, ite_eq_right hd]
      exact ⟨hd, h2⟩

/-- The greedy count is the largest number of epochs, as long as the robots are not scattered. -/
theorem ep_ge (hn : 1 ≤ n) {t m : ℕ} (h : ∀ r < t, ¬ IsScattered (c r))
    (hm : EpochsBetween σ m 0 t) : m ≤ (ep σ c t).2 := by
  by_contra hlt
  obtain ⟨h1, h2⟩ := ep_greedy (σ := σ) hn h
  obtain ⟨v, u, k1, k2, k3⟩ := epochsBetween_last (hm.mono (Nat.succ_le_of_lt (not_le.1 hlt)))
  exact h1 (doneIn_of_epoch k2 (h2 v k1) k3)

/-- A run that is never scattered has infinitely many epochs. -/
theorem iSup_ep_eq_top (hn : 1 ≤ n) (hσ : σ.Fair) (h : ∀ r, ¬ IsScattered (c r)) :
    ⨆ t, ((ep σ c t).2 : ℝ≥0∞) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hne
  obtain ⟨t, ht⟩ := exists_epochsBetween hσ m 0
  have h1 : (m : ℝ≥0∞) ≤ ((ep σ c t).2 : ℝ≥0∞) := by
    exact_mod_cast ep_ge hn (fun r _ => h r) ht
  exact absurd (h1.trans (le_iSup (fun t => ((ep σ c t).2 : ℝ≥0∞)) t)) (not_le.2 hm)

/-- The epochs to the first scattered configuration are counted by `ep`. -/
theorem hitEpochs_le (hn : 1 ≤ n) (hσ : σ.Fair) :
    ((hitEpochs σ IsScattered c : ℕ∞) : ℝ≥0∞) ≤ ⨆ t, ((ep σ c t).2 : ℝ≥0∞) := by
  classical
  by_cases h : ∃ t, IsScattered (c t)
  · have h1 : hitEpochs σ IsScattered c ≤ ((ep σ c (Nat.find h)).2 : ℕ∞) :=
      (iInf₂_le (Nat.find h) (Nat.find_spec h)).trans (by
        exact_mod_cast ep_ge hn (fun r hr => Nat.find_min h hr) (epochsBetween_epochsUpTo _ _))
    refine (ENat.toENNReal_le.2 h1).trans ?_
    simp only [ENat.toENNReal_coe]
    exact le_iSup (fun t => ((ep σ c t).2 : ℝ≥0∞)) _
  · push Not at h
    rw [iSup_ep_eq_top hn hσ h]
    exact le_top

end Epochs

/-! ## The numbers of the program -/

/-- `f` is monotone. -/
theorem phi_mono : Monotone phi := by
  intro a b h
  unfold phi
  simp only [Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.log_mono_right h)

/-- `f⁻¹` is monotone. -/
theorem phiInv_mono : Monotone phiInv := fun a b h =>
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (by omega))) 1

/-- The target `x` is monotone. -/
theorem target_mono : Monotone target := fun _ _ h =>
  phiInv_mono (Nat.succ_le_succ (phi_mono h))

/-- The target is one level higher. -/
theorem phi_target (u : ℕ) : phi (target u) = phi u + 1 := (phiInv_isGreatest _).1

/-- Below the target the level has not grown. -/
theorem lt_target {u v : ℕ} (h : phi v < phi u + 1) : v < target u := by
  by_contra hle
  have := phi_mono (not_lt.1 hle)
  rw [phi_target] at this
  omega

/-- The target is positive. -/
theorem target_pos (u : ℕ) : 1 ≤ target u := by
  have h : (1 : ℕ) < 2 ^ 2 ^ (phi u + 1 + 1) := Nat.one_lt_two_pow (by positivity)
  unfold target phiInv
  omega

/-- More points, more bits. -/
theorem bitsFor_mono (N : ℕ) : Monotone (bitsFor N) := by
  intro a b h
  refine Nat.clog_mono_right 2 ?_
  unfold dests
  have h1 := Nat.pow_le_pow_left (target_mono h) 4
  have h2 := Nat.pow_le_pow_left h 3
  omega

/-- The program has enough destinations. -/
theorem four_mul_le_pow (N u : ℕ) : 4 * target u ^ 2 * u ≤ 2 ^ bitsFor N u := by
  refine (four_mul_le (k := dests N u) ?_ ?_).trans (dests_le_two_pow N u)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

/-! ## The pair count -/

section Pairs

variable {n : ℕ}

open Classical in
/-- The number of robots on the point of robot `i`. -/
def cnt (c : Config n) (i : Fin n) : ℕ := (Finset.univ.filter fun l => c l = c i).card

/-- The weight `2 x² / m²` of a pair that starts on a point with `m` robots, `x = f⁻¹ (f u + 1)`. -/
def wt (c : Config n) (i : Fin n) : ℝ≥0∞ :=
  ((2 * target (occ c) ^ 2 : ℕ) : ℝ≥0∞) / ((cnt c i ^ 2 : ℕ) : ℝ≥0∞)

/-- The number of destinations. -/
def dst (N : ℕ) (c : Config n) : ℝ≥0∞ := ((2 ^ bitsFor N (occ c) : ℕ) : ℝ≥0∞)

open Classical in
/-- **The pair count**: an estimate of the probability that the epoch that started in `c₀` ends with
fewer than `x` points and not scattered. The configuration is now `c`, and the robots of `D` have
been active. A pair that is still together counts `1 / k` before its first activation. -/
def pairs (N : ℕ) (c₀ c : Config n) (D : Set (Fin n)) : ℝ≥0∞ :=
  ∑ i, ∑ j, if i ≠ j ∧ c₀ i = c₀ j ∧ c i = c j then
    wt c₀ i * (if i ∈ D ∨ j ∈ D then 1 else (dst N c₀)⁻¹) else 0

/-- Robots on one point have the same count. -/
theorem cnt_congr {c : Config n} {i j : Fin n} (h : c i = c j) : cnt c i = cnt c j := by
  unfold cnt; rw [h]

/-- **At its start the estimate is at most `1 / 2`.** -/
theorem pairs_start (N : ℕ) (c : Config n) : pairs N c c ∅ ≤ 1 / 2 := by
  classical
  set a : ℝ≥0∞ := ((2 * target (occ c) ^ 2 : ℕ) : ℝ≥0∞) with ha
  have h1 : pairs N c c ∅ ≤ ∑ i, (cnt c i : ℝ≥0∞) * (wt c i * (dst N c)⁻¹) := by
    unfold pairs
    refine Finset.sum_le_sum fun i _ => ?_
    calc _ ≤ ∑ j, if c j = c i then wt c i * (dst N c)⁻¹ else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases h : i ≠ j ∧ c i = c j ∧ c i = c j
          · rw [ite_eq_left h, ite_eq_left h.2.1.symm]; simp
          · rw [ite_eq_right h]; exact zero_le
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cnt]
  have h2 : pairs N c c ∅ ≤ ∑ p ∈ Finset.univ.image c, a * (dst N c)⁻¹ := by
    refine h1.trans ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ.image c)
      (fun i _ => Finset.mem_image_of_mem c (Finset.mem_univ i))]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    have h3 : ∀ l ∈ Finset.univ.filter (fun l => c l = c i),
        (cnt c l : ℝ≥0∞) * (wt c l * (dst N c)⁻¹) = (cnt c i : ℝ≥0∞) * (wt c i * (dst N c)⁻¹) := by
      intro l hl
      have := cnt_congr (Finset.mem_filter.1 hl).2
      simp only [wt, this]
    rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
    change (cnt c i : ℝ≥0∞) * _ ≤ _
    calc (cnt c i : ℝ≥0∞) * ((cnt c i : ℝ≥0∞) * (wt c i * (dst N c)⁻¹))
        = (((cnt c i ^ 2 : ℕ) : ℝ≥0∞) * wt c i) * (dst N c)⁻¹ := by push_cast; ring
      _ ≤ _ := mul_le_mul_left ENNReal.mul_div_le _
  refine h2.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  change (occ c : ℝ≥0∞) * (a * (dst N c)⁻¹) ≤ 1 / 2
  rw [← mul_assoc, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  have h4 : (2 : ℝ≥0∞) * (occ c * a) ≤ dst N c := by
    rw [ha, dst]
    have := four_mul_le_pow N (occ c)
    exact_mod_cast (show 2 * (occ c * (2 * target (occ c) ^ 2)) ≤ 2 ^ bitsFor N (occ c) by
      calc _ = 4 * target (occ c) ^ 2 * occ c := by ring
        _ ≤ _ := this)
  calc (occ c : ℝ≥0∞) * a = 1 / 2 * (2 * (occ c * a)) := by
        rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := mul_le_mul_right h4 _

/-- Points do not merge, so their number does not fall. -/
theorem occ_mono {c₀ c : Config n} (h : ∀ i j, c₀ i ≠ c₀ j → c i ≠ c j) : occ c₀ ≤ occ c := by
  classical
  have hf : Function.FactorsThrough c₀ c := fun i j e => by
    by_contra h0; exact h i j h0 e
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff c₀).1 hf
  unfold occ
  rw [show Finset.univ.image c₀ = (Finset.univ.image c).image g by
    rw [Finset.image_image, ← hg]]
  exact Finset.card_image_le

/-- **An epoch that fails has estimate at least 1**: all robots have been active, the robots are not
scattered and there are at most `x` points. This replaces Lemmas 4.1 to 4.3. -/
theorem pairs_fail (N : ℕ) {c₀ c : Config n} (h : ∀ i j, c₀ i ≠ c₀ j → c i ≠ c j)
    (hs : ¬ IsScattered c) (hx : occ c ≤ target (occ c₀)) : 1 ≤ pairs N c₀ c Set.univ := by
  classical
  obtain ⟨i, j, hc, hij⟩ : ∃ i j, c i = c j ∧ i ≠ j := by
    simpa [IsScattered, Function.Injective] using hs
  have h0 : ∀ {a b}, c a = c b → c₀ a = c₀ b := fun {a b} e => by
    by_contra h1; exact h a b h1 e
  set x := target (occ c₀) with hxd
  set G := Finset.univ.filter fun l => c₀ l = c₀ i with hG
  have hm : cnt c₀ i = G.card := rfl
  obtain ⟨q, hq2, hqx⟩ : ∃ q, 2 ≤ (G.filter fun l => c l = q).card ∧
      G.card ≤ (G.filter fun l => c l = q).card * x := by
    by_cases hsmall : G.card ≤ 2 * x
    · have h2 : 2 ≤ (G.filter fun l => c l = c i).card := by
        refine (Finset.card_pair hij).symm.le.trans (Finset.card_le_card fun l hl => ?_)
        rcases Finset.mem_insert.1 hl with rfl | hl
        · simp [hG]
        · rw [Finset.mem_singleton.1 hl]; simp [hG, hc, h0 hc]
      exact ⟨c i, h2, hsmall.trans (Nat.mul_le_mul_right _ h2)⟩
    · by_contra hno
      push Not at hno
      have h3 : ∀ q ∈ Finset.univ.image c, (G.filter fun l => c l = q).card * x < G.card := by
        intro q _
        by_cases h4 : 2 ≤ (G.filter fun l => c l = q).card
        · exact hno q h4
        · have : (G.filter fun l => c l = q).card * x ≤ 2 * x := Nat.mul_le_mul_right _ (by omega)
          omega
      have h5 := Finset.sum_lt_sum_of_nonempty (s := Finset.univ.image c)
        ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩ h3
      rw [← Finset.sum_mul, ← Finset.card_eq_sum_card_fiberwise
        (fun l _ => Finset.mem_coe.2 (Finset.mem_image_of_mem c (Finset.mem_univ l))),
        Finset.sum_const, smul_eq_mul] at h5
      have h6 : (Finset.univ.image c).card * G.card ≤ x * G.card := Nat.mul_le_mul_right _ hx
      rw [mul_comm x] at h6
      omega
  set R := G.filter fun l => c l = q with hR
  have hRm : ∀ a ∈ R, c₀ a = c₀ i ∧ c a = q := fun a ha => by
    simpa [hR, hG] using ha
  have hw : ∀ a ∈ R, wt c₀ a = wt c₀ i := fun a ha => by
    unfold wt; rw [cnt_congr (hRm a ha).1]
  have hsum : ((R.card * (R.card - 1) : ℕ) : ℝ≥0∞) * wt c₀ i ≤ pairs N c₀ c Set.univ := by
    calc ((R.card * (R.card - 1) : ℕ) : ℝ≥0∞) * wt c₀ i
        = ∑ a ∈ R, ∑ _b ∈ R.erase a, wt c₀ i := by
          rw [Finset.sum_congr rfl fun a ha => by
            rw [Finset.sum_const, Finset.card_erase_of_mem ha]]
          rw [Finset.sum_const, smul_smul, nsmul_eq_mul]
      _ ≤ _ := by
          unfold pairs
          refine le_trans (Finset.sum_le_sum fun a ha => ?_)
            (Finset.sum_le_sum_of_subset (Finset.subset_univ R))
          refine le_trans (Finset.sum_le_sum fun b hb => ?_)
            (Finset.sum_le_sum_of_subset (Finset.subset_univ (R.erase a)))
          have hb' := Finset.mem_erase.1 hb
          rw [ite_eq_left ⟨hb'.1.symm, (hRm a ha).1.trans (hRm b hb'.2).1.symm,
            (hRm a ha).2.trans (hRm b hb'.2).2.symm⟩]
          simp [hw a ha]
  refine le_trans ?_ hsum
  unfold wt
  have hG0 : ((G.card ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by
    have : 0 < G.card := Finset.card_pos.2 ⟨i, by simp [hG]⟩
    exact_mod_cast (pow_pos this 2).ne'
  rw [hm, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl hG0) (Or.inl (by simp)), one_mul]
  have hfin : G.card ^ 2 ≤ R.card * (R.card - 1) * (2 * x ^ 2) := by
    obtain ⟨r, hr⟩ : ∃ r, R.card = r + 1 := ⟨R.card - 1, by omega⟩
    rw [hr] at hqx hq2 ⊢
    calc G.card ^ 2 ≤ ((r + 1) * x) ^ 2 := Nat.pow_le_pow_left hqx 2
      _ = (r + 1) * (r + 1) * x ^ 2 := by ring
      _ ≤ (r + 1) * (2 * r) * x ^ 2 := by gcongr; omega
      _ = _ := by rw [Nat.add_sub_cancel]; ring
  exact_mod_cast hfin

end Pairs

/-! ## The potential -/

section Potential

variable {n : ℕ}

open Classical in
/-- The potential: a bound on the expected number of epochs still to come. -/
def pot (N : ℕ) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (t : ℕ) : ℝ≥0∞ :=
  if IsScattered (c t) then 0 else
    ((2 * (phi n - phi (occ (c (ep σ c t).1))) + 1 : ℕ) : ℝ≥0∞) +
      2 * pairs N (c (ep σ c t).1) (c t) (doneIn σ (ep σ c t).1 t)

/-- Finished epochs plus potential. -/
def total (N : ℕ) (σ : RoundSchedule (Fin n)) (c : ℕ → Config n) (t : ℕ) : ℝ≥0∞ :=
  ((ep σ c t).2 : ℝ≥0∞) + pot N σ c t

/-- Twice at most a half is at most 1. -/
theorem two_mul_half_le {z : ℝ≥0∞} (h : z ≤ 1 / 2) : 2 * z ≤ 1 := by
  calc 2 * z ≤ 2 * (1 / 2) := mul_le_mul_right h _
    _ = 1 := by rw [one_div, ENNReal.mul_inv_cancel (by simp) (by simp)]

/-- **The end of an epoch**: whatever happens, the total after round `t` is at most this. -/
theorem total_succ_le (N : ℕ) {σ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t : ℕ}
    (h0 : ¬ IsScattered (c t))
    (hk : ∀ i j, c (ep σ c t).1 i ≠ c (ep σ c t).1 j → c (t + 1) i ≠ c (t + 1) j) :
    total N σ c (t + 1) ≤ ((ep σ c t).2 : ℝ≥0∞) +
      (((2 * (phi n - phi (occ (c (ep σ c t).1))) + 1 : ℕ) : ℝ≥0∞) +
        2 * pairs N (c (ep σ c t).1) (c (t + 1)) (doneIn σ (ep σ c t).1 (t + 1))) := by
  classical
  set a := (ep σ c t).1 with ha
  set e := (ep σ c t).2 with he
  by_cases hd : doneIn σ a (t + 1) = Set.univ
  · have h1 : ep σ c (t + 1) = (t + 1, e + 1) := by
      simp only [ep, ite_eq_right h0]; rw [← ha, ite_eq_left hd]
    unfold total pot
    rw [h1, hd]
    by_cases hs : IsScattered (c (t + 1))
    · rw [ite_eq_left hs, add_zero]
      push_cast
      refine add_le_add_right ?_ _
      rw [add_assoc]
      exact le_add_left le_self_add
    · rw [ite_eq_right hs]
      dsimp only
      rw [doneIn_self]
      have hz := two_mul_half_le (pairs_start N (c (t + 1)))
      set u := occ (c a)
      set v := occ (c (t + 1))
      have hv : phi v ≤ phi n := phi_mono (occ_le _)
      have huv : phi u ≤ phi v := phi_mono (occ_mono hk)
      by_cases hl : phi v < phi u + 1
      · have hf := pairs_fail N hk hs (lt_target hl).le
        have h3 : ((2 * (phi n - phi v) + 1 : ℕ) : ℝ≥0∞) ≤
            ((2 * (phi n - phi u) + 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : 2 * (phi n - phi v) + 1 ≤ 2 * (phi n - phi u) + 1)
        have h4 : (2 : ℝ≥0∞) ≤ 2 * pairs N (c a) (c (t + 1)) Set.univ := by
          simpa using mul_le_mul_right hf (2 : ℝ≥0∞)
        calc ((e + 1 : ℕ) : ℝ≥0∞) + (((2 * (phi n - phi v) + 1 : ℕ) : ℝ≥0∞) +
              2 * pairs N (c (t + 1)) (c (t + 1)) ∅)
            ≤ ((e + 1 : ℕ) : ℝ≥0∞) + (((2 * (phi n - phi u) + 1 : ℕ) : ℝ≥0∞) + 1) := by gcongr
          _ = (e : ℝ≥0∞) + (((2 * (phi n - phi u) + 1 : ℕ) : ℝ≥0∞) + 2) := by
              generalize phi n - phi u = y; push_cast; ring
          _ ≤ _ := by gcongr
      · have h3 : 2 * (phi n - phi v) + 3 ≤ 2 * (phi n - phi u) + 1 := by omega
        calc ((e + 1 : ℕ) : ℝ≥0∞) + (((2 * (phi n - phi v) + 1 : ℕ) : ℝ≥0∞) +
              2 * pairs N (c (t + 1)) (c (t + 1)) ∅)
            ≤ ((e + 1 : ℕ) : ℝ≥0∞) + (((2 * (phi n - phi v) + 1 : ℕ) : ℝ≥0∞) + 1) := by gcongr
          _ = (e : ℝ≥0∞) + ((2 * (phi n - phi v) + 3 : ℕ) : ℝ≥0∞) := by
              generalize phi n - phi v = y; push_cast; ring
          _ ≤ (e : ℝ≥0∞) + ((2 * (phi n - phi u) + 1 : ℕ) : ℝ≥0∞) := by gcongr
          _ ≤ _ := by gcongr; exact le_self_add
  · have h1 : ep σ c (t + 1) = ep σ c t := by
      simp only [ep, ite_eq_right h0]; rw [← ha, ite_eq_right hd]
    unfold total pot
    rw [h1, ← ha, ← he]
    refine add_le_add_right ?_ _
    split_ifs
    · exact zero_le
    · exact le_rfl

/-- The total depends on the rounds up to `t` only. -/
theorem total_congr (N : ℕ) {σ σ' : RoundSchedule (Fin n)} {c c' : ℕ → Config n} {t : ℕ}
    (h : ∀ r < t, σ r = σ' r) (h' : ∀ r ≤ t, c r = c' r) : total N σ c t = total N σ' c' t := by
  have h1 : ep σ c t = ep σ' c' t := ep_congr fun r hr => ⟨h r hr, h' r hr.le⟩
  have h2 : ∀ a, doneIn σ a t = doneIn σ' a t := by
    intro a; ext i
    simp only [doneIn, Set.mem_ofPred_eq]
    exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun hr => by rw [h r hr]
  unfold total pot
  rw [h1, h2, h' t le_rfl, h' _ (h1 ▸ ep_fst_le t)]

end Potential

/-! ## The run of the program -/

section Run

variable {N : ℕ} {w : ScatterWorld} {adv : AdaptAdv w.n}

/-- A bound on the bits that holds for all configurations of `n` robots. -/
theorem saLog_bits_le' (N : ℕ) {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) :
    (saLog N).bits (look F c i) ≤ bitsFor N n :=
  (saLog_bits_le N F c i).trans (bitsFor_mono N (occ_le c))

/-- Nobody crashes. -/
theorem active_eq {A : BitProgram} (hA : Allowed A w adv) (ω : CoinOutcome w.n) (t : ℕ) :
    adv.active ω t = adv.sched ω t := by
  have h0 : adv.crashed ω t = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 (hA.2.1 ω t))
  unfold AdaptAdv.active
  rw [h0, Set.sdiff_empty]

/-- One round of the run of the program. -/
theorem run_step (hA : Allowed (saLog N) w adv) (ω : CoinOutcome w.n) (t : ℕ) :
    runOf (saLog N) w adv ω (t + 1) = round N (adv.sched ω t)
      (adv.planeAdv ω t (runOf (saLog N) w adv ω t)) (ω.tape t) (runOf (saLog N) w adv ω t) := by
  rw [run_succ, active_eq hA]

/-- **Separated robots stay separated.** -/
theorem run_keep (hA : Allowed (saLog N) w adv) (ω : CoinOutcome w.n) {t t' : ℕ} (h : t ≤ t')
    {i j : Fin w.n} (hij : runOf (saLog N) w adv ω t i ≠ runOf (saLog N) w adv ω t j) :
    runOf (saLog N) w adv ω t' i ≠ runOf (saLog N) w adv ω t' j := by
  induction t', h using Nat.le_induction with
  | base => exact hij
  | succ t' _ ih => rw [run_step hA]; exact round_no_merge (fun _ => rfl) ih

/-- **A scattered team does not move.** -/
theorem run_stop (hA : Allowed (saLog N) w adv) (ω : CoinOutcome w.n) {t t' : ℕ} (h : t ≤ t')
    (hs : IsScattered (runOf (saLog N) w adv ω t)) :
    runOf (saLog N) w adv ω t' = runOf (saLog N) w adv ω t := by
  induction t', h using Nat.le_induction with
  | base => rfl
  | succ t' _ ih => rw [run_step hA, ih]; exact round_scattered hs

/-- The coins of round `t`. -/
abbrev now (k t : ℕ) : Set (ℕ × Fin k × ℕ) := {q | q.1 = t}

/-- The earlier rounds keep their coins. -/
theorem redraw_same {k : ℕ} (B t : ℕ) (ω ω' : CoinOutcome k) :
    SameBits B t (redraw (now k t) ω ω') ω := by
  intro r hr i b _
  simp [redraw, hr.ne]

/-- Round `t` has the new coins. -/
theorem redraw_tape {k : ℕ} (t : ℕ) (ω ω' : CoinOutcome k) :
    (redraw (now k t) ω ω').tape t = ω'.tape t := by
  funext i b
  simp [CoinOutcome.tape, redraw]

/-- **One round does not raise the expected pair count**, whatever the adversary does. -/
theorem pairs_step (hA : Allowed (saLog N) w adv) (ω : CoinOutcome w.n) (t : ℕ)
    {c₀ : Config w.n} (D : Set (Fin w.n)) {D' : Set (Fin w.n)} (hD' : D' = D ∪ adv.sched ω t)
    (h0 : ∀ i j, c₀ i ≠ c₀ j →
      runOf (saLog N) w adv ω t i ≠ runOf (saLog N) w adv ω t j) :
    ∫⁻ ω', pairs N c₀ (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1))
        D' ∂(coinLaw w.n) ≤ pairs N c₀ (runOf (saLog N) w adv ω t) D := by
  classical
  have hD1 : ∀ l, l ∈ D' ↔ l ∈ D ∨ l ∈ adv.sched ω t := fun l => by rw [hD']; rfl
  set c := runOf (saLog N) w adv ω t with hc
  set c' : CoinOutcome w.n → Config w.n := fun ω' =>
    runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1) with hc'
  have hstep : ∀ ω', ∃ pa : PlaneAdv w.n,
      (∀ l, pa.frames l = { adv.frames ω t l with origin := c l }) ∧
      c' ω' = round N (adv.sched ω t) pa (ω'.tape t) c := by
    intro ω'
    obtain ⟨h1, h2, h3, -⟩ := run_sameBits (saLog_bits_le' N) hA.2.2 t _ ω
      (redraw_same (bitsFor N w.n) t ω ω')
    refine ⟨adv.planeAdv (redraw (now w.n t) ω ω') t c, fun l => ?_, ?_⟩
    · simp only [AdaptAdv.planeAdv, h3]
    · simp only [hc']
      rw [run_step hA, h1, h2, redraw_tape]
  have hmeas : ∀ i j, Measurable fun ω' => (if i ≠ j ∧ c₀ i = c₀ j ∧ c' ω' i = c' ω' j then
      wt c₀ i * (if i ∈ D' ∨ j ∈ D' then 1 else (dst N c₀)⁻¹)
      else 0) := by
    intro i j
    have h1 : Measurable fun ω'' : CoinOutcome w.n => (if i ≠ j ∧ c₀ i = c₀ j ∧
        runOf (saLog N) w adv ω'' (t + 1) i = runOf (saLog N) w adv ω'' (t + 1) j then
        wt c₀ i * (if i ∈ D' ∨ j ∈ D' then 1 else (dst N c₀)⁻¹)
        else 0) :=
      measurable_of_sameBits (B := bitsFor N w.n) (t := t + 1) fun ω₁ ω₂ h => by
        rw [(run_sameBits (saLog_bits_le' N) hA.2.2 (t + 1) ω₁ ω₂ h).1]
    exact h1.comp ((measurable_redraw (now w.n t)).comp measurable_prodMk_left)
  have hterm : ∀ i j, ∫⁻ ω', (if i ≠ j ∧ c₀ i = c₀ j ∧ c' ω' i = c' ω' j then
      wt c₀ i * (if i ∈ D' ∨ j ∈ D' then 1 else (dst N c₀)⁻¹)
      else 0) ∂(coinLaw w.n) ≤ if i ≠ j ∧ c₀ i = c₀ j ∧ c i = c j then
      wt c₀ i * (if i ∈ D ∨ j ∈ D then 1 else (dst N c₀)⁻¹) else 0 := by
    intro i j
    have hconst : ∀ {g : CoinOutcome w.n → ℝ≥0∞} {z : ℝ≥0∞}, (∀ ω', g ω' ≤ z) →
        ∫⁻ ω', g ω' ∂(coinLaw w.n) ≤ z := fun h => (lintegral_mono h).trans (by simp)
    by_cases h : i ≠ j ∧ c₀ i = c₀ j ∧ c i = c j
    · rw [ite_eq_left h]
      obtain ⟨hij, h2, h3⟩ := h
      by_cases hD : i ∈ D ∨ j ∈ D
      · rw [ite_eq_left hD]
        refine hconst fun ω' => ?_
        split_ifs
        · exact le_rfl
        · exact absurd (hD.imp (fun h => (hD1 i).2 (Or.inl h)) fun h => (hD1 j).2 (Or.inl h)) ‹_›
        · exact zero_le
      rw [ite_eq_right hD]
      push Not at hD
      by_cases hi : i ∈ adv.sched ω t
      · by_cases hj : j ∈ adv.sched ω t
        · -- both are active
          let F : Fin w.n → Frame := fun l => { adv.frames ω t l with origin := c l }
          let H : Coin → ℝ := fun y => (F j).toLocal (dest N (F i) c i y) 1 /
            (F j).toLocal (dest N (F i) c i y) 0
          have hH : ∀ x y : Coin, (∀ l < bitsFor N (occ c), x l = y l) → H x = H y := by
            intro x y hxy
            have : dest N (F i) c i x = dest N (F i) c i y := congrArg (F i).toGlobal
              ((saLog N).reads _ _ _ fun b hb => hxy b (hb.trans_le (saLog_bits_le N _ _ _)))
            simp only [H, this]
          have hm := meet_prob t hij (bitsFor N (occ c)) H hH
          refine (lintegral_mono (g := Set.indicator {ω' : CoinOutcome w.n |
            slope (bitsFor N (occ c)) (ω'.tape t j) = H (ω'.tape t i)}
            fun _ => wt c₀ i) fun ω' => ?_).trans ?_
          · dsimp only
            by_cases hmeet : c' ω' i = c' ω' j
            · obtain ⟨pa, hpa, e⟩ := hstep ω'
              rw [e] at hmeet
              have h4 := slope_of_meet (fun l => by rw [hpa]) hij h3 hi hj hmeet
              rw [hpa, hpa] at h4
              rw [Set.indicator_of_mem (show ω' ∈ {ω' : CoinOutcome w.n |
                slope (bitsFor N (occ c)) (ω'.tape t j) = H (ω'.tape t i)} from h4)]
              split_ifs
              · exact (mul_one _).le
              · exact absurd (Or.inl ((hD1 i).2 (Or.inr hi))) ‹_›
              · exact zero_le
            · rw [ite_eq_right fun h => hmeet h.2.2]; exact zero_le
          · refine (lintegral_indicator_const_le _ _).trans (mul_le_mul_right ?_ _)
            refine hm.trans (ENNReal.inv_le_inv.2 ?_)
            unfold dst
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (bitsFor_mono N (occ_mono h0))
        · refine hconst fun ω' => ?_
          obtain ⟨pa, hpa, e⟩ := hstep ω'
          have h4 := round_separates (N := N) (x := ω'.tape t) (adv := pa)
            (fun l => by rw [hpa]) hij h3 hi hj
          rw [← e] at h4
          rw [ite_eq_right fun h => h4 h.2.2]; exact zero_le
      · by_cases hj : j ∈ adv.sched ω t
        · refine hconst fun ω' => ?_
          obtain ⟨pa, hpa, e⟩ := hstep ω'
          have h4 := round_separates (N := N) (x := ω'.tape t) (adv := pa)
            (fun l => by rw [hpa]) hij.symm h3.symm hj hi
          rw [← e] at h4
          rw [ite_eq_right fun h => h4 h.2.2.symm]; exact zero_le
        · refine hconst fun ω' => ?_
          have h4 : ¬ (i ∈ D' ∨ j ∈ D') := by
            simp [hD1, hD.1, hD.2, hi, hj]
          rw [ite_eq_right h4]
          split_ifs
          · exact le_rfl
          · exact zero_le
    · rw [ite_eq_right h]
      refine hconst fun ω' => ?_
      rw [ite_eq_right]
      rintro ⟨h1, h2, h3⟩
      have h4 : c i ≠ c j := fun e => h ⟨h1, h2, e⟩
      obtain ⟨pa, hpa, e⟩ := hstep ω'
      rw [e] at h3
      exact round_no_merge (fun l => by rw [hpa]) h4 h3
  unfold pairs
  refine (lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hmeas i j).trans_le ?_
  refine Finset.sum_le_sum fun i _ => ?_
  refine (lintegral_finsetSum _ fun j _ => hmeas i j).trans_le ?_
  exact Finset.sum_le_sum fun j _ => hterm i j

/-! ## The expected time -/

/-- The total of the run. -/
abbrev runTotal (N : ℕ) (w : ScatterWorld) (adv : AdaptAdv w.n) (t : ℕ) (ω : CoinOutcome w.n) :
    ℝ≥0∞ := total N (adv.sched ω) (runOf (saLog N) w adv ω) t

/-- The total before round `t` is a function of the coins used before it. -/
theorem runTotal_same (hA : Allowed (saLog N) w adv) {t : ℕ} {ω ω' : CoinOutcome w.n}
    (h : SameBits (bitsFor N w.n) t ω ω') : runTotal N w adv t ω = runTotal N w adv t ω' := by
  have h1 := fun r (hr : r ≤ t) => run_sameBits (saLog_bits_le' N) hA.2.2 r ω ω' (h.mono hr)
  exact total_congr N (fun r hr => (h1 r hr.le).2.1) fun r hr => (h1 r hr).1

/-- **The expected total does not grow**, given the coins before the round. -/
theorem total_step (hA : Allowed (saLog N) w adv) (t : ℕ) (ω : CoinOutcome w.n) :
    ∫⁻ ω', runTotal N w adv (t + 1) (redraw (now w.n t) ω ω') ∂(coinLaw w.n) ≤
      runTotal N w adv t ω := by
  classical
  have hsame := fun ω' => redraw_same (bitsFor N w.n) t ω ω'
  have hrun := fun ω' r (hr : r ≤ t) =>
    run_sameBits (saLog_bits_le' N) hA.2.2 r _ ω ((hsame ω').mono hr)
  by_cases hs : IsScattered (runOf (saLog N) w adv ω t)
  · refine (lintegral_mono (g := fun _ => runTotal N w adv t ω) fun ω' => ?_).trans (by simp)
    dsimp only
    rw [← runTotal_same hA (hsame ω')]
    have hs' : IsScattered (runOf (saLog N) w adv (redraw (now w.n t) ω ω') t) := by
      rw [(hrun ω' t le_rfl).1]; exact hs
    have hs1 : IsScattered (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)) := by
      rw [run_stop hA _ (Nat.le_succ t) hs']; exact hs'
    unfold runTotal total pot
    rw [ite_eq_left hs1, ite_eq_left hs']
    simp only [ep, ite_eq_left hs', le_refl]
  · set σ := adv.sched ω
    set c := runOf (saLog N) w adv ω with hc
    have hep : ∀ ω', ep (adv.sched (redraw (now w.n t) ω ω'))
        (runOf (saLog N) w adv (redraw (now w.n t) ω ω')) t = ep σ c t := fun ω' =>
      ep_congr fun r hr => ⟨(hrun ω' r hr.le).2.1, (hrun ω' r hr.le).1⟩
    have ha := ep_fst_le (σ := σ) (c := c) t
    set a := (ep σ c t).1
    have hdone : ∀ ω', doneIn (adv.sched (redraw (now w.n t) ω ω')) a (t + 1) =
        doneIn σ a t ∪ σ t := by
      intro ω'
      rw [← doneIn_succ ha]
      ext i
      simp only [doneIn, Set.mem_ofPred_eq]
      exact exists_congr fun r => and_congr_right fun _ => and_congr_right fun hr => by
        rw [(hrun ω' r (Nat.lt_succ_iff.1 hr)).2.1]
    have hpt : ∀ ω', runTotal N w adv (t + 1) (redraw (now w.n t) ω ω') ≤
        ((ep σ c t).2 : ℝ≥0∞) + (((2 * (phi w.n - phi (occ (c a))) + 1 : ℕ) : ℝ≥0∞) +
          2 * pairs N (c a) (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1))
            (doneIn σ a t ∪ σ t)) := by
      intro ω'
      have h1 := total_succ_le N (σ := adv.sched (redraw (now w.n t) ω ω'))
        (c := runOf (saLog N) w adv (redraw (now w.n t) ω ω')) (t := t)
        (by rw [(hrun ω' t le_rfl).1]; exact hs)
        (fun i j h => run_keep hA _ ((ep_fst_le t).trans (Nat.le_succ t)) h)
      rw [hep, hdone, (hrun ω' a ha).1] at h1
      exact h1
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const,
      lintegral_const_mul' _ _ (by simp)]
    simp only [lintegral_const, measure_univ, mul_one]
    unfold runTotal total pot
    rw [ite_eq_right hs]
    refine add_le_add_right (add_le_add_right (mul_le_mul_right ?_ _) _) _
    exact pairs_step hA ω t _ rfl fun i j h => run_keep hA ω ha h

/-- The expected total is at most its value at the start, `2 (f n + 1)`. -/
theorem expect_total (hA : Allowed (saLog N) w adv) (t : ℕ) :
    ∫⁻ ω, runTotal N w adv t ω ∂(coinLaw w.n) ≤ ((2 * (phi w.n + 1) : ℕ) : ℝ≥0∞) := by
  induction t with
  | zero =>
    refine (lintegral_mono (g := fun _ => ((2 * (phi w.n + 1) : ℕ) : ℝ≥0∞)) fun ω => ?_).trans
      (by simp)
    unfold runTotal total pot
    simp only [ep, Nat.cast_zero, zero_add, doneIn_self]
    split_ifs
    · exact zero_le
    · have h1 := two_mul_half_le (pairs_start N (runOf (saLog N) w adv ω 0))
      have h2 : 2 * (phi w.n - phi (occ (runOf (saLog N) w adv ω 0))) + 1 ≤ 2 * phi w.n + 1 := by
        omega
      calc _ ≤ ((2 * phi w.n + 1 : ℕ) : ℝ≥0∞) + 1 := by gcongr
        _ = _ := by push_cast; ring
  | succ t ih =>
    have hm : Measurable (runTotal N w adv (t + 1)) :=
      measurable_of_sameBits fun _ _ h => runTotal_same hA h
    rw [lintegral_redraw (now w.n t) hm]
    exact (lintegral_mono (total_step hA t)).trans ih

/-- The number of finished epochs is measurable. -/
theorem measurable_ep (hA : Allowed (saLog N) w adv) (t : ℕ) : Measurable fun ω =>
    ((ep (adv.sched ω) (runOf (saLog N) w adv ω) t).2 : ℝ≥0∞) := by
  refine measurable_of_sameBits (B := bitsFor N w.n) (t := t) fun ω ω' h => ?_
  have h1 := fun r (hr : r ≤ t) => run_sameBits (saLog_bits_le' N) hA.2.2 r ω ω' (h.mono hr)
  rw [ep_congr fun r hr => ⟨(h1 r hr.le).2.1, (h1 r hr.le).1⟩]

/-- **The expected number of epochs** is at most `2 (f n + 1)`. -/
theorem expect_epochs (hA : Allowed (saLog N) w adv) :
    ∫⁻ ω, ⨆ t, ((ep (adv.sched ω) (runOf (saLog N) w adv ω) t).2 : ℝ≥0∞) ∂(coinLaw w.n) ≤
      ((2 * (phi w.n + 1) : ℕ) : ℝ≥0∞) := by
  rw [lintegral_iSup (measurable_ep hA) fun s t h ω => by
    exact_mod_cast ep_mono (σ := adv.sched ω) (c := runOf (saLog N) w adv ω) h]
  exact iSup_le fun t => (lintegral_mono fun ω => le_self_add).trans (expect_total hA t)

/-- **[Bramas2017RandomBit] Theorem 4.2, p. 17, for `f = log ∘ log`**, in SSYNC: from every start of
`n` robots the program scatters within `2 (f n + 1)` expected epochs. -/
theorem saLog_expTime (N : ℕ) {w : ScatterWorld} (hw : 1 ≤ w.n) :
    ExpTimeLe (saLog N) w (2 * (phi w.n + 1)) := fun adv hA =>
  (lintegral_mono fun ω => hitEpochs_le hw (hA.1 ω).1).trans (expect_epochs (adv := adv) hA)

/-- **The program solves scattering**: with probability 1 the robots reach distinct points and stay
there. -/
theorem saLog_solves (N : ℕ) {w : ScatterWorld} (hw : 1 ≤ w.n) :
    model_weak_multiplicity_coins.Solves (saLog N) w := by
  intro adv hA
  refine ProbOne.of_ae ?_
  have h := ae_lt_top (Measurable.iSup (measurable_ep hA))
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (expect_epochs (adv := adv) hA))
  filter_upwards [h] with ω hω
  by_contra hno
  refine hω.ne (iSup_ep_eq_top hw (hA.1 ω).1 fun r hr => hno ⟨r, hr, fun t ht => ?_⟩)
  exact run_stop hA ω ht hr

end Run

/-! ## The rows -/

/-- The time of the program in the model. -/
theorem saLog_time_le (N : ℕ) {w : ScatterWorld} (hw : 1 ≤ w.n) :
    model_weak_multiplicity_coins.time (saLog N) w ≤ 2 * (phi w.n + 1) :=
  Nat.sInf_le (saLog_expTime N hw)

/-- The upper half of every row: the program meets the goal on all teams in `O(log log n)` expected
epochs, with no colour. -/
theorem saLog_meets (N C : ℕ) : MeetsOn model_weak_multiplicity_coins
    (Covers model_weak_multiplicity_coins .finite C (saLog N)) (.atMost fun _ => 0) .finite
    (.bigO fun w => Nat.log2 (Nat.log2 (model_weak_multiplicity_coins.size w))) (saLog N) := by
  refine ⟨⟨gathered 1, le_rfl, trivial⟩, fun _ _ => le_rfl, trivial, ⟨⟨2, fun w hw => ?_⟩,
    fun w hw => ⟨_, saLog_expTime N hw.1⟩⟩, fun w hw => saLog_solves N hw.1⟩
  exact saLog_time_le N hw.1

/-- **[Bramas2017RandomBit] Corollary 4.1, p. 19 (upper bound)**: one program scatters every team in
`O(log log n)` expected epochs. -/
theorem obligation_Bramas2017RandomBit_weak_multiplicity_0_at_model :
    Claims.scattering.obligation_Bramas2017RandomBit_weak_multiplicity_0
      model_weak_multiplicity_coins model_weak_multiplicity_coins_assumptions :=
  ⟨saLog 1, 0, saLog_meets 1 0⟩

/-- **No colours are needed.** -/
theorem obligation_optimal_colours_weak_multiplicity_at_model :
    Claims.scattering.obligation_optimal_colours_weak_multiplicity
      model_weak_multiplicity_coins model_weak_multiplicity_coins_assumptions := by
  obtain ⟨h1, h2, h3, -, h5⟩ := saLog_meets 1 0
  exact ⟨⟨saLog 1, 0, h1, h2, h3, trivial, h5⟩, fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

end

end MobilityMatters.Survey.Scattering.WeakMultiplicityCoins
