module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Specs.Search
public import MobilityMatters.Problems.Other
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
(Moved verbatim from `Survey/LinearSearch.lean` by hub task #4672; the namespace is unchanged.)

# Linear search (the cow-path problem) in Lean

This file formalises the survey's family **linear-search** (the cow-path problem) of
`Mobility Matters`, one model per variant, and proves what it can.

The model of the family follows the survey's model `search-in-geometric-domains` and the
papers it cites:

* a **robot** is a point that moves on the line (or on the rays) at speed at most 1, and
  detects the **target** only when it reaches it;
* the robot starts at the **origin**, the point `0` of the line;
* the target lies at an unknown distance `d ≥ 1` on an unknown side;
* the measure is the **competitive ratio**: the worst case, over the positions of the
  target, of the time until the target is found, divided by `d`.

A **strategy** is the rule that fixes where the robot walks, as a function of the target's
position; the strategy may not react to the target before it has been reached
(`MobilityMatters.Specs.Causal`).

## What is proved

* `obligation_BaezaYates1993Searching_line_0`: the **doubling strategy** -- turn at `2^i`
  on the right for even `i` and at `2^i` on the left for odd `i` -- finds every target at
  distance at least 1 within nine times that distance, and its competitive ratio is
  *exactly* 9 (`doublingStrategy_ratio`).  This is the survey's result for the variant
  "One robot on a line" [BaezaYates1993Searching], and it is the whole content of the
  doubling analysis of Section 2 below.
* `doubling_not_within`, `doubling_sup_reading`, `doubling_satisfies_sup_reading` and
  `doublingRatioAt_tends_to_nine`: the **competitive ratio of the doubling strategy comes
  arbitrarily close to `9`, and never reaches it**.  The ratio of the strategy in the
  instance of the target `x` is `doublingRatioAt x` -- the time at which the robot first
  reaches `x`, divided by the distance to it -- it is at most `9` in every instance
  (`doublingRatioAt_le_9`), and the target `2^(2n) + 1` has the ratio
  `9 - 10/(2^(2n) + 1)` (`doublingRatioAt_turning`), which comes arbitrarily close to `9`
  from below.  This is the sanity check of the **supremum** reading of a lower bound on a
  real measure: `RNeeds` asks, for every `ε > 0`, for an instance whose measure is at
  least `9 - ε`, and not for an instance whose measure is at least `9`, which a
  competitive ratio need not attain.
* `obligation_Czyzowicz2019FaultyLine_line_crash_0`: with four robots and one crash
  fault, two robots go to the right and two to the left, and a reliable robot always
  reports the target within time `|x|`; the competitive ratio is 1
  (`fourWay_ratio`), the survey's own remark that the ratio is 1 when `k ≥ 2f+2`.
* `honest_triple_line_byzantine` (no longer a survey row: hub task 278): three honest robots that follow
  the doubling strategy all reach the target within nine times its distance and all
  report it, so more than the one Byzantine robot can fake (`triple_ratio`).
* `randomSide_expectedRatio_le_9`: a randomized strategy -- one coin for the first side,
  then doubling -- has a finite *expected* competitive ratio, at most 9
  (`randomSide_expectedTime_le`, `randomSide_ratio_le`).
* `obligation_Bampas2019Speeds_two_speeds_0`: the **mimicry strategy** -- the slow robot
  follows the path of the fast robot at its own speed -- brings both robots of speeds 1
  and 2 to the target within nine times its distance (`mimicry_ratio`).

## What is not proved

The lower bound (no deterministic strategy beats 9) and the optimality claim are stated,
not proved; see the docstrings of `stmt_obligation_lb_BaezaYates1993Searching_line_0` and
`stmt_obligation_optimal_time_line`.  The variant on `m` rays is modelled faithfully but
its obligation is stated, not proved; so are the survey's *optimal* values for the
crash-faulty, Byzantine and two-speed variants (the obligations only ask for the
existence of a strategy, which is proved).  The survey's own value for the **randomized**
variant, `≈ 4.5911` [Kao1996Randomized], is now what the generated obligation asks for
(the expected competitive ratio is at most `4.5912`, the value of the survey rounded up at
the last digit), and it is not proved: it needs the SmartCow strategy of
[Kao1996Randomized], whose *first* turning point is itself random.  The weaker statement
that a randomized strategy with a finite expected competitive ratio exists is proved
(`randomSide_expectedRatio_le_9`); see
`stmt_obligation_Kao1996Randomized_line_randomized_0`.  The status table is
`verify/survey/linear-search.md`.
-/

set_option linter.unusedVariables false

namespace MobilityMatters.Survey.LinearSearch

open Classical
open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization


/-! ## 1. The doubling strategy on the line -/

/-! ### Powers of two -/

/-- For every natural number `n`, the real power `2 ^ n` is at least `n + 1`. There is no further hypothesis; the bound is sharp for `n = 0` and `n = 1`. -/
lemma two_pow_ge (n : ℕ) : (2:ℝ)^n ≥ (n : ℝ) + 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_succ]; nlinarith [ih]

/-- Monotonicity of powers of two: if `i ≤ j`, then `(2 : ℝ) ^ i ≤ (2 : ℝ) ^ j`. No positivity hypothesis is needed beyond the indices being natural numbers. -/
lemma two_pow_mono : ∀ (i j : ℕ), i ≤ j → (2:ℝ)^i ≤ (2:ℝ)^j := by
  intro i j
  induction j with
  | zero =>
      intro h
      have h0 : i = 0 := Nat.eq_zero_of_le_zero h
      subst h0
      simp
  | succ j ih =>
      intro h
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'
        exact le_rfl
      · have h2 := ih (Nat.le_of_lt_succ h')
        have hpos : (0:ℝ) ≤ (2:ℝ)^j := by positivity
        rw [pow_succ]; nlinarith

/-- Strict monotonicity of powers of two: if `i < j`, then `(2 : ℝ) ^ i < (2 : ℝ) ^ j`. -/
lemma two_pow_lt {i j : ℕ} (h : i < j) : (2:ℝ)^i < (2:ℝ)^j := by
  have h1 : (2:ℝ)^i ≤ (2:ℝ)^(j - 1) := two_pow_mono i (j - 1) (Nat.le_pred_of_lt h)
  have h2 : (2:ℝ)^(j - 1) < (2:ℝ)^(j - 1) * 2 := by
    have hpos : (0:ℝ) < (2:ℝ)^(j - 1) := by positivity
    nlinarith
  have h3 : (2:ℝ)^(j - 1) * 2 = (2:ℝ)^j := by
    calc (2:ℝ)^(j - 1) * 2 = (2:ℝ)^((j - 1) + 1) := by rw [pow_add]; norm_num
      _ = (2:ℝ)^j := by rw [show (j - 1) + 1 = j by omega]
  calc (2:ℝ)^i ≤ (2:ℝ)^(j - 1) := h1
    _ < (2:ℝ)^(j - 1) * 2 := h2
    _ = (2:ℝ)^j := h3

/-! ### Trips -/

/-- The turning distance of trip `i`: the distance from the origin reached on trip `i`, defined as `(2 : ℝ) ^ i`. -/
def turnDist (i : ℕ) : ℝ := (2:ℝ)^i

/-- The start time of trip `i`, defined as `2 * (turnDist i - 1)`. In particular `tripStart 0 = 0`; later trips start after the previous trip has gone out and back. -/
def tripStart (i : ℕ) : ℝ := 2 * (turnDist i - 1)

/-- The signed side of trip `i`: `1` when `i` is even (the right-hand trip) and `-1` otherwise (the left-hand trip), as used in the definition of `doublingPos`. -/
def tripSide (i : ℕ) : ℝ := if Even i then 1 else -1

/-- The next trip starts after the current trip's out-and-back walk: `tripStart (i + 1) = tripStart i + 2 * turnDist i`. -/
lemma tripStart_succ (i : ℕ) : tripStart (i+1) = tripStart i + 2 * turnDist i := by
  simp only [tripStart, turnDist]; rw [pow_succ]; ring

/-- Closed form for the start time of trip `i`: `tripStart i = (2 : ℝ) ^ (i + 1) - 2`. -/
lemma tripStart_eq (i : ℕ) : tripStart i = (2:ℝ)^(i+1) - 2 := by
  simp only [tripStart, turnDist]; rw [pow_succ]; ring

/-- Trip start times are monotone: if `i ≤ j`, then `tripStart i ≤ tripStart j`. -/
lemma tripStart_mono {i j : ℕ} (h : i ≤ j) : tripStart i ≤ tripStart j := by
  simp only [tripStart, turnDist]; have := two_pow_mono i j h; nlinarith

/-- Trip start times are strictly increasing: if `i < j`, then `tripStart i < tripStart j`. -/
lemma tripStart_lt {i j : ℕ} (h : i < j) : tripStart i < tripStart j := by
  simp only [tripStart, turnDist]; have := two_pow_lt h; nlinarith

/-- Every turning distance is positive: `0 < turnDist i` for all natural numbers `i`. -/
lemma turnDist_pos (i : ℕ) : (0:ℝ) < turnDist i := by
  simp only [turnDist]; positivity

/-- Every trip starts at a non-negative time: `0 ≤ tripStart i` for all natural numbers `i`. -/
lemma tripStart_nonneg (i : ℕ) : (0:ℝ) ≤ tripStart i := by
  simp only [tripStart, turnDist]
  have h : (1:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast Nat.one_le_two_pow (n := i)
  nlinarith

/-- An odd natural number is not even: from `Odd i` conclude `¬ Even i`. -/
lemma not_even_of_odd {i : ℕ} (h : Odd i) : ¬ Even i := by
  obtain ⟨a, ha⟩ := h
  rintro ⟨b, hb⟩
  omega

/-- On an even trip the side is `1`: if `Even i`, then `tripSide i = 1` (the right-hand trip). -/
lemma tripSide_even (i : ℕ) (h : Even i) : tripSide i = 1 := by simp [tripSide, h]

/-- On an odd trip the side is `-1`: if `Odd i`, then `tripSide i = -1` (the left-hand trip). -/
lemma tripSide_odd (i : ℕ) (h : Odd i) : tripSide i = -1 := by
  simp [tripSide, not_even_of_odd h]

/-- The side of a trip is a unit: `|tripSide i| = 1` for every `i`. Even trips have side `1` and odd trips have side `-1` (see `tripSide_even` and `tripSide_odd`), so the absolute value is always `1`. -/
lemma tripSide_abs (i : ℕ) : |tripSide i| = 1 := by
  rw [tripSide]; split <;> norm_num

/-! ### The trip index -/

/-- Some trip index dominates `t + 2`: for every time `t` there is an `i` with `(2 : ℝ) ^ (i + 2) > t + 2`. No hypothesis on `t` is needed; this unboundedness is what makes the least such index `tripIdx t` well defined. -/
theorem exists_tripIdx (t : ℝ) : ∃ i : ℕ, (2:ℝ)^(i+2) > t + 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t + 2)
  refine ⟨n, ?_⟩
  have h2 : (2:ℝ)^(n+2) = (2:ℝ)^n * 4 := by rw [pow_add]; norm_num
  have h3 := two_pow_ge n
  nlinarith

/-- The index of the trip in progress at time `t`: the least `i` with `(2 : ℝ) ^ (i + 2) > t + 2`, obtained by `Nat.find` from `exists_tripIdx`. For `t ≥ 0` this is the unique trip with `tripStart i ≤ t < tripStart (i + 1)` (see `tripIdx_spec`); it is defined for all `t` by the same least-index rule. -/
noncomputable def tripIdx (t : ℝ) : ℕ := Nat.find (exists_tripIdx t)

/-- The defining upper bound of `tripIdx t`: `(2 : ℝ) ^ (tripIdx t + 2) > t + 2`. This holds for every `t`, with no sign hypothesis, directly from `Nat.find_spec` applied to `exists_tripIdx`. -/
lemma tripIdx_upper (t : ℝ) : (2:ℝ)^(tripIdx t + 2) > t + 2 := Nat.find_spec (exists_tripIdx t)

/-- The lower bound for the trip index at a non-negative time: if `0 ≤ t`, then `(2 : ℝ) ^ (tripIdx t + 1) ≤ t + 2`. The hypothesis `ht` is used in the case `tripIdx t = 0`; in general it follows because `tripIdx t - 1`, when it exists, is not a witness of `exists_tripIdx t`. -/
lemma tripIdx_lower (t : ℝ) (ht : 0 ≤ t) : (2:ℝ)^(tripIdx t + 1) ≤ t + 2 := by
  have hmin : ∀ j : ℕ, j < tripIdx t → (2:ℝ)^(j+2) ≤ t + 2 := by
    intro j hj
    by_contra hcon
    have hgt : (2:ℝ)^(j+2) > t + 2 := by linarith
    exact absurd hgt (Nat.find_min (exists_tripIdx t) hj)
  by_cases hi : tripIdx t = 0
  · rw [hi]; norm_num; linarith
  · have hlt : tripIdx t - 1 < tripIdx t := by
      rw [← Nat.pred_eq_sub_one]
      exact Nat.pred_lt (by simpa using hi)
    have h := hmin (tripIdx t - 1) hlt
    have heq : (tripIdx t - 1) + 2 = tripIdx t + 1 := by omega
    rw [heq] at h
    exact h

/-- For a non-negative time `t`, `tripIdx t` is the trip in progress: `tripStart (tripIdx t) ≤ t < tripStart (tripIdx t + 1)`. This combines `tripIdx_lower` and `tripIdx_upper` through the closed form `tripStart_eq`. -/
lemma tripIdx_spec (t : ℝ) (ht : 0 ≤ t) :
    tripStart (tripIdx t) ≤ t ∧ t < tripStart (tripIdx t + 1) := by
  constructor
  · rw [tripStart_eq]; have := tripIdx_lower t ht; linarith
  · rw [tripStart_eq]; have := tripIdx_upper t; linarith

/-- Uniqueness of the trip in progress: if `0 ≤ t` and `i` also satisfies `tripStart i ≤ t < tripStart (i + 1)`, then `tripIdx t = i`. The hypothesis `ht` gives the specification of `tripIdx t` (`tripIdx_spec`), and monotonicity of `tripStart` (`tripStart_mono`) rules out any other index. -/
lemma tripIdx_eq (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (h1 : tripStart i ≤ t) (h2 : t < tripStart (i+1)) :
    tripIdx t = i := by
  have hspec := tripIdx_spec t ht
  rcases Nat.lt_trichotomy (tripIdx t) i with h | h | h
  · exfalso
    have h' : tripStart (tripIdx t + 1) ≤ tripStart i := tripStart_mono (by omega)
    linarith
  · exact h
  · exfalso
    have h' : tripStart (i+1) ≤ tripStart (tripIdx t) := tripStart_mono (by omega)
    linarith

/-- At time `0` the robot is on trip `0`: `tripIdx 0 = 0`. The index `0` already satisfies `(2 : ℝ) ^ (0 + 2) > 0 + 2`, so the least index is at most `0`. -/
lemma tripIdx_zero : tripIdx 0 = 0 := by
  have h : tripIdx 0 ≤ 0 :=
    Nat.find_min' (exists_tripIdx 0) (m := 0) (show (2:ℝ)^(0+2) > 0 + 2 from by norm_num)
  exact Nat.le_zero.mp h

/-! ### The position of the robot -/

/-- The position of the robot at time `t` under the doubling strategy. Let `i = tripIdx t` be the trip in progress; on that trip the robot walks out to `tripSide i * turnDist i` and back, so its position is `tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|)`, a tent of height `turnDist i` peaking at the turning time `tripStart i + turnDist i`. -/
noncomputable def doublingPos (t : ℝ) : ℝ :=
  let i := tripIdx t
  tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|)

/-- If `0 ≤ t` and `i` is the trip containing `t` (`tripStart i ≤ t < tripStart (i + 1)`), then `doublingPos t` is the tent formula for trip `i`: `tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|)`. The hypotheses identify `tripIdx t` with `i` via `tripIdx_eq`. -/
lemma doublingPos_eq (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (h1 : tripStart i ≤ t) (h2 : t < tripStart (i+1)) :
    doublingPos t = tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|) := by
  simp only [doublingPos, tripIdx_eq t ht i h1 h2]

/-- On the outward leg of trip `i`, the robot moves away from the origin at unit speed: if `0 ≤ t`, `tripStart i ≤ t`, and `t ≤ tripStart i + turnDist i` (the turning time), then `doublingPos t = tripSide i * (t - tripStart i)`. The sign `tripSide i` gives the direction of the trip. -/
lemma doublingPos_out (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (h1 : tripStart i ≤ t)
    (h2 : t ≤ tripStart i + turnDist i) :
    doublingPos t = tripSide i * (t - tripStart i) := by
  have hpos : (0:ℝ) < turnDist i := turnDist_pos i
  have h2' : t < tripStart (i+1) := by rw [tripStart_succ]; linarith
  rw [doublingPos_eq t ht i h1 h2']
  have habs : |t - (tripStart i + turnDist i)| = tripStart i + turnDist i - t := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]; ring

/-- On the return leg of trip `i`, the robot moves back toward the origin at unit speed: if `0 ≤ t`, `tripStart i + turnDist i ≤ t` (the turning time has passed), and `t < tripStart (i + 1)`, then `doublingPos t = tripSide i * (tripStart (i + 1) - t)`, reaching `0` at the end of the trip. -/
lemma doublingPos_back (t : ℝ) (ht : 0 ≤ t) (i : ℕ) (h1 : tripStart i + turnDist i ≤ t)
    (h2 : t < tripStart (i+1)) :
    doublingPos t = tripSide i * (tripStart (i+1) - t) := by
  have hpos : (0:ℝ) < turnDist i := turnDist_pos i
  rw [doublingPos_eq t ht i (by linarith) h2]
  have habs : |t - (tripStart i + turnDist i)| = t - (tripStart i + turnDist i) := by
    rw [abs_of_nonneg (by linarith)]
  rw [habs, tripStart_succ]; ring

/-- The robot starts at the origin: `doublingPos 0 = 0`. Time `0` lies on trip `0`, at distance `0` from its start `tripStart 0 = 0`. -/
lemma doublingPos_zero : doublingPos 0 = 0 := by
  have h1 : tripStart 0 ≤ 0 := by simp [tripStart, turnDist]
  have h2 : 0 < tripStart 1 := by simp [tripStart, turnDist]
  rw [doublingPos_eq 0 (by norm_num) 0 h1 h2]
  simp [tripSide, turnDist, tripStart]

/-- At the start of every trip the robot is back at the origin. -/
lemma doublingPos_at_tripStart (i : ℕ) : doublingPos (tripStart i) = 0 := by
  have h1 : tripStart i ≤ tripStart i := le_rfl
  have h2 : tripStart i < tripStart (i+1) := by
    rw [tripStart_succ]; have hpos : (0:ℝ) < turnDist i := turnDist_pos i; linarith
  rw [doublingPos_eq (tripStart i) (tripStart_nonneg i) i h1 h2]
  have habs : |tripStart i - (tripStart i + turnDist i)| = turnDist i := by
    have hpos : (0:ℝ) < turnDist i := turnDist_pos i
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]
  simp [tripSide, turnDist]

/-! ### The robot moves at unit speed -/

/-- Successor monotonicity of trip start times: if `i + 1 ≤ j`, then `tripStart (i + 1) ≤ tripStart j`. This is `tripStart_mono` applied to the given index inequality. -/
lemma tripStart_succ_le (i j : ℕ) (h : i + 1 ≤ j) : tripStart (i+1) ≤ tripStart j :=
  tripStart_mono h

/-- A trip starts no later than the successor of any later trip's index: if `i ≤ j`, then `tripStart i ≤ tripStart (j + 1)`. This follows from `tripStart_mono` and `i ≤ j + 1`. -/
lemma tripStart_le_succ (i j : ℕ) (h : i ≤ j) : tripStart i ≤ tripStart (j+1) :=
  tripStart_mono (h.trans (Nat.le_succ j))

/-- On the outward leg of trip `i` the robot is at distance `t - tripStart i` from the
origin. -/
lemma tent_out (i : ℕ) {t : ℝ} (h1 : tripStart i ≤ t) (h2 : t ≤ tripStart i + turnDist i) :
    tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|) = tripSide i * (t - tripStart i) := by
  have habs : |t - (tripStart i + turnDist i)| = tripStart i + turnDist i - t := by
    rw [abs_of_nonpos (by linarith)]; ring
  rw [habs]; ring

/-- On the return leg of trip `i` the robot is at distance `tripStart (i+1) - t` from the
origin. -/
lemma tent_back (i : ℕ) {t : ℝ} (h1 : tripStart i + turnDist i ≤ t) (h2 : t ≤ tripStart (i+1)) :
    tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|)
      = tripSide i * (tripStart (i+1) - t) := by
  have habs : |t - (tripStart i + turnDist i)| = t - (tripStart i + turnDist i) := by
    rw [abs_of_nonneg (by linarith)]
  rw [habs, tripStart_succ]; ring

/-- During trip `i` the robot is never further from the origin than the distance it has
walked since the start of the trip. -/
lemma tent_le_origin (i : ℕ) {t : ℝ} (h1 : tripStart i ≤ t) (h2 : t ≤ tripStart (i+1)) :
    |tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|)| ≤ t - tripStart i := by
  by_cases hleg : t ≤ tripStart i + turnDist i
  · rw [tent_out i h1 hleg, abs_mul, tripSide_abs i, one_mul]
    rw [abs_of_nonneg (by linarith)]
  · have hleg' : tripStart i + turnDist i ≤ t := le_of_not_ge hleg
    rw [tent_back i hleg' h2, abs_mul, tripSide_abs i, one_mul]
    rw [abs_of_nonneg (by linarith)]
    have h3 : tripStart (i+1) - t ≤ t - tripStart i := by
      rw [tripStart_succ]
      have hpos : (0:ℝ) < turnDist i := turnDist_pos i
      linarith
    exact h3

/-- During trip `i` the robot is never further from the origin than the time it still
needs to walk back to the origin. -/
lemma tent_le_return (i : ℕ) {t : ℝ} (h1 : tripStart i ≤ t) (h2 : t ≤ tripStart (i+1)) :
    |tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|)| ≤ tripStart (i+1) - t := by
  by_cases hleg : t ≤ tripStart i + turnDist i
  · rw [tent_out i h1 hleg, abs_mul, tripSide_abs i, one_mul]
    rw [abs_of_nonneg (by linarith)]
    have h3 : t - tripStart i ≤ tripStart (i+1) - t := by
      rw [tripStart_succ]
      have hpos : (0:ℝ) < turnDist i := turnDist_pos i
      linarith
    exact h3
  · have hleg' : tripStart i + turnDist i ≤ t := le_of_not_ge hleg
    rw [tent_back i hleg' h2, abs_mul, tripSide_abs i, one_mul]
    rw [abs_of_nonneg (by linarith)]

/-- The tent of a single trip is 1-Lipschitz. -/
lemma tent_lipschitz (i : ℕ) {s u : ℝ} (hsu : s ≤ u) :
    |tripSide i * (turnDist i - |u - (tripStart i + turnDist i)|) -
        tripSide i * (turnDist i - |s - (tripStart i + turnDist i)|)| ≤ u - s := by
  have hside : |tripSide i| = 1 := tripSide_abs i
  have h1 : |u - (tripStart i + turnDist i)| - |s - (tripStart i + turnDist i)| ≤ |u - s| := by
    convert abs_sub_abs_le_abs_sub (u - (tripStart i + turnDist i)) (s - (tripStart i + turnDist i))
      using 1 ; ring_nf
  have h2 : |s - (tripStart i + turnDist i)| - |u - (tripStart i + turnDist i)| ≤ |s - u| := by
    convert abs_sub_abs_le_abs_sub (s - (tripStart i + turnDist i)) (u - (tripStart i + turnDist i))
      using 1 ; ring_nf
  have h2' : |s - u| = |u - s| := abs_sub_comm _ _
  have h3 : |(|s - (tripStart i + turnDist i)| - |u - (tripStart i + turnDist i)|)| ≤ |u - s| := by
    rw [abs_le]
    constructor
    · linarith [h2, h2']
    · linarith [h1]
  have hdiff : tripSide i * (turnDist i - |u - (tripStart i + turnDist i)|) -
      tripSide i * (turnDist i - |s - (tripStart i + turnDist i)|)
      = tripSide i * (|s - (tripStart i + turnDist i)| - |u - (tripStart i + turnDist i)|) := by
    ring
  rw [hdiff, abs_mul, hside, one_mul]
  calc |(|s - (tripStart i + turnDist i)| - |u - (tripStart i + turnDist i)|)| ≤ |u - s| := h3
    _ ≤ u - s := by rw [abs_of_nonneg (by linarith)]

/-- The tent of trip `i` vanishes at the end of the trip. -/
lemma tent_at_tripStart (i : ℕ) :
    tripSide i * (turnDist i - |tripStart (i+1) - (tripStart i + turnDist i)|) = 0 := by
  rw [tripStart_succ]
  have hpos : (0:ℝ) < turnDist i := turnDist_pos i
  have habs : |tripStart i + 2 * turnDist i - (tripStart i + turnDist i)| = turnDist i := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [habs]; ring

/-- On trip `i` the robot follows the tent of that trip. -/
lemma doublingPos_onTrip (i : ℕ) {t : ℝ} (h1 : tripStart i ≤ t) (h2 : t ≤ tripStart (i+1)) :
    doublingPos t = tripSide i * (turnDist i - |t - (tripStart i + turnDist i)|) := by
  rcases lt_or_eq_of_le h2 with hlt | heq
  · exact doublingPos_eq t (by have := tripStart_nonneg i; linarith) i h1 hlt
  · subst heq
    rw [doublingPos_at_tripStart, tent_at_tripStart]

/-- The doubling strategy moves at speed at most 1. -/
lemma doublingPos_lipschitz {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |doublingPos t - doublingPos s| ≤ t - s := by
  have his := tripIdx_spec s hs
  have hit := tripIdx_spec t (le_trans hs hst)
  rcases Nat.lt_trichotomy (tripIdx s) (tripIdx t) with hlt | heq | hgt
  · -- different trips: the robot is back at the origin in between
    have hA : |doublingPos s| ≤ tripStart (tripIdx s + 1) - s := by
      rw [doublingPos_onTrip (tripIdx s) his.1 (by linarith [his.2])]
      exact tent_le_return (tripIdx s) his.1 (by linarith [his.2])
    have hB : |doublingPos t| ≤ t - tripStart (tripIdx t) := by
      rw [doublingPos_onTrip (tripIdx t) hit.1 (by linarith [hit.2])]
      exact tent_le_origin (tripIdx t) hit.1 (by linarith [hit.2])
    have htri : |doublingPos t - doublingPos s| ≤ |doublingPos t| + |doublingPos s| := by
      simpa using abs_sub_le (doublingPos t) 0 (doublingPos s)
    calc |doublingPos t - doublingPos s| ≤ |doublingPos t| + |doublingPos s| := htri
      _ ≤ (t - tripStart (tripIdx t)) + (tripStart (tripIdx s + 1) - s) := by
        have := add_le_add hB hA
        linarith
      _ ≤ t - s := by
        have h3 := tripStart_succ_le (tripIdx s) (tripIdx t) (by omega)
        linarith
  · -- the same trip
    have hs' : doublingPos s
        = tripSide (tripIdx s) * (turnDist (tripIdx s) - |s - (tripStart (tripIdx s) + turnDist (tripIdx s))|) :=
      doublingPos_onTrip (tripIdx s) his.1 (by linarith [his.2])
    have ht' : doublingPos t
        = tripSide (tripIdx t) * (turnDist (tripIdx t) - |t - (tripStart (tripIdx t) + turnDist (tripIdx t))|) :=
      doublingPos_onTrip (tripIdx t) hit.1 (by linarith [hit.2])
    rw [heq] at hs'
    rw [hs', ht']
    exact tent_lipschitz (tripIdx t) hst
  · exfalso
    have h3 := tripStart_mono (Nat.succ_le_of_lt hgt)
    linarith [his.1, hit.2]

/-- The doubling strategy is a legal trajectory: it starts at the origin and moves at
speed at most 1. -/
lemma doublingPos_speed : SpeedBounded 1 doublingPos :=
  fun s t hs hst => by
    rw [Real.dist_eq, abs_sub_comm]
    simpa using (doublingPos_lipschitz hs hst)

/-! ### The trip in which the robot reaches a distance -/

/-- The successor of an odd natural number is even: if `n` is odd, say `n = 2 * r + 1`, then `n + 1 = 2 * (r + 1)`. The hypothesis `h` is the only input; no size condition on `n` is needed. -/
lemma even_succ_of_odd {n : ℕ} (h : Odd n) : Even (n+1) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r+1, ?_⟩
  omega

/-- Every turning distance is non-negative: `0 ≤ turnDist i` for all `i`, since `turnDist i` is the power `(2 : ℝ) ^ i`. This is the non-strict form of `turnDist_pos`; no hypothesis on `i` is needed. -/
lemma turnDist_nonneg (i : ℕ) : (0:ℝ) ≤ turnDist i := by
  simp only [turnDist]; positivity

/-- For every real distance `d`, however large or negative, some even trip reaches at least that distance: there is an even index `i` with `turnDist i ≥ d`. Even trips are the right-hand trips (`tripSide i = 1`). The proof takes a natural number above `max d 1`, uses `(2 : ℝ) ^ n ≥ n + 1` (`two_pow_ge`), and if that `n` is odd bumps to `n + 1`, whose turning distance is at least as large by monotonicity of powers of two. -/
theorem exists_evenTrip (d : ℝ) : ∃ i : ℕ, Even i ∧ turnDist i ≥ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max d 1)
  have h2 : (n : ℝ) + 1 ≤ (2:ℝ)^n := two_pow_ge n
  have h3 : d < (n : ℝ) + 1 := by linarith [hn, le_max_left d 1]
  by_cases he : Even n
  · refine ⟨n, he, ?_⟩
    simp only [turnDist]
    linarith
  · have hodd : Odd n := Nat.not_even_iff_odd.mp he
    refine ⟨n+1, even_succ_of_odd hodd, ?_⟩
    simp only [turnDist]
    have h4 : (2:ℝ)^n ≤ (2:ℝ)^(n+1) := two_pow_mono n (n+1) (by omega)
    linarith

/-- For every real distance `d`, however large or negative, some odd trip reaches at least that distance: there is an odd index `i` with `turnDist i ≥ d`. Odd trips are the left-hand trips (`tripSide i = -1`). As in `exists_evenTrip`, a natural number above `max d 1` is used via `two_pow_ge`, bumping to `n + 1` when `n` is even. -/
theorem exists_oddTrip (d : ℝ) : ∃ i : ℕ, Odd i ∧ turnDist i ≥ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max d 1)
  have h2 : (n : ℝ) + 1 ≤ (2:ℝ)^n := two_pow_ge n
  have h3 : d < (n : ℝ) + 1 := by linarith [hn, le_max_left d 1]
  by_cases ho : Odd n
  · refine ⟨n, ho, ?_⟩
    simp only [turnDist]
    linarith
  · have heven : Even n := by
      rw [Nat.even_iff]
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact h0
      · exact absurd h1 (fun h1 => ho (Nat.odd_iff.mpr h1))
    refine ⟨n+1, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := heven
      refine ⟨r, ?_⟩
      omega
    · simp only [turnDist]
      have h4 : (2:ℝ)^n ≤ (2:ℝ)^(n+1) := two_pow_mono n (n+1) (by omega)
      linarith

/-- The index of the first even trip reaching distance `d`: the least `i` such that `Even i` and `turnDist i ≥ d`, obtained by `Nat.find` from `exists_evenTrip`. It is noncomputable because `Nat.find` uses classical choice. Its defining properties are `evenTripIdx_spec` (it is even and reaches `d`) and `evenTripIdx_min` (no smaller even index reaches `d`). -/
noncomputable def evenTripIdx (d : ℝ) : ℕ := Nat.find (exists_evenTrip d)

/-- The index of the first odd trip reaching distance `d`: the least `i` such that `Odd i` and `turnDist i ≥ d`, obtained by `Nat.find` from `exists_oddTrip`. It is noncomputable because `Nat.find` uses classical choice. Its defining properties are `oddTripIdx_spec` (it is odd and reaches `d`) and `oddTripIdx_min` (no smaller odd index reaches `d`). -/
noncomputable def oddTripIdx (d : ℝ) : ℕ := Nat.find (exists_oddTrip d)

/-- The defining specification of `evenTripIdx d`: it is an even index and its turning distance reaches `d` (`turnDist (evenTripIdx d) ≥ d`). This is `Nat.find_spec` applied to `exists_evenTrip d`; no hypothesis on `d` is needed. -/
lemma evenTripIdx_spec (d : ℝ) : Even (evenTripIdx d) ∧ turnDist (evenTripIdx d) ≥ d :=
  Nat.find_spec (exists_evenTrip d)

/-- The defining specification of `oddTripIdx d`: it is an odd index and its turning distance reaches `d` (`turnDist (oddTripIdx d) ≥ d`). This is `Nat.find_spec` applied to `exists_oddTrip d`; no hypothesis on `d` is needed. -/
lemma oddTripIdx_spec (d : ℝ) : Odd (oddTripIdx d) ∧ turnDist (oddTripIdx d) ≥ d :=
  Nat.find_spec (exists_oddTrip d)

/-- Minimality of `evenTripIdx d`: if `j` is even and its turning distance reaches `d` (`turnDist j ≥ d`), then `evenTripIdx d ≤ j`. In other words `evenTripIdx d` is the first even index reaching `d`. This is `Nat.find_min'` applied to `exists_evenTrip d`. -/
lemma evenTripIdx_min (d : ℝ) {j : ℕ} (hj : Even j) (hjd : turnDist j ≥ d) :
    evenTripIdx d ≤ j :=
  Nat.find_min' (exists_evenTrip d) (m := j) ⟨hj, hjd⟩

/-- Minimality of `oddTripIdx d`: if `j` is odd and its turning distance reaches `d` (`turnDist j ≥ d`), then `oddTripIdx d ≤ j`. In other words `oddTripIdx d` is the first odd index reaching `d`. This is `Nat.find_min'` applied to `exists_oddTrip d`. -/
lemma oddTripIdx_min (d : ℝ) {j : ℕ} (hj : Odd j) (hjd : turnDist j ≥ d) :
    oddTripIdx d ≤ j :=
  Nat.find_min' (exists_oddTrip d) (m := j) ⟨hj, hjd⟩

/-- If the robot reaches distance `d` on trip `i`, and no earlier trip on the same side
reached `d`, then it reaches it within time `9 d`. -/
lemma tripStart_add_le_9d {i : ℕ} {d : ℝ} (hd : (1:ℝ) ≤ d) (hi : 2 ≤ i)
    (hprev : turnDist (i-2) < d) : tripStart i + d ≤ 9 * d := by
  have hmul : (2:ℝ)^i = (2:ℝ)^(i-2) * 4 := by
    have h1 : (2:ℝ)^i = (2:ℝ)^(i-2) * (2:ℝ)^2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    norm_num
  have h2 : (2:ℝ)^(i-2) < d := by simpa [turnDist] using hprev
  have h3 : (2:ℝ)^(i+1) = 8 * (2:ℝ)^(i-2) := by
    have h1 : (2:ℝ)^(i+1) = (2:ℝ)^(i-2) * (2:ℝ)^3 := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1]
    ring
  rw [tripStart_eq, h3]
  nlinarith

/-- The robot reaches the position `d > 0` within time `9 d`. -/
lemma doubling_reaches_right (d : ℝ) (hd : 1 ≤ d) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 * d ∧ doublingPos t = d := by
  have hspec := evenTripIdx_spec d
  have hlarge : turnDist (evenTripIdx d) ≥ d := hspec.2
  have htime : tripStart (evenTripIdx d) + d ≤ 9 * d := by
    by_cases hzero : evenTripIdx d = 0
    · rw [hzero] at hlarge
      have hd1 : d = 1 := by
        have : turnDist 0 = 1 := by simp [turnDist]
        linarith
      subst hd1
      rw [hzero]
      simp [tripStart, turnDist]
    · have hge : 2 ≤ evenTripIdx d := by
        obtain ⟨r, hr⟩ := hspec.1
        omega
      have hprev : turnDist (evenTripIdx d - 2) < d := by
        by_contra hcon
        have hge : turnDist (evenTripIdx d - 2) ≥ d := le_of_not_gt hcon
        have heven : Even (evenTripIdx d - 2) := by
          obtain ⟨r, hr⟩ := hspec.1
          refine ⟨r-1, ?_⟩
          omega
        have h2 := evenTripIdx_min d heven hge
        omega
      exact tripStart_add_le_9d hd hge hprev
  refine ⟨tripStart (evenTripIdx d) + d, ?_, htime, ?_⟩
  · have h0 := tripStart_nonneg (evenTripIdx d)
    linarith
  · have h1 : tripStart (evenTripIdx d) ≤ tripStart (evenTripIdx d) + d := by linarith
    have h2 : tripStart (evenTripIdx d) + d ≤ tripStart (evenTripIdx d) + turnDist (evenTripIdx d) := by
      linarith
    rw [doublingPos_out _ (by have h0 := tripStart_nonneg (evenTripIdx d); linarith)
      (evenTripIdx d) h1 h2, tripSide_even (evenTripIdx d) hspec.1]
    ring

/-- The robot reaches the position `-d < 0` within time `9 d`. -/
lemma doubling_reaches_left (d : ℝ) (hd : 1 ≤ d) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 * d ∧ doublingPos t = -d := by
  have hspec := oddTripIdx_spec d
  have hlarge : turnDist (oddTripIdx d) ≥ d := hspec.2
  have htime : tripStart (oddTripIdx d) + d ≤ 9 * d := by
    by_cases hone : oddTripIdx d = 1
    · rw [hone] at hlarge
      have h1 : d ≤ 2 := by
        have : turnDist 1 = 2 := by simp [turnDist]
        linarith
      have h2 : tripStart 1 + d ≤ 9 * d := by
        have h3 : tripStart 1 = 2 := by rw [tripStart_eq]; norm_num
        linarith
      rw [hone]
      exact h2
    · have hge : 3 ≤ oddTripIdx d := by
        obtain ⟨r, hr⟩ := hspec.1
        omega
      have hprev : turnDist (oddTripIdx d - 2) < d := by
        by_contra hcon
        have hge : turnDist (oddTripIdx d - 2) ≥ d := le_of_not_gt hcon
        have hodd : Odd (oddTripIdx d - 2) := by
          obtain ⟨r, hr⟩ := hspec.1
          refine ⟨r-1, ?_⟩
          omega
        have h2 := oddTripIdx_min d hodd hge
        omega
      exact tripStart_add_le_9d hd (by omega) hprev
  refine ⟨tripStart (oddTripIdx d) + d, ?_, htime, ?_⟩
  · have h0 := tripStart_nonneg (oddTripIdx d)
    linarith
  · have h1 : tripStart (oddTripIdx d) ≤ tripStart (oddTripIdx d) + d := by linarith
    have h2 : tripStart (oddTripIdx d) + d ≤ tripStart (oddTripIdx d) + turnDist (oddTripIdx d) := by
      linarith
    rw [doublingPos_out _ (by have h0 := tripStart_nonneg (oddTripIdx d); linarith)
      (oddTripIdx d) h1 h2, tripSide_odd (oddTripIdx d) hspec.1]
    ring

/-- **The doubling strategy finds every target at distance at least 1 within time
`9 d`.**  This is the competitive ratio 9 of Baeza-Yates, Culberson and Rawlins
[BaezaYates1993Searching]: the robot walks out to `2^i` on the right for even `i` and to
`2^i` on the left for odd `i`, and never walks more than nine times the distance to the
target. -/
lemma doubling_reaches (x : ℝ) (hx : 1 ≤ |x|) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧ doublingPos t = x := by
  by_cases hneg : x < 0
  · have hxn : |x| = -x := abs_of_nonpos (le_of_lt hneg)
    obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches_left (-x) (by rw [hxn] at hx; exact hx)
    refine ⟨t, ht0, ?_, ?_⟩
    · rw [hxn]; exact ht1
    · simpa using ht2
  · have hxn : |x| = x := abs_of_nonneg (le_of_not_gt hneg)
    obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches_right x (by rw [hxn] at hx; exact hx)
    refine ⟨t, ht0, ?_, ht2⟩
    · rw [hxn]; exact ht1
/-! ### The first time the robot reaches a target -/

/-- On trip `j` the robot is on its side, and no further from the origin than the turning
point of that trip. -/
lemma doublingPos_side (j : ℕ) {t : ℝ} (h1 : tripStart j ≤ t) (h2 : t ≤ tripStart (j+1)) :
    0 ≤ tripSide j * doublingPos t ∧ tripSide j * doublingPos t ≤ turnDist j := by
  have habs : |t - (tripStart j + turnDist j)| ≤ turnDist j := by
    have h3 : tripStart (j+1) = tripStart j + 2 * turnDist j := tripStart_succ j
    rw [abs_le]
    constructor <;> linarith
  have hsq : tripSide j * tripSide j = 1 := by rw [tripSide]; split <;> norm_num
  have hshape : doublingPos t = tripSide j * (turnDist j - |t - (tripStart j + turnDist j)|) :=
    doublingPos_onTrip j h1 h2
  have habs0 : (0:ℝ) ≤ |t - (tripStart j + turnDist j)| := abs_nonneg _
  rw [hshape, ← mul_assoc, hsq, one_mul]
  constructor <;> linarith

/-- **The robot reaches the position `x` on the right for the first time at time
`tripStart i + x`**, where `i` is the first trip on the right that turns beyond `x`. -/
lemma doubling_not_reached_right (x : ℝ) (hx : 1 ≤ x) {t : ℝ} (ht : 0 ≤ t)
    (htx : t < tripStart (evenTripIdx x) + x) : doublingPos t ≠ x := by
  have hspec := evenTripIdx_spec x
  have hj := tripIdx_spec t ht
  rcases Nat.lt_trichotomy (tripIdx t) (evenTripIdx x) with hlt | heq | hgt
  · -- an earlier trip: it does not go beyond the turning point of that trip
    have hside := doublingPos_side (tripIdx t) hj.1 (le_of_lt hj.2)
    by_cases hodd : Odd (tripIdx t)
    · have hodd' : tripSide (tripIdx t) = -1 := tripSide_odd _ hodd
      rw [hodd'] at hside
      have : doublingPos t ≤ 0 := by linarith [hside.1]
      linarith
    · have heven : Even (tripIdx t) := by
        rcases Nat.mod_two_eq_zero_or_one (tripIdx t) with h0 | h1
        · exact Nat.even_iff.mpr h0
        · exact absurd h1 (fun h1 => hodd (Nat.odd_iff.mpr h1))
      have hsmall : turnDist (tripIdx t) < x := by
        by_contra hcon
        have hge : turnDist (tripIdx t) ≥ x := le_of_not_gt hcon
        have hmin := evenTripIdx_min x heven hge
        omega
      have heven' : tripSide (tripIdx t) = 1 := tripSide_even _ heven
      rw [heven'] at hside
      have : doublingPos t ≤ turnDist (tripIdx t) := by linarith [hside.2]
      linarith
  · -- the same trip: the robot is still on its way out
    have hbig : turnDist (evenTripIdx x) ≥ x := hspec.2
    have hleg : t ≤ tripStart (evenTripIdx x) + turnDist (evenTripIdx x) := by linarith
    have h1 : tripStart (evenTripIdx x) ≤ t := by
      have hthis := hj.1
      rw [heq] at hthis
      exact hthis
    have h2 : t < tripStart (evenTripIdx x + 1) := by
      rw [tripStart_succ]
      have hpos : (0:ℝ) < turnDist (evenTripIdx x) := turnDist_pos _
      linarith
    rw [doublingPos_out t ht (evenTripIdx x) h1 hleg, tripSide_even (evenTripIdx x) hspec.1]
    intro hcon
    linarith
  · -- a later trip: the robot has already passed `x`
    have h3 := tripStart_mono (Nat.succ_le_of_lt hgt)
    have hbig : turnDist (evenTripIdx x) ≥ x := hspec.2
    have hpos : (0:ℝ) < turnDist (evenTripIdx x) := turnDist_pos _
    have h4 : tripStart (evenTripIdx x + 1) > tripStart (evenTripIdx x) + x := by
      rw [tripStart_succ]
      linarith
    have h5 : tripStart (evenTripIdx x + 1) ≤ t := by
      have := hj.1
      linarith [this]
    linarith

/-- **The doubling strategy does not achieve competitive ratio 8.**  The target at distance
`4.1` on the right is found only at time `30 + 4.1 = 34.1`, which is more than
`8 · 4.1 = 32.8`: the target lies just beyond the turning point `4` of trip 2, and the robot
only reaches it on trip 4. -/
lemma doubling_not_within_8 :
    ∃ x : ℝ, 1 ≤ |x| ∧ ∀ t, 0 ≤ t → t ≤ 8 * |x| → doublingPos t ≠ x := by
  refine ⟨41 / 10, by norm_num, ?_⟩
  have hspec := evenTripIdx_spec (41 / 10)
  have hbig : turnDist (evenTripIdx (41 / 10)) ≥ 41 / 10 := hspec.2
  have hge : 4 ≤ evenTripIdx (41 / 10) := by
    have h0 : turnDist 0 = 1 := by simp [turnDist]
    have h2 : turnDist 2 = 4 := by simp [turnDist]; norm_num
    have hne0 : evenTripIdx (41 / 10) ≠ 0 := by
      intro h
      rw [h, h0] at hbig
      norm_num at hbig
    have hne2 : evenTripIdx (41 / 10) ≠ 2 := by
      intro h
      rw [h, h2] at hbig
      norm_num at hbig
    obtain ⟨r, hr⟩ := hspec.1
    omega
  have hstart : tripStart 4 = 30 := by rw [tripStart_eq]; norm_num
  have htime : tripStart (evenTripIdx (41 / 10)) + 41 / 10 > 8 * (41 / 10) := by
    have h3 := tripStart_mono hge
    rw [hstart] at h3
    linarith
  intro t ht h8
  have ht' : t < tripStart (evenTripIdx (41 / 10)) + 41 / 10 := by linarith
  exact doubling_not_reached_right (41 / 10) (by norm_num) ht ht'

/-! ### The ratio comes arbitrarily close to 9 -/

/-- **The time at which the doubling strategy first reaches the target `x`** (on the right,
`x ≥ 1`): the moment it reaches `x` on the first trip that turns beyond `x`, which is the
trip `evenTripIdx x`, at the time `tripStart (evenTripIdx x) + x`.  The robot is at `x`
at that time (`doubling_reaches_right`) and at no earlier time
(`doubling_not_reached_right`), so this is the *first* time. -/
lemma doubling_firstTime_right (x : ℝ) (hx : 1 ≤ x) {t : ℝ} (ht : 0 ≤ t)
    (heq : doublingPos t = x) : tripStart (evenTripIdx x) + x ≤ t := by
  by_contra hcon
  have hlt : t < tripStart (evenTripIdx x) + x := by linarith
  exact absurd heq (doubling_not_reached_right x hx ht hlt)

/-- **The first trip on the right that turns beyond the target `2^(2n) + 1`** is the trip
`2n + 2`: the trip `2n` turned at `2^(2n)`, just short of the target, and the trip
`2n + 2` turns at `2^(2n+2)`, beyond it. -/
lemma evenTripIdx_turning (n : ℕ) :
    evenTripIdx ((2:ℝ)^(2*n) + 1) = 2*n + 2 := by
  have h1 : (2:ℝ)^(2*n) < (2:ℝ)^(2*n) + 1 := by linarith
  have hp : (1:ℝ) ≤ (2:ℝ)^(2*n) := by exact_mod_cast Nat.one_le_two_pow (n := 2*n)
  have h2 : (2:ℝ)^(2*n) + 1 ≤ (2:ℝ)^(2*n + 2) := by
    have h3 : (2:ℝ)^(2*n + 2) = 4 * (2:ℝ)^(2*n) := by rw [pow_add]; ring
    linarith
  -- the trip `2n + 2` is even, and turns beyond the target
  have hle : evenTripIdx ((2:ℝ)^(2*n) + 1) ≤ 2*n + 2 := by
    refine evenTripIdx_min _ ?_ ?_
    · exact ⟨n + 1, by omega⟩
    · simp only [turnDist]; exact h2
  -- no earlier even trip turns beyond the target
  have hge : 2*n + 2 ≤ evenTripIdx ((2:ℝ)^(2*n) + 1) := by
    by_contra hcon
    have hlt : evenTripIdx ((2:ℝ)^(2*n) + 1) < 2*n + 2 := by omega
    have hev : Even (evenTripIdx ((2:ℝ)^(2*n) + 1)) := (evenTripIdx_spec _).1
    obtain ⟨k, hk⟩ := hev
    rw [hk] at hlt
    have hk2 : k + k ≤ 2 * n := by omega
    have hmono : (2:ℝ)^(k + k) ≤ (2:ℝ)^(2*n) := two_pow_mono (k + k) (2*n) (by omega)
    have hspec := evenTripIdx_spec ((2:ℝ)^(2*n) + 1)
    simp only [turnDist] at hspec
    rw [hk] at hspec
    linarith
  exact le_antisymm hle hge

/-- **The doubling strategy does not achieve the competitive ratio `9 - ε`, for any
`ε > 0`.**  For every `ε > 0` there is a target `x` at distance at least 1 that the robot
reaches only after the time `(9 - ε) · |x|`.

This is the **supremum** of the doubling strategy's competitive ratio: the ratio of the
strategy in the instance of the target `x` is the time at which the robot first reaches
`x` divided by the distance to it (`doubling_firstTime_right`, `doublingRatioAt`), it is at
most `9` in every instance (`doubling_reaches`, `doublingRatioAt_le_9`), and it comes
arbitrarily close to `9` here, without ever reaching it -- the target `2^(2n) + 1` is found
at the time `9 · (2^(2n) + 1) - 10`, so its ratio is `9 - 10/(2^(2n) + 1)`, which tends to
`9` from below (`doublingRatioAt_turning`).  This is why the Framework reads a lower bound
on a real measure as a **supremum** (`RNeeds`: for every `ε > 0` an instance whose measure
is at least `r - ε`) and not as an instance whose measure is at least `r`. -/
lemma doubling_not_within (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 1 ≤ |x| ∧ ∀ t, 0 ≤ t → t ≤ (9 - ε) * |x| → doublingPos t ≠ x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10 / ε)
  have hpow : (n : ℝ) + 1 ≤ (2:ℝ)^(2*n) := by
    have h1 : (2:ℝ)^n ≤ (2:ℝ)^(2*n) := two_pow_mono n (2*n) (by omega)
    have h2 : (n:ℝ) + 1 ≤ (2:ℝ)^n := by exact_mod_cast two_pow_ge n
    linarith
  have hbig : 10 / ε < (2:ℝ)^(2*n) := by linarith
  have hidx : evenTripIdx ((2:ℝ)^(2*n) + 1) = 2*n + 2 := evenTripIdx_turning n
  -- the robot reaches the target at the time `9 · (2^(2n) + 1) - 10`
  have hT : tripStart (2*n + 2) + ((2:ℝ)^(2*n) + 1) = 9 * ((2:ℝ)^(2*n) + 1) - 10 := by
    rw [tripStart_eq]
    have h3 : (2:ℝ)^(2*n + 3) = 8 * (2:ℝ)^(2*n) := by rw [pow_add]; ring
    rw [h3]
    ring
  refine ⟨(2:ℝ)^(2*n) + 1, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · intro t ht hratio
    have hεx : ε * ((2:ℝ)^(2*n) + 1) > 10 := by
      have hx : (10:ℝ) / ε < (2:ℝ)^(2*n) + 1 := by linarith
      have hmul : 10 < ((2:ℝ)^(2*n) + 1) * ε := (div_lt_iff₀ hε).mp hx
      linarith
    have hlt : t < tripStart (2*n + 2) + ((2:ℝ)^(2*n) + 1) := by
      rw [abs_of_nonneg (by positivity)] at hratio
      rw [hT]
      linarith
    have hlt' : t < tripStart (evenTripIdx ((2:ℝ)^(2*n) + 1)) + ((2:ℝ)^(2*n) + 1) := by
      rw [hidx]
      exact hlt
    exact doubling_not_reached_right ((2:ℝ)^(2*n) + 1) (by linarith) ht hlt'

/-- **The doubling strategy's competitive ratio comes arbitrarily close to `9`.**  This is
the sanity check of the **supremum** reading of a lower bound on a real measure: the
doubling strategy satisfies it for `r = 9`, because its ratio in the instance of the
target `x` is greater than `9 - ε` for every `ε > 0` and some `x`
(`doubling_not_within`), and never reaches `9`. -/
theorem doubling_sup_reading :
    ∀ ε > 0, ∃ x : ℝ, 1 ≤ |x| ∧ ∀ t, 0 ≤ t → t ≤ (9 - ε) * |x| → doublingPos t ≠ x :=
  doubling_not_within

/-! ### The competitive ratio of the doubling strategy, instance by instance -/

/-- The **competitive ratio of the doubling strategy in the instance of the target `x`**
(on the right, `x ≥ 1`): the time at which the robot first reaches `x`, divided by the
distance to it.  The first time is `tripStart (evenTripIdx x) + x` -- the moment the robot
reaches `x` on the first trip that turns beyond `x` (`doubling_firstTime_right`,
`doubling_reaches_right`) -- and the ratio is the survey's own
`MobilityMatters.Search.competitiveRatio`. -/
noncomputable def doublingRatioAt (x : ℝ) : ℝ :=
  competitiveRatio (tripStart (evenTripIdx x) + x) x

/-- **The ratio of the doubling strategy in the instance of the target `x` is at most
`9`**: the robot reaches the target within nine times its distance (`doubling_reaches`). -/
lemma doublingRatioAt_le_9 (x : ℝ) (hx : 1 ≤ x) : doublingRatioAt x ≤ 9 := by
  obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches_right x hx
  have hfirst : tripStart (evenTripIdx x) + x ≤ t := doubling_firstTime_right x hx ht0 ht2
  have hxpos : 0 < x := by linarith
  rw [doublingRatioAt, competitiveRatio]
  exact (div_le_iff₀ hxpos).2 (by linarith)

/-- **The ratio of the doubling strategy in the instance of the target `2^(2n) + 1` is
`9 - 10/(2^(2n) + 1)`**: the target lies just beyond the turning point `2^(2n)` of the
trip `2n`, so the robot finds it only on the trip `2n + 2`, at the time
`9 · (2^(2n) + 1) - 10`.  The ratio is therefore always *below* `9`, and it comes
arbitrarily close to it as `n` grows. -/
lemma doublingRatioAt_turning (n : ℕ) :
    doublingRatioAt ((2:ℝ)^(2*n) + 1) = 9 - 10 / ((2:ℝ)^(2*n) + 1) := by
  rw [doublingRatioAt, competitiveRatio, evenTripIdx_turning]
  have hT : tripStart (2*n + 2) + ((2:ℝ)^(2*n) + 1) = 9 * ((2:ℝ)^(2*n) + 1) - 10 := by
    rw [tripStart_eq]
    have h3 : (2:ℝ)^(2*n + 3) = 8 * (2:ℝ)^(2*n) := by rw [pow_add]; ring
    rw [h3]
    ring
  rw [hT]
  have hxpos : 0 < (2:ℝ)^(2*n) + 1 := by positivity
  field_simp

/-- **The competitive ratio of the doubling strategy comes arbitrarily close to `9`.**  For
every `ε > 0` there is a target `x` at distance at least 1 whose ratio is greater than
`9 - ε`; the ratio is at most `9` in every instance (`doublingRatioAt_le_9`), so the
**supremum** of the ratio over the instances is exactly `9`, and it is never attained
(`doublingRatioAt_turning`).  This is what the sup reading of a lower bound on a real
measure says. -/
lemma doublingRatioAt_tends_to_nine (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℝ, 1 ≤ x ∧ 9 - ε < doublingRatioAt x := by
  obtain ⟨n, hn⟩ := exists_nat_gt (10 / ε)
  have hpow : (n : ℝ) + 1 ≤ (2:ℝ)^(2*n) := by
    have h1 : (2:ℝ)^n ≤ (2:ℝ)^(2*n) := two_pow_mono n (2*n) (by omega)
    have h2 : (n:ℝ) + 1 ≤ (2:ℝ)^n := by exact_mod_cast two_pow_ge n
    linarith
  have hbig : 10 / ε < (2:ℝ)^(2*n) := by linarith
  refine ⟨(2:ℝ)^(2*n) + 1, by linarith, ?_⟩
  rw [doublingRatioAt_turning]
  have hxpos : 0 < (2:ℝ)^(2*n) + 1 := by positivity
  have hx : (10:ℝ) / ε < (2:ℝ)^(2*n) + 1 := by linarith
  have hmul : 10 < ε * ((2:ℝ)^(2*n) + 1) := (div_lt_iff₀' hε).mp hx
  have hfrac : 10 / ((2:ℝ)^(2*n) + 1) < ε := (div_lt_iff₀ hxpos).2 hmul
  linarith
/-! ## 2. Strategies, goals and the competitive ratio -/

/-- A **strategy** for `k` robots on the line: the trajectory of each robot, as a function of
the (unknown) position of the target.  The strategy may not react to the target before some
robot has reached it; that is the causality condition `MobilityMatters.Specs.Causal`. -/
abbrev LineStrategy (k : ℕ) := ℝ → Fin k → ℝ → ℝ

/-- The **competitive ratio** of a strategy on the line: the least `ρ` such that every
target at distance at least `1` is found within time `ρ · |x|`.  This is the measure of the
survey for the linear-search family: "the worst-case time divided by the distance to the
target". -/
noncomputable def lineRatio (γ : LineStrategy 1) : ℕ :=
  if h : ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ γ x 0 t = x
  then Nat.find h
  else 0

/-- If some natural number `ρ` already works for `γ`, then the least such number `lineRatio γ` works too: for every target `x` with `1 ≤ |x|`, the robot reaches `x` at some non-negative time `t` with `t ≤ (lineRatio γ) * |x|`. The hypothesis `h` supplies the existence of a working `ρ`; `lineRatio γ` is then `Nat.find h`, and the conclusion is `Nat.find_spec h`. -/
lemma lineRatio_spec {γ : LineStrategy 1}
    (h : ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ γ x 0 t = x) :
    ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ (lineRatio γ) * |x| ∧ γ x 0 t = x := by
  rw [lineRatio, dite_eq_left h]
  exact Nat.find_spec h

/-- The competitive ratio of a strategy is the least ratio it achieves. -/
lemma lineRatio_eq {γ : LineStrategy 1} {ρ : ℕ}
    (hρ : ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ γ x 0 t = x)
    (hsmall : ∀ ρ' < ρ, ∃ x : ℝ, 1 ≤ |x| ∧ ∀ t, 0 ≤ t → t ≤ ρ' * |x| → γ x 0 t ≠ x) :
    lineRatio γ = ρ := by
  have hex : ∃ ρ' : ℕ, ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ ρ' * |x| ∧ γ x 0 t = x := ⟨ρ, hρ⟩
  rw [lineRatio, dite_eq_left hex]
  have h1 : Nat.find hex ≤ ρ := Nat.find_min' hex (m := ρ) hρ
  refine le_antisymm h1 ?_
  by_contra hcon
  have hlt : Nat.find hex < ρ := lt_of_not_ge hcon
  obtain ⟨x, hx, hnot⟩ := hsmall (Nat.find hex) hlt
  obtain ⟨t, ht0, ht1, ht2⟩ := Nat.find_spec hex x hx
  exact absurd ht2 (hnot t ht0 ht1)

/-! ## 3. The model of the variant "One robot on a line" -/

/-- **A target at distance one** (the inhabitation witness of the claims below). -/
def unitTarget : {x : ℝ // 1 ≤ |x|} := ⟨1, by norm_num⟩

/-- **No faulty robot** (the inhabitation witness of the faulty variants). -/
def noFaulty (k f : ℕ) : {F : Finset (Fin k) // F.card ≤ f} := ⟨∅, by simp⟩

/-- The **doubling strategy** of Baeza-Yates, Culberson and Rawlins [BaezaYates1993Searching]:
the robot walks out to `2^i` on the right for even `i` and to `2^i` on the left for odd `i`,
returning to the origin after every trip. -/
noncomputable def doublingStrategy : LineStrategy 1 := fun _ _ t => doublingPos t

/-- The doubling strategy is causal: `Causal doublingStrategy` in the sense of `MobilityMatters.Specs.Causal`. Indeed `doublingStrategy e i t` is `doublingPos t` for every target `e` and robot `i`, so its movements do not depend on the target at all and therefore agree for any two targets, whether or not either has been reached; the proof is `rfl`. -/
lemma doublingStrategy_causal : Causal doublingStrategy := by
  intro e e' t _ _ i s _
  rfl

/-- The doubling strategy is legal for the single robot `i` and every target `x`: its trajectory `doublingStrategy x i` is `SpeedBounded 1`, so the distance travelled between any `0 ≤ s ≤ t` is at most `t - s`, and it starts at the origin, `doublingStrategy x i 0 = 0`. No hypothesis on `x` is needed, since `doublingStrategy` ignores the target. -/
lemma doublingStrategy_legal (i : Fin 1) (x : ℝ) :
    SpeedBounded 1 (doublingStrategy x i) ∧ doublingStrategy x i 0 = 0 :=
  ⟨doublingPos_speed, doublingPos_zero⟩

/-- The doubling strategy has competitive ratio exactly 9: it finds every target within
nine times its distance, and it does not find every target within eight times its
distance (the target at `4.1` on the right is found only at time `34.1`). -/
lemma doublingStrategy_ratio : lineRatio doublingStrategy = 9 := by
  refine lineRatio_eq (ρ := 9) ?_ ?_
  · intro x hx
    obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches x hx
    exact ⟨t, ht0, ht1, by simpa [doublingStrategy] using ht2⟩
  · intro ρ' hρ'
    obtain ⟨x, hx, hnot⟩ := doubling_not_within_8
    refine ⟨x, hx, ?_⟩
    intro t ht0 ht1
    have h8 : ρ' ≤ 8 := by omega
    have h8' : (ρ' : ℝ) ≤ 8 := by exact_mod_cast h8
    exact hnot t ht0 (by nlinarith [abs_nonneg x])

/-! ## 4. The model of the variant "One robot on $m$ rays" -/

/-- A **strategy on `m` rays**: the trajectory of the single robot on the `m`-star, as a
function of the (unknown) position of the target. -/
abbrev RayStrategy (m : ℕ) := StarPoint m → Fin 1 → ℝ → StarPoint m

/-- The origin of the `m`-star: the point at distance `0`; every ray has the same
endpoint, so the origin does not depend on the ray. -/
def starOrigin (m : ℕ) (hm : 0 < m) : StarPoint m := (⟨⟨0, hm⟩, 0⟩)

/-- The competitive ratio of a strategy on `m` rays: the least `ρ` such that every target on
a ray at distance at least 1 is found within time `ρ` times its distance. -/
noncomputable def raysRatio (m : ℕ) (γ : RayStrategy m) : ℕ :=
  if h : ∃ ρ : ℕ, ∀ p : StarPoint m, RaysTarget m p →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * (p.2 : ℝ) ∧ γ p 0 t = p
  then Nat.find h
  else 0

/-- The **optimal competitive ratio on `m` rays**, as recorded by the survey
[BaezaYates1993Searching, Theorem 2.3]: `1 + 2 m^m / (m-1)^(m-1)`.  The survey's value is
the ratio of the *generalised linear spiral*, which turns at the distances
`(m/(m-1))^i` and visits the rays cyclically. -/
noncomputable def raysOptimalRatio (m : ℕ) : ℝ := 1 + 2 * (m : ℝ)^m / ((m : ℝ) - 1) ^ (m - 1)

/-- The two-ray star is the line: the point at distance `r` on the right ray is `r` and the
point at distance `r` on the left ray is `-r`, and the star's metric is the line's metric.
This is the inclusion between the two values of the survey's axis `domain`: the line is the
`m = 2` case of the rays. -/
def starToLine {m : ℕ} (p : StarPoint m) : ℝ :=
  if p.1.val = 0 then (p.2 : ℝ) else -(p.2 : ℝ)

/-- On the two-ray star, `starToLine` identifies the two rays with the line: ray `0` maps to `+r` and ray `1` maps to `-r` for a point at distance `r`. Under this identification, the star distance `starDist p q` — the absolute difference of the distances on the same ray, or the sum of the distances through the junction on different rays — equals the absolute difference of the line positions `starToLine p` and `starToLine q`. -/
lemma starToLine_two (p q : StarPoint 2) :
    starDist p q = |starToLine p - starToLine q| := by
  rcases p with ⟨⟨i, hi⟩, rp⟩
  rcases q with ⟨⟨j, hj⟩, rq⟩
  have hij : i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hij with h | h | h
  · subst h
    by_cases h0 : i = 0
    · subst h0
      simp [starDist, starToLine]
    · have h1 : i = 1 := by omega
      subst h1
      simp [starDist, starToLine]
      rw [show -(↑rp : ℝ) + ↑rq = -((↑rp : ℝ) - ↑rq) by ring, abs_neg]
  · rcases h with ⟨rfl, rfl⟩
    simp [starDist, starToLine]
    rw [abs_of_nonneg (by positivity)]
  · rcases h with ⟨rfl, rfl⟩
    simp [starDist, starToLine]
    rw [show -(↑rp : ℝ) - ↑rq = -((↑rp : ℝ) + ↑rq) by ring, abs_neg, abs_of_nonneg (by positivity)]

/-! ## 5. The model of the variant "One randomized robot on a line" -/

/-- A **randomized strategy** on the line: a probability distribution over deterministic
strategies, with finite support.  The measure of the survey is the *expected* competitive
ratio, against an oblivious adversary: the target is fixed before the coins are tossed. -/
structure RandomizedStrategy where
  /-- the number of seeds of the coin -/
  seeds : ℕ
  /-- the probability of each seed -/
  prob : Fin seeds → ℝ
  /-- the probabilities sum to one -/
  prob_sum : ∑ i, prob i = 1
  /-- the probabilities are non-negative -/
  prob_nonneg : ∀ i, 0 ≤ prob i
  /-- the deterministic strategy of each seed -/
  strat : Fin seeds → LineStrategy 1

/-- The time at which the robot of the strategy `σ` reaches the target `x`; `⊤` if it never
does.  The robot only moves for `t ≥ 0`. -/
noncomputable def firstTime (σ : LineStrategy 1) (x : ℝ) : ENNReal :=
  if h : {t : ℝ | 0 ≤ t ∧ σ x 0 t = x}.Nonempty
  then ENNReal.ofReal (sInf {t : ℝ | 0 ≤ t ∧ σ x 0 t = x})
  else ⊤

/-- The **expected time** at which a randomized strategy reaches the target `x`. -/
noncomputable def expectedTime (A : RandomizedStrategy) (x : ℝ) : ENNReal :=
  ∑ i, ENNReal.ofReal (A.prob i) * firstTime (A.strat i) x

/-- The **expected competitive ratio** of a randomized strategy: the least `ρ` such that the
expected time to reach every target is at most `ρ` times its distance. -/
noncomputable def expectedRatio (A : RandomizedStrategy) : ℕ :=
  if h : ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| →
      (expectedTime A x : ENNReal) ≤ ENNReal.ofReal (ρ * |x|)
  then Nat.find h
  else 0

/-- The **mirror image** of the doubling strategy: the robot walks out to `2^i` on the left
for even `i` and to `2^i` on the right for odd `i`.  It finds every target within nine
times its distance, by the same analysis as the doubling strategy. -/
noncomputable def mirrorStrategy : LineStrategy 1 := fun _ _ t => -doublingPos t

/-- The mirror strategy finds every target `x` at distance at least `1` from the origin (`hx : 1 ≤ |x|`) within nine times its distance: there is a time `t` with `0 ≤ t`, `t ≤ 9 * |x|`, and `mirrorStrategy x 0 t = x`. This is the doubling bound applied to `-x`, since `mirrorStrategy` negates `doublingPos`. -/
lemma mirrorStrategy_reaches (x : ℝ) (hx : 1 ≤ |x|) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧ mirrorStrategy x 0 t = x := by
  obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches (-x) (by simpa using hx)
  refine ⟨t, ht0, by simpa using ht1, ?_⟩
  have : mirrorStrategy x 0 t = -doublingPos t := rfl
  rw [this]
  rw [ht2]; ring

/-- The mirror strategy is causal: for any two targets `e` and `e'`, and any time `t` at which neither target has been reached, the trajectories agree up to `t`. This holds because `mirrorStrategy` is defined as `-doublingPos t` for every target and robot, so it does not depend on the target at all. -/
lemma mirrorStrategy_causal : Causal mirrorStrategy := by
  intro e e' t _ _ i s _
  rfl

/-- The mirror strategy is legal for the single robot `i` and every target `x`: its trajectory `mirrorStrategy x i` is `SpeedBounded 1`, so the distance travelled between any `0 ≤ s ≤ t` is at most `t - s` (negating `doublingPos` preserves distances), and it starts at the origin, `mirrorStrategy x i 0 = 0`. No hypothesis on `x` is needed, since `mirrorStrategy` ignores the target. -/
lemma mirrorStrategy_legal (i : Fin 1) (x : ℝ) :
    SpeedBounded 1 (mirrorStrategy x i) ∧ mirrorStrategy x i 0 = 0 := by
  constructor
  · intro s t hs hst
    simp only [mirrorStrategy]
    rw [Real.dist_eq]
    calc |-doublingPos s - -doublingPos t| = |-(doublingPos s - doublingPos t)| := by
          rw [show -doublingPos s - -doublingPos t = -((doublingPos s : ℝ) - doublingPos t) by ring,
            abs_neg]
      _ ≤ t - s := by
        rw [show -(doublingPos s - doublingPos t) = doublingPos t - doublingPos s by ring]
        exact doublingPos_lipschitz hs hst
      _ = 1 * (t - s) := by ring
  · simp [mirrorStrategy, doublingPos_zero]

/-- **The randomized strategy that tosses one coin**: with probability `1/2` it doubles on
the right first, with probability `1/2` it doubles on the left first.  Its expected
competitive ratio is at most 9: each of the two seeds has competitive ratio at most 9, so
the expected time to reach a target at distance `d` is at most `9 d`. -/
noncomputable def randomSideStrategy : RandomizedStrategy where
  seeds := 2
  prob := fun _ => (1 / 2 : ℝ)
  prob_sum := by simp
  prob_nonneg := fun _ => by norm_num
  strat := fun i => if i.val = 0 then doublingStrategy else mirrorStrategy
/-! ## 6. The model of the variant "$k$ robots on a line, $f$ crash faults" -/

/-- A **strategy with reports** for `k` robots on the line: the trajectory of each robot,
and what each robot reports about the target. -/
structure CrashStrategy (k : ℕ) where
  /-- the trajectory of each robot, as a function of the target's position -/
  γ : ℝ → Fin k → ℝ → ℝ
  /-- what each robot reports about the target, as a function of the target's position -/
  r : ℝ → Fin k → ℝ → Option ℝ

/-- The competitive ratio of a strategy with `f` crash faults: the least `ρ` such that,
whatever set of at most `f` robots fails to report the target, some robot reports it
within time `ρ` times the distance to the target. -/
noncomputable def crashRatio (k f : ℕ) (A : CrashStrategy k) : ℕ :=
  if h : ∃ ρ : ℕ, ∀ (x : ℝ) (F : Finset (Fin k)), 1 ≤ |x| → F.card ≤ f →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ ∃ i ∉ F, A.r x i t = some x
  then Nat.find h
  else 0

/-- If some natural number `ρ` already works for `A` under at most `f` crash faults — for every target `x` with `1 ≤ |x|` and every fault set `F` with `F.card ≤ f`, some robot outside `F` reports `some x` at a time `t` with `0 ≤ t ≤ ρ * |x|` — then the least such number, `crashRatio k f A`, also works: the same guarantee holds with `ρ` replaced by `crashRatio k f A`. The hypothesis `h` supplies the existence of a working `ρ`; the conclusion is `Nat.find_spec h` for that `h`. -/
lemma crashRatio_spec {k f : ℕ} {A : CrashStrategy k}
    (h : ∃ ρ : ℕ, ∀ (x : ℝ) (F : Finset (Fin k)), 1 ≤ |x| → F.card ≤ f →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ ∃ i ∉ F, A.r x i t = some x) :
    ∀ (x : ℝ) (F : Finset (Fin k)), 1 ≤ |x| → F.card ≤ f →
      ∃ t, 0 ≤ t ∧ t ≤ (crashRatio k f A) * |x| ∧ ∃ i ∉ F, A.r x i t = some x := by
  rw [crashRatio, dite_eq_left h]
  exact Nat.find_spec h

/-! ## 7. The model of the variant "$k$ robots on a line, Byzantine faults" -/

/-- The competitive ratio of a strategy with `f` Byzantine faults: the least `ρ` such that
the robots *know* where the target is within time `ρ` times its distance, that is, such
that more than `f` robots report the same position. -/
noncomputable def byzantineRatio (k f : ℕ) (A : CrashStrategy k) : ℕ :=
  if h : ∃ ρ : ℕ, ∀ (x : ℝ) (F : Finset (Fin k)), 1 ≤ |x| → F.card ≤ f →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧
        ∃ y, (Finset.filter (fun i => A.r x i t = some y) Finset.univ).card > f
  then Nat.find h
  else 0

/-- If some natural number `ρ` already works for `A` under at most `f` Byzantine faults — for every target `x` with `1 ≤ |x|` and every fault set `F` with `F.card ≤ f`, at some time `t` with `0 ≤ t ≤ ρ * |x|` some position `y` is reported by more than `f` robots — then the least such number, `byzantineRatio k f A`, also works: the same guarantee holds with `ρ` replaced by `byzantineRatio k f A`. The hypothesis `h` supplies the existence of a working `ρ`; the conclusion is `Nat.find_spec h` for that `h`. -/
lemma byzantineRatio_spec {k f : ℕ} {A : CrashStrategy k}
    (h : ∃ ρ : ℕ, ∀ (x : ℝ) (F : Finset (Fin k)), 1 ≤ |x| → F.card ≤ f →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧
        ∃ y, (Finset.filter (fun i => A.r x i t = some y) Finset.univ).card > f) :
    ∀ (x : ℝ) (F : Finset (Fin k)), 1 ≤ |x| → F.card ≤ f →
      ∃ t, 0 ≤ t ∧ t ≤ (byzantineRatio k f A) * |x| ∧
        ∃ y, (Finset.filter (fun i => A.r x i t = some y) Finset.univ).card > f := by
  rw [byzantineRatio, dite_eq_left h]
  exact Nat.find_spec h

/-! ## 8. The model of the variant "Two robots of different speeds" -/

/-- The competitive ratio of a strategy of two robots with different maximum speeds: the
least `ρ` such that *both* robots reach every target within time `ρ` times its distance
(the survey's goal of *evacuation*). -/
noncomputable def twoSpeedsRatio (v₁ v₂ : ℝ) (A : LineStrategy 2) : ℕ :=
  if h : ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ ∀ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ A x i s = x
  then Nat.find h
  else 0

/-- If some natural number `ρ` already works for the two-robot strategy `A` — for every target `x` with `1 ≤ |x|`, both robots reach `x` by a common time `t` with `0 ≤ t ≤ ρ * |x|` (each at some earlier time `s ≤ t`) — then the least such number, `twoSpeedsRatio v₁ v₂ A`, also works: the same guarantee holds with `ρ` replaced by `twoSpeedsRatio v₁ v₂ A`. The hypothesis `h` supplies the existence of a working `ρ`; the conclusion is `Nat.find_spec h` for that `h`. The speeds `v₁` and `v₂` are parameters of the ratio as defined, but the reaching condition in `h` and in the conclusion does not mention them. -/
lemma twoSpeedsRatio_spec {v₁ v₂ : ℝ} {A : LineStrategy 2}
    (h : ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧
      ∀ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ A x i s = x) :
    ∀ x : ℝ, 1 ≤ |x| → ∃ t, 0 ≤ t ∧ t ≤ (twoSpeedsRatio v₁ v₂ A) * |x| ∧
      ∀ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ A x i s = x := by
  rw [twoSpeedsRatio, dite_eq_left h]
  exact Nat.find_spec h

/-! ## 9. The crash faults: four robots, one fault, ratio 1 -/

/-- The **four-way strategy**: two robots walk to the right and two to the left, each at unit
speed, and every robot reports the target when it passes over it. -/
noncomputable def fourWayStrategy : CrashStrategy 4 where
  γ := fun _ i t => if i = 0 ∨ i = 1 then t else -t
  r := fun x i t => if (if i = 0 ∨ i = 1 then t else -t) = x then some x else none

/-- Every robot of the four-way strategy starts at the origin: for each robot `i` and every target `x`, `fourWayStrategy.γ x i 0 = 0`, since robots `0` and `1` move as `t` and robots `2` and `3` move as `-t`, and both are `0` at `t = 0`. -/
lemma fourWay_start (i : Fin 4) (x : ℝ) : fourWayStrategy.γ x i 0 = 0 := by
  simp [fourWayStrategy]

/-- Every robot of the four-way strategy moves at unit speed: for each robot `i` and every target `x`, the trajectory `fourWayStrategy.γ x i` is `SpeedBounded 1`, so the distance travelled between any `0 ≤ s ≤ t` is at most `t - s`. Robots `0` and `1` move as `t` and robots `2` and `3` move as `-t`, so each moves at speed exactly `1`. -/
lemma fourWay_speed (i : Fin 4) (x : ℝ) : SpeedBounded 1 (fourWayStrategy.γ x i) := by
  intro s t hs hst
  by_cases hi : i = 0 ∨ i = 1
  · simp only [fourWayStrategy, hi, ite_true]
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  · simp only [fourWayStrategy, hi, ite_false]
    rw [Real.dist_eq, show -s - -t = t - s by ring, abs_of_nonneg (by linarith)]
    linarith

/-- Every robot of the four-way strategy is reliable for the target `x`: whenever robot `i` passes over `x` at time `t` (its position `fourWayStrategy.γ x i t` equals `x`), it reports `some x` at `t`; and whenever it reports `some y` at any time `t`, that report is correct, `y = x`. This is because `fourWayStrategy.r x i t` is `some x` exactly when the robot's position at `t` equals `x`, and `none` otherwise. -/
lemma fourWay_reliable (i : Fin 4) (x : ℝ) :
    Reliable (fourWayStrategy.γ x) x (fourWayStrategy.r x) i := by
  constructor
  · intro t ht
    have ht' : (if i = 0 ∨ i = 1 then t else -t) = x := by
      simpa only [fourWayStrategy, Passes] using ht
    simp only [fourWayStrategy]
    rw [ite_eq_left ht']
  · intro t y ht
    simp only [fourWayStrategy] at ht
    by_cases hc : (if i = 0 ∨ i = 1 then t else -t) = x
    · simp [hc] at ht
      exact ht.symm
    · simp [hc] at ht

/-- A fault set `F` of at most one robot, `F.card ≤ 1`, cannot contain two distinct robots `i` and `j`: at least one of them is outside `F`. This is the pigeonhole step that lets the four-way strategy use one of a pair of robots heading in the same direction even when one robot has crashed. -/
lemma fourWay_not_both {F : Finset (Fin 4)} (hF : F.card ≤ 1) {i j : Fin 4} (hij : i ≠ j) :
    i ∉ F ∨ j ∉ F := by
  by_cases hi : i ∉ F
  · exact Or.inl hi
  · by_cases hj : j ∉ F
    · exact Or.inr hj
    · exfalso
      have hi' : i ∈ F := by simpa using hi
      have hj' : j ∈ F := by simpa using hj
      have hsub : ({i, j} : Finset (Fin 4)) ⊆ F := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi'
        · exact hj'
      have : 2 ≤ F.card := by
        calc 2 = ({i, j} : Finset (Fin 4)).card := by simp [hij]
          _ ≤ F.card := Finset.card_le_card hsub
      omega

/-- For a target `x` with `1 ≤ |x|` and a fault set `F` of at most one robot (`F.card ≤ 1`), the four-way strategy finds `x` by time `|x|`: there is a time `t` with `0 ≤ t ≤ 1 * |x|` and a robot `i ∉ F` whose report at `t` is `some x`. Robots `0` and `1` move right and robots `2` and `3` move left, so at most one crash leaves a robot on the target's side. -/
lemma fourWay_guarantee (x : ℝ) (hx : 1 ≤ |x|) (F : Finset (Fin 4)) (hF : F.card ≤ 1) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 * |x| ∧ ∃ i ∉ F, fourWayStrategy.r x i t = some x := by
  by_cases hxpos : 0 < x
  · refine ⟨x, by linarith, ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rcases fourWay_not_both hF (by decide : (0 : Fin 4) ≠ 1) with h0 | h1
      · refine ⟨0, h0, ?_⟩
        simp [fourWayStrategy]
      · refine ⟨1, h1, ?_⟩
        simp [fourWayStrategy]
  · have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have hxle : x ≤ 0 := by linarith
    have hxneg : x < 0 := by
      by_contra hcon
      have : x = 0 := by linarith
      exact absurd this hx0
    refine ⟨-x, by linarith, ?_, ?_⟩
    · rw [abs_of_neg hxneg]; linarith
    · rcases fourWay_not_both hF (by decide : (2 : Fin 4) ≠ 3) with h2 | h3
      · refine ⟨2, h2, ?_⟩
        simp [fourWayStrategy]
      · refine ⟨3, h3, ?_⟩
        simp [fourWayStrategy]

/-- There is a natural-number ratio `ρ` bounding the four-way strategy for every target `x` with `1 ≤ |x|` and every fault set `F` with `F.card ≤ 1`: some time `t` with `0 ≤ t ≤ ρ * |x|` has a robot `i ∉ F` reporting `some x`. The witness is `ρ = 1`, obtained from `fourWay_guarantee`. -/
lemma fourWay_ratio_exists :
    ∃ ρ : ℕ, ∀ (x : ℝ) (F : Finset (Fin 4)), 1 ≤ |x| → F.card ≤ 1 →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧ ∃ i ∉ F, fourWayStrategy.r x i t = some x := by
  refine ⟨1, ?_⟩
  intro x F hx hF
  obtain ⟨t, ht0, ht1, ht2⟩ := fourWay_guarantee x hx F hF
  exact ⟨t, ht0, by simpa using ht1, ht2⟩

/-- **With four robots and one crash fault, the competitive ratio is 1.**  This is the
survey's own remark that the ratio is 1 when `k ≥ 2f+2`
[Kupavskii2018Lower]: two robots go to the right and two to the left, so that at least one
of the two on each side is reliable. -/
lemma fourWay_ratio : crashRatio 4 1 fourWayStrategy ≤ 1 := by
  rw [crashRatio, dite_eq_left fourWay_ratio_exists]
  refine Nat.find_min' fourWay_ratio_exists (m := 1) ?_
  intro x F hx hF
  obtain ⟨t, ht0, ht1, ht2⟩ := fourWay_guarantee x hx F hF
  exact ⟨t, ht0, by simpa using ht1, ht2⟩

/-! ## 10. The Byzantine faults: three honest robots, one liar -/

/-- The **honest triple**: three robots all follow the doubling strategy, and each of them
reports the target when it passes over it. -/
noncomputable def tripleDoublingStrategy : CrashStrategy 3 where
  γ := fun _ i t => doublingPos t
  r := fun x i t => if doublingPos t = x then some x else none

/-- Every robot `i` of the honest triple starts at the origin: its position `tripleDoublingStrategy.γ x i 0` is `0` for every target `x`, since each robot follows `doublingPos`, which starts at `0`. -/
lemma triple_start (i : Fin 3) (x : ℝ) : tripleDoublingStrategy.γ x i 0 = 0 := by
  simp [tripleDoublingStrategy, doublingPos_zero]

/-- Every robot `i` of the honest triple moves at speed at most `1`: the trajectory `tripleDoublingStrategy.γ x i` is `SpeedBounded 1` for every target `x`, because each robot follows `doublingPos` (`doublingPos_speed`). -/
lemma triple_speed (i : Fin 3) (x : ℝ) : SpeedBounded 1 (tripleDoublingStrategy.γ x i) := by
  simpa [tripleDoublingStrategy] using doublingPos_speed

/-- Every robot `i` of the honest triple is reliable for the target `x`: whenever it passes over `x`, it reports `some x`, and whenever it reports `some y`, that report is correct, `y = x`. This holds because `tripleDoublingStrategy.r x i t` is `some x` exactly when `doublingPos t = x`, and `none` otherwise. -/
lemma triple_reliable (i : Fin 3) (x : ℝ) :
    Reliable (tripleDoublingStrategy.γ x) x (tripleDoublingStrategy.r x) i := by
  constructor
  · intro t ht
    have ht' : doublingPos t = x := by simpa only [tripleDoublingStrategy, Passes] using ht
    simp only [tripleDoublingStrategy]
    rw [ite_eq_left ht']
  · intro t y ht
    simp only [tripleDoublingStrategy] at ht
    by_cases hc : doublingPos t = x
    · simp [hc] at ht
      exact ht.symm
    · simp [hc] at ht

/-- If `doublingPos t = x`, then at time `t` all three robots of the honest triple report `x`: the number of robots `i` with `tripleDoublingStrategy.r x i t = some x` is `3`, since each robot's report is `some x` exactly when `doublingPos t = x`. -/
lemma triple_reports (x t : ℝ) (ht : doublingPos t = x) :
    (Finset.filter (fun i : Fin 3 => tripleDoublingStrategy.r x i t = some x) Finset.univ).card
      = 3 := by
  simp [tripleDoublingStrategy, ht]

/-- There is a natural-number ratio `ρ` bounding the honest triple for every target `x` with `1 ≤ |x|` and every fault set `F` with `F.card ≤ 1`: some time `t` with `0 ≤ t ≤ ρ * |x|` has some value `y` reported by more than one robot (`> 1` of the three). The witness is `ρ = 9`, obtained from `doubling_reaches` and `triple_reports`. -/
lemma triple_ratio_exists :
    ∃ ρ : ℕ, ∀ (x : ℝ) (F : Finset (Fin 3)), 1 ≤ |x| → F.card ≤ 1 →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧
        ∃ y, (Finset.filter (fun i => tripleDoublingStrategy.r x i t = some y) Finset.univ).card > 1 := by
  refine ⟨9, ?_⟩
  intro x F hx hF
  obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches x hx
  have ht2' : doublingPos t = x := by simpa using ht2
  refine ⟨t, ht0, by simpa using ht1, x, ?_⟩
  rw [triple_reports x t ht2']
  omega

/-- **Three robots that follow the doubling strategy find the target within nine times its
distance, and then all three of them report it.**  With one Byzantine robot, a majority of
two reports is enough, and a correct robot never reports a false position, so the target is
known. -/
lemma triple_ratio : byzantineRatio 3 1 tripleDoublingStrategy ≤ 9 := by
  rw [byzantineRatio, dite_eq_left triple_ratio_exists]
  refine Nat.find_min' triple_ratio_exists (m := 9) ?_
  intro x F hx hF
  obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches x hx
  have ht2' : doublingPos t = x := by simpa using ht2
  exact ⟨t, ht0, by simpa using ht1, x, by rw [triple_reports x t ht2']; omega⟩

/-! ## 11. Two robots of different speeds: the mimicry strategy -/

/-- The **mimicry strategy**: the slow robot follows the path of the fast robot, at its own
speed.  Both robots reach the target, and the last one to arrive is the slow robot. -/
noncomputable def mimicryStrategy (v₁ v₂ : ℝ) : LineStrategy 2 :=
  fun _ i t => doublingPos (if i = 0 then v₁ * t else v₂ * t)

/-- Each robot of the mimicry strategy `mimicryStrategy 1 2` moves at its own speed: for `i = 0` the trajectory is `SpeedBounded 1` and for `i ≠ 0` it is `SpeedBounded 2`, for every target `x`. Robot `i = 0` follows `doublingPos t` and robot `i ≠ 0` follows `doublingPos (2 * t)`, and `doublingPos` is `SpeedBounded 1` (`doublingPos_lipschitz`). -/
lemma mimicry_speed (i : Fin 2) (x : ℝ) :
    SpeedBounded (if i = 0 then 1 else 2) (mimicryStrategy 1 2 x i) := by
  intro s t hs hst
  by_cases hi : i = 0
  · simp only [mimicryStrategy, hi, ite_true]
    rw [Real.dist_eq]
    calc |doublingPos (1 * s) - doublingPos (1 * t)| = |doublingPos (1 * t) - doublingPos (1 * s)| :=
        abs_sub_comm _ _
      _ ≤ 1 * t - 1 * s := doublingPos_lipschitz (by linarith) (by linarith)
      _ = 1 * (t - s) := by ring
  · simp only [mimicryStrategy, hi, ite_false]
    rw [Real.dist_eq]
    calc |doublingPos (2 * s) - doublingPos (2 * t)| = |doublingPos (2 * t) - doublingPos (2 * s)| :=
        abs_sub_comm _ _
      _ ≤ 2 * t - 2 * s := doublingPos_lipschitz (by linarith) (by linarith)
      _ = 2 * (t - s) := by ring

/-- Every robot `i` of the mimicry strategy `mimicryStrategy 1 2` starts at the origin: its position at time `0` is `0` for every target `x`, since it follows `doublingPos` evaluated at `0` (up to the factor `1` or `2`, both giving `0`). -/
lemma mimicry_start (i : Fin 2) (x : ℝ) : mimicryStrategy 1 2 x i 0 = 0 := by
  simp [mimicryStrategy, doublingPos_zero]

/-- For a target `x` with `1 ≤ |x|`, both robots of the mimicry strategy `mimicryStrategy 1 2` reach `x` by time `9 * |x|`: there is a time `t` with `0 ≤ t ≤ 9 * |x|` such that every robot `i` reaches `x` at some time `s` with `0 ≤ s ≤ t`. The fast robot reaches `x` at `t / 2` and the slow robot at `t`, where `t` is the time given by `doubling_reaches`. -/
lemma mimicry_reaches (x : ℝ) (hx : 1 ≤ |x|) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧
      ∀ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ mimicryStrategy 1 2 x i s = x := by
  obtain ⟨T, hT0, hT1, hT2⟩ := doubling_reaches x hx
  have hT2' : doublingPos T = x := by simpa using hT2
  refine ⟨T, hT0, hT1, ?_⟩
  intro i
  by_cases hi : i = 0
  · refine ⟨T, hT0, le_rfl, ?_⟩
    simp only [mimicryStrategy, hi, ite_true]
    rw [show 1 * T = T by ring, hT2']
  · have hhalf : 2 * (T / 2) = T := by ring
    refine ⟨T / 2, ?_, ?_, ?_⟩
    · positivity
    · have : T / 2 ≤ T := by linarith
      exact this
    · simp only [mimicryStrategy, hi, ite_false]
      rw [hhalf, hT2']

/-- There is a natural-number ratio `ρ` bounding the mimicry strategy `mimicryStrategy 1 2` for every target `x` with `1 ≤ |x|`: some time `t` with `0 ≤ t ≤ ρ * |x|` has every robot `i` reaching `x` at some time `s` with `0 ≤ s ≤ t`. The witness is `ρ = 9`, obtained from `mimicry_reaches`. -/
lemma mimicry_ratio_exists :
    ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| →
      ∃ t, 0 ≤ t ∧ t ≤ ρ * |x| ∧
        ∀ i, ∃ s, 0 ≤ s ∧ s ≤ t ∧ mimicryStrategy 1 2 x i s = x := by
  refine ⟨9, ?_⟩
  intro x hx
  obtain ⟨t, ht0, ht1, ht2⟩ := mimicry_reaches x hx
  exact ⟨t, ht0, by simpa using ht1, ht2⟩

/-- **The mimicry strategy has competitive ratio at most 9** (with a slow robot of speed 1
and a fast robot of speed 2): both robots reach the target within nine times its distance,
and the last one to arrive is the slow robot. -/
lemma mimicry_ratio : twoSpeedsRatio 1 2 (mimicryStrategy 1 2) ≤ 9 := by
  rw [twoSpeedsRatio, dite_eq_left mimicry_ratio_exists]
  refine Nat.find_min' mimicry_ratio_exists (m := 9) ?_
  intro x hx
  obtain ⟨t, ht0, ht1, ht2⟩ := mimicry_reaches x hx
  exact ⟨t, ht0, by simpa using ht1, ht2⟩

/-! ## 12. The randomized robot: one coin for the first side -/

/-- The first reaching time `firstTime σ x` is at most any witnessing time `t`: if `0 ≤ t` and the strategy `σ` reaches the target `x` at `t` (`σ x 0 t = x`), then `(firstTime σ x : ENNReal) ≤ ENNReal.ofReal t`. This is the defining infimum property of `firstTime`, which is the infimum of the non-negative reaching times. -/
lemma firstTime_le {σ : LineStrategy 1} {x t : ℝ} (ht : 0 ≤ t) (hx : σ x 0 t = x) :
    (firstTime σ x : ENNReal) ≤ ENNReal.ofReal t := by
  have hb : BddBelow {t : ℝ | 0 ≤ t ∧ σ x 0 t = x} := ⟨0, fun u hu => hu.1⟩
  have hne : {t : ℝ | 0 ≤ t ∧ σ x 0 t = x}.Nonempty := ⟨t, ⟨ht, hx⟩⟩
  rw [firstTime, dite_eq_left hne]
  exact ENNReal.ofReal_le_ofReal (csInf_le hb ⟨ht, hx⟩)

lemma doubling_firstTime_le (x : ℝ) (hx : 1 ≤ |x|) :
    (firstTime doublingStrategy x : ENNReal) ≤ ENNReal.ofReal (9 * |x|) := by
  obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches x hx
  exact (firstTime_le (σ := doublingStrategy) (x := x) (t := t) ht0
    (by simpa [doublingStrategy] using ht2)).trans (ENNReal.ofReal_le_ofReal ht1)

lemma mirror_firstTime_le (x : ℝ) (hx : 1 ≤ |x|) :
    (firstTime mirrorStrategy x : ENNReal) ≤ ENNReal.ofReal (9 * |x|) := by
  obtain ⟨t, ht0, ht1, ht2⟩ := mirrorStrategy_reaches x hx
  exact (firstTime_le (σ := mirrorStrategy) (x := x) (t := t) ht0
    (by simpa [mirrorStrategy] using ht2)).trans (ENNReal.ofReal_le_ofReal ht1)

lemma expectedRatio_spec {A : RandomizedStrategy}
    (h : ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| →
      (expectedTime A x : ENNReal) ≤ ENNReal.ofReal (ρ * |x|)) :
    ∀ x : ℝ, 1 ≤ |x| → (expectedTime A x : ENNReal) ≤ ENNReal.ofReal ((expectedRatio A) * |x|) := by
  rw [expectedRatio, dite_eq_left h]
  exact Nat.find_spec h

/-- **The expected time of a randomized strategy whose every seed finds the target within
`9 |x|` is at most `9 |x|`.** -/
lemma expectedTime_le_of {A : RandomizedStrategy} {x : ℝ}
    (h : ∀ i, (firstTime (A.strat i) x : ENNReal) ≤ ENNReal.ofReal (9 * |x|))
    (hp : ∀ i, 0 ≤ A.prob i) (hs : ∑ i, A.prob i = 1) :
    (expectedTime A x : ENNReal) ≤ ENNReal.ofReal (9 * |x|) := by
  have hterm : ∀ i, ENNReal.ofReal (A.prob i) * firstTime (A.strat i) x
      ≤ ENNReal.ofReal (A.prob i) * ENNReal.ofReal (9 * |x|) := by
    intro i
    exact mul_le_mul_of_nonneg_left (h i) (by simp)
  have hsum : ∑ i, ENNReal.ofReal (A.prob i) * firstTime (A.strat i) x
      ≤ ∑ i, ENNReal.ofReal (A.prob i) * ENNReal.ofReal (9 * |x|) := Finset.sum_le_sum (fun i _ => hterm i)
  rw [expectedTime]
  calc ∑ i, ENNReal.ofReal (A.prob i) * firstTime (A.strat i) x
      ≤ ∑ i, ENNReal.ofReal (A.prob i) * ENNReal.ofReal (9 * |x|) := hsum
    _ = ENNReal.ofReal (9 * |x|) * ∑ i, ENNReal.ofReal (A.prob i) := by
        calc (∑ i, ENNReal.ofReal (A.prob i) * ENNReal.ofReal (9 * |x|))
            = (∑ i, ENNReal.ofReal (A.prob i)) * ENNReal.ofReal (9 * |x|) := by
              rw [Finset.sum_mul]
            _ = ENNReal.ofReal (9 * |x|) * ∑ i, ENNReal.ofReal (A.prob i) := by
              rw [mul_comm]
    _ = ENNReal.ofReal (9 * |x|) * ENNReal.ofReal (∑ i, A.prob i) := by
        have hconv : (∑ i, ENNReal.ofReal (A.prob i)) = ENNReal.ofReal (∑ i, A.prob i) := by
          have h := (ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset (Fin A.seeds)))
            (f := fun i => A.prob i) (fun i _ => hp i))
          simpa using h.symm
        rw [hconv]
    _ = ENNReal.ofReal (9 * |x|) * 1 := by
        rw [hs, show ENNReal.ofReal (1 : ℝ) = 1 from by norm_num]
    _ = ENNReal.ofReal (9 * |x|) := by ring

lemma randomSide_seeds : randomSideStrategy.seeds = 2 := rfl

lemma randomSide_strat (i : Fin randomSideStrategy.seeds) :
    randomSideStrategy.strat i = if i.val = 0 then doublingStrategy else mirrorStrategy := rfl

lemma randomSide_cases (i : Fin randomSideStrategy.seeds) : i.val = 0 ∨ i.val = 1 := by
  have h2 : i.val < randomSideStrategy.seeds := i.isLt
  have h3 : randomSideStrategy.seeds = 2 := randomSide_seeds
  omega

lemma randomSide_firstTime_le (x : ℝ) (hx : 1 ≤ |x|) (i : Fin randomSideStrategy.seeds) :
    (firstTime (randomSideStrategy.strat i) x : ENNReal) ≤ ENNReal.ofReal (9 * |x|) := by
  rcases randomSide_cases i with h0 | h1
  · rw [randomSide_strat, ite_eq_left h0]
    exact doubling_firstTime_le x hx
  · rw [randomSide_strat, ite_eq_right (by omega)]
    exact mirror_firstTime_le x hx

lemma randomSide_expectedTime_le (x : ℝ) (hx : 1 ≤ |x|) :
    (expectedTime randomSideStrategy x : ENNReal) ≤ ENNReal.ofReal (9 * |x|) := by
  refine expectedTime_le_of (A := randomSideStrategy) (x := x)
    (fun i => randomSide_firstTime_le x hx i) ?_ randomSideStrategy.prob_sum
  intro i
  have : randomSideStrategy.prob i = (1 / 2 : ℝ) := rfl
  rw [this]
  norm_num

lemma randomSide_ratio_exists :
    ∃ ρ : ℕ, ∀ x : ℝ, 1 ≤ |x| →
      (expectedTime randomSideStrategy x : ENNReal) ≤ ENNReal.ofReal (ρ * |x|) := by
  refine ⟨9, ?_⟩
  intro x hx
  exact randomSide_expectedTime_le x hx

/-- **The expected competitive ratio of the strategy that tosses one coin is at most `9`**:
the least integer `ρ` such that the expected time to reach every target is at most `ρ`
times its distance is at most `9`. -/
lemma randomSide_ratio_le : expectedRatio randomSideStrategy ≤ 9 := by
  rw [expectedRatio, dite_eq_left randomSide_ratio_exists]
  exact Nat.find_min' randomSide_ratio_exists (m := 9) (fun x hx => randomSide_expectedTime_le x hx)

end MobilityMatters.Survey.LinearSearch
