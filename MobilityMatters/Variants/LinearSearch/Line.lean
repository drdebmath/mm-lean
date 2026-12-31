module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.Line
public import MobilityMatters.Survey.LinearSearchVariants.Line

@[expose] public section

/-!
# Linear search, variant `line`: one robot on a line (Baeza-Yates, Culberson, Rawlins, 1993)

Variant `linear-search/line` of the survey; source paper BaezaYates1993Searching only.
The variant's statement: one unit-speed robot starts at the origin of a line, the target
is at unknown distance `d ≥ 1`, time is the competitive ratio. Main result: ratio `9` is optimal.

Ricardo A. Baeza-Yates, Joseph C. Culberson, Gregory J. E. Rawlins.
*Searching in the plane.*  Information and Computation 106 (1993), 234–252.
(The PDF `papers/BaezaYates1993Searching.pdf` is a scan; it was read page by page.)

This file formalises the **lower bound of linear search** (Section 2.1, Theorem 2.1, the
optimality half): no deterministic strategy of one robot finds a point on the line at an
unknown distance within fewer than `9` times that distance.  The upper bound (linear
spiral search, i.e. doubling, has ratio `9`) is already proved in
`MobilityMatters/Survey/LinearSearch.lean` (`doublingStrategy_ratio`).

## The model

The survey's model `model_line` of `Survey/LinearSearch.lean`: one robot on the real
line, starting at `0`, speed at most `1`; the target is any point `x` with `|x| ≥ 1`; a
strategy (`LineStrategy 1`) is a trajectory for every position of the target, **causal**
(it does not depend on the target before the target is reached).  The paper's model is
the same with integer distances (steps) and turning-point strategies `f(i)`.

## The proof

The paper reduces every algorithm to a turning-point function `f` ("Any algorithm to
solve this problem can be described as a function `f`", p. 236), derives Eq. (1) and
Inequality (2) `∑_{j=1}^{i+1} f(j) ≤ c (f(i)+1)`, and shows `c ≥ 4` through the
polynomials `g(k)` and the roots of `λ² - cλ + c`.  Here:

* **no reduction is assumed.**  For an arbitrary trajectory the turning points are
  extracted from the trajectory itself: `xs (n+1)` is the farthest the robot has gone on
  one side when it first goes beyond the previous turning point `xs n` on the other side
  (`xs`, `gs`, `Ts`); they alternate sides and increase on each side (`Setting.step`);
* **the adversary** places the target just beyond `xs n` (`Setting.adversary`):
  `Ts n + xs (n+1) + xs n ≤ c · xs n`, and the travel between turning points gives
  `Ts n + xs (n+1) + xs (n+2) ≤ Ts (n+1)` (`Setting.travel`);
* **the final step** is the elementary quotient argument instead of the characteristic
  roots: with `W n = (Ts n + xs (n+1))/2`, `W (n+2) ≤ k (W (n+1) - W n)` with
  `k = (c-1)/2`, and the quotients `W (n+1)/W n` would drop by `2√k - k > 0` at each step
  if `k < 4` (`four_le_of_recurrence`).  Hence `c ≥ 9`;
* **causality** reduces a strategy to the path it follows while the target is not found
  (`freePath`, `freePath_finds`).

## Status table

| paper statement | Lean name | status |
|---|---|---|
| §2.1, Theorem 2.1, lower bound: every algorithm takes at least `9n` (ratio `≥ 9`), for arbitrary unit-speed trajectories (real ratio `c`) | `nine_le_of_trajectory` | PROVED |
| the same, over the survey's strategies (causal, speed `≤ 1`, from the origin) | `nine_le_of_strategy`, `no_strategy_below_nine` | PROVED |
| proof of Theorem 2.1: from Inequality (2) and `f(i) ≥ f(i-2)+1` to `c ≥ 4` | `paper_ineq2_four_le` | PROVED (by the quotient argument, not by the paper's `g(k)`) |
| the reduction "any algorithm is a function `f`" and Eq. (1) | — | NOT STATED (not needed: the turning points are extracted from an arbitrary trajectory, `xs`, `Setting.adversary`) |
| the polynomials `g(k)`, the recurrence `g(k) = c g(k-1) - c g(k-2)` and its roots | — | NOT STATED (replaced by `four_le_of_recurrence`) |
| §2.1, linear spiral search takes at most `9n` | `Survey.LinearSearch.doublingStrategy_ratio` | PROVED (in `Survey/LinearSearch.lean`) |
| remark after Theorem 2.1 (algorithms with `9n - Θ(lg n)^i` steps) | — | NOT STATED |
| §2.2, Theorem 2.2 and Corollary 2.1 (average case) | — | NOT STATED |
| §2.3, generalized linear spiral search on `m` rays and Theorem 2.3 | — | NOT STATED |
| §3 onwards (lattice and plane) | — | NOT STATED |

**Survey obligations** (model `model_line` of `Survey/LinearSearch.lean`):

| obligation | Lean name | status |
|---|---|---|
| `obligation_lb_BaezaYates1993Searching_line_0` (`RNeeds model_line 9`) | `obligation_lb_BaezaYates1993Searching_line_0` (via `obligation_lb_attained`) | PROVED, non-vacuous (the doubling strategy solves every instance) |
| `obligation_optimal_time_line` (exact `9` and `RNeeds 9`) | `obligation_optimal_time_line` | PROVED |
| `obligation_BaezaYates1993Searching_line_0` | `Survey.LinearSearch.obligation_BaezaYates1993Searching_line_0` | PROVED (earlier) |
| `obligation_BaezaYates1993Searching_rays_0` | — | NOT STATED here |

## Caveats

* `model_line`'s measure `lineRatio` is the least **integer** ratio; the obligation
  follows from the real statement `nine_le_of_strategy`, which is the paper's.
* The theorem is for real target positions; the paper's targets are at integer distance.
  The continuous version is the survey's model (and the standard modern statement);
  the integer-distance version is not derived here.
* No error of the paper is claimed.  The paper's step "positive for all `k > 0` iff
  `c ≥ 4`" is not checked; the conclusion is reached by another route.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (a) and (b). `nine_le_of_strategy` is reused by `Survey.LinearSearch.Proofs.obligation_lb_BaezaYates1993Searching_line_0` and `obligation_optimal_time_line`. Those are the proofs of records `linear-search/line/lower_bound/BaezaYates1993Searching` and `linear-search/line/optimality/time` over the generated model `Survey.LinearSearch.Models.model_line`. The theorems of the same names in this file instantiate the generated claims at the hand-written model `Survey.LinearSearch.model_line`. Record `linear-search/line/result/BaezaYates1993Searching` is proved in `Survey.LinearSearch.Proofs`.
-/

namespace MobilityMatters.Variants.LinearSearch.Line

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Formalization
open MobilityMatters.Survey.LinearSearch

/-! ## 1. The algebraic core: the quotient argument -/

/-- `k - k/q ≤ q - (2√k - k)` for every `q > 0`: the inequality `q + k/q ≥ 2√k`. -/
lemma quotient_drop {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    k - k / q ≤ q - (2 * Real.sqrt k - k) := by
  have hs := Real.sq_sqrt hk.le
  have key : q - 2 * Real.sqrt k + k / q = (q - Real.sqrt k) ^ 2 / q := by
    field_simp
    nlinarith [hs]
  have : 0 ≤ (q - Real.sqrt k) ^ 2 / q := by positivity
  linarith

/-- For `0 < k < 4` the drop `2√k - k` is positive. -/
lemma drop_pos {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : 0 < 2 * Real.sqrt k - k := by
  have hs := Real.sq_sqrt hk.le
  have hpos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hlt : Real.sqrt k < 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hk.le hk4
  nlinarith

/-- **The quotient lemma.**  A positive, strictly increasing sequence `W` with
`W (n+2) ≤ k · (W (n+1) - W n)` for every `n` forces `k ≥ 4`.

Proof: the quotients `q n = W (n+1) / W n` are positive and satisfy
`q (n+1) ≤ k - k / q n ≤ q n - (2√k - k)`; if `k < 4` they drop by a fixed positive
amount at every step, which a positive sequence cannot do. -/
theorem four_le_of_recurrence (W : ℕ → ℝ) (k : ℝ) (hpos : ∀ n, 0 < W n)
    (hinc : ∀ n, W n < W (n + 1)) (hrec : ∀ n, W (n + 2) ≤ k * (W (n + 1) - W n)) :
    4 ≤ k := by
  by_contra h4
  rw [not_le] at h4
  have hk : 0 < k := by
    by_contra hk
    rw [not_lt] at hk
    have h1 := hrec 0
    have h2 := hpos 2
    have h3 := hinc 0
    nlinarith
  set ε := 2 * Real.sqrt k - k with hε
  have hεpos : 0 < ε := drop_pos hk h4
  set q : ℕ → ℝ := fun n => W (n + 1) / W n with hq
  have hqpos : ∀ n, 0 < q n := fun n => div_pos (hpos _) (hpos _)
  have hstep : ∀ n, q (n + 1) ≤ q n - ε := by
    intro n
    have hW0 := hpos n
    have hW1 := hpos (n + 1)
    have e1 : q (n + 1) ≤ k - k / q n := by
      simp only [hq]
      have : k - k / (W (n + 1) / W n) = k * (W (n + 1) - W n) / W (n + 1) := by
        field_simp
      rw [this, div_le_div_iff_of_pos_right hW1]
      exact hrec n
    exact e1.trans (quotient_drop hk (hqpos n))
  have hiter : ∀ n : ℕ, q n ≤ q 0 - n * ε := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hstep n
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (q 0 / ε)
  have h1 := hiter n
  have h2 := hqpos n
  have h3 : q 0 < n * ε := by
    rw [div_lt_iff₀ hεpos] at hn
    linarith
  linarith

/-! ## 2. The paper's form: Inequality (2) forces `c ≥ 4` -/

/-- The partial sum `S i = f(1) + ⋯ + f(i)` of the paper's turning points. -/
def S (f : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, f (j + 1)

lemma S_succ (f : ℕ → ℝ) (i : ℕ) : S f (i + 1) = S f i + f (i + 1) := by
  simp [S, Finset.sum_range_succ]

/-- The paper's turning points grow: from `f(i) ≥ f(i-2) + 1` with `f(-1) = f(0) = 0`
(here: `f 1 ≥ 1`, `f 2 ≥ 1` and `f (i+2) ≥ f i + 1` for `i ≥ 1`), `f (i+1) ≥ (i+1)/2`. -/
lemma f_ge_half (f : ℕ → ℝ) (h1 : 1 ≤ f 1) (h2 : 1 ≤ f 2)
    (hgrow : ∀ i, 1 ≤ i → f i + 1 ≤ f (i + 2)) : ∀ i : ℕ, ((i : ℝ) + 1) / 2 ≤ f (i + 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => norm_num; linarith
    | 1, _ => norm_num; linarith
    | i + 2, ih =>
      have := ih i (by omega)
      have hg := hgrow (i + 1) (by omega)
      push_cast at this ⊢
      linarith

/-- **[BaezaYates1993Searching, proof of Theorem 2.1, from Inequality (2) to `c ≥ 4`]**,
in the paper's own terms.  Let `f(i)` be the distance walked before the `i`-th turn,
with the paper's condition `f(i) ≥ f(i-2) + 1` (`f(-1) = f(0) = 0`), and suppose
Inequality (2): `∑_{j=1}^{i+1} f(j) ≤ c · (f(i) + 1)` for all `i ≥ 1`.  Then `c ≥ 4`.

The paper derives this from the positivity of the polynomials `g(k)` and the roots of
`λ² - cλ + c`; the proof here is the elementary quotient argument
(`four_le_of_recurrence`), applied to the partial sums from a large index on, where the
additive `+1` of (2) is absorbed into any constant `c' > c` (the paper's own "for a fixed
and sufficiently large `i`"). -/
theorem paper_ineq2_four_le (f : ℕ → ℝ) (c : ℝ) (h1 : 1 ≤ f 1) (h2 : 1 ≤ f 2)
    (hgrow : ∀ i, 1 ≤ i → f i + 1 ≤ f (i + 2))
    (h2ineq : ∀ i, 1 ≤ i → S f (i + 1) ≤ c * (f i + 1)) : 4 ≤ c := by
  have hhalf := f_ge_half f h1 h2 hgrow
  have hfpos : ∀ i, 0 < f (i + 1) := fun i => by
    have := hhalf i; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
  by_contra hc
  rw [not_le] at hc
  set c' := (c + 4) / 2 with hc'
  have hcc' : c < c' := by linarith
  have hc'4 : c' < 4 := by linarith
  -- a large index from which `c (f i + 1) ≤ c' f i`
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |c| / (c' - c))
  have hbig : ∀ i, N ≤ i → c * (f (i + 1) + 1) ≤ c' * f (i + 1) := by
    intro i hi
    have hfi := hhalf i
    have hiN : (N : ℝ) ≤ i := by exact_mod_cast hi
    have hd : 0 < c' - c := by linarith
    have : 2 * |c| < (c' - c) * (N : ℝ) := by
      rw [div_lt_iff₀ hd] at hN; linarith
    have habs := le_abs_self c
    have habs0 := abs_nonneg c
    nlinarith
  set W : ℕ → ℝ := fun n => S f (N + n + 1) with hW
  have hSpos : ∀ i, 0 < S f (i + 1) := by
    intro i
    induction i with
    | zero => simp [S]; exact hfpos 0
    | succ i ih => rw [S_succ]; linarith [hfpos (i + 1)]
  apply absurd (four_le_of_recurrence W c' (fun n => hSpos _) ?_ ?_) (not_le.2 hc'4)
  · intro n
    simp only [hW]
    rw [show N + (n + 1) + 1 = (N + n + 1) + 1 by omega, S_succ f (N + n + 1)]
    linarith [hfpos (N + n + 1)]
  · intro n
    simp only [hW]
    have e1 : W (n + 1) - W n = f (N + n + 2) := by
      simp only [hW]
      rw [show N + (n + 1) + 1 = (N + n + 1) + 1 by omega, S_succ f (N + n + 1)]; ring
    simp only [hW] at e1
    rw [e1]
    have hI := h2ineq (N + n + 2) (by omega)
    have hB := hbig (N + n + 1) (by omega)
    rw [show N + (n + 2) + 1 = N + n + 2 + 1 by omega]
    rw [show N + n + 1 + 1 = N + n + 2 by omega] at hB
    linarith

/-! ## 3. Arbitrary trajectories: the adversary just beyond a turning point

A trajectory `p : ℝ → ℝ` of the robot (its position at each time), with `p 0 = 0` and
speed at most 1 on `[0, ∞)`.  A *side* is `σ = 1` (right) or `σ = -1` (left); the
robot's signed progress on side `σ` is `σ * p t`. -/

section Trajectory

/-- **The departure time** beyond the distance `u` on side `σ`: the infimum of the times at
which the robot is strictly farther than `u` on that side.  A target just beyond `u` on
side `σ` cannot be found before it. -/
noncomputable def dep (p : ℝ → ℝ) (σ u : ℝ) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ u < σ * p t}

open Classical in
/-- A time in `[0, g]` at which the robot is farthest on side `σ` (the **turning point**
of that side up to time `g`), when it exists; `0` otherwise. -/
noncomputable def argmaxOn (p : ℝ → ℝ) (σ g : ℝ) : ℝ :=
  if h : ∃ T, T ∈ Set.Icc 0 g ∧ ∀ s ∈ Set.Icc 0 g, σ * p s ≤ σ * p T then Classical.choose h
  else 0

lemma argmaxOn_spec (p : ℝ → ℝ) (σ g : ℝ)
    (h : ∃ T, T ∈ Set.Icc 0 g ∧ ∀ s ∈ Set.Icc 0 g, σ * p s ≤ σ * p T) :
    argmaxOn p σ g ∈ Set.Icc 0 g ∧
      ∀ s ∈ Set.Icc 0 g, σ * p s ≤ σ * p (argmaxOn p σ g) := by
  rw [argmaxOn, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

lemma side_abs {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with h | h <;> simp [h]

lemma side_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with h | h <;> simp [h]

/-- Speed at most one, read on a side. -/
lemma lip_abs {p : ℝ → ℝ} (hlip : SpeedBounded 1 p) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : |σ * p t - σ * p s| ≤ t - s := by
  have h := hlip s t hs hst
  rw [Real.dist_eq, one_mul] at h
  rw [← mul_sub, abs_mul, side_abs hσ, one_mul, abs_sub_comm]
  exact h

lemma lip_side {p : ℝ → ℝ} (hlip : SpeedBounded 1 p) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : σ * p t - σ * p s ≤ t - s :=
  (le_abs_self _).trans (lip_abs hlip hσ hs hst)

lemma lip_side' {p : ℝ → ℝ} (hlip : SpeedBounded 1 p) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : σ * p s - σ * p t ≤ t - s := by
  have := lip_abs hlip hσ hs hst
  rw [abs_sub_comm] at this
  exact (le_abs_self _).trans this

/-- The farthest point of a side over `[0, g]` is attained (the trajectory is continuous). -/
lemma exists_argmax {p : ℝ → ℝ} (hlip : SpeedBounded 1 p) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {g : ℝ} (hg : 0 ≤ g) :
    ∃ T, T ∈ Set.Icc 0 g ∧ ∀ s ∈ Set.Icc 0 g, σ * p s ≤ σ * p T := by
  have hcont : ContinuousOn (fun s => σ * p s) (Set.Icc 0 g) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    rcases le_total a b with h | h
    · have := lip_abs hlip hσ ha.1 h
      rw [abs_sub_comm] at this
      rw [abs_sub_comm] at hab
      have : |b - a| = b - a := abs_of_nonneg (by linarith)
      linarith
    · have := lip_abs hlip hσ hb.1 h
      have : |a - b| = a - b := abs_of_nonneg (by linarith)
      linarith
  obtain ⟨T, hT, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hg) hcont
  exact ⟨T, hT, fun s hs => isMaxOn_iff.mp hmax s hs⟩

section DepFacts

variable {p : ℝ → ℝ} {σ u : ℝ}

lemma dep_nonneg (hne : ∃ t, 0 ≤ t ∧ u < σ * p t) : 0 ≤ dep p σ u :=
  le_csInf hne (fun _ ht => ht.1)

lemma dep_le {t : ℝ} (ht0 : 0 ≤ t) (ht : u < σ * p t) : dep p σ u ≤ t :=
  csInf_le ⟨0, fun _ hs => hs.1⟩ ⟨ht0, ht⟩

lemma le_of_lt_dep {t : ℝ} (ht0 : 0 ≤ t) (ht : t < dep p σ u) : σ * p t ≤ u := by
  by_contra h
  rw [not_le] at h
  exact absurd (dep_le ht0 h) (not_le.2 ht)

lemma exists_near_dep (hne : ∃ t, 0 ≤ t ∧ u < σ * p t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, 0 ≤ t ∧ u < σ * p t ∧ t < dep p σ u + ε := by
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (dep p σ u) hε)
  exact ⟨t, ht.1, ht.2, hlt⟩

/-- At its departure time the robot is at least at the distance `u` on the side. -/
lemma le_at_dep (hlip : SpeedBounded 1 p) (hσ : σ = 1 ∨ σ = -1)
    (hne : ∃ t, 0 ≤ t ∧ u < σ * p t) : u ≤ σ * p (dep p σ u) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨t, ht0, hut, htd⟩ := exists_near_dep hne (sub_pos.2 h)
  have hdt : dep p σ u ≤ t := dep_le ht0 hut
  have := lip_side hlip hσ (dep_nonneg hne) hdt
  linarith

end DepFacts

/-- The robot goes beyond every distance on every side: the target at distance `u + 1` is
found. -/
lemma beyond {p : ℝ → ℝ} {c : ℝ}
    (hfind : ∀ y : ℝ, 1 ≤ |y| → ∃ t, 0 ≤ t ∧ t ≤ c * |y| ∧ p t = y)
    {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hu : 0 ≤ u) : ∃ t, 0 ≤ t ∧ u < σ * p t := by
  have hy : 1 ≤ |σ * (u + 1)| := by
    rw [abs_mul, side_abs hσ, one_mul, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨t, ht0, -, hpt⟩ := hfind _ hy
  refine ⟨t, ht0, ?_⟩
  rw [hpt, ← mul_assoc, side_sq hσ]
  linarith

/-! ### The turning points of an arbitrary trajectory -/

/-- The side of the `n`-th turning point: `σ₀, -σ₀, σ₀, …`. -/
def sg (σ₀ : ℝ) (n : ℕ) : ℝ := σ₀ * (-1) ^ n

lemma sg_zero (σ₀ : ℝ) : sg σ₀ 0 = σ₀ := by simp [sg]

lemma sg_succ (σ₀ : ℝ) (n : ℕ) : sg σ₀ (n + 1) = - sg σ₀ n := by
  simp [sg, pow_succ]

lemma sg_two (σ₀ : ℝ) (n : ℕ) : sg σ₀ (n + 2) = sg σ₀ n := by
  rw [sg_succ, sg_succ, neg_neg]

lemma sg_side {σ₀ : ℝ} (h : σ₀ = 1 ∨ σ₀ = -1) (n : ℕ) : sg σ₀ n = 1 ∨ sg σ₀ n = -1 := by
  induction n with
  | zero => rw [sg_zero]; exact h
  | succ n ih =>
    rw [sg_succ]
    rcases ih with h' | h' <;> rw [h'] <;> norm_num

/-- **The turning points.**  `xs 0 = 1` on side `σ₀`; then `xs (n+1)` is the farthest the
robot has gone on the other side `sg (n+1)` by the time it first goes beyond `xs n` on
side `sg n`.  These are the paper's `f(i)` for an arbitrary trajectory. -/
noncomputable def xs (p : ℝ → ℝ) (σ₀ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => sg σ₀ (n + 1) * p (argmaxOn p (sg σ₀ (n + 1)) (dep p (sg σ₀ n) (xs p σ₀ n)))

/-- The time at which the robot first goes beyond the turning point `xs n`. -/
noncomputable def gs (p : ℝ → ℝ) (σ₀ : ℝ) (n : ℕ) : ℝ := dep p (sg σ₀ n) (xs p σ₀ n)

/-- The time at which the robot stands on the turning point `xs (n+1)`. -/
noncomputable def Ts (p : ℝ → ℝ) (σ₀ : ℝ) (n : ℕ) : ℝ := argmaxOn p (sg σ₀ (n + 1)) (gs p σ₀ n)

lemma xs_succ (p : ℝ → ℝ) (σ₀ : ℝ) (n : ℕ) :
    xs p σ₀ (n + 1) = sg σ₀ (n + 1) * p (Ts p σ₀ n) := rfl

/-- The hypotheses of the lower bound: a trajectory from the origin at speed at most 1
that finds every target at distance at least 1 within `c` times its distance; `σ₀` is
the side on which the robot goes beyond the distance 1 *last*. -/
structure Setting (p : ℝ → ℝ) (c σ₀ : ℝ) : Prop where
  p0 : p 0 = 0
  lip : SpeedBounded 1 p
  find : ∀ y : ℝ, 1 ≤ |y| → ∃ t, 0 ≤ t ∧ t ≤ c * |y| ∧ p t = y
  side : σ₀ = 1 ∨ σ₀ = -1
  first : dep p (-σ₀) 1 ≤ dep p σ₀ 1

namespace Setting

variable {p : ℝ → ℝ} {c σ₀ : ℝ} (H : Setting p c σ₀)
include H

lemma sgs (n : ℕ) : sg σ₀ n = 1 ∨ sg σ₀ n = -1 := sg_side H.side n

lemma ne (n : ℕ) (hx : 0 ≤ xs p σ₀ n) : ∃ t, 0 ≤ t ∧ xs p σ₀ n < sg σ₀ n * p t :=
  beyond H.find (H.sgs n) hx

lemma gs_nonneg (n : ℕ) (hx : 0 ≤ xs p σ₀ n) : 0 ≤ gs p σ₀ n := dep_nonneg (H.ne n hx)

lemma Ts_spec (n : ℕ) (hx : 0 ≤ xs p σ₀ n) :
    Ts p σ₀ n ∈ Set.Icc 0 (gs p σ₀ n) ∧
      ∀ s ∈ Set.Icc 0 (gs p σ₀ n), sg σ₀ (n + 1) * p s ≤ xs p σ₀ (n + 1) :=
  argmaxOn_spec p _ _ (exists_argmax H.lip (H.sgs (n + 1)) (H.gs_nonneg n hx))

lemma xs_one : 1 ≤ xs p σ₀ 1 := by
  have hx0 : (0:ℝ) ≤ xs p σ₀ 0 := by simp [xs]
  have hne : ∃ t, 0 ≤ t ∧ (1:ℝ) < -σ₀ * p t := beyond H.find (by
    rcases H.side with h | h <;> simp [h]) zero_le_one
  have hd := le_at_dep H.lip (by rcases H.side with h | h <;> simp [h]) hne
  have hmem : dep p (-σ₀) 1 ∈ Set.Icc 0 (gs p σ₀ 0) := by
    refine ⟨dep_nonneg hne, ?_⟩
    have : gs p σ₀ 0 = dep p σ₀ 1 := by simp [gs, xs, sg_zero]
    rw [this]; exact H.first
  have := (H.Ts_spec 0 hx0).2 _ hmem
  have hs1 : sg σ₀ (0 + 1) = -σ₀ := by rw [sg_succ, sg_zero]
  rw [hs1] at this
  linarith

/-- **The departure times increase and the turning points on one side increase**: if the
turning points `xs n` and `xs (n+1)` are at distance at least 1, the robot first goes
beyond `xs (n+1)` strictly after it first goes beyond `xs n`, and in between it goes
strictly beyond `xs n`, so `xs (n+2) > xs n`. -/
lemma step (n : ℕ) (h0 : 1 ≤ xs p σ₀ n) (h1 : 1 ≤ xs p σ₀ (n + 1)) :
    gs p σ₀ n < gs p σ₀ (n + 1) ∧ xs p σ₀ n < xs p σ₀ (n + 2) := by
  have hne0 := H.ne n (by linarith)
  have hne1 := H.ne (n + 1) (by linarith)
  have hspec := H.Ts_spec n (by linarith)
  have hg0 := H.gs_nonneg n (by linarith)
  have hg1 := H.gs_nonneg (n + 1) (by linarith)
  have hlt : gs p σ₀ n < gs p σ₀ (n + 1) := by
    by_contra hle
    rw [not_lt] at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨t, ht0, hut, htd⟩ := exists_near_dep hne1 (sub_pos.2 hlt)
      have : t ≤ gs p σ₀ n := by unfold gs at htd ⊢; linarith
      have := hspec.2 t ⟨ht0, this⟩
      linarith
    · have a0 := le_at_dep H.lip (H.sgs n) hne0
      have a1 := le_at_dep H.lip (H.sgs (n + 1)) hne1
      have e : gs p σ₀ (n + 1) = gs p σ₀ n := heq
      unfold gs at e a0
      rw [e, sg_succ] at a1
      linarith
  refine ⟨hlt, ?_⟩
  obtain ⟨t, ht0, hut, htd⟩ := exists_near_dep hne0 (sub_pos.2 hlt)
  have hspec1 := H.Ts_spec (n + 1) (by linarith)
  have := hspec1.2 t ⟨ht0, by unfold gs at htd ⊢; linarith⟩
  rw [show n + 1 + 1 = n + 2 by rfl, sg_two] at this
  linarith

lemma xs_ge_one_pair (n : ℕ) : 1 ≤ xs p σ₀ n ∧ 1 ≤ xs p σ₀ (n + 1) := by
  induction n with
  | zero => exact ⟨by simp [xs], H.xs_one⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have := (H.step n ih.1 ih.2).2
    show 1 ≤ xs p σ₀ (n + 2)
    linarith [ih.1]

lemma xs_ge_one (n : ℕ) : 1 ≤ xs p σ₀ n := (H.xs_ge_one_pair n).1

lemma Ts_props (n : ℕ) :
    0 ≤ Ts p σ₀ n ∧ Ts p σ₀ n ≤ gs p σ₀ n ∧ sg σ₀ (n + 1) * p (Ts p σ₀ n) = xs p σ₀ (n + 1) := by
  have h := (H.Ts_spec n (by linarith [H.xs_ge_one n])).1
  exact ⟨h.1, h.2, (xs_succ p σ₀ n).symm⟩

/-- **The robot stands on the turning points in order**: `Ts n < Ts (n+1)`. -/
lemma Ts_lt (n : ℕ) : Ts p σ₀ n < Ts p σ₀ (n + 1) := by
  obtain ⟨a0, a1, a2⟩ := H.Ts_props n
  obtain ⟨b0, b1, b2⟩ := H.Ts_props (n + 1)
  have hx := (H.step n (H.xs_ge_one n) (H.xs_ge_one (n + 1))).2
  have hxn1 := H.xs_ge_one (n + 1)
  have hxn2 := H.xs_ge_one (n + 2)
  rw [show n + 1 + 1 = n + 2 by rfl, sg_two] at b2
  by_contra hle
  rw [not_lt] at hle
  -- at the time `Ts (n+1)` the robot is beyond `xs n` on side `sg n`, so not before `gs n`
  have hge : gs p σ₀ n ≤ Ts p σ₀ (n + 1) := by
    by_contra h
    rw [not_le] at h
    have := le_of_lt_dep b0 h
    linarith
  have e1 : Ts p σ₀ (n + 1) = Ts p σ₀ n := le_antisymm hle (by linarith)
  rw [e1] at b2
  rw [sg_succ, neg_mul] at a2
  linarith

/-- **Inequality (travel)**: from the turning point `xs (n+1)` to the turning point
`xs (n+2)` on the other side the robot walks at least `xs (n+1) + xs (n+2)`. -/
lemma travel (n : ℕ) :
    Ts p σ₀ n + xs p σ₀ (n + 1) + xs p σ₀ (n + 2) ≤ Ts p σ₀ (n + 1) := by
  obtain ⟨a0, -, a2⟩ := H.Ts_props n
  obtain ⟨-, -, b2⟩ := H.Ts_props (n + 1)
  have hl := lip_side H.lip (H.sgs (n + 2)) a0 (H.Ts_lt n).le
  have e : sg σ₀ (n + 2) = - sg σ₀ (n + 1) := sg_succ σ₀ (n + 1)
  have b2' : sg σ₀ (n + 2) * p (Ts p σ₀ (n + 1)) = xs p σ₀ (n + 2) := b2
  rw [b2', e] at hl
  have : -sg σ₀ (n + 1) * p (Ts p σ₀ n) = - xs p σ₀ (n + 1) := by rw [neg_mul, a2]
  linarith

/-- **The adversary** ([BaezaYates1993Searching], Eq. (1)): a target just beyond the
turning point `xs n`, on its side, is found only after the robot has gone to the next
turning point `xs (n+1)` on the other side and come back; hence
`Ts n + xs (n+1) + xs n ≤ c · xs n`. -/
lemma adversary (n : ℕ) :
    Ts p σ₀ n + xs p σ₀ (n + 1) + xs p σ₀ n ≤ c * xs p σ₀ n := by
  obtain ⟨a0, a1, a2⟩ := H.Ts_props n
  have hxn := H.xs_ge_one n
  have hδ : ∀ δ : ℝ, 0 < δ →
      Ts p σ₀ n + xs p σ₀ (n + 1) + xs p σ₀ n + δ ≤ c * xs p σ₀ n + c * δ := by
    intro δ hδ
    set y := sg σ₀ n * (xs p σ₀ n + δ) with hy
    have hyabs : |y| = xs p σ₀ n + δ := by
      rw [hy, abs_mul, side_abs (H.sgs n), one_mul, abs_of_nonneg (by linarith)]
    obtain ⟨t, ht0, htc, hpt⟩ := H.find y (by rw [hyabs]; linarith)
    have hside : sg σ₀ n * p t = xs p σ₀ n + δ := by
      rw [hpt, hy, ← mul_assoc, side_sq (H.sgs n), one_mul]
    have hgt : gs p σ₀ n ≤ t := dep_le ht0 (by rw [hside]; linarith)
    have hl := lip_side H.lip (H.sgs n) a0 (a1.trans hgt)
    have e : sg σ₀ (n + 1) = - sg σ₀ n := sg_succ σ₀ n
    rw [e, neg_mul] at a2
    rw [hside] at hl
    rw [hyabs] at htc
    nlinarith
  by_contra h
  rw [not_le] at h
  set A := Ts p σ₀ n + xs p σ₀ (n + 1) + xs p σ₀ n
  set B := c * xs p σ₀ n
  have h1 := hδ 1 one_pos
  have hc : 1 < c := by linarith
  have h2 := hδ ((A - B) / (2 * (c - 1))) (div_pos (by linarith) (by linarith))
  have hne : c - 1 ≠ 0 := ne_of_gt (by linarith)
  have e : (c - 1) * ((A - B) / (2 * (c - 1))) = (A - B) / 2 := by
    field_simp
  nlinarith

end Setting

/-- **[BaezaYates1993Searching, Theorem 2.1], for an arbitrary trajectory.**  If a robot
starting at the origin and moving at speed at most 1 visits every point `y` with
`|y| ≥ 1` by time `c · |y|`, then `c ≥ 9`.

No reduction to turning-point strategies is assumed: the turning points `xs n` are
extracted from the trajectory itself (`xs`, `Ts`), the adversary places the target just
beyond each of them (`Setting.adversary`), and the quotient argument
(`four_le_of_recurrence`) closes the proof. -/
theorem nine_le_of_trajectory (p : ℝ → ℝ) (c : ℝ) (hp0 : p 0 = 0)
    (hlip : SpeedBounded 1 p)
    (hfind : ∀ y : ℝ, 1 ≤ |y| → ∃ t, 0 ≤ t ∧ t ≤ c * |y| ∧ p t = y) : 9 ≤ c := by
  obtain ⟨σ₀, hσ, hfirst⟩ : ∃ σ₀ : ℝ, (σ₀ = 1 ∨ σ₀ = -1) ∧ dep p (-σ₀) 1 ≤ dep p σ₀ 1 := by
    rcases le_total (dep p 1 1) (dep p (-1) 1) with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, h⟩
  have H : Setting p c σ₀ := ⟨hp0, hlip, hfind, hσ, hfirst⟩
  set W : ℕ → ℝ := fun n => (Ts p σ₀ n + xs p σ₀ (n + 1)) / 2 with hW
  have hc1 : 1 ≤ c := by
    have ha := H.adversary 0
    have hT := (H.Ts_props 0).1
    have hx1 := H.xs_ge_one 1
    have h0 : xs p σ₀ 0 = 1 := rfl
    rw [h0] at ha
    simp only [zero_add] at ha
    linarith
  have hk := four_le_of_recurrence W ((c - 1) / 2)
    (fun n => by
      have := (H.Ts_props n).1; have := H.xs_ge_one (n + 1)
      simp only [hW]; linarith)
    (fun n => by
      have := H.travel n; have := H.xs_ge_one (n + 2)
      simp only [hW]; linarith)
    (fun n => by
      have hadv := H.adversary (n + 2)
      have htr := H.travel n
      simp only [hW]
      have : (n + 2 + 1) = (n + 1) + 2 := rfl
      have hx := H.xs_ge_one (n + 2)
      nlinarith)
  linarith

end Trajectory

/-! ## 4. Strategies of the survey's model: the robot follows one path until it finds the target

A strategy of `Survey/LinearSearch.lean` (`LineStrategy 1`) gives a trajectory for every
position of the target, and it is **causal**: before the target is reached, the
trajectory does not depend on it.  The *target-free path* `freePath A t` is the position
at time `t` of the robot searching for a target that it cannot have reached by time `t`
(the target `|t| + 1`, beyond the distance the robot can cover). -/

section Strategies

variable (A : LineStrategy 1)

/-- The path the robot follows as long as it has not found the target. -/
noncomputable def freePath (t : ℝ) : ℝ := A (|t| + 1) 0 t

variable {A}

/-- A target farther than `t` cannot be reached by time `t`. -/
lemma not_reached_far (hleg : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0)
    {y t : ℝ} (hy : 1 ≤ |y|) (hyt : t < |y|) : ¬ Reached (A y) y t := by
  rintro ⟨i, s, hs0, hst, hs⟩
  have h := (hleg y hy i).1 0 s le_rfl hs0
  rw [(hleg y hy i).2, hs, Real.dist_eq, zero_sub, abs_neg] at h
  linarith

/-- Before the target is found, the robot is on the target-free path. -/
lemma eq_freePath (hcaus : Causal A) (hleg : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0)
    {y u : ℝ} (hu : ¬ Reached (A y) y u) : A y 0 u = freePath A u :=
  hcaus y (|u| + 1) u hu
    (not_reached_far hleg (by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg u])
      (by rw [abs_of_pos (by positivity)]; linarith [le_abs_self u])) 0 u le_rfl

lemma freePath_zero (hleg : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0) :
    freePath A 0 = 0 := (hleg _ (by norm_num) 0).2

lemma freePath_speed (hcaus : Causal A)
    (hleg : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0) :
    SpeedBounded 1 (freePath A) := by
  intro s t hs hst
  have hfar : ∀ u v : ℝ, 0 ≤ u → u ≤ v → A (|v| + 1) 0 u = freePath A u := by
    intro u v hu huv
    have hv : |(|v| + 1)| = v + 1 := by
      rw [abs_of_pos (by positivity), abs_of_nonneg (hu.trans huv)]
    exact eq_freePath hcaus hleg
      (not_reached_far hleg (by rw [hv]; linarith) (by rw [hv]; linarith))
  rw [← hfar s t hs hst]
  exact (hleg (|t| + 1) (by rw [abs_of_pos (by positivity)]; linarith [abs_nonneg t]) 0).1 s t hs hst

/-- Every target the strategy finds by time `T` lies on the target-free path by time `T`:
the first time `t₁` at which the robot reaches the target exists, before it the robot is
on the free path, and both paths are continuous. -/
lemma freePath_finds (hcaus : Causal A)
    (hleg : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0)
    {y T : ℝ} (hy : 1 ≤ |y|) (hT : 0 ≤ T) (hyT : A y 0 T = y) :
    ∃ t, 0 ≤ t ∧ t ≤ T ∧ freePath A t = y := by
  set S := {s : ℝ | 0 ≤ s ∧ s ≤ T ∧ A y 0 s = y} with hS
  have hne : S.Nonempty := ⟨T, hT, le_rfl, hyT⟩
  have hbdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  set t₁ := sInf S with ht₁
  have h0 : 0 ≤ t₁ := le_csInf hne (fun _ h => h.1)
  have hle : t₁ ≤ T := csInf_le hbdd ⟨hT, le_rfl, hyT⟩
  have hsp := (hleg y hy 0).1
  -- the robot is at `y` at time `t₁`
  have hat : A y 0 t₁ = y := by
    by_contra hne'
    have hd : 0 < |A y 0 t₁ - y| := abs_pos.2 (sub_ne_zero.2 hne')
    obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right t₁ hd)
    have h1 := hsp t₁ s h0 (csInf_le hbdd hs)
    rw [Real.dist_eq, hs.2.2, one_mul] at h1
    linarith
  have hpos : 0 < t₁ := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, (hleg y hy 0).2] at hat
      rw [← hat] at hy; norm_num at hy
    · exact h
  -- before `t₁` the target is not reached, so the robot is on the free path
  have hbefore : ∀ u, 0 ≤ u → u < t₁ → A y 0 u = freePath A u := by
    intro u hu hut
    refine eq_freePath hcaus hleg ?_
    rintro ⟨i, s, hs0, hsu, hs⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have := csInf_le hbdd (show s ∈ S from ⟨hs0, by linarith, hs⟩)
    linarith
  refine ⟨t₁, h0, hle, ?_⟩
  by_contra hne'
  set d := |freePath A t₁ - y| with hd
  have hdpos : 0 < d := abs_pos.2 (sub_ne_zero.2 hne')
  set e := min t₁ (d / 4) with he
  have he0 : 0 < e := lt_min hpos (by linarith)
  have het : e ≤ t₁ := min_le_left _ _
  have hed : e ≤ d / 4 := min_le_right _ _
  have hu0 : 0 ≤ t₁ - e := by linarith
  have h1 := freePath_speed hcaus hleg (t₁ - e) t₁ hu0 (by linarith)
  have h2 := hsp (t₁ - e) t₁ hu0 (by linarith)
  rw [hbefore (t₁ - e) hu0 (by linarith), hat, Real.dist_eq] at h2
  rw [Real.dist_eq] at h1
  have := abs_sub_le (freePath A t₁) (freePath A (t₁ - e)) y
  rw [abs_sub_comm] at h1
  linarith

/-- **[BaezaYates1993Searching, Theorem 2.1], over the survey's model of strategies.**
No causal strategy of one robot moving at speed at most 1 from the origin finds every
target `x` with `|x| ≥ 1` within time `c · |x|` for a real `c < 9`. -/
theorem nine_le_of_strategy (hcaus : Causal A)
    (hleg : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0) (c : ℝ)
    (hfind : ∀ y : ℝ, 1 ≤ |y| → ∃ t, 0 ≤ t ∧ t ≤ c * |y| ∧ A y 0 t = y) : 9 ≤ c := by
  refine nine_le_of_trajectory (freePath A) c (freePath_zero hleg) (freePath_speed hcaus hleg) ?_
  intro y hy
  obtain ⟨T, hT0, hTc, hTy⟩ := hfind y hy
  obtain ⟨t, ht0, htT, hty⟩ := freePath_finds hcaus hleg hy hT0 hTy
  exact ⟨t, ht0, htT.trans hTc, hty⟩

/-- The same statement as a non-existence: for every real `c < 9` no strategy achieves
the ratio `c`. -/
theorem no_strategy_below_nine (c : ℝ) (hc : c < 9) :
    ¬ ∃ A : LineStrategy 1, Causal A ∧ (∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0) ∧
      ∀ y : ℝ, 1 ≤ |y| → ∃ t, 0 ≤ t ∧ t ≤ c * |y| ∧ A y 0 t = y := by
  rintro ⟨A, hcaus, hleg, hfind⟩
  linarith [nine_le_of_strategy hcaus hleg c hfind]

end Strategies

/-! ## 5. The survey's obligations for the variant "One robot on a line" -/

/-- Every strategy that solves every instance of `model_line` has `lineRatio ≥ 9`. -/
theorem lineRatio_ge_nine (A : LineStrategy 1)
    (hsol : ∀ w : model_line.World, model_line.admits A w → model_line.Solves A w) :
    (9 : ℝ) ≤ (lineRatio A : ℝ) := by
  have h1 := hsol ⟨1, by norm_num⟩ trivial
  refine nine_le_of_strategy h1.1 (fun y hy i => (hsol ⟨y, hy⟩ trivial).2.1 i)
    (lineRatio A : ℝ) (fun y hy => (hsol ⟨y, hy⟩ trivial).2.2)

/-- **The survey's lower bound for the variant "One robot on a line"**
[BaezaYates1993Searching, Theorem 2.1], in its attained reading: every strategy that
solves every instance of `model_line` has competitive ratio at least `9` in every
instance. -/
theorem obligation_lb_attained : RNeeds.attained model_line 9 := by
  intro alg hsol
  exact ⟨⟨1, by norm_num⟩, lineRatio_ge_nine alg hsol⟩

/-- **The generated obligation `obligation_lb_BaezaYates1993Searching_line_0`**
(`RNeeds model_line 9`), discharged over the hand-written model of
`Survey/LinearSearch.lean`.  Non-vacuous: the doubling strategy solves every instance
(`obligation_BaezaYates1993Searching_line_0`) and its measure is exactly `9`. -/
theorem obligation_lb_BaezaYates1993Searching_line_0 :
    Claims.linear_search.obligation_lb_BaezaYates1993Searching_line_0 model_line rfl :=
  RNeeds.of_attained obligation_lb_attained

/-- **The survey's optimality claim** `obligation_optimal_time_line`: the doubling
strategy has competitive ratio exactly `9` (`doublingStrategy_ratio`), and no strategy
has a smaller one (`obligation_lb_BaezaYates1993Searching_line_0`). -/
theorem obligation_optimal_time_line :
    Claims.linear_search.obligation_optimal_time_line model_line rfl := by
  refine ⟨⟨doublingStrategy, trivial, trivial, trivial, ?_, ⟨⟨1, by norm_num⟩, trivial⟩, ?_⟩,
    obligation_lb_BaezaYates1993Searching_line_0⟩
  · intro w
    show (lineRatio doublingStrategy : ℝ) = 9
    exact_mod_cast doublingStrategy_ratio
  · intro w _
    refine ⟨doublingStrategy_causal, fun i => doublingStrategy_legal i w.1, ?_⟩
    obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches w.1 w.2
    refine ⟨t, ht0, ?_, ht2⟩
    rw [doublingStrategy_ratio]; exact ht1

end MobilityMatters.Variants.LinearSearch.Line
