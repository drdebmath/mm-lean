module

public import MobilityMatters.Formalization.Claims.SymmetricRendezvousSearch.LineOblivious
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Symmetric rendezvous search on the line with oblivious self-distance strategies (hub task #6803)

Hand-written model of `symmetric-rendezvous-search/line-oblivious`, and the quadratic upper bound.
Source: [Georgiou2026Symmetric] (ISAAC 2026, article 29), Section 2.1 (pp. 29:4-29:5) for the model.

**Reading.**  Two robots start at `-d` and `d` on the integer line, `d ≥ 1` known, and make
synchronous unit steps.  A strategy gives, for each distance `i` from the own start, the probability
of moving away from it; the first move from the start is unbiased, because the robots have no common
orientation.  Both robots use the same strategy with independent random numbers (`coins`, a product
probability measure).  The time is the **expected** rendezvous time `E[T_d]`, a Lebesgue integral in
`[0, ∞]`; an algorithm solves an instance when this expectation is finite, which is stronger than
meeting with probability one.  In the model, `size` and `startDistance` are `L = 2d`; `time` is the
expectation rounded up and `cost` its real value (both are read together with `timeBounded`, which
says that the expectation is finite).

**What is not measured.**  `bits = 0` is the memory kept between rounds.  The distance to the own
start and the side, which the robot observes in each round, are sensed input and are not charged.
`edges = 0` is not a measurement: the line is infinite, and no row reads this field.

| Source | Lean | Status |
|---|---|---|
| Section 2.1, equation (1), pp. 29:4-29:5: strategy, run, `T_d`, `E[T_d]`, `R_d` | `Strategy`, `run`, `meetTime`, `expectedTime`, `optimalTime` | DEFINED |
| the survey's model and its assumptions | `model_line_oblivious`, `model_line_oblivious_assumptions` | DEFINED / PROVED |
| Theorem 15, p. 29:12: `U_{d,2d}(a) = O(d²)` | `georgiou2026_theorem15`; `uniformTruncated_expectedTime` (constant `85/4`) | PROVED |
| `R_d = O(d²)`, p. 29:12 | `optimalTime_le` | PROVED |
| the survey's row, `Θ(L²)` (restated 27 Dec 2026) | `georgiou2026_line_oblivious_row` in `LineObliviousLower.lean`; its algorithm `truncatedAlgo`, `truncatedAlgo_time` | PROVED (there) |
| an admitted instance, a solver, a failing algorithm | `model_line_oblivious_distinguishes` | PROVED |
| Theorem 12, p. 29:11: `R_d = Ω(d²)` | `georgiou2026_theorem12_statement`; proof `georgiou2026_theorem12` in `LineObliviousLower.lean` (constant `1/8`) | PROVED (there) |
| Theorem 9 (`R_1`), Theorem 13 (unknown `d`) | none | NOT STATED |

**Proof of Theorem 15.**  The strategy and the statement are the source's; the proof is our own and
is not the source's repeated-trial argument (p. 29:12, by Lemma 11).  An explicit potential of
degree four (`pot4`) drops by at least one per round in expectation, so the expected time is at most
its value at the start, `(85/4) d²`.

**Theorem 12 is stated here and proved in `LineObliviousLower.lean`** (hub task #6811), by our own
potential argument.  The source gives only the backbone of its argument (p. 29:11), and one step does
not follow as written: Lemma 11 gives the *expected* commute time between `0` and `d`, while the
argument uses that a commute shorter than `d²/2` is *unlikely*.  An expectation alone does not give
this; a bound on the spread of the commute time (for example a second moment) is missing.  The proof
in `LineObliviousLower.lean` does not use this step.
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious

open MeasureTheory ProbabilityTheory MobilityMatters.Formalization
open scoped ENNReal unitInterval

/-! ### The model -/

/-- **An oblivious self-distance strategy** (p. 29:5): `away i` is the probability that a robot at
distance `i` from its own start moves away from it; at its start the move is unbiased. -/
structure Strategy where
  /-- the probability of moving away from the own start, at distance `i` from it -/
  away : ℕ → I
  /-- the move from the own start is unbiased -/
  away_zero : (away 0 : ℝ) = 1 / 2

/-- The probability `b_x` that the displacement `x` increases (Section 2.2, p. 29:5). -/
noncomputable def Strategy.up (a : Strategy) (x : ℤ) : I :=
  if 0 ≤ x then a.away x.natAbs else σ (a.away x.natAbs)

/-- One unit step of a robot at displacement `x` with the random number `u`. -/
noncomputable def stepOne (a : Strategy) (x : ℤ) (u : I) : ℤ :=
  if u < a.up x then x + 1 else x - 1

/-- One synchronous round of the two robots, with independent random numbers. -/
noncomputable def stepPair (a : Strategy) (z : ℤ × ℤ) (c : I × I) : ℤ × ℤ :=
  (stepOne a z.1 c.1, stepOne a z.2 c.2)

/-- The random numbers of a run: two per round, one for each robot. -/
abbrev Coins : Type := ℕ → I × I

/-- Their law: all are independent and uniform on `[0, 1]`. -/
noncomputable def coins : Measure Coins := Measure.infinitePi fun _ => (volume : Measure (I × I))

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

/-- The displacements `(X_t, Y_t)` of the two robots from their own starts. -/
noncomputable def run (a : Strategy) (ω : Coins) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | t + 1 => stepPair a (run a ω t) (ω t)

/-- The robots, started at `-d` and `d`, are on the same node: `-d + x = d + y`. -/
def Met (d : ℕ) (z : ℤ × ℤ) : Prop := -(d : ℤ) + z.1 = d + z.2

/-- **The rendezvous time** `T_d = inf {t | X_t = Y_t + 2d}` (equation (1)); `∞` without one. -/
noncomputable def meetTime (d : ℕ) (a : Strategy) (ω : Coins) : ℝ≥0∞ :=
  ⨅ t : ℕ, ⨅ _ : Met d (run a ω t), (t : ℝ≥0∞)

/-- **The expected rendezvous time** `E[T_d(a)]`. -/
noncomputable def expectedTime (d : ℕ) (a : Strategy) : ℝ≥0∞ := ∫⁻ ω, meetTime d a ω ∂coins

/-- The optimum `R_d` of the known-distance setting (p. 29:5). -/
noncomputable def optimalTime (d : ℕ) : ℝ≥0∞ := ⨅ a : Strategy, expectedTime d a

/-- An instance: the robots start at distance `L = 2d`, with `d ≥ 1`. -/
structure LineWorld where
  /-- half the initial distance -/
  d : ℕ
  /-- the robots do not start together -/
  pos : 0 < d

/-- **The model of `symmetric-rendezvous-search/line-oblivious`**.  The distance is known, so an
algorithm gives a strategy for every `d`. -/
noncomputable def model_line_oblivious : Model where
  assumptions := [("domain", "line"), ("memory", "oblivious")]
  World := LineWorld
  Algo := ℕ → Strategy
  goal a w := expectedTime w.d (a w.d) < ∞
  Solves a w := expectedTime w.d (a w.d) < ∞
  team _ := 2
  size w := 2 * w.d
  edges _ := 0
  degree _ := 2
  agents _ := 2
  colours _ := 0
  bits _ _ := 0
  time a w := ⌈(expectedTime w.d (a w.d)).toReal⌉₊
  cost a w := (expectedTime w.d (a w.d)).toReal
  timeBounded a w := expectedTime w.d (a w.d) < ∞
  startDistance w := 2 * w.d

theorem model_line_oblivious_assumptions : model_line_oblivious.assumptions = Claims.symmetric_rendezvous_search.assumptions_line_oblivious := rfl

/-! ### The expected time is at most a potential -/

theorem measurable_stepPair (a : Strategy) :
    Measurable fun p : (ℤ × ℤ) × (I × I) => stepPair a p.1 p.2 := by
  have h : Measurable a.up := Measurable.of_discrete
  have hp : Measurable fun x : ℤ => x + 1 := Measurable.of_discrete
  have hm : Measurable fun x : ℤ => x - 1 := Measurable.of_discrete
  unfold stepPair stepOne
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.ite (measurableSet_lt (by fun_prop) (h.comp (by fun_prop)))
      (hp.comp (by fun_prop)) (hm.comp (by fun_prop))
  · exact Measurable.ite (measurableSet_lt (by fun_prop) (h.comp (by fun_prop)))
      (hp.comp (by fun_prop)) (hm.comp (by fun_prop))

theorem measurable_run (a : Strategy) (t : ℕ) : Measurable fun ω => run a ω t := by
  induction t with
  | zero => exact measurable_const
  | succ t ih => exact (measurable_stepPair a).comp (ih.prodMk (measurable_pi_apply t))

theorem run_congr (a : Strategy) {ω ω' : Coins} (t : ℕ) (h : ∀ s < t, ω s = ω' s) :
    run a ω t = run a ω' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    rw [ih fun s hs => h s (by omega), h t (by omega)]

/-- No rendezvous up to time `t`. -/
def Apart (d : ℕ) (a : Strategy) (t : ℕ) : Set Coins := {ω | ∀ s ≤ t, ¬ Met d (run a ω s)}

theorem measurableSet_apart (d : ℕ) (a : Strategy) (t : ℕ) : MeasurableSet (Apart d a t) := by
  have : Apart d a t = ⋂ s, ⋂ _ : s ≤ t, (fun ω => run a ω s) ⁻¹' {z | ¬ Met d z} := by
    ext ω; simp [Apart]
  rw [this]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
    measurable_run a s (MeasurableSet.of_discrete)

/-- `T_d` is at most the number of times `t` with no rendezvous up to `t`. -/
theorem meetTime_le (d : ℕ) (a : Strategy) (ω : Coins) :
    meetTime d a ω ≤ ∑' t, (Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases h : ∃ t, Met d (run a ω t)
  · refine (iInf₂_le (Nat.find h) (Nat.find_spec h)).trans ?_
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (Nat.find h)))
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
    · simp
    · intro t ht
      refine Set.indicator_of_mem ?_ _
      intro s hs
      exact Nat.find_min h (lt_of_le_of_lt hs (Finset.mem_range.mp ht))
  · push Not at h
    have : (fun t => (Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) ω) = fun _ => 1 := by
      funext t
      exact Set.indicator_of_mem (show ω ∈ Apart d a t from fun s _ => h s) _
    rw [this, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    exact le_top

/-- The random numbers of the rounds before `t` and those of round `t` are independent. -/
theorem past_present (t : ℕ) :
    coins.map (fun ω => ((Finset.range t).restrict ω, ω t)) =
      (coins.map (Finset.range t).restrict).prod volume := by
  have hi : iIndepFun (fun (i : ℕ) (ω : Coins) => ω i) coins :=
    iIndepFun_infinitePi (P := fun _ => (volume : Measure (I × I))) (X := fun _ => id)
      (fun _ => measurable_id)
  have h1 := hi.indepFun_finset (Finset.range t) {t} (by simp) (fun i => measurable_pi_apply i)
  have h2 : IndepFun (Finset.range t).restrict (fun ω : Coins => ω t) coins :=
    h1.comp (φ := id) (ψ := fun p : (({t} : Finset ℕ) → I × I) => p ⟨t, by simp⟩)
      measurable_id (measurable_pi_apply _)
  rw [(indepFun_iff_map_prod_eq_prod_map_map
    (Finset.measurable_restrict _).aemeasurable (measurable_pi_apply t).aemeasurable).mp h2]
  congr 1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure (I × I))) t).map_eq

/-- The Markov property in the form needed: the next round averages over fresh numbers. -/
theorem lintegral_next (d : ℕ) (a : Strategy) (V : ℤ × ℤ → ℝ≥0∞) (t : ℕ) :
    ∫⁻ ω, (Apart d a t).indicator (fun ω => V (run a ω (t + 1))) ω ∂coins =
      ∫⁻ ω, (Apart d a t).indicator (fun ω => ∫⁻ c, V (stepPair a (run a ω t) c)) ω ∂coins := by
  classical
  have hV : Measurable V := Measurable.of_discrete
  let ext : (Finset.range t → I × I) → Coins :=
    fun p s => if h : s ∈ Finset.range t then p ⟨s, h⟩ else (0, 0)
  have hext : Measurable ext := by
    refine measurable_pi_iff.mpr fun s => ?_
    by_cases h : s ∈ Finset.range t
    · have he : (fun p => ext p s) = fun p => p ⟨s, h⟩ := by funext p; exact dite_eq_left h
      rw [he]
      exact measurable_pi_apply _
    · have he : (fun p => ext p s) = fun _ => (0, 0) := by funext p; exact dite_eq_right h
      rw [he]
      exact measurable_const
  have hrun : ∀ ω : Coins, ∀ s ≤ t, run a (ext ((Finset.range t).restrict ω)) s = run a ω s := by
    intro ω s hs
    refine run_congr a s fun r hr => ?_
    have : r < t := by omega
    simp [ext, this]
  have hap : ∀ ω : Coins, ext ((Finset.range t).restrict ω) ∈ Apart d a t ↔ ω ∈ Apart d a t := by
    intro ω
    refine forall_congr' fun s => forall_congr' fun hs => ?_
    rw [hrun ω s hs]
  let F : (Finset.range t → I × I) × (I × I) → ℝ≥0∞ := fun q =>
    (ext ⁻¹' Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) q.1 * V (stepPair a (run a (ext q.1) t) q.2)
  have hF : Measurable F := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_const.indicator (hext (measurableSet_apart d a t))).comp measurable_fst
    · exact hV.comp ((measurable_stepPair a).comp
        ((((measurable_run a t).comp hext).comp measurable_fst).prodMk measurable_snd))
  have hl : ∀ ω, (Apart d a t).indicator (fun ω => V (run a ω (t + 1))) ω =
      F ((Finset.range t).restrict ω, ω t) := by
    intro ω
    by_cases h : ω ∈ Apart d a t
    · have h' := (hap ω).mpr h
      simp only [F, Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h'), one_mul,
        hrun ω t le_rfl, run]
    · have h' := fun x => h ((hap ω).mp x)
      simp only [F, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun x => h' (Set.mem_preimage.mp x)), zero_mul]
  have hr : ∀ ω, (Apart d a t).indicator (fun ω => ∫⁻ c, V (stepPair a (run a ω t) c)) ω =
      ∫⁻ c, F ((Finset.range t).restrict ω, c) := by
    intro ω
    by_cases h : ω ∈ Apart d a t
    · have h' := (hap ω).mpr h
      simp only [F, Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h'), one_mul,
        hrun ω t le_rfl]
    · have h' := fun x => h ((hap ω).mp x)
      simp only [F, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun x => h' (Set.mem_preimage.mp x)), zero_mul, lintegral_zero]
  simp_rw [hl, hr]
  have hres : Measurable ((Finset.range t).restrict : Coins → _) := by fun_prop
  rw [← lintegral_map (f := F) hF (hres.prodMk (measurable_pi_apply t)), past_present,
    lintegral_prod _ hF.aemeasurable,
    lintegral_map (f := fun p => ∫⁻ c, F (p, c)) hF.lintegral_prod_right' hres]

/-- **The potential bound**: if a potential drops by at least one per round, in expectation, until
the rendezvous, then the expected rendezvous time is at most its value at the start. -/
theorem expectedTime_le_potential (d : ℕ) (a : Strategy) (V : ℤ × ℤ → ℝ≥0∞)
    (hV : ∀ z, ¬ Met d z → 1 + ∫⁻ c, V (stepPair a z c) ≤ V z) :
    expectedTime d a ≤ V (0, 0) := by
  have hVm : Measurable V := Measurable.of_discrete
  let one := fun t => ∫⁻ ω, (Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂coins
  let pot := fun t => ∫⁻ ω, (Apart d a t).indicator (fun ω => V (run a ω t)) ω ∂coins
  have hstep : ∀ t, one t + pot (t + 1) ≤ pot t := by
    intro t
    have h1 : pot (t + 1) ≤
        ∫⁻ ω, (Apart d a t).indicator (fun ω => V (run a ω (t + 1))) ω ∂coins := by
      refine lintegral_mono fun ω => ?_
      exact Set.indicator_le_indicator_of_subset
        (show Apart d a (t + 1) ⊆ Apart d a t from fun ω h s hs => h s (Nat.le_succ_of_le hs))
        (fun _ => bot_le) ω
    refine (add_le_add le_rfl h1).trans ?_
    rw [lintegral_next, ← lintegral_add_left
      (measurable_const.indicator (measurableSet_apart d a t))]
    refine lintegral_mono fun ω => ?_
    by_cases h : ω ∈ Apart d a t
    · simp only [Set.indicator_of_mem h]
      exact hV _ (h t le_rfl)
    · simp [Set.indicator_of_notMem h]
  have hsum : ∀ N, (∑ t ∈ Finset.range N, one t) + pot N ≤ pot 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add le_rfl (hstep N)).trans ih
  have h0 : pot 0 ≤ V (0, 0) := by
    calc pot 0 ≤ ∫⁻ _, V (0, 0) ∂coins := by
          refine lintegral_mono fun ω => ?_
          exact Set.indicator_le_self _ _ ω
      _ = V (0, 0) := by simp
  calc expectedTime d a
      ≤ ∫⁻ ω, ∑' t, (Apart d a t).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂coins :=
        lintegral_mono (meetTime_le d a)
    _ = ∑' t, one t := lintegral_tsum fun t =>
        (measurable_const.indicator (measurableSet_apart d a t)).aemeasurable
    _ ≤ V (0, 0) := ENNReal.tsum_le_of_sum_range_le fun N =>
        (le_self_add.trans (hsum N)).trans h0

/-- The average over one robot's random number. -/
theorem lintegral_stepOne (a : Strategy) (x : ℤ) (g : ℤ → ℝ≥0∞) :
    ∫⁻ u : I, g (stepOne a x u) =
      ENNReal.ofReal (a.up x) * g (x + 1) + ENNReal.ofReal (1 - a.up x) * g (x - 1) := by
  rw [← lintegral_add_compl _ (measurableSet_Iio (a := a.up x))]
  congr 1
  · rw [setLIntegral_congr_fun (g := fun _ => g (x + 1)) measurableSet_Iio
      (fun u hu => by simp only [stepOne, ite_eq_left (Set.mem_Iio.mp hu)])]
    rw [setLIntegral_const, unitInterval.volume_Iio, mul_comm]
  · rw [Set.compl_Iio, setLIntegral_congr_fun (g := fun _ => g (x - 1)) measurableSet_Ici
      (fun u hu => by simp only [stepOne, ite_eq_right (not_lt.mpr (Set.mem_Ici.mp hu))])]
    rw [setLIntegral_const, unitInterval.volume_Ici, mul_comm]

theorem lintegral_stepPair (a : Strategy) (z : ℤ × ℤ) (V : ℤ × ℤ → ℝ≥0∞) :
    ∫⁻ c, V (stepPair a z c) = ∫⁻ u : I, ∫⁻ v : I, V (stepOne a z.1 u, stepOne a z.2 v) := by
  have hV : Measurable V := Measurable.of_discrete
  have := (hV.comp ((measurable_stepPair a).comp (measurable_const (a := z) |>.prodMk
    (measurable_id (α := I × I))))).aemeasurable (μ := volume)
  exact lintegral_prod _ this

/-! ### Theorem 15 -/

/-- **The level-`n` uniform truncated strategy** (p. 29:12): `a_i = 1/2` for `i < n`, `a_i = 0` for
`i ≥ n` (and `a_0 = 1/2` always). -/
noncomputable def uniformTruncated (n : ℕ) : Strategy where
  away i := if i < n ∨ i = 0 then ⟨1 / 2, by norm_num, by norm_num⟩ else 0
  away_zero := by simp

/-- The potential, times `n²`, at the displacements `x` and `y = -w`. -/
noncomputable def pot4 (n x w : ℝ) : ℝ :=
  85 / 16 * n ^ 4 - 3 * n ^ 3 * (x + w) - 6 * n ^ 2 * x * w - n ^ 2 * (x ^ 2 + w ^ 2) / 2
    - 3 * n * (x ^ 2 * w + x * w ^ 2) + n * (x ^ 3 + w ^ 3) - 3 / 2 * x ^ 2 * w ^ 2
    + (x ^ 4 + w ^ 4) / 4

theorem pot4_symm (n x w : ℝ) : pot4 n x w = pot4 n w x := by unfold pot4; ring

theorem pot4_one_nonneg {x w : ℝ} (hx : -1 ≤ x) (hx' : x ≤ 1) (hw : -1 ≤ w) (hw' : w ≤ 1)
    (h : x + w ≤ 1) : 0 ≤ pot4 1 x w := by
  obtain ⟨s, hs⟩ : ∃ s, s = x + w := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x * w := ⟨_, rfl⟩
  have e : pot4 1 x w = 85 / 16 - 3 * s - s ^ 2 / 2 + s ^ 3 + s ^ 4 / 4
      - q * ((s + 1) * (s + 5)) - q ^ 2 := by subst hs hq; unfold pot4; ring
  have hs1 : s ≤ 1 := by linarith
  have hs2 : -2 ≤ s := by linarith
  have q1 : q ≤ 1 := by subst hq; nlinarith
  have q2 : -1 ≤ q := by subst hq; nlinarith
  have q3 : 4 * q ≤ s ^ 2 := by subst hs hq; nlinarith [sq_nonneg (x - w)]
  have q4 : -s - 1 ≤ q := by subst hs hq; nlinarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hB : 0 ≤ 69 / 16 - 3 * s - s ^ 2 / 2 + s ^ 3 + s ^ 4 / 4 := by
    nlinarith [sq_nonneg (s ^ 2 + 2 * s - 3), sq_nonneg (s - 1), sq_nonneg (s + 1),
      mul_nonneg (sub_nonneg.mpr hs1) (by linarith : (0 : ℝ) ≤ s + 2),
      mul_nonneg (sq_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ s + 2)]
  rw [e]
  rcases le_total s (-1) with h1 | h1
  · have : q * ((s + 1) * (s + 5)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    linarith
  · have hK : 0 ≤ (s + 1) * (s + 5) := mul_nonneg (by linarith) (by linarith)
    rcases le_total q 0 with h0 | h0
    · have : q * ((s + 1) * (s + 5)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hK
      linarith
    · have a1 : q * ((s + 1) * (s + 5)) ≤ s ^ 2 / 4 * ((s + 1) * (s + 5)) :=
        mul_le_mul_of_nonneg_right (by linarith) hK
      have a2 : q ^ 2 ≤ (s ^ 2 / 4) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
      have a3 : 0 ≤ (1 - s) * (85 + 37 * s + 9 * s ^ 2 + s ^ 3) := by
        refine mul_nonneg (by linarith) ?_
        nlinarith [mul_nonneg (sq_nonneg s) (by linarith : (0 : ℝ) ≤ s + 2)]
      nlinarith

theorem pot4_nonneg {n x w : ℝ} (hn : 0 < n) (hx : -n ≤ x) (hx' : x ≤ n) (hw : -n ≤ w)
    (hw' : w ≤ n) (h : x + w ≤ n) : 0 ≤ pot4 n x w := by
  have e : pot4 n x w = n ^ 4 * pot4 1 (x / n) (w / n) := by
    unfold pot4; field_simp
  rw [e]
  refine mul_nonneg (by positivity) (pot4_one_nonneg ?_ ?_ ?_ ?_ ?_)
  · rw [le_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]; linarith
  · rw [le_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]; linarith
  · rw [← add_div, div_le_iff₀ hn]; linarith

/-- The states the truncated run can reach (`n` is the level and the initial distance `2d`). -/
def Inv (n : ℕ) (z : ℤ × ℤ) : Prop :=
  -(n : ℤ) ≤ z.1 ∧ z.1 ≤ n ∧ -(n : ℤ) ≤ z.2 ∧ z.2 ≤ n ∧ (z.1 + z.2) % 2 = 0 ∧ z.1 - z.2 ≤ n

/-- The real potential of a state. -/
noncomputable def potR (n : ℕ) (z : ℤ × ℤ) : ℝ := pot4 n z.1 (-z.2) / (n : ℝ) ^ 2

open Classical in
/-- The potential: `potR` on the reachable states, `∞` elsewhere. -/
noncomputable def pot (n : ℕ) (z : ℤ × ℤ) : ℝ≥0∞ :=
  if Inv n z then ENNReal.ofReal (potR n z) else ∞

theorem pot_of_inv {n : ℕ} {z : ℤ × ℤ} (h : Inv n z) : pot n z = ENNReal.ofReal (potR n z) :=
  ite_eq_left h

theorem potR_nonneg {n : ℕ} (hn : 0 < n) {z : ℤ × ℤ} (h : Inv n z) : 0 ≤ potR n z := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : -(n : ℝ) ≤ z.1 := by exact_mod_cast h1
  have h2' : (z.1 : ℝ) ≤ n := by exact_mod_cast h2
  have h3' : -(n : ℝ) ≤ z.2 := by exact_mod_cast h3
  have h4' : (z.2 : ℝ) ≤ n := by exact_mod_cast h4
  have h6' : (z.1 : ℝ) - z.2 ≤ n := by exact_mod_cast h6
  exact div_nonneg (pot4_nonneg hn' h1' h2' (by linarith) (by linarith) (by linarith))
    (by positivity)

theorem up_mid {n : ℕ} {x : ℤ} (h1 : -(n : ℤ) < x) (h2 : x < n) :
    ((uniformTruncated n).up x : ℝ) = 1 / 2 := by
  have h : x.natAbs < n ∨ x.natAbs = 0 := by omega
  unfold Strategy.up uniformTruncated
  simp only [h, ite_true]
  split_ifs
  · rfl
  · rw [unitInterval.coe_symm_eq]; norm_num

theorem up_top {n : ℕ} (hn : 0 < n) : ((uniformTruncated n).up (n : ℤ) : ℝ) = 0 := by
  have h : ¬ ((n : ℤ).natAbs < n ∨ (n : ℤ).natAbs = 0) := by omega
  have h0 : (0 : ℤ) ≤ n := by omega
  unfold Strategy.up uniformTruncated
  simp only [h, h0, ite_true, ite_false]
  rfl

theorem up_bot {n : ℕ} (hn : 0 < n) : ((uniformTruncated n).up (-(n : ℤ)) : ℝ) = 1 := by
  have h : ¬ ((-(n : ℤ)).natAbs < n ∨ (-(n : ℤ)).natAbs = 0) := by omega
  have h0 : ¬ (0 : ℤ) ≤ -n := by omega
  unfold Strategy.up uniformTruncated
  simp only [h, h0, ite_false]
  simp

theorem avg_mid {a : Strategy} {x : ℤ} (h : (a.up x : ℝ) = 1 / 2) {g : ℤ → ℝ≥0∞} {p m : ℝ}
    (hp : g (x + 1) = ENNReal.ofReal p) (hm : g (x - 1) = ENNReal.ofReal m) (hp0 : 0 ≤ p)
    (hm0 : 0 ≤ m) : ∫⁻ u : I, g (stepOne a x u) = ENNReal.ofReal ((p + m) / 2) := by
  rw [lintegral_stepOne, h, hp, hm, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by linarith)]
  congr 1; ring

theorem avg_top {a : Strategy} {x : ℤ} (h : (a.up x : ℝ) = 0) (g : ℤ → ℝ≥0∞) :
    ∫⁻ u : I, g (stepOne a x u) = g (x - 1) := by
  rw [lintegral_stepOne, h]; simp

theorem avg_bot {a : Strategy} {x : ℤ} (h : (a.up x : ℝ) = 1) (g : ℤ → ℝ≥0∞) :
    ∫⁻ u : I, g (stepOne a x u) = g (x + 1) := by
  rw [lintegral_stepOne, h]; simp

theorem finish {n : ℕ} (hn : 0 < n) {z : ℤ × ℤ} (hz : Inv n z) {r : ℝ} (hr : 0 ≤ r)
    (h : (n : ℝ) ^ 2 + r * (n : ℝ) ^ 2 ≤ pot4 n z.1 (-z.2)) :
    1 + ENNReal.ofReal r ≤ pot n z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pot_of_inv hz, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) hr]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold potR
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **The potential drops by at least one per round** until the rendezvous. -/
theorem pot_step {d : ℕ} (hd : 0 < d) (z : ℤ × ℤ) (hz : ¬ Met d z) :
    1 + ∫⁻ c, pot (2 * d) (stepPair (uniformTruncated (2 * d)) z c) ≤ pot (2 * d) z := by
  by_cases hi : Inv (2 * d) z
  swap
  · rw [show pot (2 * d) z = ∞ from ite_eq_right hi]; exact le_top
  obtain ⟨n, hn⟩ : ∃ n, n = 2 * d := ⟨_, rfl⟩
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨x, y⟩ := z
  have hlt : x - y ≤ n - 2 := by
    obtain ⟨-, -, -, -, h5, h6⟩ := hi
    simp only [Met] at hz h5 h6
    omega
  rw [← hn] at hi ⊢
  have hi' := hi
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hi'
  simp only at h1 h2 h3 h4 h5
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnp : (0 : ℝ) < n := by linarith
  have hltR : (x : ℝ) - y ≤ n - 2 := by exact_mod_cast hlt
  have h3R : -(n : ℝ) ≤ y := by exact_mod_cast h3
  have h2R : (x : ℝ) ≤ n := by exact_mod_cast h2
  have h1R : -(n : ℝ) ≤ x := by exact_mod_cast h1
  have h4R : (y : ℝ) ≤ n := by exact_mod_cast h4
  rw [lintegral_stepPair]
  have inv : ∀ x' y' : ℤ, (x' = x + 1 ∨ x' = x - 1) → (y' = y + 1 ∨ y' = y - 1) →
      -(n : ℤ) ≤ x' → x' ≤ n → -(n : ℤ) ≤ y' → y' ≤ n → Inv n (x', y') := by
    intro x' y' hx hy a b c e
    refine ⟨a, b, c, e, ?_, ?_⟩ <;> simp only <;> omega
  -- the inner average, for a next displacement `x'` of the first robot
  have inner : ∀ x' : ℤ, (x' = x + 1 ∨ x' = x - 1) → -(n : ℤ) ≤ x' → x' ≤ n →
      ∃ r : ℝ, 0 ≤ r ∧
        ∫⁻ v : I, pot n (x', stepOne (uniformTruncated n) y v) = ENNReal.ofReal r ∧
        ((-(n : ℤ) < y ∧ y < n ∧ r = (potR n (x', y + 1) + potR n (x', y - 1)) / 2) ∨
          (y = n ∧ r = potR n (x', y - 1)) ∨ (y = -n ∧ r = potR n (x', y + 1))) := by
    intro x' hx a b
    rcases eq_or_ne y n with hy | hy
    · have i1 := inv x' (y - 1) hx (Or.inr rfl) a b (by omega) (by omega)
      refine ⟨_, potR_nonneg hn0 i1, ?_, Or.inr (Or.inl ⟨hy, rfl⟩)⟩
      rw [avg_top (by rw [hy]; exact up_top hn0) (fun y' => pot n (x', y')), pot_of_inv i1]
    rcases eq_or_ne y (-n) with hy' | hy'
    · have i1 := inv x' (y + 1) hx (Or.inl rfl) a b (by omega) (by omega)
      refine ⟨_, potR_nonneg hn0 i1, ?_, Or.inr (Or.inr ⟨hy', rfl⟩)⟩
      rw [avg_bot (by rw [hy']; exact up_bot hn0) (fun y' => pot n (x', y')), pot_of_inv i1]
    · have i1 := inv x' (y + 1) hx (Or.inl rfl) a b (by omega) (by omega)
      have i2 := inv x' (y - 1) hx (Or.inr rfl) a b (by omega) (by omega)
      have p1 := potR_nonneg hn0 i1
      have p2 := potR_nonneg hn0 i2
      refine ⟨_, by linarith, ?_, Or.inl ⟨by omega, by omega, rfl⟩⟩
      exact avg_mid (up_mid (by omega) (by omega)) (g := fun y' => pot n (x', y'))
        (pot_of_inv i1) (pot_of_inv i2) p1 p2
  let G : ℤ → ℝ≥0∞ := fun x' => ∫⁻ v : I, pot n (x', stepOne (uniformTruncated n) y v)
  change 1 + ∫⁻ u : I, G (stepOne (uniformTruncated n) x u) ≤ _
  have clear : ∀ p : ℝ, p / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = p := fun p =>
    div_mul_cancel₀ p (by positivity)
  rcases eq_or_ne x n with hx | hx
  · obtain ⟨r, r0, hr, hc⟩ := inner (x - 1) (Or.inr rfl) (by omega) (by omega)
    rw [avg_top (by rw [hx]; exact up_top hn0) G, show G (x - 1) = _ from hr]
    refine finish hn0 hi r0 ?_
    have hxR : (x : ℝ) = n := by exact_mod_cast hx
    have hy2 : (2 : ℝ) ≤ y := by linarith
    rcases hc with ⟨-, -, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, -⟩
    · simp only [potR, div_mul_eq_mul_div, add_mul, clear]
      push_cast
      rw [hxR]
      unfold pot4
      nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr h4R),
        mul_nonneg hnp.le (mul_nonneg (sub_nonneg.mpr hy2) (sub_nonneg.mpr h4R)),
        mul_nonneg hnp.le (mul_nonneg hnp.le (sub_nonneg.mpr hy2)),
        mul_nonneg hnp.le (sub_nonneg.mpr hnR)]
    · have hyR : (y : ℝ) = n := by exact_mod_cast hy
      simp only [potR, clear]
      push_cast
      rw [hxR, hyR]
      unfold pot4
      nlinarith [mul_nonneg hnp.le (mul_nonneg hnp.le (sub_nonneg.mpr hnR)),
        mul_nonneg hnp.le (sub_nonneg.mpr hnR)]
    · omega
  rcases eq_or_ne x (-n) with hx' | hx'
  · obtain ⟨r, r0, hr, hc⟩ := inner (x + 1) (Or.inl rfl) (by omega) (by omega)
    rw [avg_bot (by rw [hx']; exact up_bot hn0) G, show G (x + 1) = _ from hr]
    refine finish hn0 hi r0 ?_
    have hxR : (x : ℝ) = -n := by exact_mod_cast hx'
    rcases hc with ⟨-, -, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · simp only [potR, div_mul_eq_mul_div, add_mul, clear]
      push_cast
      rw [hxR]
      unfold pot4
      nlinarith
    · have hyR : (y : ℝ) = n := by exact_mod_cast hy
      simp only [potR, clear]
      push_cast
      rw [hxR, hyR]
      unfold pot4
      nlinarith
    · have hyR : (y : ℝ) = -n := by exact_mod_cast hy
      simp only [potR, clear]
      push_cast
      rw [hxR, hyR]
      unfold pot4
      nlinarith [mul_nonneg hnp.le (mul_nonneg hnp.le (sub_nonneg.mpr hnR)),
        mul_nonneg hnp.le (sub_nonneg.mpr hnR)]
  · obtain ⟨r, r0, hr, hc⟩ := inner (x + 1) (Or.inl rfl) (by omega) (by omega)
    obtain ⟨m, m0, hm, hc'⟩ := inner (x - 1) (Or.inr rfl) (by omega) (by omega)
    rw [avg_mid (up_mid (by omega) (by omega)) (g := G) hr hm r0 m0]
    refine finish hn0 hi (by linarith) ?_
    rcases hc with ⟨c1, c2, rfl⟩ | ⟨hy, rfl⟩ | ⟨hy, rfl⟩
    · rcases hc' with ⟨-, -, rfl⟩ | ⟨hy, -⟩ | ⟨hy, -⟩
      · simp only [potR, div_mul_eq_mul_div, add_mul, clear]
        push_cast
        unfold pot4
        nlinarith
      · omega
      · omega
    · rcases hc' with ⟨-, c2, -⟩ | ⟨-, rfl⟩ | ⟨hy', -⟩
      · omega
      · have hyR : (y : ℝ) = n := by exact_mod_cast hy
        simp only [potR, div_mul_eq_mul_div, add_mul, clear]
        push_cast
        rw [hyR]
        unfold pot4
        nlinarith
      · omega
    · have hyR : (y : ℝ) = -n := by exact_mod_cast hy
      have hx2 : (x : ℝ) ≤ -2 := by linarith
      rcases hc' with ⟨c1, -, -⟩ | ⟨hy', -⟩ | ⟨-, rfl⟩
      · omega
      · omega
      · simp only [potR, div_mul_eq_mul_div, add_mul, clear]
        push_cast
        rw [hyR]
        unfold pot4
        have e1 : (0 : ℝ) ≤ -2 - x := by linarith
        have e2 : (0 : ℝ) ≤ n + x := by linarith
        nlinarith [mul_nonneg e1 e2, mul_nonneg hnp.le (mul_nonneg e1 e2),
          mul_nonneg hnp.le (mul_nonneg hnp.le e1), mul_nonneg hnp.le (sub_nonneg.mpr hnR)]

/-- **[Georgiou2026Symmetric], Theorem 15 (p. 29:12)**, with an explicit constant: the level-`2d`
uniform truncated strategy meets in expected time at most `(85/4) d²`. -/
theorem uniformTruncated_expectedTime {d : ℕ} (hd : 0 < d) :
    expectedTime d (uniformTruncated (2 * d)) ≤ ENNReal.ofReal (85 / 4 * (d : ℝ) ^ 2) := by
  refine (expectedTime_le_potential d _ (pot (2 * d)) (pot_step hd)).trans ?_
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [pot_of_inv (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold potR pot4
  push_cast
  field_simp
  ring

/-- **Theorem 15 as the source states it**: `U_{d,2d}(a) = O(d²)`. -/
theorem georgiou2026_theorem15 : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d →
    expectedTime d (uniformTruncated (2 * d)) ≤ ENNReal.ofReal (C * (d : ℝ) ^ 2) :=
  ⟨85 / 4, by norm_num, fun _ hd => uniformTruncated_expectedTime hd⟩

/-- Hence `R_d = O(d²)` (Section 4.4, by Lemma 4). -/
theorem optimalTime_le {d : ℕ} (hd : 0 < d) :
    optimalTime d ≤ ENNReal.ofReal (85 / 4 * (d : ℝ) ^ 2) :=
  (iInf_le _ _).trans (uniformTruncated_expectedTime hd)

/-- **[Georgiou2026Symmetric], Theorem 12 (p. 29:11)**, the statement: `R_d = Ω(d²)`, for every
strategy, also one that depends on `d`.  Proved as `georgiou2026_theorem12` in
`LineObliviousLower.lean`; the module docstring records the gap in the source's sketch. -/
def georgiou2026_theorem12_statement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ENNReal.ofReal (c * (d : ℝ) ^ 2) ≤ optimalTime d

/-! ### The survey's row, and a failing algorithm -/

/-- The algorithm of Theorem 15: for the known `d`, the level-`2d` uniform truncated strategy. -/
noncomputable def truncatedAlgo : ℕ → Strategy := fun d => uniformTruncated (2 * d)

theorem truncatedAlgo_solves (w : LineWorld) : model_line_oblivious.Solves truncatedAlgo w :=
  lt_of_le_of_lt (uniformTruncated_expectedTime w.pos) ENNReal.ofReal_lt_top

/-- The row's algorithm has the source's bound in the model's time measures. -/
theorem truncatedAlgo_time (w : LineWorld) :
    model_line_oblivious.timeBounded truncatedAlgo w ∧
      model_line_oblivious.cost truncatedAlgo w ≤ 85 / 4 * (w.d : ℝ) ^ 2 ∧
      model_line_oblivious.time truncatedAlgo w ≤ 22 * w.d ^ 2 := by
  have h : (expectedTime w.d (truncatedAlgo w.d)).toReal ≤ 85 / 4 * (w.d : ℝ) ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (uniformTruncated_expectedTime w.pos)
  refine ⟨truncatedAlgo_solves w, h, Nat.ceil_le.mpr (h.trans ?_)⟩
  push_cast
  nlinarith [sq_nonneg (w.d : ℝ)]

/-- The strategy that always returns at once stays within distance 1 of its start (almost surely),
so it never meets from distance `2d ≥ 4`: its expected time is infinite. -/
theorem homebody_expectedTime {d : ℕ} (hd : 2 ≤ d) :
    expectedTime d (uniformTruncated 1) = ∞ := by
  have hne : ∀ᵐ ω ∂coins, ∀ t, (ω t).1 ≠ 1 ∧ (ω t).2 ≠ 1 := by
    rw [ae_all_iff]
    intro t
    have hq : QuasiMeasurePreserving (fun ω : Coins => ω t) coins volume :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure (I × I)))
        t).quasiMeasurePreserving
    have h1 : ∀ᵐ c : I × I, c.1 ≠ 1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 1)
    have h2 : ∀ᵐ c : I × I, c.2 ≠ 1 :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 1)
    exact QuasiMeasurePreserving.ae hq (h1.and h2)
  have one : ∀ (x : ℤ) (u : I), u ≠ 1 → -1 ≤ x → x ≤ 1 →
      -1 ≤ stepOne (uniformTruncated 1) x u ∧ stepOne (uniformTruncated 1) x u ≤ 1 := by
    intro x u hu a b
    obtain rfl | rfl | rfl : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    · have : (uniformTruncated 1).up (-1) = 1 := Subtype.ext (by simpa using up_bot one_pos)
      simp [stepOne, this, lt_of_le_of_ne unitInterval.le_one' hu]
    · unfold stepOne; split_ifs <;> simp
    · have : (uniformTruncated 1).up 1 = 0 := Subtype.ext (by simpa using up_top one_pos)
      simp [stepOne, this]
  have : ∀ᵐ ω ∂coins, meetTime d (uniformTruncated 1) ω = ∞ := by
    filter_upwards [hne] with ω hω
    have hb : ∀ t, (-1 ≤ (run (uniformTruncated 1) ω t).1 ∧ (run (uniformTruncated 1) ω t).1 ≤ 1) ∧
        (-1 ≤ (run (uniformTruncated 1) ω t).2 ∧ (run (uniformTruncated 1) ω t).2 ≤ 1) := by
      intro t
      induction t with
      | zero => simp [run]
      | succ t ih =>
        exact ⟨one _ _ (hω t).1 ih.1.1 ih.1.2, one _ _ (hω t).2 ih.2.1 ih.2.2⟩
    unfold meetTime
    simp only [iInf_eq_top]
    intro t ht
    have := hb t
    simp only [Met] at ht
    omega
  unfold expectedTime
  rw [lintegral_congr_ae this]
  simp

/-- The model separates algorithms: one admitted instance, one solver, one failing algorithm. -/
theorem model_line_oblivious_distinguishes :
    ∃ w : LineWorld, model_line_oblivious.admits truncatedAlgo w ∧
      model_line_oblivious.Solves truncatedAlgo w ∧
      ¬ model_line_oblivious.Solves (fun _ => uniformTruncated 1) w :=
  ⟨⟨2, two_pos⟩, trivial, truncatedAlgo_solves _, fun h =>
    (ne_of_lt h) (homebody_expectedTime le_rfl)⟩

end MobilityMatters.Survey.SymmetricRendezvousSearch.LineOblivious
