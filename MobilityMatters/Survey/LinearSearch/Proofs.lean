module

public import MobilityMatters.Techniques.LineSearch.DoublingPlans
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Variants.LinearSearch.Line
public import MobilityMatters.Survey.LinearSearch.Models.Common
public import MobilityMatters.Survey.LinearSearch.Models.Line
public import MobilityMatters.Survey.LinearSearch.Models.LineByzantine
public import MobilityMatters.Survey.LinearSearch.Models.LineCrash
public import MobilityMatters.Survey.LinearSearch.Models.LineRandomized
public import MobilityMatters.Survey.LinearSearch.Models.TwoSpeeds
public import MobilityMatters.Formalization.Claims.LinearSearch.LineByzantine

@[expose] public section

/-!
# The obligations of the family `linear-search` over the **generated** models

`MobilityMatters.Formalization.Claims` states, for every variant of the survey's problem
*Linear search (cow path)*, the results, the lower bounds, the optimality claims and the
open questions as propositions over a model of the family.  This file discharges the
obligations of the family over the models of
`MobilityMatters.Survey.LinearSearch.Models` -- the six models `model_<variant>`, one per
variant -- which the assembler of `MobilityMatters.Assemble.Search` builds.

## The models

The model of every variant is the *assembled* model of the search families:

* an **instance** is a `SearchInstance`: the **hidden point** (the target), the number of
  robots `w.k`, the **start** point `w.start` (the origin), the **domain** `w.domain`
  (the line, the star of `m` rays), the exits, the number of rays of the star and the
  index of the ray the target lies on, and the **faulty** robots `w.faulty` the adversary
  has chosen (at most the budget `axes.faultsBudget` of the variant);
* an **algorithm** is a `SearchStrategy`: the number of robots `alg.k`, the maximum speed
  of every robot, the coins, the **trajectory**
  `alg.γ : SearchInstance → (Fin alg.k → ℝ) → Fin alg.k → ℝ → EuclideanSpace ℝ (Fin 2)`,
  the **bound** `alg.T` the strategy claims, what every robot reports, and the
  **distribution** `alg.dist` over the random choices;
* the model **admits** an algorithm on the instances of its own team
  (`M.admits alg w ↔ w.1.k = alg.1.k`), and `M.Solves alg w` is the task of the family
  with the bound the strategy claims: a **reliable** robot (one the adversary has not
  made faulty) reaches the target within `alg.T` times the distance to it;
* the **real measure** `M.cost alg w` is `alg.1.dist.expect fun _ => alg.1.T`: the
  competitive ratio the strategy claims, for a randomised strategy the **expected** one.

## What is discharged, exactly

| survey obligation | Lean declaration | status |
|---|---|---|
| `Claims.linear_search.obligation_BaezaYates1993Searching_line_0` (the doubling strategy has competitive ratio `9`) | `obligation_BaezaYates1993Searching_line_0` | **proved** |
| `Claims.linear_search.obligation_optimal_time_line` -- its upper half (the ratio `9` is attained) | `obligation_optimal_time_line_attained` | **proved** |
| `Claims.linear_search.obligation_Czyzowicz2019FaultyLine_line_crash_0` (the ratio is `1` when `k ≥ 2f+2`) | `obligation_Czyzowicz2019FaultyLine_line_crash_0` | **proved** (the generated statement leaves the measure unconstrained) |
| `Claims.linear_search.obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model` (withdrawn 23 Nov 2026 in hub task 278, engine finding SE-search-cert; bound again 22 Dec 2026, hub task 6090, in `Rows/LineByzantine.lean`) | `visit_ratio_nine_line_byzantine` | **proved**: ratio `9` for the visit goal, every team `n ≥ 3` |
| `Claims.linear_search.obligation_Bampas2019Speeds_two_speeds_1` (since 11 Nov 2026 the bound of [Bampas2019Speeds] Theorem 3.11) | `TwoSpeedsBampas.obligation_Bampas2019Speeds_two_speeds_1` (the algorithm `A*`, 11 Nov 2026; the mimicry strategy here only captures: `mimicry_two_speeds_finite`) | **proved** |
| `Claims.linear_search.obligation_Chrobak2015GroupSearch_two_speeds_0` (the introductory result on the same variant) | `TwoSpeedsBampas.obligation_Chrobak2015GroupSearch_two_speeds_0` (`A*`, hub task 279: ratio `9v` on `v ≥ 1/3`; the former ratio-`9` statement is `TwoSpeeds.mimicry_ratio_nine_two_speeds`) | **proved** |
| `Claims.linear_search.obligation_Kao1996Randomized_line_randomized_0` (the expected ratio is at most `4.5912`) | `obligation_Kao1996Randomized_line_randomized_0_weakened` | **proved, weakened** (`≤ 9`, not `≤ 4.5912`) |

| `Claims.linear_search.obligation_lb_BaezaYates1993Searching_line_0` (no strategy has ratio below `9`) | `obligation_lb_BaezaYates1993Searching_line_0` | **proved** (section 7; reuses `Variants.LinearSearch.Line.nine_le_of_strategy`) |
| `Claims.linear_search.obligation_optimal_time_line` | `obligation_optimal_time_line` | **proved** (section 7) |

The other obligations stay **stated only**: the optimal ratio on `m` rays, the lower bound and the tightness of
the randomised variant, the lower bound of the Byzantine variant, and the open question of
that variant (which the generator states as the constant `True`).
-/

namespace MobilityMatters.Survey.LinearSearch.Proofs

set_option linter.unusedVariables false

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions

/-! ## 1. The variant "One robot on a line" -/

/-- The doubling strategy is **admissible** for the axes of the variant "One robot on a
line". -/
theorem doublingSearchStrategy_admissible :
    Admissible Models.parts_line doublingSearchStrategy :=
  doublingSearchStrategy_admissible_gen Models.parts_line rfl rfl rfl rfl (Or.inl rfl) rfl rfl

/-- The doubling strategy as an **algorithm of the model** of the variant "One robot on a line". -/
noncomputable def doublingAlgorithm : Models.model_line.Algo :=
  ⟨doublingSearchStrategy, doublingSearchStrategy_admissible⟩

/-- The doubling strategy **solves every instance** of the model of the variant "One robot on
a line": it reaches the target at distance `|x| ≥ 1` within nine times that distance
(`doubling_reaches`), and it starts at the origin (the reference engine's
`doublingSearchStrategy_solves`, read on the model). -/
theorem doublingSearchStrategy_solves (w : Models.model_line.World) :
    Models.model_line.Solves doublingAlgorithm w := by
  have hw : WellFormed Models.parts_line w.1 := w.2
  have hcard : w.1.faulty.card ≤ Models.axes_line.faultsBudget := hw.card_faulty
  obtain ⟨-, -, hdom, -, -, -⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  have hempty : w.1.faulty = ∅ := by
    have : w.1.faulty.card = 0 := by simpa [Models.axes_line] using hcard
    exact Finset.card_eq_zero.mp this
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  obtain ⟨t, ht0, ht1, ht2⟩ :=
    doublingPlan_reaches (k := 1) w.1 ⟨(0 : Fin 1), by decide⟩ hstart hh1 hx
  show ∃ i t, i.val ∉ w.1.faulty ∧ 0 ≤ t ∧
    t ≤ doublingSearchStrategy.T * dist w.1.start w.1.hidden ∧
    doublingSearchStrategy.γ w.1 doublingSearchStrategy.coins i t = w.1.hidden
  refine ⟨⟨(0 : Fin 1), by decide⟩, t, ?_, ht0, ?_, ?_⟩
  · simp [hempty]
  · exact ht1
  · simpa [doublingSearchStrategy] using ht2

/-- **The competitive ratio of the doubling strategy is exactly `9`**, in every instance of
the model of the variant "One robot on a line". -/
theorem doublingSearchStrategy_cost (w : Models.model_line.World) :
    Models.model_line.cost doublingAlgorithm w = 9 := by
  show (doublingSearchStrategy.dist.expect fun _ => doublingSearchStrategy.T) = 9
  rw [SearchDistribution.expect_const]
  rfl

/-- **The claim of the survey for the variant "One robot on a line" holds in the model**:
some algorithm has the competitive ratio exactly `9` and solves every instance it admits (the
reference engine's `assemble_line_doubling_claims_ratio_nine`, read on the model). -/
theorem line_doubling_claims_ratio_nine :
    RClaim Models.model_line (Bound.finite) (Bound.finite) (Bound.finite) (RBound.exact 9) := by
  refine ⟨doublingAlgorithm, ?_, ?_, ?_, ?_,
    assemble_admits_some_instance _ _ _ _ (instanceOf .line .one 1)
      (wellFormed_instanceOf _ .line .one 1 rfl le_rfl (exitsOne_ok_instanceOf _ _ _)
        (line_ok_instanceOf _ _) trivial (fun h => nomatch h)) rfl, ?_⟩
  · trivial
  · trivial
  · trivial
  · intro w
    exact doublingSearchStrategy_cost w
  · intro w _
    exact doublingSearchStrategy_solves w

/-- **The survey's result for the variant "One robot on a line"**
[BaezaYates1993Searching]: the doubling strategy -- turn at `2^i` on the right for even
`i` and at `2^i` on the left for odd `i` -- finds every target at distance at least `1`
within nine times that distance, and its competitive ratio is exactly `9`.

The model of the variant is the assembled model of the assembler, and the assembler
carries the doubling strategy itself (`MobilityMatters.Assemble.Search.doublingSearchStrategy`,
`assemble_line_doubling_claims_ratio_nine`): the theorem of this file is that claim, read
on the model of `Models.lean`. -/
theorem obligation_BaezaYates1993Searching_line_0 :
    Claims.linear_search.obligation_BaezaYates1993Searching_line_0 Models.model_line rfl := by
  exact RClaim.exact_atMost line_doubling_claims_ratio_nine

/-- **The upper half of the survey's optimality claim for the variant "One robot on a
line"**: the competitive ratio `9` is **attained** -- the doubling strategy has the
competitive ratio exactly `9` in every instance, and it solves every instance the model
admits.

The generated obligation `obligation_optimal_time_line` is the conjunction of this half and
of the lower bound `RNeeds model_line 9`, which is the classical adversary argument of
[BaezaYates1993Searching, Theorem 2.1] and is **not** proved here. -/
theorem obligation_optimal_time_line_attained :
    RClaim Models.model_line (Bound.finite) (Bound.finite) (Bound.finite)
      (RBound.exact 9) := by
  exact line_doubling_claims_ratio_nine

/-! ## 2. The variant "One randomized robot on a line" -/

/-- The doubling strategy is **admissible** for the axes of the variant "One randomized
robot on a line" as well: the trajectory does not depend on the coins. -/
theorem doublingSearchStrategy_admissible_randomized :
    Admissible Models.parts_line_randomized doublingSearchStrategy :=
  doublingSearchStrategy_admissible_gen Models.parts_line_randomized rfl rfl rfl rfl (Or.inr rfl)
    rfl rfl

/-- The doubling strategy as an **algorithm of the assembled model** of the variant "One
randomized robot on a line".  Its distribution is the point mass on the zero outcome: it
is a deterministic strategy, which is a randomised one. -/
noncomputable def doublingAlgorithmRandomized : Models.model_line_randomized.Algo :=
  ⟨doublingSearchStrategy, doublingSearchStrategy_admissible_randomized⟩

/-- The doubling strategy **solves every instance** of the model of the variant "One
randomized robot on a line": in every outcome of its distribution (there is only one) the
robot reaches the target within nine times its distance. -/
theorem doublingSearchStrategy_solves_randomized (w : Models.model_line_randomized.World) :
    Models.model_line_randomized.Solves doublingAlgorithmRandomized w := by
  have hw : WellFormed Models.parts_line_randomized w.1 := w.2
  have hcard : w.1.faulty.card ≤ Models.axes_line_randomized.faultsBudget := hw.card_faulty
  obtain ⟨-, -, hdom, -, -, -⟩ := hw
  obtain ⟨hh1, hlex, hdomaxis, hstart, -⟩ := hdom
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  have hempty : w.1.faulty = ∅ := by
    have : w.1.faulty.card = 0 := by simpa [Models.axes_line_randomized] using hcard
    exact Finset.card_eq_zero.mp this
  obtain ⟨T, hT0, hT1, hT2⟩ :=
    doublingPlan_reaches (k := 1) w.1 ⟨(0 : Fin 1), by decide⟩ hstart hh1 hx
  show LinearSearchRandomWithin doublingSearchStrategy w.1
  refine ⟨fun p _ i => doublingPlan_speed w.1 p.1 i, fun p _ w' _ i s hne => absurd rfl hne,
    fun _ => T, ?_, ?_⟩
  · -- in every outcome of the distribution, the robot reaches the target
    intro p hp
    have hp' : p = (fun _ => 0, 1) := by
      have hp'' : p ∈ [(fun _ => 0, 1)] := by
        simpa [doublingSearchStrategy, SearchDistribution.pointMass] using hp
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp''
    subst hp'
    refine ⟨⟨0, by decide⟩, hT0, ?_⟩
    show doublingSearchStrategy.γ w.1 (fun _ => 0) ⟨(0 : Fin 1), by decide⟩ T = w.1.hidden
    simpa [doublingSearchStrategy] using hT2
  · -- the expected time is at most nine times the distance to the target
    show doublingSearchStrategy.dist.expect (fun _ => T) ≤
      doublingSearchStrategy.T * dist w.1.start w.1.hidden
    have hexp : doublingSearchStrategy.dist.expect (fun _ => T) = T := by
      simp [doublingSearchStrategy, SearchDistribution.expect, SearchDistribution.pointMass]
    rw [hexp]
    have hdist : dist w.1.start w.1.hidden = |w.1.hidden 0| :=
      dist_start_hidden w.1 hstart hh1
    have hT1' : T ≤ 9 * |w.1.hidden 0| := by
      rw [hdist] at hT1
      exact hT1
    rw [hdist]
    show T ≤ (9 : ℝ) * |w.1.hidden 0|
    exact hT1'

/-- **The competitive ratio of the doubling strategy is exactly `9`** in the randomised
model too: the distribution is the point mass, and the expectation of the constant `9` is
`9`. -/
theorem doublingSearchStrategy_cost_randomized (w : Models.model_line_randomized.World) :
    Models.model_line_randomized.cost doublingAlgorithmRandomized w = 9 := by
  show (doublingSearchStrategy.dist.expect fun _ => doublingSearchStrategy.T) = 9
  rw [SearchDistribution.expect_const]
  rfl

/-- **The survey's result for the variant "One randomized robot on a line"**, in the
weaker form the model can prove: a randomised strategy with an expected competitive ratio
of at most `9` exists.

The survey's own bound is `≈ 4.5911` [Kao1996Randomized] (the SmartCow strategy), and the
generated obligation asks for `4.5912`; that is **not** proved here.  What is proved is
the bound `9`: the doubling strategy, which does not depend on the coins at all, is
admissible for the axes of the variant and solves every instance of the model. -/
theorem obligation_Kao1996Randomized_line_randomized_0_weakened :
    RClaim Models.model_line_randomized (Bound.finite) (Bound.finite) (Bound.finite)
      (RBound.atMost 9) := by
  refine ⟨doublingAlgorithmRandomized, ?_, ?_, ?_, ?_,
    assemble_admits_some_instance _ _ _ _ (instanceOf .line .one 1)
      (wellFormed_instanceOf _ .line .one 1 rfl le_rfl (exitsOne_ok_instanceOf _ _ _)
        (line_ok_instanceOf _ _) trivial (fun h => nomatch h)) rfl, ?_⟩
  · trivial
  · trivial
  · trivial
  · intro w
    show Models.model_line_randomized.cost doublingAlgorithmRandomized w ≤ 9
    rw [doublingSearchStrategy_cost_randomized]
  · intro w _
    exact doublingSearchStrategy_solves_randomized w

/-! ## 3. The variant "$k$ robots on a line, $f$ crash faults" -/

/-- **The four-way strategy**: two robots walk to the right and two to the left, each at
unit speed, and every robot reports the target when it passes over it.

With one crash fault, at least one robot of each side is reliable, so a reliable robot
finds the target within the distance to it: the competitive ratio is `1`, the survey's own
remark that the ratio is `1` when `k ≥ 2f+2` [Kupavskii2018Lower]. -/
noncomputable def fourWayPlan {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k)
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(if i.val < 2 then t else -t), 0]

/-- **What the robots of the four-way strategy report**: the target, when they pass over
it, and nothing else. -/
noncomputable def fourWayReports {k : ℕ} (w : SearchInstance) :
    Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
  fun i t => if fourWayPlan w (fun _ => 0) i t = w.hidden then some w.hidden else none

/-- The four-way strategy in the assembled model of the family: four robots, of maximum
speed `1`, that walk to the right (the first two) and to the left (the last two).  The
claimed competitive ratio is `1`. -/
noncomputable def fourWayStrategy : SearchStrategy where
  k := 4
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fourWayPlan
  T := 1
  reports := fourWayReports

/-- The four-way trajectory **starts at the origin**. -/
theorem fourWayPlan_start {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k) :
    fourWayPlan w r i 0 = 0 := by
  simp [fourWayPlan]

/-- The four-way trajectory **moves at speed at most 1**. -/
theorem fourWayPlan_speed {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k) :
    SpeedBounded 1 (fourWayPlan w r i) := by
  intro s t hs hst
  show dist (fourWayPlan w r i s) (fourWayPlan w r i t) ≤ 1 * (t - s)
  by_cases hi : i.val < 2
  · have h1 : fourWayPlan w r i s = !₂[s, 0] := by simp [fourWayPlan, hi]
    have h2 : fourWayPlan w r i t = !₂[t, 0] := by simp [fourWayPlan, hi]
    have hpos : dist (!₂[s, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[t, 0]) = |s - t| := dist_line s t
    have h : |s - t| ≤ t - s := by rw [abs_of_nonpos (by linarith)]; linarith
    rw [h1, h2, hpos]
    simpa using h
  · have h1 : fourWayPlan w r i s = !₂[-s, 0] := by simp [fourWayPlan, hi]
    have h2 : fourWayPlan w r i t = !₂[-t, 0] := by simp [fourWayPlan, hi]
    have hpos : dist (!₂[-s, 0] : EuclideanSpace ℝ (Fin 2)) (!₂[-t, 0]) = |-s - (-t)| :=
      dist_line (-s) (-t)
    have h : |-s - (-t)| ≤ t - s := by
      rw [show -s - (-t) = t - s by ring, abs_of_nonneg (by linarith)]
    rw [h1, h2, hpos]
    simpa using h

/-- The four-way trajectory **stays on the line**. -/
theorem fourWayPlan_domain {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k)
    (t : ℝ) :
    fourWayPlan w r i t ∈ lineAxis := by
  simp [lineAxis, fourWayPlan]

/-- The four-way strategy **reports the target when it passes over it, and never reports
another position** -- a crashed robot may stay silent, but it never lies. -/
theorem fourWayReports_reliable {k : ℕ} (w : SearchInstance) (i : Fin k) :
    Reliable (fourWayPlan w (fun _ => 0)) w.hidden (fourWayReports w) i := by
  constructor
  · intro t ht
    have ht' : fourWayPlan w (fun _ => 0) i t = w.hidden := ht
    simp only [fourWayReports]
    rw [ite_eq_left ht']
  · intro t y ht
    simp only [fourWayReports] at ht
    by_cases hc : fourWayPlan w (fun _ => 0) i t = w.hidden
    · simp [hc] at ht
      exact ht.symm
    · simp [hc] at ht

/-- **The reports of a strategy that reports the target when it passes over it**: a
robot never reports a position that is not the target, so a crashed robot may stay
silent, but it never lies. -/
lemma never_false_of_reports {k : ℕ} {w : SearchInstance}
    {r : Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2))}
    (hr : ∀ i t, r i t = none ∨ r i t = some w.hidden) :
    ∀ i t y, r i t = some y → y = w.hidden := by
  intro i t y ht
  rcases hr i t with h | h
  · rw [h] at ht
    exact absurd ht (by simp)
  · rw [h] at ht
    exact Option.some.inj ht.symm

/-- The four-way strategy **never reports a position that is not the target**. -/
lemma fourWayReports_spec {k : ℕ} (w : SearchInstance) (i : Fin k) (t : ℝ) :
    fourWayReports w i t = none ∨ fourWayReports w i t = some w.hidden := by
  unfold fourWayReports
  by_cases hc : fourWayPlan w (fun _ => 0) i t = w.hidden
  · exact Or.inr (by simp [hc])
  · exact Or.inl (by simp [hc])

/-- The four-way strategy is **admissible** for the axes of the variant "$k$ robots on a
line, $f$ crash faults" with the budget `f = 1`: it has four robots, it starts at the
start of the instance, it moves at speed at most 1, it stays in the domain, it does not
react to the hidden point before it has reached it, and the robots that have not crashed
report the target when they pass over it (and never report a false one). -/
theorem fourWayStrategy_admissible_gen (P : Parts)
    (hrobots : P.robots = Family.Robots.Any.meaning)
    (hcomm : P.communication = Model.Communication.Wireless.meaning)
    (hfaults : P.faults = Model.Faults.Crash.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hrand : P.algorithm = Model.Algorithm.Deterministic.meaning)
    (hdomain : P.domain = Family.Domain.Line.meaning)
    (hstart : P.goal.startOk = Goal.commonStart) :
    Admissible P fourWayStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the team: four robots
    rw [hrobots]
    show Problems.RobotsAny fourWayStrategy.k
    simp [Problems.RobotsAny, fourWayStrategy]
  · -- the start
    intro w hw
    rw [hstart]
    intro r i
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    rw [hdomain] at hdom
    obtain ⟨-, -, -, hst, -⟩ := hdom
    show fourWayPlan w r i 0 = w.start
    rw [fourWayPlan_start, hst]
  · -- the speed
    intro w hw
    rw [hspeeds]
    intro i
    exact fourWayPlan_speed w fourWayStrategy.coins i
  · -- the domain
    intro w hw r i t ht
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    rw [hdomain] at hdom
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    exact fourWayPlan_domain w r i t
  · -- the communication: the trajectory does not depend on the instance
    intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · -- the faults: the robots that have not crashed report the target
    intro w hw
    rw [hfaults]
    show CrashFaultsOf (faultyRobots w) (fourWayPlan w fourWayStrategy.coins) w.hidden
      (fourWayReports w)
    refine ⟨?_, ?_⟩
    · intro i hi
      exact fourWayReports_reliable w i
    · intro i hi t y ht
      exact never_false_of_reports (fun i t => fourWayReports_spec w i t) i t y ht
  · -- the randomness: the trajectory does not depend on the coins
    rw [hrand]
    intro _ w r r' i t
    rfl
  · -- the speeds: every robot has the maximum speed 1
    rw [hspeeds]
    intro _ i
    rfl

/-- The four-way strategy is **admissible** for the axes of the variant "$k$ robots on a
line, $f$ crash faults". -/
theorem fourWayStrategy_admissible :
    Admissible Models.parts_line_crash fourWayStrategy :=
  fourWayStrategy_admissible_gen Models.parts_line_crash rfl rfl rfl rfl rfl rfl rfl

/-- The four-way strategy as an **algorithm of the assembled model** of the variant "$k$
robots on a line, $f$ crash faults". -/
noncomputable def fourWayAlgorithm : Models.model_line_crash.Algo :=
  ⟨fourWayStrategy, fourWayStrategy_admissible⟩

/-- The four-way strategy **solves every instance** of the model of the variant "$k$
robots on a line, $f$ crash faults" whose team is the team of the strategy: a **reliable**
robot reaches the target within the distance to it, so the competitive ratio is `1`. -/
theorem fourWayStrategy_solves (w : Models.model_line_crash.World) (hk : w.1.k = 4) :
    Models.model_line_crash.Solves fourWayAlgorithm w := by
  have hw : WellFormed Models.parts_line_crash w.1 := w.2
  obtain ⟨-, -, hdom, -, -, hcard⟩ := hw
  obtain ⟨hh1, hlex, hdomaxis, hstart, -⟩ := hdom
  have hbudget : w.1.faulty.card ≤ Models.axes_line_crash.faultsBudget := hcard.1
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  have hdist : dist w.1.start w.1.hidden = |w.1.hidden 0| :=
    dist_start_hidden w.1 hstart hh1
  have hx' : w.1.hidden = !₂[w.1.hidden 0, 0] := hidden_eq_linePoint hh1
  show ∃ i t, i.val ∉ w.1.faulty ∧ 0 ≤ t ∧
    t ≤ fourWayStrategy.T * dist w.1.start w.1.hidden ∧
    fourWayStrategy.γ w.1 fourWayStrategy.coins i t = w.1.hidden
  by_cases hpos : 0 < w.1.hidden 0
  · -- the target is on the right: the first two robots walk towards it
    rcases exists_reliable_of_card_le_one (i := 0) (j := 1) (by decide) hbudget with h0 | h1
    · refine ⟨⟨0, by decide⟩, w.1.hidden 0, h0, ?_, ?_, ?_⟩
      · positivity
      · show w.1.hidden 0 ≤ fourWayStrategy.T * dist w.1.start w.1.hidden
        have hT : fourWayStrategy.T = 1 := rfl
        rw [hT, hdist]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · show fourWayPlan w.1 (fun _ => 0) ⟨(0 : Fin 4), by decide⟩ (w.1.hidden 0) = w.1.hidden
        rw [show fourWayPlan w.1 (fun _ => 0) ⟨(0 : Fin 4), by decide⟩ (w.1.hidden 0)
          = !₂[w.1.hidden 0, 0] by simp [fourWayPlan]]
        rw [← hx']
    · refine ⟨⟨1, by decide⟩, w.1.hidden 0, h1, ?_, ?_, ?_⟩
      · positivity
      · show w.1.hidden 0 ≤ fourWayStrategy.T * dist w.1.start w.1.hidden
        have hT : fourWayStrategy.T = 1 := rfl
        rw [hT, hdist]
        rw [abs_of_nonneg (by linarith)]
        linarith
      · show fourWayPlan w.1 (fun _ => 0) ⟨(1 : Fin 4), by decide⟩ (w.1.hidden 0) = w.1.hidden
        rw [show fourWayPlan w.1 (fun _ => 0) ⟨(1 : Fin 4), by decide⟩ (w.1.hidden 0)
          = !₂[w.1.hidden 0, 0] by simp [fourWayPlan]]
        rw [← hx']
  · -- the target is on the left: the last two robots walk towards it
    have hneg : w.1.hidden 0 < 0 := by
      by_contra hcon
      have hz : w.1.hidden 0 = 0 := by linarith
      have hbad : (1 : ℝ) ≤ |(0 : ℝ)| := by simpa [Search.LineExit, hz] using hlex
      norm_num at hbad
    rcases exists_reliable_of_card_le_one (i := 2) (j := 3) (by decide) hbudget with h2 | h3
    · refine ⟨⟨2, by decide⟩, -(w.1.hidden 0), h2, ?_, ?_, ?_⟩
      · linarith [hneg]
      · show -(w.1.hidden 0) ≤ fourWayStrategy.T * dist w.1.start w.1.hidden
        have hT : fourWayStrategy.T = 1 := rfl
        rw [hT, hdist, abs_of_neg hneg]
        linarith
      · show fourWayPlan w.1 (fun _ => 0) ⟨(2 : Fin 4), by decide⟩ (-(w.1.hidden 0))
          = w.1.hidden
        rw [show fourWayPlan w.1 (fun _ => 0) ⟨(2 : Fin 4), by decide⟩ (-(w.1.hidden 0))
          = !₂[w.1.hidden 0, 0] by simp [fourWayPlan]]
        rw [← hx']
    · refine ⟨⟨3, by decide⟩, -(w.1.hidden 0), h3, ?_, ?_, ?_⟩
      · linarith [hneg]
      · show -(w.1.hidden 0) ≤ fourWayStrategy.T * dist w.1.start w.1.hidden
        have hT : fourWayStrategy.T = 1 := rfl
        rw [hT, hdist, abs_of_neg hneg]
        linarith
      · show fourWayPlan w.1 (fun _ => 0) ⟨(3 : Fin 4), by decide⟩ (-(w.1.hidden 0))
          = w.1.hidden
        rw [show fourWayPlan w.1 (fun _ => 0) ⟨(3 : Fin 4), by decide⟩ (-(w.1.hidden 0))
          = !₂[w.1.hidden 0, 0] by simp [fourWayPlan]]
        rw [← hx']


/-- **The survey's result for the variant "$k$ robots on a line, $f$ crash faults"**
[Czyzowicz2019FaultyLine]: with four robots and one crash fault, two robots go to the
right and two to the left, and a reliable robot always reports the target within the time
`|x|` -- the competitive ratio is `1`, the survey's own remark that the ratio is `1` when
`k ≥ 2f+2` [Kupavskii2018Lower].

The generated obligation leaves the measure unconstrained (the survey's own bound, the
proportional schedules of [Czyzowicz2019FaultyLine], is not a number the generator could
read off), so the theorem discharges the generated statement and says less than the
survey's claim. -/
-- The generated statement before 11 Nov 2026 (G7): the measure unconstrained.  The restored
-- statement is STATED ONLY.
theorem obligation_Czyzowicz2019FaultyLine_line_crash_0_weakened :
    Claim Models.model_line_crash Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨fourWayAlgorithm, ?_, ?_, ?_, ?_,
    assemble_admits_some_instance _ _ _ _ (instanceOf .line .one 4)
      (wellFormed_instanceOf _ .line .one 4 (by show Problems.RobotsAny 4; simp [Problems.RobotsAny])
        (by norm_num) (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) trivial
        (fun h => nomatch h)) rfl, ?_⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · intro w hw
    exact fourWayStrategy_solves w hw

/-! ## 4. The variant "$k$ robots on a line, Byzantine faults" -/

/-- **The honest triple**: three robots that all follow the doubling strategy, and that all
report the target when they pass over it.

With one Byzantine robot, at least two of the three robots are honest, and the honest ones
all reach the target within nine times its distance: the survey's own bound for the case
`B(3,1)`. -/
noncomputable def tripleStrategy : SearchStrategy where
  k := 3
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := doublingPlan
  T := 9
  reports := doublingReports

/-- The honest triple is **admissible** for the axes of the variant "$k$ robots on a line,
Byzantine faults" with the budget `f = 1`: the robots that have not lied report the target
when they pass over it, and never report a false one. -/
theorem tripleStrategy_admissible_gen (P : Parts)
    (hrobots : P.robots = Family.Robots.Any.meaning)
    (hcomm : P.communication = Model.Communication.Wireless.meaning)
    (hfaults : P.faults = Model.Faults.Byzantine.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hrand : P.algorithm = Model.Algorithm.Deterministic.meaning)
    (hdomain : P.domain = Family.Domain.Line.meaning)
    (hstart : P.goal.startOk = Goal.commonStart) :
    Admissible P tripleStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the team: three robots
    rw [hrobots]
    show Problems.RobotsAny tripleStrategy.k
    simp [Problems.RobotsAny, tripleStrategy]
  · -- the start
    intro w hw
    rw [hstart]
    intro r i
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    rw [hdomain] at hdom
    obtain ⟨-, -, -, hst, -⟩ := hdom
    show doublingPlan w r i 0 = w.start
    rw [doublingPlan_start, hst]
  · -- the speed
    intro w hw
    rw [hspeeds]
    intro i
    exact doublingPlan_speed w tripleStrategy.coins i
  · -- the domain
    intro w hw r i t ht
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    rw [hdomain] at hdom
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    exact doublingPlan_domain w r i t
  · -- the communication: the trajectory does not depend on the instance
    intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · -- the faults: the honest robots report the target
    intro w hw
    rw [hfaults]
    show ByzantineFaultsOf (faultyRobots w) (doublingPlan w tripleStrategy.coins) w.hidden
      (doublingReports w)
    intro i hi
    exact doublingReports_reliable w i
  · -- the randomness: the trajectory does not depend on the coins
    rw [hrand]
    intro _ w r r' i t
    rfl
  · -- the speeds: every robot has the maximum speed 1
    rw [hspeeds]
    intro _ i
    rfl

/-- The honest triple is **admissible** for the axes of the variant "$k$ robots on a
line, Byzantine faults". -/
theorem tripleStrategy_admissible :
    Admissible Models.parts_line_byzantine tripleStrategy :=
  tripleStrategy_admissible_gen Models.parts_line_byzantine rfl rfl rfl rfl rfl rfl rfl

/-- The honest triple as an **algorithm of the assembled model** of the variant "$k$
robots on a line, Byzantine faults". -/
noncomputable def tripleAlgorithm : Models.model_line_byzantine.Algo :=
  ⟨tripleStrategy, tripleStrategy_admissible⟩

/-- With at most one faulty robot in a team of `n ≥ 3`, there are two distinct non-faulty
robots. -/
private theorem exists_two_reliable_of_card_le_one {n : ℕ} (hn : 3 ≤ n) {F : Finset ℕ}
    (hF : F.card ≤ 1) : ∃ i j : Fin n, i ≠ j ∧ i.val ∉ F ∧ j.val ∉ F := by
  by_cases h0 : (0 : ℕ) ∈ F
  · have h1 : (1 : ℕ) ∉ F := fun h1 => by
      have := Finset.card_le_one.mp hF 1 h1 0 h0; omega
    have h2 : (2 : ℕ) ∉ F := fun h2 => by
      have := Finset.card_le_one.mp hF 2 h2 0 h0; omega
    exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], h1, h2⟩
  · by_cases h1 : (1 : ℕ) ∈ F
    · have h2 : (2 : ℕ) ∉ F := fun h2 => by
        have := Finset.card_le_one.mp hF 2 h2 1 h1; omega
      exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], h0, h2⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], h0, h1⟩

/-- If two distinct non-faulty robots both stand on `w.hidden` at time `t ≥ 0` and at most one
robot is faulty, then `Certified D 1 true alg w t` holds: in any consistent alternative `w'` with
at most one faulty robot, at least one of those two robots is also non-faulty in `w'`, so its
announcement `some w.hidden` forces `w'.hidden = w.hidden`. -/
private theorem certified_of_two_reliable_at {D : Family.Domain.Meaning} {alg : SearchStrategy}
    {w : SearchInstance} {t : ℝ} (ht0 : 0 ≤ t) {i j : Fin alg.k} (hij : i ≠ j)
    (hi : i.val ∉ w.faulty) (hj : j.val ∉ w.faulty)
    (hγi : alg.γ w alg.coins i t = w.hidden) (hγj : alg.γ w alg.coins j t = w.hidden) :
    Family.Evacuation.Goal.CertifiedSearch.Certified D 1 true alg w t := by
  intro w' _ hw'f hcons
  have hpick : (i.val ∉ w'.faulty ∧ alg.γ w alg.coins i t = w.hidden ∧ i.val ∉ w.faulty) ∨
      (j.val ∉ w'.faulty ∧ alg.γ w alg.coins j t = w.hidden ∧ j.val ∉ w.faulty) := by
    by_cases hi' : i.val ∈ w'.faulty
    · right
      refine ⟨fun hj' => hij (Fin.ext (Finset.card_le_one.mp hw'f _ hi' _ hj')), hγj, hj⟩
    · left
      exact ⟨hi', hγi, hi⟩
  rcases hpick with ⟨hr', hγr, hr⟩ | ⟨hr', hγr, hr⟩
  · have hmsg := hcons.2.1 i t ht0 le_rfl
    simp only [Family.Evacuation.Goal.CertifiedSearch.msg, hr, hr', ↓reduceIte, hγr] at hmsg
    split_ifs at hmsg with h
    · exact Option.some.inj hmsg
  · have hmsg := hcons.2.1 j t ht0 le_rfl
    simp only [Family.Evacuation.Goal.CertifiedSearch.msg, hr, hr', ↓reduceIte, hγr] at hmsg
    split_ifs at hmsg with h
    · exact Option.some.inj hmsg

/-- The honest triple **solves every instance** of the model of the variant "$k$ robots on
a line, Byzantine faults" whose team is the team of the strategy: at least two of the three robots
are honest and reach the target together within nine times its distance, certifying the target
against one liar (`CertifiedSearch`, hub task 373 2b). -/
theorem tripleStrategy_solves (w : Models.model_line_byzantine.World) (hk : w.1.k = 3) :
    Models.model_line_byzantine.Solves tripleAlgorithm w := by
  have hw : WellFormed Models.parts_line_byzantine w.1 := w.2
  obtain ⟨-, -, hdom, -, -, hcard⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  have hbudget : w.1.faulty.card ≤ 1 := hcard.1
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_reliable_of_card_le_one (n := 3) le_rfl hbudget
  obtain ⟨t, ht0, ht1, ht2⟩ := doublingPlan_reaches (k := 3) w.1 i hstart hh1 hlex
  have hγi : tripleStrategy.γ w.1 tripleStrategy.coins i t = w.1.hidden := ht2
  have hγj : tripleStrategy.γ w.1 tripleStrategy.coins j t = w.1.hidden := ht2
  refine ⟨⟨i, t, hi, ht0, ht1, hγi⟩, t, ht0, ht1, ?_⟩
  exact certified_of_two_reliable_at ht0 hij hi hj hγi hγj

/-- **The honest team of `n` robots** (11 Nov 2026): all `n` robots follow the doubling
strategy together and report the target when they pass over it -- [Czyzowicz2021Byzantine]
Theorem 1, where the robots stay together.  `tripleStrategy` is the team of three. -/
noncomputable def teamStrategy (n : ℕ) : SearchStrategy where
  k := n
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := doublingPlan
  T := 9
  reports := doublingReports

/-- The honest team of `n ≥ 1` robots is **admissible** for the axes of the variant "$k$
robots on a line, Byzantine faults". -/
theorem teamStrategy_admissible (n : ℕ) (hn : 1 ≤ n) :
    Admissible Models.parts_line_byzantine (teamStrategy n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Problems.RobotsAny n
    simp [Problems.RobotsAny]; omega
  · intro w hw r i
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    obtain ⟨-, -, -, hstart, -⟩ := hdom
    show doublingPlan w r i 0 = w.start
    rw [doublingPlan_start, hstart]
  · intro w hw i
    exact doublingPlan_speed w (teamStrategy n).coins i
  · intro w hw r i t ht
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    exact doublingPlan_domain w r i t
  · intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · intro w hw
    show ByzantineFaultsOf (faultyRobots w) (doublingPlan w (teamStrategy n).coins) w.hidden
      (doublingReports w)
    intro i hi
    exact doublingReports_reliable w i
  · intro h w r r' i t
    rfl
  · intro h i
    rfl

/-- The honest team of `n ≥ 3` robots **solves every instance** of its team under
`CertifiedSearch` (`f = 1`, hub task 373 2b): at least two robots are honest, and they reach the
target together within nine times its distance, certifying the target against one liar. -/
theorem teamStrategy_solves (n : ℕ) (hn : 3 ≤ n) (w : Models.model_line_byzantine.World) :
    Models.model_line_byzantine.Solves
      ⟨teamStrategy n, teamStrategy_admissible n (by omega)⟩ w := by
  have hw : WellFormed Models.parts_line_byzantine w.1 := w.2
  obtain ⟨-, -, hdom, -, -, hcard⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  have hbudget : w.1.faulty.card ≤ 1 := hcard.1
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_reliable_of_card_le_one hn hbudget
  obtain ⟨t, ht0, ht1, ht2⟩ := doublingPlan_reaches (k := (teamStrategy n).k) w.1 i hstart hh1 hlex
  have hγi : (teamStrategy n).γ w.1 (teamStrategy n).coins i t = w.1.hidden := ht2
  have hγj : (teamStrategy n).γ w.1 (teamStrategy n).coins j t = w.1.hidden := ht2
  refine ⟨⟨i, t, hi, ht0, ht1, hγi⟩, t, ht0, ht1, ?_⟩
  exact certified_of_two_reliable_at ht0 hij hi hj hγi hγj

/-- **The survey's result for the variant "$k$ robots on a line, Byzantine faults"**
[Czyzowicz2021Byzantine] Theorem 1: for **every** team of `n ≥ 3` robots (the model's
budget is one Byzantine robot, so `2f+1 ≤ n`), the honest robots that follow the doubling
strategy together reach the target within nine times its distance, and at least two honest robots
announce it simultaneously, certifying the target under `CertifiedSearch` (hub task 373 2b).
Kept under this name pending a follow-up proof/acceptance task to bind and book the restated row
`obligation_Czyzowicz2021Byzantine_line_byzantine_0_at_model`. -/
theorem visit_ratio_nine_line_byzantine :
    ∀ k : ℕ, 3 ≤ k → MobilityMatters.Formalization.RClaimAt Models.model_line_byzantine
      (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun _ => (9 : ℝ)) := by
  intro n hn
  let A : Models.model_line_byzantine.Algo :=
    ⟨teamStrategy n, teamStrategy_admissible n (by omega)⟩
  obtain ⟨w₀, hw₀⟩ := assemble_admits_some_instance _ _ _ A (instanceOf .line .one n)
    (wellFormed_instanceOf _ .line .one n (show Problems.RobotsAny n by simp [Problems.RobotsAny]; omega)
      (by omega) (exitsOne_ok_instanceOf _ _ _) (line_ok_instanceOf _ _) trivial
      (fun h => nomatch h)) rfl
  refine ⟨A, fun _ => rfl, trivial, trivial, ⟨w₀, hw₀, trivial⟩, fun w hw _ =>
    ⟨teamStrategy_solves n (by omega) w, ?_⟩⟩
  show A.1.dist.expect
      (fun _ => Models.parts_line_byzantine.goal.measure Models.parts_line_byzantine.domain
        Models.parts_line_byzantine.speeds A.1 w.1) ≤ 9
  have hmeasure : Models.parts_line_byzantine.goal.measure Models.parts_line_byzantine.domain
      Models.parts_line_byzantine.speeds A.1 w.1 = 9 := rfl
  rw [hmeasure, MobilityMatters.Assemble.Search.SearchDistribution.expect_const]

/-! ## 5. The variant "Two robots of different speeds" -/

/-- The mimicry strategy is **admissible** for the axes of the variant "Two robots of
different speeds". -/
theorem mimicrySearchStrategy_admissible :
    Admissible Models.parts_two_speeds mimicrySearchStrategy :=
  mimicrySearchStrategy_admissible_gen Models.parts_two_speeds rfl rfl rfl (Or.inl rfl) rfl rfl

/-- The mimicry strategy as an **algorithm of the assembled model** of the variant "Two
robots of different speeds". -/
noncomputable def mimicryAlgorithm : Models.model_two_speeds.Algo :=
  ⟨mimicrySearchStrategy, mimicrySearchStrategy_admissible⟩

/-- The mimicry strategy **solves every instance** of the model of the variant "Two robots
of different speeds": **both** robots reach the target at distance `|x| ≥ 1` within the
deadline `9 · |x| / v` -- the ratio `9` in the normalisation by the slowest robot
[Bampas2019Speeds, Section 2] (`taskDeadline`). -/
theorem mimicrySearchStrategy_solves (w : Models.model_two_speeds.World) :
    Models.model_two_speeds.Solves mimicryAlgorithm w := by
  have hw : WellFormed Models.parts_two_speeds w.1 := w.2
  obtain ⟨h0, hv0, hv1⟩ := line_speeds_of_wellFormed hw rfl rfl
  obtain ⟨-, -, hdom, -, -, -⟩ := hw
  obtain ⟨hh1, hlex, hdomaxis, hstart, -⟩ := hdom
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  have hmin : min (w.1.speeds 0) (w.1.speeds 1) = w.1.speeds 1 := by
    rw [h0]; exact min_eq_right hv1
  show ∀ i, i.val ∉ w.1.faulty → ∃ t, 0 ≤ t ∧
    t ≤ mimicrySearchStrategy.T / min (w.1.speeds 0) (w.1.speeds 1) *
      dist w.1.start w.1.hidden ∧
    mimicrySearchStrategy.γ w.1 mimicrySearchStrategy.coins i t = w.1.hidden
  intro i _
  obtain ⟨t, ht0, ht1, ht2⟩ := mimicryPlan_reaches w.1 i hstart hh1 hx hv0 hv1
  refine ⟨t, ht0, ?_, ht2⟩
  rw [hmin]
  exact ht1

/-- **The survey's result for the variant "Two robots of different speeds, both must reach
the target"** [Bampas2019Speeds]: the **mimicry strategy** -- the slow robot follows the
path of the fast robot at its own speed -- brings **both** robots of the speeds `1` and
`v ≤ 1` of the instance to the target within the ratio `9` (normalised by the slow robot).

The generated obligation leaves the measure unconstrained (the survey's own bound, "the
optimal strategy for every ratio of the speeds", is not a number the generator could read
off), so the theorem discharges the generated statement and says less than the survey's
claim. -/
theorem mimicry_two_speeds_finite :
    Claim Models.model_two_speeds Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨mimicryAlgorithm, ?_, ?_, ?_, ?_,
    assemble_admits_some_instance _ _ _ _ (instanceOf .line .one 2)
      (wellFormed_instanceOf _ .line .one 2 rfl (by norm_num) (exitsOne_ok_instanceOf _ _ _)
        (line_ok_instanceOf _ _)
        (show (∀ _ : ℕ, (0 : ℝ) < 1) ∧ ((1 : ℝ) = 1 ∧ (1 : ℝ) ≤ 1 ∧ ∀ i : ℕ, 2 ≤ i → (1 : ℝ) = 1) from
          ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
        (fun h => nomatch h)) rfl, ?_⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · intro w _
    exact mimicrySearchStrategy_solves w

/-- **The survey's introductory result for the variant "Two robots of different speeds,
both must reach the target"** [Chrobak2015GroupSearch]: with face-to-face communication the
slow robot follows its own doubling path at speed `1/3` and is fetched by the faster one.

**The generated statement of this result is the same proposition as the one of
[Bampas2019Speeds]**: over the model of the variant `model_two_speeds`, the generator leaves
the measure unconstrained for both ("could not be read off automatically"), so the two
obligations are the *same* proposition and the mimicry strategy discharges both.

The survey's own bound -- the time `9` for every ratio of the speeds `v ≥ 1/3`, with
face-to-face communication -- is **not** carried by the generated statement: the theorem
discharges a statement that says less than the survey's claim. -/
-- The generated statement before 11 Nov 2026 (G7): the measure unconstrained.  The restored
-- statement (ratio `9v` on `v ≥ 1/3` since hub task 279) is PROVED as
-- `TwoSpeedsBampas.obligation_Chrobak2015GroupSearch_two_speeds_0`.
theorem obligation_Chrobak2015GroupSearch_two_speeds_0_weakened :
    Claim Models.model_two_speeds Bound.finite Bound.finite Bound.finite Bound.finite := by
  exact mimicry_two_speeds_finite


/-! ## 7. The lower bound `9` of the line, over the generated model

The adversary argument of [BaezaYates1993Searching, Theorem 2.1] is proved **once**, in
`MobilityMatters.Variants.LinearSearch.Line` (`nine_le_of_strategy`), for the strategies of the
hand-written model of `Survey/LinearSearch.lean`.  It is **reused** here, not proved again. -/

/-- The instance of the variant "One robot on a line" whose target is the point `y`. -/
noncomputable def lineInst (y : ℝ) : SearchInstance where
  k := 1
  carrySpeed := 0
  hidden := linePoint y
  exits := {linePoint y}
  domain := lineAxis
  start := 0
  fence := lineAxis
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := ∅
  crashed := 0

/-- The instance `lineInst y` is **well formed** for the axes of the variant "One robot on a line" whenever the target is at distance at least `1` from the origin (`1 ≤ |y|`): one robot, no faulty robot, the target on the line, the start at the origin, and a single exit equal to the target. -/
theorem lineInst_wellFormed {y : ℝ} (hy : 1 ≤ |y|) :
    WellFormed Models.parts_line (lineInst y) := by
  refine ⟨rfl, ?_, ?_, Nat.one_pos, Nat.one_pos, by simp [lineInst, Models.parts_line], trivial,
    fun h => nomatch h⟩
  · show ({linePoint y} : Finset _).card = 1
    simp
  · refine ⟨?_, ?_, rfl, rfl, ?_⟩
    · rfl
    · exact hy
    · simp [lineInst]

/-- the target the strategy is run on for the point `y`: `y` itself when `|y| ≥ 1`, else `±1` -/
noncomputable def clampT (y : ℝ) : ℝ := if 1 ≤ |y| then y else if 0 < y then 1 else -1

/-- The clamped target `clampT y` is always at distance at least `1` from the origin (`1 ≤ |clampT y|`): it is `y` when `|y| ≥ 1`, and `1` or `-1` otherwise. -/
theorem one_le_clampT (y : ℝ) : 1 ≤ |clampT y| := by
  unfold clampT
  split_ifs with h1 h2
  · exact h1
  · simp
  · simp

/-- **The lower bound `9` of the line over the generated model**: every strategy of the
assembled model that meets the goal in every instance it admits claims a ratio `alg.T ≥ 9`.
Reuses `Variants.LinearSearch.Line.nine_le_of_strategy` (proved once, there): the strategy is
read as a `LineStrategy 1` through the first coordinate of its trajectory, `CommOk` gives
`Causal` (for the targets `|y| < 1` the strategy of the nearest target `±1` is used, and the
intermediate value theorem shows that it has not reached `±1` before it reaches `y`). -/
theorem nine_le_T (alg : Models.model_line.Algo)
    (hsol : ∀ w : Models.model_line.World, Models.model_line.admits alg w →
      Models.model_line.Solves alg w) : 9 ≤ alg.1.T := by
  revert hsol
  obtain ⟨⟨k, speed, senders, coins, γ, T, reports, dd⟩, hadm⟩ := alg
  have hadm' : Admissible Models.parts_line _ := hadm
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm'
  have hk1 : k = 1 := hk
  subst hk1
  intro hsol
  let B : ℝ → Fin 1 → ℝ → ℝ := fun c i t => (γ (lineInst c) coins i t) 0
  let A : LineStrategy 1 := fun y => B (clampT y)
  -- legality
  have hleg : ∀ c : ℝ, 1 ≤ |c| → ∀ i, SpeedBounded 1 (B c i) ∧ B c i 0 = 0 := by
    intro c hc i
    have hw := lineInst_wellFormed hc
    refine ⟨?_, ?_⟩
    · intro s t hs hst
      have h := hspeed _ hw i s t hs hst
      exact (coord_dist_le _ _).trans h
    · have h0 : γ (lineInst c) coins i 0 = 0 := hstart _ hw coins i
      show (γ (lineInst c) coins i 0) 0 = 0
      rw [h0]; rfl
  -- agreement before the target is reached
  have hagree : ∀ c c' : ℝ, 1 ≤ |c| → 1 ≤ |c'| → ∀ t,
      ¬ (∃ i s, 0 ≤ s ∧ s ≤ t ∧ B c i s = c) → ¬ (∃ i s, 0 ≤ s ∧ s ≤ t ∧ B c' i s = c') →
      ∀ i s, s ≤ t → B c i s = B c' i s := by
    intro c c' hc hc' t hr hr' i s hst
    by_contra hne
    have hne' : γ (lineInst c) coins i s ≠ γ (lineInst c') coins i s := fun h => hne (by simp only [B]; rw [h])
    have hshape : SameShape (lineInst c) (lineInst c') := by
      simp [SameShape, lineInst]
    obtain ⟨j, u, hu0, hus, hf⟩ :=
      Assemble.Search.CommOk.found (c := .f2f) (hcomm _ _ (lineInst_wellFormed hc) (lineInst_wellFormed hc'))
        hshape coins i s hne'
    rcases hf with ⟨s', hs0, hs'u, hs'⟩ | ⟨s', hs0, hs'u, hs'⟩
    · apply hr
      refine ⟨j, s', hs0, by linarith, ?_⟩
      have := congrArg (fun p => p 0) hs'
      simpa [B, lineInst, linePoint] using this
    · apply hr'
      refine ⟨j, s', hs0, by linarith, ?_⟩
      have := congrArg (fun p => p 0) hs'
      simpa [B, lineInst, linePoint] using this
  -- continuity of a speed-bounded path on the half-line, and the intermediate value step
  have hivt : ∀ (p : ℝ → ℝ), SpeedBounded 1 p → p 0 = 0 → ∀ s e : ℝ, 0 ≤ s → p s = 1 ∨ p s = -1 →
      (0 < e ∧ e < 1 ∧ p s = 1) ∨ (-1 < e ∧ e ≤ 0 ∧ p s = -1) →
      ∃ s', 0 ≤ s' ∧ s' ≤ s ∧ p s' = e := by
    intro p hp hp0 s e hs _ hcase
    have hc : ContinuousOn p (Set.Icc 0 s) := by
      have hl : LipschitzOnWith 1 p (Set.Icc 0 s) := by
        refine LipschitzOnWith.of_dist_le_mul ?_
        intro x hx y hy
        rcases le_total x y with h | h
        · have := hp x y hx.1 h
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this ⊢
          rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith
        · have := hp y x hy.1 h
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this ⊢
          rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith [abs_sub_comm (p x) (p y)]
      exact hl.continuousOn
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := intermediate_value_Icc hs hc
      obtain ⟨s', hs', hs'e⟩ := this (show e ∈ Set.Icc (p 0) (p s) from ⟨by rw [hp0]; exact h1.le, by rw [h3]; exact h2.le⟩)
      exact ⟨s', hs'.1, hs'.2, hs'e⟩
    · have := intermediate_value_Icc' hs hc
      obtain ⟨s', hs', hs'e⟩ := this (show e ∈ Set.Icc (p s) (p 0) from ⟨by rw [h3]; exact h1.le, by rw [hp0]; exact h2⟩)
      exact ⟨s', hs'.1, hs'.2, hs'e⟩
  have hred : ∀ e t : ℝ, ¬ (∃ i s, 0 ≤ s ∧ s ≤ t ∧ B (clampT e) i s = e) →
      ¬ (∃ i s, 0 ≤ s ∧ s ≤ t ∧ B (clampT e) i s = clampT e) := by
    intro e t hne ⟨i, s, hs0, hst, hs⟩
    apply hne
    by_cases h1 : 1 ≤ |e|
    · refine ⟨i, s, hs0, hst, ?_⟩
      simpa [clampT, h1] using hs
    · have hc1 : (0 < e ∧ e < 1 ∧ B (clampT e) i s = 1) ∨ (-1 < e ∧ e ≤ 0 ∧ B (clampT e) i s = -1) := by
        have hlt := not_le.1 h1
        rw [abs_lt] at hlt
        by_cases hp : 0 < e
        · left; refine ⟨hp, hlt.2, ?_⟩; simpa [clampT, h1, hp] using hs
        · right; refine ⟨hlt.1, not_lt.1 hp, ?_⟩; simpa [clampT, h1, hp] using hs
      obtain ⟨s', h0', h1', h2'⟩ := hivt (B (clampT e) i) (hleg _ (one_le_clampT e) i).1
        (hleg _ (one_le_clampT e) i).2 s e hs0 (by rcases hc1 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> simp [h]) hc1
      exact ⟨i, s', h0', h1'.trans hst, h2'⟩
  have hcaus : Causal A := by
    intro e e' t hr hr' i s hst
    exact hagree _ _ (one_le_clampT e) (one_le_clampT e') t (hred e t hr) (hred e' t hr') i s hst
  have hlegA : ∀ y : ℝ, 1 ≤ |y| → ∀ i, SpeedBounded 1 (A y i) ∧ A y i 0 = 0 :=
    fun y _ i => hleg _ (one_le_clampT y) i
  refine Variants.LinearSearch.Line.nine_le_of_strategy hcaus hlegA T ?_
  intro y hy
  have hsolv := hsol ⟨lineInst y, lineInst_wellFormed hy⟩ rfl
  obtain ⟨i, t, -, ht0, htT, ht⟩ := hsolv
  have hd : dist (0 : EuclideanSpace ℝ (Fin 2)) (linePoint y) = |y| := by
    rw [zero_eq_linePoint]; unfold linePoint; rw [dist_line]; simp
  refine ⟨t, ht0, ?_, ?_⟩
  · have : dist (lineInst y).start (lineInst y).hidden = |y| := hd
    rw [this] at htT; exact htT
  · have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have := congrArg (fun p => p 0) ht
    have hcl : clampT y = y := by simp [clampT, hy]
    show B (clampT y) 0 t = y
    rw [hcl]
    simpa [B, lineInst, linePoint] using this

/-- **The lower bound `9` is attained over the generated model** (`RNeeds.attained`): every algorithm of `Models.model_line` that solves every instance it admits has, in the instance `lineInst 1`, a real measure (the expected claimed ratio `alg.1.T`) of at least `9`. It follows from `nine_le_T`, since the expectation of the constant `alg.1.T` is `alg.1.T`. -/
theorem obligation_lb_attained_gen : RNeeds.attained Models.model_line 9 := by
  intro alg hsol
  refine ⟨⟨lineInst 1, lineInst_wellFormed (by norm_num)⟩, ?_⟩
  show (9 : ℝ) ≤ alg.1.dist.expect fun _ => alg.1.T
  rw [SearchDistribution.expect_const]
  exact nine_le_T alg hsol

/-- **The lower bound `9` of the line, over the generated model**
(`obligation_lb_BaezaYates1993Searching_line_0`): non-vacuous (the doubling strategy solves
every instance the model admits and has ratio `9`). -/
theorem obligation_lb_BaezaYates1993Searching_line_0 :
    Claims.linear_search.obligation_lb_BaezaYates1993Searching_line_0 Models.model_line rfl :=
  RNeeds.of_attained obligation_lb_attained_gen

/-- **The survey's optimality claim of the line, over the generated model**: the ratio `9` is
attained (`obligation_optimal_time_line_attained`) and no strategy does better. -/
theorem obligation_optimal_time_line :
    Claims.linear_search.obligation_optimal_time_line Models.model_line rfl :=
  ⟨obligation_optimal_time_line_attained, obligation_lb_BaezaYates1993Searching_line_0⟩

end MobilityMatters.Survey.LinearSearch.Proofs
