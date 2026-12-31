module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Randomized
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Two
public import MobilityMatters.Techniques.LineSearch.Doubling

@[expose] public section

/-!
# The doubling and the mimicry strategies on the line, over the composed engine

* `doublingPlan`, `doublingReports`, `doublingSearchStrategy`: every robot walks the doubling path
  ([BaezaYates1993Searching]); it reaches a target at distance `d ≥ 1` by `9 d`
  (`doublingPlan_reaches`) and is admissible for every line parts with one robot, unit speeds and no
  faults (`doublingSearchStrategy_admissible_gen`).
* `mimicryPlan`, `mimicryReports`, `mimicrySearchStrategy`: the slow robot of two walks the same
  path at its own speed (`mimicrySearchStrategy_admissible_gen`, `mimicryPlan_reaches`).
* `exists_reliable_of_card_le_one`, `coord_dist_le`: two small facts used with them.

The statements are over the parts of the engine (`Compose.Parts`); no model of a family is used.
Moved verbatim from `Survey/LinearSearch/Proofs.lean` (hub task #4672; the namespace is unchanged).
-/

set_option linter.unusedVariables false

namespace MobilityMatters.Survey.LinearSearch.Proofs

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions

/-! ## 0. The doubling strategy, over the parts

The reference engine's `doublingPlan`, `doublingReports` and `doublingSearchStrategy`
(`Assemble/Search.lean`), defined here verbatim so that this file does not import the reference
engine; `Assemble/Search/RestateCheck.lean` proves each equal to the reference definition. -/

/-- The **trajectory of the doubling strategy** in the plane: the robot walks the doubling
trajectory of [BaezaYates1993Searching] on the `x`-axis.  It depends on neither the instance
nor the coins. -/
noncomputable def doublingPlan {k : ℕ} (_w : SearchInstance) (_r : Fin k → ℝ) (_i : Fin k)
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[doublingPos t, 0]

/-- **What the robots of the doubling strategy report**: the target, when they pass over
it, and nothing else. -/
noncomputable def doublingReports {k : ℕ} (w : SearchInstance) :
    Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
  fun i t => if doublingPlan w (fun _ => 0) i t = w.hidden then some w.hidden else none

/-- The doubling trajectory **starts at the origin**. -/
theorem doublingPlan_start {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k) :
    doublingPlan w r i 0 = 0 := by
  simp [doublingPlan, doublingPos_zero]

/-- The doubling trajectory **moves at speed at most 1**. -/
theorem doublingPlan_speed {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k) :
    SpeedBounded 1 (doublingPlan w r i) := by
  intro s t hs hst
  show dist (doublingPlan w r i s) (doublingPlan w r i t) ≤ 1 * (t - s)
  simp only [doublingPlan]
  rw [dist_line]
  have h := doublingPos_lipschitz hs hst
  simpa [abs_sub_comm] using h

/-- The doubling trajectory **stays on the line**. -/
theorem doublingPlan_domain {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k)
    (t : ℝ) : doublingPlan w r i t ∈ lineAxis := by
  simp [lineAxis, doublingPlan]

/-- The doubling strategy **reports the target when it passes over it, and never reports
another position**. -/
theorem doublingReports_reliable {k : ℕ} (w : SearchInstance) (i : Fin k) :
    Reliable (doublingPlan w (fun _ => 0)) w.hidden (doublingReports w) i := by
  constructor
  · intro t ht
    have ht' : doublingPlan w (fun _ => 0) i t = w.hidden := ht
    simp only [doublingReports]
    rw [ite_eq_left ht']
  · intro t y ht
    simp only [doublingReports] at ht
    by_cases hc : doublingPlan w (fun _ => 0) i t = w.hidden
    · simp [hc] at ht
      exact ht.symm
    · simp [hc] at ht

/-- **The doubling strategy**: one robot that walks the doubling trajectory on the `x`-axis
of the plane, and reports the target when it passes over it.  The claimed competitive ratio
is `9`. -/
noncomputable def doublingSearchStrategy : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := doublingPlan
  T := 9
  reports := doublingReports

/-- The doubling strategy **reaches the target** of an instance of the line at distance
`|x| ≥ 1` within nine times that distance, whichever robot of the team is asked. -/
theorem doublingPlan_reaches {k : ℕ} (w : SearchInstance) (i : Fin k)
    (hstart : w.start = 0) (hh1 : w.hidden 1 = 0) (hx : 1 ≤ |w.hidden 0|) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 * dist w.start w.hidden ∧
      doublingPlan w (fun _ => 0) i t = w.hidden := by
  obtain ⟨t, ht0, ht1, ht2⟩ := doubling_reaches (w.hidden 0) hx
  refine ⟨t, ht0, ?_, ?_⟩
  · rw [dist_start_hidden w hstart hh1]
    exact ht1
  · simp only [doublingPlan]
    rw [hidden_eq_linePoint hh1, ht2]

/-- **The doubling strategy is admissible** for the axes of a variant of the family whose
domain is the line, whose robots are one, whose faults are none, whose speeds are equal,
whose communication is face-to-face, and whose algorithm is deterministic or randomized:
it has one robot, it starts at the start of the instance, it moves at speed at most 1, it
stays in the domain, it does not react to the hidden point before it has reached it, and it
reports the target when it passes over it. -/
theorem doublingSearchStrategy_admissible_gen (P : Parts)
    (hrobots : P.robots = Family.Robots.One.meaning)
    (hcomm : P.communication = Model.Communication.F2f.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning)
    (hrand : P.algorithm = Model.Algorithm.Deterministic.meaning ∨
      P.algorithm = Model.Algorithm.Randomized.meaning)
    (hdomain : P.domain = Family.Domain.Line.meaning)
    (hstart : P.goal.startOk = Goal.commonStart) :
    Admissible P doublingSearchStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the team: one robot
    rw [hrobots]
    show Problems.RobotsOne doublingSearchStrategy.k
    simp [Problems.RobotsOne, doublingSearchStrategy]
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
    exact doublingPlan_speed w doublingSearchStrategy.coins i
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
  · -- the faults: the robot reports the target when it passes over it
    intro w hw
    rw [hfaults]
    show NoFaults (doublingPlan w doublingSearchStrategy.coins) w.hidden (doublingReports w)
    intro i
    exact doublingReports_reliable w i
  · -- the randomness: the trajectory does not depend on the coins
    rcases hrand with h | h <;> rw [h]
    · intro _ w r r' i t
      rfl
    · intro h'
      cases h'
  · -- the speeds: every robot has the maximum speed 1
    rw [hspeeds]
    intro _ i
    rfl

/-- **At most one of two robots is faulty**, when the adversary has chosen at most one
faulty robot. -/
lemma exists_reliable_of_card_le_one {w : SearchInstance} {i j : ℕ} (hij : i ≠ j)
    (hcard : w.faulty.card ≤ 1) : i ∉ w.faulty ∨ j ∉ w.faulty := by
  by_cases hi : i ∈ w.faulty
  · right
    intro hj
    exfalso
    have hsub : ({i, j} : Finset ℕ) ⊆ w.faulty := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    have : 2 ≤ w.faulty.card := by
      calc 2 = ({i, j} : Finset ℕ).card := by simp [hij]
        _ ≤ w.faulty.card := Finset.card_le_card hsub
    omega
  · exact Or.inl hi

/-- **The trajectory of the mimicry strategy in the plane**: the fast robot (robot `0`, of
speed `1`) walks the doubling trajectory of the line, and the slow robot (robot `1`, of the
speed `v = w.speeds 1 ≤ 1` **of the instance**, known to all) follows the same path at its
own speed.  The speeds are the instance's [Bampas2019Speeds] ("two robots with speeds `1`
and `v`"), not the strategy's. -/
noncomputable def mimicryPlan {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k)
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[doublingPos (if i.val = 0 then t else w.speeds 1 * t), 0]

/-- **What the robots of the mimicry strategy report**: the target, when they pass over
it, and nothing else. -/
noncomputable def mimicryReports {k : ℕ} (w : SearchInstance) :
    Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
  fun i t => if mimicryPlan w (fun _ => 0) i t = w.hidden then some w.hidden else none

/-- The mimicry trajectory **starts at the origin**. -/
theorem mimicryPlan_start {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k) :
    mimicryPlan w r i 0 = 0 := by
  simp [mimicryPlan, doublingPos_zero]

/-- The mimicry trajectory **moves at the speeds of the instance**: robot `0` at speed at
most `1`, robot `1` at speed at most `v = w.speeds 1 ≥ 0`. -/
theorem mimicryPlan_speed {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k)
    (hv : 0 ≤ w.speeds 1) :
    SpeedBounded (if i.val = 0 then 1 else w.speeds 1) (mimicryPlan w r i) := by
  intro s t hs hst
  by_cases hi : i.val = 0
  · simp [mimicryPlan, hi]
    rw [dist_line]
    have h : |doublingPos t - doublingPos s| ≤ t - s := doublingPos_lipschitz hs hst
    simpa [abs_sub_comm] using h
  · simp [mimicryPlan, hi]
    rw [dist_line]
    have h : |doublingPos (w.speeds 1 * t) - doublingPos (w.speeds 1 * s)|
        ≤ w.speeds 1 * (t - s) := by
      have h' := doublingPos_lipschitz (s := w.speeds 1 * s) (t := w.speeds 1 * t)
        (mul_nonneg hv hs) (mul_le_mul_of_nonneg_left hst hv)
      linarith [h']
    simpa [abs_sub_comm] using h

/-- The mimicry trajectory **stays on the line**. -/
theorem mimicryPlan_domain {k : ℕ} (w : SearchInstance) (r : Fin k → ℝ) (i : Fin k)
    (t : ℝ) :
    mimicryPlan w r i t ∈ lineAxis := by
  simp [lineAxis, mimicryPlan]

/-- The mimicry strategy **reports the target when it passes over it, and never reports
another position**. -/
theorem mimicryReports_reliable {k : ℕ} (w : SearchInstance) (i : Fin k) :
    Reliable (mimicryPlan w (fun _ => 0)) w.hidden (mimicryReports w) i := by
  constructor
  · intro t ht
    have ht' : mimicryPlan w (fun _ => 0) i t = w.hidden := ht
    simp only [mimicryReports]
    rw [ite_eq_left ht']
  · intro t y ht
    simp only [mimicryReports] at ht
    by_cases hc : mimicryPlan w (fun _ => 0) i t = w.hidden
    · simp [hc] at ht
      exact ht.symm
    · simp [hc] at ht

/-- The mimicry strategy **reaches the target** of an instance of the line at distance
`|x| ≥ 1` within `9/v` times that distance, whichever robot of the team is asked, when the
slow speed is `0 < v ≤ 1`: the fast robot walks the doubling trajectory (within `9|x|`),
and the slow one walks it at the speed `v` (within `9|x|/v`). -/
theorem mimicryPlan_reaches {k : ℕ} (w : SearchInstance) (i : Fin k)
    (hstart : w.start = 0) (hh1 : w.hidden 1 = 0) (hx : 1 ≤ |w.hidden 0|)
    (hv0 : 0 < w.speeds 1) (hv1 : w.speeds 1 ≤ 1) :
    ∃ t, 0 ≤ t ∧ t ≤ 9 / w.speeds 1 * dist w.start w.hidden ∧
      mimicryPlan w (fun _ => 0) i t = w.hidden := by
  obtain ⟨T, hT0, hT1, hT2⟩ := doubling_reaches (w.hidden 0) hx
  have hd : dist w.start w.hidden = |w.hidden 0| := dist_start_hidden w hstart hh1
  have h9 : 9 * |w.hidden 0| ≤ 9 / w.speeds 1 * |w.hidden 0| := by
    have : (9 : ℝ) ≤ 9 / w.speeds 1 := by rw [le_div_iff₀ hv0]; nlinarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  by_cases hi : i.val = 0
  · refine ⟨T, hT0, ?_, ?_⟩
    · rw [hd]
      exact hT1.trans h9
    · simp [mimicryPlan, hi]
      rw [hidden_eq_linePoint hh1, hT2]
  · refine ⟨T / w.speeds 1, div_nonneg hT0 hv0.le, ?_, ?_⟩
    · rw [hd, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hv0]
      exact hT1
    · simp [mimicryPlan, hi]
      rw [show w.speeds 1 * (T / w.speeds 1) = T by field_simp, hidden_eq_linePoint hh1, hT2]

/-- **The mimicry strategy in the assembled model of the family**: two robots that walk the
doubling trajectory, the slow one at its own speed, and that report the target when they
pass over it.  The claimed competitive ratio is `9`, in the normalisation of
[Bampas2019Speeds]: the time divided by the offline time `|x|/v` of the slow robot. -/
noncomputable def mimicrySearchStrategy : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := mimicryPlan
  T := 9
  reports := mimicryReports

/-- **The speeds of a well-formed instance of a two-speed line variant**: robot `0` has
speed `1` and robot `1` a speed `0 < v ≤ 1` (`SpeedProfile`). -/
theorem line_speeds_of_wellFormed {P : Parts} {w : SearchInstance}
    (hw : WellFormed P w) (hspeeds : P.speeds = Model.Speeds.Distinct.meaning)
    (hdomain : P.domain = Family.Domain.Line.meaning) :
    w.speeds 0 = 1 ∧ 0 < w.speeds 1 ∧ w.speeds 1 ≤ 1 := by
  have hprof := hw.speedProfile
  rw [hspeeds, hdomain] at hprof
  obtain ⟨hpos, hr⟩ := hprof
  exact ⟨hr.1, hpos 1, hr.2.1⟩

/-- The mimicry strategy is **admissible** for the parts of a two-speed line variant: the two
robots move at most at the speeds `1` and `v` of the instance, they start at the start of
the instance, they stay in the domain, their trajectories depend only on the shape of the
instance (its speeds), and they report the target when they pass over it. -/
theorem mimicrySearchStrategy_admissible_gen (P : Parts)
    (hrobots : P.robots = Family.Robots.Two.meaning)
    (hfaults : P.faults = Model.Faults.None.meaning)
    (hspeeds : P.speeds = Model.Speeds.Distinct.meaning)
    (hrand : P.algorithm = Model.Algorithm.Deterministic.meaning ∨
      P.algorithm = Model.Algorithm.Randomized.meaning)
    (hdomain : P.domain = Family.Domain.Line.meaning)
    (hstart : P.goal.startOk = Goal.commonStart) :
    Admissible P mimicrySearchStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the team: two robots
    rw [hrobots]
    show Problems.RobotsTwo mimicrySearchStrategy.k
    simp [Problems.RobotsTwo, mimicrySearchStrategy]
  · -- the start
    intro w hw
    rw [hstart]
    intro r i
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    rw [hdomain] at hdom
    obtain ⟨-, -, -, hst, -⟩ := hdom
    show mimicryPlan w r i 0 = w.start
    rw [mimicryPlan_start, hst]
  · -- the speeds: robot `0` at speed at most `1`, robot `1` at speed at most `v`
    intro w hw
    obtain ⟨h0, hv0, -⟩ := line_speeds_of_wellFormed hw hspeeds hdomain
    have hpos : ∀ i, 0 < w.speeds i := by
      have h := hw.speedProfile
      rw [hspeeds] at h
      exact h.1
    rw [hspeeds]
    refine ⟨fun i => hpos i.val, ?_⟩
    intro i
    have h := mimicryPlan_speed w mimicrySearchStrategy.coins i hv0.le
    have hsp : (if i.val = 0 then 1 else w.speeds 1) = w.speeds i.val := by
      have hi2 : i.val < 2 := i.isLt
      by_cases hi : i.val = 0
      · rw [if_pos hi, hi, h0]
      · rw [if_neg hi, show i.val = 1 by omega]
    rw [hsp] at h
    exact h
  · -- the domain
    intro w hw r i t ht
    obtain ⟨-, -, hdom, -, -, -⟩ := hw
    rw [hdomain] at hdom
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    exact mimicryPlan_domain w r i t
  · -- the communication: the trajectory depends only on the speeds of the instance
    intro w w' hw hw' hshape r i s hne
    exfalso
    have hv : w.speeds = w'.speeds := by
      rw [hfaults] at hshape
      exact Model.Faults.None.sameSpeeds w w' hshape
    have heq : mimicrySearchStrategy.γ w r i s = mimicrySearchStrategy.γ w' r i s := by
      show mimicryPlan w r i s = mimicryPlan w' r i s
      simp only [mimicryPlan, hv]
    exact absurd hne (fun h => h heq)
  · -- the faults: the robots report the target when they pass over it
    intro w hw
    rw [hfaults]
    show NoFaults (mimicryPlan w mimicrySearchStrategy.coins) w.hidden (mimicryReports w)
    intro i
    exact mimicryReports_reliable w i
  · -- the randomness: the trajectory does not depend on the coins
    rcases hrand with h | h <;> rw [h]
    · intro _ w r r' i t
      rfl
    · intro h'
      cases h'
  · -- the speeds are distinct, so the axis does not constrain them
    rw [hspeeds]
    intro h
    cases h

theorem coord_dist_le (x y : EuclideanSpace ℝ (Fin 2)) : dist (x 0) (y 0) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have := PiLp.norm_apply_le (x - y) 0
  simpa [Real.norm_eq_abs] using this

end MobilityMatters.Survey.LinearSearch.Proofs
