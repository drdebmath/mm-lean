module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication

@[expose] public section

/-!
# The assembler of the family `moving-target-search`

The survey's family `moving-target-search` belongs to the model
`search-in-geometric-domains`, but the assembler of that model
(`MobilityMatters/Assemble/Search.lean`) hides a **static** point, and has neither the axis
`direction` (does the target move away from the origin or toward it) nor the axis
`knowledge` (what the robots know of the distance `d` and of the speed `u` of the target).
This file is the assembler of the family, kept apart so that the four families the search
assembler serves are not touched.  Since 13 Nov 2026 (the split of the search engine by assumption) it
imports only the core of the search model class (`Assemble/Search/Core.lean`: `Communication`,
`rayPoint`, `starPlane`, `dist_line`) and its communication axis (`Learns`), not the old engine.  It reuses the components of the search assembler and of
the domain layer: the communication models (`Assemble.Search.Communication`,
`Assemble.Search.Learns`, built on `Search.FaceToFace`, `Search.SenderReceiver`,
`Search.Wireless`), the speed condition (`Search.EqualSpeeds`), and the geometry of the star
of `m` rays (`Assemble.Search.rayPoint`, `Assemble.Search.starPlane`).

## The problem (the survey's statement)

Robots of unit speed start at the origin of the line (or of `m` rays).  The target starts at
distance `d ≥ 1` from the origin, on a side (ray) unknown to the robots, and moves along it
at constant speed `u`, either away from the origin (`u < 1`) or toward it (`u ≥ 0`); the
robots know which.  The target cannot change its speed or direction.  Depending on the
setting the robots know `d`, `u`, both or neither.  The target is **captured** when every
robot stands on it.  **Time** is the competitive ratio: the supremum, over the target's
initial positions and speeds, of the capture time divided by the time the robots would need
if they knew the target's initial position.

## The model

* An **instance** (`MTInstance`) is the number `k` of robots, the number `m` of rays (`2`
  for the line), the ray of the target, whether it moves toward the origin, its initial
  distance `d` and its speed `u`.  The target is at `rayPoint m ray (d ± u t)` at time `t`
  (`targetPos`); on the line (`m = 2`) a target moving toward the origin crosses it and
  goes on along the other side, as in [Coleman2022Line] (the robot that waits at the origin
  meets it there).
* A **strategy** (`MTStrategy`) is the trajectory of every robot in every instance, the set
  of the senders (communication `sr`), and the **ratio it claims** in every instance, `T w`.
  The ratio may depend on the instance -- the survey's bounds depend on `u`, and, when the
  robots know nothing, on `d` as well.
* A strategy is **admissible** (`Admissible`) when its robots start at the origin, move at
  speed at most `1` (`Search.EqualSpeeds`), stay in the star, and are **causal**
  (`CommOk`): in two instances that agree on what the robots know (`SameKnown`: the team,
  the number of rays, and `d` and `u` when the variant tells them), the position of a robot
  may differ only once some robot has met the target in one of the two instances and the
  news has reached it through the communication model, in that same instance.
* A strategy **solves** an instance (`CapturesWithin`) when every robot stands on the target
  at some time `t ≥ 0` with `t ≤ T w · optTime w`, where `optTime w` is the capture time of
  robots that know the initial position: `d / (1 - u)` away, `d / (1 + u)` toward.
* The **real parameters** (`realParam`, 11 Nov 2026) are the speed `u` (`targetSpeed`) and the
  initial distance `d` (`targetDist`) of the target, which the survey's ratios are written in.
* The **real measure** (`cost`) is the claimed ratio `T w`; the natural measure `time` is
  its ceiling; the number of **edges** of an instance is its number of rays `m` (the star
  with `m` rays has `m` edges), which is how the generated lower bounds "at least `m`" read
  it.

So `RClaim … (RBound.atMost r)` says that some strategy captures every target within `r`
times the optimal time, `RNeeds M r` says that every strategy that captures every target has
claimed ratios that come arbitrarily close to `r` -- the supremum over the instances, the
survey's competitive ratio -- and `Claim … Bound.finite` says that some strategy captures
every target.

## What the model does not capture

* The communication condition is the one of the search assembler: a robot learns from a
  robot it meets (`f2f`) or from a sender (`sr`) **directly**; news relayed through a third
  robot is not modelled.  The variants of the family have one or two robots, for which this
  is no restriction.
* Only the values of the axes `faults = none`, `speeds = equal` and
  `algorithm = deterministic` are assembled: they are the values every variant of the family
  records.
* A target moving toward the origin on `m ≥ 3` rays leaves the star when it passes the
  origin (`rayPoint` with a negative radius); no variant of the survey has such a target.
-/

namespace MobilityMatters.Assemble.MovingTarget

open MobilityMatters.Search
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search (Communication Learns rayPoint starPlane dist_line)

/-! ## The axes -/

/-- The **domain** axis: `m ≥ 2` rays from a common origin, or the line (two rays). -/
inductive MTDomain where
  | rays
  | line
  deriving DecidableEq, Repr

/-- The **robots** axis: any number `k ≥ 1`, one robot, or two robots. -/
inductive MTRobots where
  | any
  | one
  | two
  deriving DecidableEq, Repr

/-- The **direction** axis: the robots do not know, or the target moves away from the
origin, or toward it. -/
inductive MTDirection where
  | unknown
  | away
  | toward
  deriving DecidableEq, Repr

/-- The **knowledge** axis: the robots know nothing, the speed `u`, the distance `d`, or
both. -/
inductive MTKnowledge where
  | none
  | speed
  | distance
  | full
  deriving DecidableEq, Repr

/-- The **faults** axis: only the value `none`, the one every variant records, is
assembled. -/
inductive MTFaults where
  | none
  deriving DecidableEq, Repr

/-- The **speeds** axis: only the value `equal` (unit speed), the one every variant
records, is assembled. -/
inductive MTSpeeds where
  | equal
  deriving DecidableEq, Repr

/-- The **algorithm** axis: only deterministic strategies are assembled. -/
inductive MTRandomness where
  | deterministic
  deriving DecidableEq, Repr

/-- The id the survey records for a domain. -/
def MTDomain.id : MTDomain → String
  | .rays => "rays" | .line => "line"

/-- The id the survey records for a team. -/
def MTRobots.id : MTRobots → String
  | .any => "any" | .one => "one" | .two => "two"

/-- The id the survey records for a direction. -/
def MTDirection.id : MTDirection → String
  | .unknown => "unknown" | .away => "away" | .toward => "toward"

/-- The id the survey records for a knowledge. -/
def MTKnowledge.id : MTKnowledge → String
  | .none => "none" | .speed => "speed" | .distance => "distance" | .full => "full"

/-- The id the survey records for the faults. -/
def MTFaults.id : MTFaults → String
  | .none => "none"

/-- The id the survey records for the speeds. -/
def MTSpeeds.id : MTSpeeds → String
  | .equal => "equal"

/-- The id the survey records for the algorithm. -/
def MTRandomness.id : MTRandomness → String
  | .deterministic => "deterministic"

/-- The **axes** of a variant of the family. -/
structure MTAxes where
  domain : MTDomain
  robots : MTRobots
  direction : MTDirection
  knowledge : MTKnowledge
  communication : Communication
  faults : MTFaults
  speeds : MTSpeeds
  randomness : MTRandomness

/-- The **assumptions** of a variant, in the alphabetical order of the axis names.  The
survey records the direction, the faults, the knowledge, the team and the speeds of every
variant; the domain when it is the line (the rays are the weakest value); the communication
when there is more than one robot; and never the algorithm (every variant is
deterministic). -/
def axesToAssumptions (a : MTAxes) : Assumptions :=
  (match a.robots with
    | .one => []
    | _ => [("communication", a.communication.id)]) ++
  [("direction", a.direction.id)] ++
  (match a.domain with
    | .rays => []
    | .line => [("domain", "line")]) ++
  [("faults", a.faults.id), ("knowledge", a.knowledge.id), ("robots", a.robots.id),
    ("speeds", a.speeds.id)]

/-- The **goal** of the family: capture the target, scored by the competitive ratio. -/
inductive MTGoal where
  | capture
  deriving DecidableEq, Repr

/-- The goal of the family `moving-target-search`. -/
def captureGoal : MTGoal := .capture

/-! ## The instances -/

/-- An **instance**: the team, the number of rays (`2` for the line), the ray of the target,
whether it moves toward the origin, its initial distance and its speed. -/
structure MTInstance where
  k : ℕ
  m : ℕ
  ray : ℕ
  toward : Bool
  d : ℝ
  u : ℝ

/-- The **team condition**. -/
def RobotsOk : MTRobots → ℕ → Prop
  | .any, k => 1 ≤ k
  | .one, k => k = 1
  | .two, k => k = 2

/-- The **domain condition**: the line has two rays, a star at least two; the target is on
one of them. -/
def DomainOk : MTDomain → MTInstance → Prop
  | .line, w => w.m = 2 ∧ w.ray < 2
  | .rays, w => 2 ≤ w.m ∧ w.ray < w.m

/-- The **direction condition**: when the robots know the direction, the instance has it. -/
def DirectionOk : MTDirection → MTInstance → Prop
  | .unknown, _ => True
  | .away, w => w.toward = false
  | .toward, w => w.toward = true

/-- An instance is **well formed** for the axes: the team, the domain and the direction are
the axes', the target starts at distance at least `1`, and its speed is non-negative, and
below `1` when it moves away. -/
def WellFormed (axes : MTAxes) (w : MTInstance) : Prop :=
  RobotsOk axes.robots w.k ∧ DomainOk axes.domain w ∧ DirectionOk axes.direction w ∧
    1 ≤ w.d ∧ 0 ≤ w.u ∧ (w.toward = false → w.u < 1)

/-- The **signed distance** of the target from the origin, along its ray, at time `t`. -/
noncomputable def targetDist (w : MTInstance) (t : ℝ) : ℝ :=
  if w.toward then w.d - w.u * t else w.d + w.u * t

/-- The **position** of the target at time `t`. -/
noncomputable def targetPos (w : MTInstance) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rayPoint w.m w.ray (targetDist w t)

/-- The **optimal time**: the capture time of robots that know the initial position of the
target, the denominator of the competitive ratio. -/
noncomputable def optTime (w : MTInstance) : ℝ :=
  if w.toward then w.d / (1 + w.u) else w.d / (1 - w.u)

/-- The robots know the distance. -/
def knowsDistance : MTKnowledge → Bool
  | .distance => true | .full => true | _ => false

/-- The robots know the speed. -/
def knowsSpeed : MTKnowledge → Bool
  | .speed => true | .full => true | _ => false

/-- Two instances **look the same to the robots** before they meet the target: the same
team, the same number of rays, and the same distance and speed when the robots know them.
(The direction is fixed by the well-formedness when the robots know it.) -/
def SameKnown (kn : MTKnowledge) (w w' : MTInstance) : Prop :=
  w.k = w'.k ∧ w.m = w'.m ∧ (knowsDistance kn = true → w.d = w'.d) ∧
    (knowsSpeed kn = true → w.u = w'.u)

/-! ## The strategies -/

/-- A **strategy**: the team, the senders (communication `sr`), the trajectory of every
robot in every instance, and the competitive ratio it claims in every instance. -/
structure MTStrategy where
  k : ℕ
  senders : Set (Fin k)
  γ : MTInstance → Fin k → ℝ → EuclideanSpace ℝ (Fin 2)
  T : MTInstance → ℝ

/-- Robot `j` stands on the target of `w` at time `v`. -/
def Met (alg : MTStrategy) (w : MTInstance) (j : Fin alg.k) (v : ℝ) : Prop :=
  alg.γ w j v = targetPos w v

/-- The **causality condition**: in two instances that look the same to the robots, the
position of robot `i` may differ at time `s` only if, **in one of them**, some robot `j` met
the target at a time `v ≤ s` and robot `i` could learn it from robot `j` between `v` and `s`
**in that same run**.  (Until 10 November 2026 the channel was asked in the run of `w`
whatever the run of the meeting, which, for both orders of a pair, asked for the channel in
both runs; see `proof/search-commok-repair.md`.) -/
def CommOk (axes : MTAxes) (alg : MTStrategy) (w w' : MTInstance) : Prop :=
  SameKnown axes.knowledge w w' →
    ∀ (i : Fin alg.k) (s : ℝ), 0 ≤ s → alg.γ w i s ≠ alg.γ w' i s →
      ∃ (j : Fin alg.k) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧
        ((Learns axes.communication alg.senders (alg.γ w) j i v s ∧ Met alg w j v) ∨
          (Learns axes.communication alg.senders (alg.γ w') j i v s ∧ Met alg w' j v))

/-- **The met clause** of the condition: two runs of instances that look the same agree
until some robot has met the target of one of them. -/
theorem CommOk.met {axes : MTAxes} {alg : MTStrategy} {w w' : MTInstance}
    (h : CommOk axes alg w w') (hsame : SameKnown axes.knowledge w w') (i : Fin alg.k)
    (s : ℝ) (hs : 0 ≤ s) (hne : alg.γ w i s ≠ alg.γ w' i s) :
    ∃ (j : Fin alg.k) (v : ℝ), 0 ≤ v ∧ v ≤ s ∧ (Met alg w j v ∨ Met alg w' j v) := by
  obtain ⟨j, v, hv0, hvs, ⟨-, hm⟩ | ⟨-, hm⟩⟩ := h hsame i s hs hne
  · exact ⟨j, v, hv0, hvs, Or.inl hm⟩
  · exact ⟨j, v, hv0, hvs, Or.inr hm⟩

/-- An **admissible** strategy: its team is the axis', its robots start at the origin, move
at unit speed, stay in the star, and are causal. -/
def Admissible (axes : MTAxes) (alg : MTStrategy) : Prop :=
  RobotsOk axes.robots alg.k ∧
    (∀ w, WellFormed axes w → ∀ i, alg.γ w i 0 = 0) ∧
    (∀ w, WellFormed axes w → EqualSpeeds (alg.γ w)) ∧
    (∀ w, WellFormed axes w → ∀ i t, 0 ≤ t → alg.γ w i t ∈ starPlane w.m) ∧
    (∀ w w', WellFormed axes w → WellFormed axes w' → CommOk axes alg w w')

/-- Every robot stands on the target at time `t`. -/
def Captured (alg : MTStrategy) (w : MTInstance) (t : ℝ) : Prop :=
  ∀ i : Fin alg.k, alg.γ w i t = targetPos w t

/-- The strategy **captures the target within its claimed ratio**. -/
def CapturesWithin (alg : MTStrategy) (w : MTInstance) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ alg.T w * optTime w ∧ Captured alg w t

/-! ## The assembler -/

/-- **The real parameters of an instance** (11 Nov 2026, G7): the speed `u` and the initial
distance `d` of the target, the parameters the survey's ratios are written in; the parameters
of the other families are not parameters of this one (`0`). -/
def mtParam : RealParam → MTInstance → ℝ
  | .targetSpeed, w => w.u
  | .targetDist, w => w.d
  | _, _ => 0


/-- The **assembled model** of a variant of the family `moving-target-search`. -/
noncomputable def assemble (axes : MTAxes) (_goal : MTGoal) : Model where
  assumptions := axesToAssumptions axes
  World := { w : MTInstance // WellFormed axes w }
  Algo := { alg : MTStrategy // Admissible axes alg }
  goal alg w := alg.1.k = w.1.k ∧ ∃ t, 0 ≤ t ∧ Captured alg.1 w.1 t
  Solves alg w := CapturesWithin alg.1 w.1
  team w := w.1.k
  size w := w.1.m + 1
  edges w := w.1.m
  degree w := w.1.m
  agents alg := alg.1.k
  colours _ := 0
  bits _ _ := 0
  time alg w := Nat.ceil (alg.1.T w.1)
  cost alg w := alg.1.T w.1
  admits alg w := w.1.k = alg.1.k
  realParam p w := mtParam p w.1

/-- The assembled model carries the assumptions of the variant. -/
theorem assemble_assumptions (axes : MTAxes) (goal : MTGoal) :
    (assemble axes goal).assumptions = axesToAssumptions axes := rfl

/-! ## The geometry of the line -/

lemma rayPoint_two_zero (r : ℝ) : rayPoint 2 0 r = !₂[r, 0] := by
  simp [rayPoint]

lemma rayPoint_two_one (r : ℝ) : rayPoint 2 1 r = !₂[-r, 0] := by
  have h : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  simp only [rayPoint]
  rw [h, Real.cos_pi, Real.sin_pi]
  congr 1
  simp

lemma linePoint_zero : (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

lemma linePoint_mem_starPlane (x : ℝ) : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) ∈ starPlane 2 := by
  by_cases hx : 0 ≤ x
  · exact ⟨0, x, (rayPoint_two_zero x).symm, hx⟩
  · refine ⟨1, -x, ?_, by linarith⟩
    rw [rayPoint_two_one, neg_neg]

lemma linePoint_inj {a b : ℝ} (h : (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[b, 0]) :
    a = b := by
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  simpa using this

/-- The **side** of the target on the line: `1` on ray `0`, `-1` on ray `1`. -/
noncomputable def side (w : MTInstance) : ℝ := if w.ray = 0 then 1 else -1

lemma side_sq (w : MTInstance) : side w * side w = 1 := by
  unfold side; split <;> norm_num

/-- On the line, the target is the point of the `x`-axis at its signed distance times its
side. -/
lemma targetPos_line {w : MTInstance} (hm : w.m = 2) (hr : w.ray < 2) (t : ℝ) :
    targetPos w t = !₂[side w * targetDist w t, 0] := by
  unfold targetPos side
  rw [hm]
  rcases (by omega : w.ray = 0 ∨ w.ray = 1) with h | h
  · rw [h, rayPoint_two_zero]; simp
  · rw [h, rayPoint_two_one]; simp

lemma optTime_pos {axes : MTAxes} {w : MTInstance} (hw : WellFormed axes w) :
    0 < optTime w := by
  obtain ⟨-, -, -, hd, hu, hu1⟩ := hw
  unfold optTime
  cases ht : w.toward
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have := hu1 ht
    apply div_pos <;> linarith
  · simp only [↓reduceIte]
    apply div_pos <;> linarith

lemma one_le_of_robotsOk {r : MTRobots} {k : ℕ} (h : RobotsOk r k) : 1 ≤ k := by
  cases r <;> simp only [RobotsOk] at h <;> omega

/-! ## Strategies on the line that do not react to the target

A strategy whose robots all follow one **plan** on the line -- a function of the instance,
through what the robots know of it, and of the time -- is admissible as soon as the plan
starts at the origin and moves at unit speed: its robots never react to the target, so the
causality condition holds for every communication model. -/

/-- The strategy whose `k` robots all follow the plan on the line, with the claimed ratio
`T`. -/
noncomputable def lineStrategy (k : ℕ) (plan : MTInstance → ℝ → ℝ) (T : MTInstance → ℝ) :
    MTStrategy where
  k := k
  senders := ∅
  γ w _ t := !₂[plan w t, 0]
  T := T

theorem lineStrategy_admissible (axes : MTAxes) (k : ℕ) (hk : RobotsOk axes.robots k)
    (hdom : axes.domain = .line) (plan : MTInstance → ℝ → ℝ) (T : MTInstance → ℝ)
    (h0 : ∀ w, WellFormed axes w → plan w 0 = 0)
    (hlip : ∀ w, WellFormed axes w → ∀ s t, 0 ≤ s → s ≤ t → |plan w t - plan w s| ≤ t - s)
    (hknown : ∀ w w', WellFormed axes w → WellFormed axes w' →
      SameKnown axes.knowledge w w' → plan w = plan w') :
    Admissible axes (lineStrategy k plan T) := by
  refine ⟨hk, ?_, ?_, ?_, ?_⟩
  · intro w hw i
    show (!₂[plan w 0, 0] : EuclideanSpace ℝ (Fin 2)) = 0
    rw [h0 w hw, linePoint_zero]
  · intro w hw i s t hs hst
    show dist (!₂[plan w s, 0] : EuclideanSpace ℝ (Fin 2)) !₂[plan w t, 0] ≤ 1 * (t - s)
    rw [dist_line, abs_sub_comm, one_mul]
    exact hlip w hw s t hs hst
  · intro w hw i t _
    have hm : w.m = 2 := by
      have h := hw.2.1
      rw [hdom] at h
      exact h.1
    rw [hm]
    exact linePoint_mem_starPlane _
  · intro w w' hw hw' hsame i s _ hne
    exfalso
    apply hne
    show (!₂[plan w s, 0] : EuclideanSpace ℝ (Fin 2)) = !₂[plan w' s, 0]
    rw [hknown w w' hw hw' hsame]

open Classical in
/-- The ratio a strategy that captures every target can claim: the capture time divided by
the optimal time. -/
noncomputable def captureRatio (plan : MTInstance → ℝ → ℝ) (w : MTInstance) : ℝ :=
  if h : ∃ t, 0 ≤ t ∧ plan w t = side w * targetDist w t then
    Classical.choose h / optTime w
  else 0

/-- **A plan that meets the target of every instance captures it** within the ratio
`captureRatio`. -/
theorem lineStrategy_captures (axes : MTAxes) (k : ℕ) (hdom : axes.domain = .line)
    (plan : MTInstance → ℝ → ℝ) (w : MTInstance) (hw : WellFormed axes w)
    (hmeet : ∃ t, 0 ≤ t ∧ plan w t = side w * targetDist w t) :
    CapturesWithin (lineStrategy k plan (captureRatio plan)) w := by
  have hdw := hw.2.1
  rw [hdom] at hdw
  obtain ⟨hm, hr⟩ := hdw
  have hopt := optTime_pos hw
  refine ⟨Classical.choose hmeet, (Classical.choose_spec hmeet).1, ?_, ?_⟩
  · show Classical.choose hmeet ≤ captureRatio plan w * optTime w
    unfold captureRatio
    split_ifs
    rw [div_mul_cancel₀ _ (ne_of_gt hopt)]
  · intro i
    show (!₂[plan w (Classical.choose hmeet), 0] : EuclideanSpace ℝ (Fin 2)) = _
    rw [targetPos_line hm hr, (Classical.choose_spec hmeet).2]

/-- **The plan meets the target** as soon as it is, at some time, at least as far along the
target's side as the target: the intermediate value theorem. -/
theorem meet_of_overtake (plan : ℝ → ℝ) (σ : ℝ) (D : ℝ → ℝ)
    (hplan : ContinuousOn plan (Set.Ici 0)) (hD : Continuous D)
    (h0 : σ * plan 0 ≤ D 0) {T : ℝ} (hT : 0 ≤ T) (hTD : D T ≤ σ * plan T) :
    ∃ t, 0 ≤ t ∧ σ * plan t = D t := by
  have hcont : ContinuousOn (fun t => σ * plan t - D t) (Set.Icc 0 T) := by
    apply ContinuousOn.sub
    · exact (hplan.mono Set.Icc_subset_Ici_self).const_smul σ
    · exact hD.continuousOn
  have hivt := intermediate_value_Icc hT hcont
  have hmem : (0 : ℝ) ∈ Set.Icc (σ * plan 0 - D 0) (σ * plan T - D T) := by
    constructor <;> linarith
  obtain ⟨t, ht, hft⟩ := hivt hmem
  exact ⟨t, ht.1, by simp only at hft; linarith⟩

/-- A plan that moves at unit speed is continuous on the times `t ≥ 0`. -/
theorem continuousOn_of_lip (f : ℝ → ℝ)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ t - s) : ContinuousOn f (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  rcases le_total a b with h | h
  · have := hlip a b ha h
    rw [abs_sub_comm]
    calc |f b - f a| ≤ b - a := this
      _ = |a - b| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      _ < ε := hab
  · have := hlip b a hb h
    calc |f a - f b| ≤ a - b := this
      _ = |a - b| := by rw [abs_of_nonneg (by linarith)]
      _ < ε := hab

/-- The assembled model has the strategies of `lineStrategy` as algorithms. -/
noncomputable def lineAlgo (axes : MTAxes) (goal : MTGoal) (k : ℕ) (plan : MTInstance → ℝ → ℝ)
    (T : MTInstance → ℝ) (h : Admissible axes (lineStrategy k plan T)) :
    (assemble axes goal).Algo :=
  ⟨lineStrategy k plan T, h⟩

/-- **A well-formed instance of every admitted team on the line** (the inhabitation guard of
`Framework.Claim`, 5 Nov 2026): the target at distance `1` on the first ray, standing still,
moving the way the direction axis says. -/
theorem exists_line_instance (axes : MTAxes) (k : ℕ) (hk : RobotsOk axes.robots k)
    (hdom : axes.domain = .line) : ∃ w : MTInstance, WellFormed axes w ∧ w.k = k := by
  have hd : DomainOk axes.domain ⟨k, 2, 0, false, 1, 0⟩ := by rw [hdom]; exact ⟨rfl, by norm_num⟩
  have hd' : DomainOk axes.domain ⟨k, 2, 0, true, 1, 0⟩ := by rw [hdom]; exact ⟨rfl, by norm_num⟩
  cases hdir : axes.direction with
  | unknown =>
    exact ⟨⟨k, 2, 0, false, 1, 0⟩, ⟨hk, hd, by rw [hdir]; trivial, le_rfl, le_rfl,
      fun _ => by norm_num⟩, rfl⟩
  | away =>
    exact ⟨⟨k, 2, 0, false, 1, 0⟩, ⟨hk, hd, by rw [hdir]; rfl, le_rfl, le_rfl,
      fun _ => by norm_num⟩, rfl⟩
  | toward =>
    exact ⟨⟨k, 2, 0, true, 1, 0⟩, ⟨hk, hd', by rw [hdir]; rfl, le_rfl, le_rfl,
      fun h => Bool.noConfusion h⟩, rfl⟩

/-- **The finite claim of a variant on the line**: a plan that starts at the origin, moves
at unit speed, depends only on what the robots know, and meets the target of every instance,
discharges `Claim … Bound.finite`. -/
theorem claim_finite_of_plan (axes : MTAxes) (goal : MTGoal) (k : ℕ)
    (hk : RobotsOk axes.robots k) (hdom : axes.domain = .line) (plan : MTInstance → ℝ → ℝ)
    (h0 : ∀ w, WellFormed axes w → plan w 0 = 0)
    (hlip : ∀ w, WellFormed axes w → ∀ s t, 0 ≤ s → s ≤ t → |plan w t - plan w s| ≤ t - s)
    (hknown : ∀ w w', WellFormed axes w → WellFormed axes w' →
      SameKnown axes.knowledge w w' → plan w = plan w')
    (hmeet : ∀ w, WellFormed axes w → ∃ t, 0 ≤ t ∧ plan w t = side w * targetDist w t) :
    Claim (assemble axes goal) Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨lineAlgo axes goal k plan (captureRatio plan)
    (lineStrategy_admissible axes k hk hdom plan _ h0 hlip hknown),
    trivial, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hw, hwk⟩ := exists_line_instance axes k hk hdom
    exact ⟨⟨w, hw⟩, hwk⟩
  intro w _
  exact lineStrategy_captures axes k hdom plan w.1 w.2 (hmeet w.1 w.2)

end MobilityMatters.Assemble.MovingTarget
