module

public import MobilityMatters.Survey.Convergence.Goal
public import MobilityMatters.Formalization.Claims.Convergence.LimitedAsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Plane.CommonTargetContraction
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.KAsync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.Convergence.Goal

@[expose] public section

/-!
# The model of the variant `limited-async` of the family `convergence`: k-ASYNC, connected start

Hand-written leaf model (hub task 369; contract of audit #189, items C1-C2) of

* [Katreniak2011Convergence]: B. Katreniak, *Convergence with limited visibility by asynchronous
  mobile robots*, SIROCCO 2011, pp. 125-137;
* [Kirkpatrick2024Separating]: D. Kirkpatrick, I. Kostitsyna, A. Navarra, G. Prencipe, N. Santoro,
  *Separating bounded and unbounded asynchrony for autonomous robots: point convergence with
  limited visibility*, 2024 (pages below: the version arXiv 2105.13042v1).

The model is `model k`, one for every bound `k` on the asynchrony.

**The model of the papers and its reading here.**

* **k-ASYNC**: "from the moment one robot observes the current situation to the moment it finishes
  its movement, no other robot performs more than k starts of the full activation cycles"
  ([Katreniak2011Convergence] p. 128); "at most k activations of one robot can occur within a
  single active interval of another" ([Kirkpatrick2024Separating] Sect. 2.3.1, p. 10).  The runs are
  the event runs of the engine (separate *Look*, *Compute* and *Move* events) with the constraint
  `PlaneEventRun.KBoundedOn k`: `scheduler = k-async` (`KAsync.meaning k`).
* **Visibility**: a robot sees the robots at distance at most `V`: `visibility = limited`.  The
  unit of distance of the model is `V`, so the radius is `1`.  The robots do not know it
  ([Katreniak2011Convergence] p. 127, "The robots don't know r"; [Kirkpatrick2024Separating] p. 6,
  "dependence on the visibility range V is not built into the algorithm"): `unit = variable`, the
  adversary chooses the unit of a robot at every *Look*.
* **Movement**: a robot may stop before its destination: `movement = non-rigid`, with the least
  travelled distance `δ` (the robot reaches its destination or travels at least `δ`).
  [Katreniak2011Convergence] p. 127: a fixed distance `θ` "unknown for the algorithm" (moved at
  least once in `Q` cycles, which allows more runs than the engine does);
  [Kirkpatrick2024Separating] Sect. 2.3.2, p. 10: a fraction `ξ ∈ (0, 1]` of the way, "unknown to
  the robots", which by footnote 6 subsumes the bound `δ` for moves of length `O(V)`.
* **`δ` belongs to the instance.**  Once the radius is `1`, a fixed `δ = 1` would make every move
  of length at most `V` rigid (`stopPoint_one_eq`), and rescaling the start no longer gives the
  other values of `δ / V`.  So an instance of `model k` carries an arbitrary `δ > 0`, and one
  program, which is not told `δ`, runs on all of them.  The model with one fixed `δ` is
  `modelAt k δ`; a row over `model k` gives the row over every `modelAt k δ`
  (`claim_modelAt_of_claim`), `modelAt k 1` included.
* Points, no obstruction, oblivious, anonymous, one deterministic algorithm, no fault, no light
  ([Katreniak2011Convergence] p. 127): `body = point`, `opacity = transparent`,
  `memory = oblivious`, `ids = anonymous`, `algorithm = deterministic`, `faults = none`.
  "It cannot tell how many robots are at a given location" (p. 127): `multiplicity = none`.
  "No kind of agreement on the unit of length, the origin and the orientation of angles" (p. 127):
  `frames = none`.  The model re-chooses the frame at every activation
  (engine finding PE-frames-per-activation).
* [Kirkpatrick2024Separating] also tolerates small errors of perception and motion; the model is
  the error-free case.
* The team is any `n ≥ 2` (`GatherAny`); one robot is not an instance of the model.

**The goal and the start.**  Convergence of all the robots to one point (`Specs.Converges`), as in
the family's goal; the only change is the start: "with ... the initial visibility graph being
connected" ([Katreniak2011Convergence] p. 128), "starting from an arbitrary connected
configuration" ([Kirkpatrick2024Separating] Sect. 2.4, p. 10).  The time bound of the family's goal
is solvability, so "finite" time is the only time stated.

**The assumption list.**  The survey's list `assumptions_limited_async` omits the scheduler, which
the engine would read as full ASYNC, where the question is open ([Kirkpatrick2024Separating]
Sect. 8, Q2, p. 37).  The model's list is the survey's with `scheduler = k-async` added
(`model_assumptions`), so the two are different (`model_assumptions_ne`).  The value of `k`, the
connected start and the unknown `δ` are not in the list.

| source | Lean name | status |
|---|---|---|
| the assumptions of both papers, `k`-ASYNC, `δ` unknown | `axesAt`, `partsAt`, `modelAt`, `model` | DEFINED |
| connected start ([Katreniak2011Convergence] p. 128; [Kirkpatrick2024Separating] Sect. 2.4 p. 10) | `goalMeaning` | DEFINED |
| the goal differs from the family's in the start only | `goalMeaning_eq` | PROVED |
| the model's assumptions are the survey's and `scheduler = k-async` | `model_assumptions`, `model_assumptions_ne` | PROVED |
| [Katreniak2011Convergence] Thm 7, p. 135 (survey result, `k = 1`) | `katreniakRow` | STATED ONLY |
| [Kirkpatrick2024Separating] pp. 5-6, p. 29 (survey result, every `k ≥ 1`) | `kirkpatrickRow` | STATED ONLY |
| the second row gives the first | `katreniakRow_of_kirkpatrickRow` | PROVED |
| a row over `model k` gives the row for every fixed `δ` | `claim_modelAt_of_claim` | PROVED |
| `δ = V` would make moves of length at most `V` rigid | `stopPoint_one_eq` | PROVED |
| every program has an admitted k-ASYNC event run, `k ≥ 1` | `exists_admitted_kAsyncRun` | PROVED |
| what the idle program solves, `k ≥ 1` | `idle_solves_iff` | PROVED |
| sanity: an admitted world for every team `n ≥ 2` and every `δ > 0` | `togetherWorld`, `admits_all` | PROVED |
| sanity: a program that meets the goal on an admitted world | `idle_solves_together` | PROVED |
| sanity: a program that fails on an admitted world | `idle_fails_pair` | PROVED |
| sanity: two robots at distance above `V` are not a start | `not_connected_pair` | PROVED |

[Katreniak2011Convergence]: https://doi.org/10.1007/978-3-642-22212-2_12
[Kirkpatrick2024Separating]: https://doi.org/10.1007/s00446-024-00463-7
-/

namespace MobilityMatters.Survey.Convergence.LimitedAsyncModel

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Assemble.PlaneEvents

noncomputable section

/-! ## The goal, with a connected start -/

/-- The **goal record** of the variant: the family `convergence`, any team. -/
def goal_limited_async : PlaneGoal where
  family := .convergence
  reading := .goal
  measure := .rounds
  team := .any

/-- **The goal of the variant**: the goal of the family `convergence`, from a start whose
visibility graph is connected ([Katreniak2011Convergence] p. 128; [Kirkpatrick2024Separating]
Sect. 2.4, p. 10). -/
def goalMeaning : Family.Goal.Meaning :=
  { Family.Convergence.Goal.meaning goal_limited_async with
    start := fun _ V w => V.connected w.2.start }

/-- The goal of the variant is the family's goal in every field but the start. -/
theorem goalMeaning_eq :
    { goalMeaning with start := (Family.Convergence.Goal.meaning goal_limited_async).start } =
      Family.Convergence.Goal.meaning goal_limited_async := rfl

/-! ## The model for one stopping distance -/

/-- The **axes** of the variant, for the bound `k` on the asynchrony and the least travelled
distance `δ` of a stopped move, in units of the visibility radius. -/
def axesAt (k : ℕ) (δ : ℝ) : PlaneAxes where
  body := .point
  scheduler := .kAsync k
  memory := .oblivious
  frames := .none
  movement := .nonRigid δ
  multiplicity := .none
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .variable

/-- The **meanings of the assumptions** of the variant, and its goal with a connected start. -/
def partsAt (k : ℕ) (δ : ℝ) : Compose.Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.KAsync.meaning k
  memory := Model.Memory.Oblivious.meaning
  frames := Model.Frames.None.meaning
  movement := Model.Movement.NonRigid.meaning δ
  multiplicity := Model.Multiplicity.None.meaning
  visibility := Model.Visibility.Limited.meaning 1
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.None.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := goalMeaning

/-- The parts fit the type layer of the axes. -/
theorem partsAt_fits (k : ℕ) (δ : ℝ) : (partsAt k δ).Fits (axesAt k δ) where
  access := rfl
  state := rfl
  level := rfl
  visibility := rfl
  movement := rfl
  opacity := rfl
  sight := fun _ _ _ => rfl

/-- The model with one **fixed** least travelled distance `δ`.  A program of this model may depend
on `δ`; the model of the variant is `model`. -/
def modelAt (k : ℕ) (δ : ℝ) : Formalization.Model :=
  Compose.composeT (axesAt k δ) goal_limited_async (partsAt k δ) rfl

/-- **Why `δ` is not fixed**: with `δ = V = 1` a robot reaches every destination at distance at
most `1`, whatever the adversary chooses. -/
theorem stopPoint_one_eq {p g : P} (τ : ℝ) (h : dist p g ≤ 1) : stopPoint p g τ 1 = g :=
  stopPoint_eq_target_of_dist_le one_pos h

/-! ## The model of the variant -/

/-- The same program run with another stopping distance: every field is copied, so the program
cannot read `δ`. -/
def withStop {k : ℕ} {δ₀ : ℝ} (p : PlaneUniformProgram (axesAt k δ₀)) (δ : ℝ) :
    PlaneUniformProgram (axesAt k δ) where
  c := p.c
  init := p.init
  initLight := p.initLight
  compute := p.compute
  keep := p.keep
  halt := p.halt

/-- The program as an algorithm of the model with the stopping distance `δ`. -/
def runAt {k : ℕ} (p : PlaneUniformProgram (axesAt k 1)) (δ : ℝ) : (modelAt k δ).Algo :=
  (⟨withStop p δ, Parts.uniform_admissible (partsAt k δ) (axesAt k δ) goal_limited_async rfl _⟩ :
    UniformAlgo ((partsAt k δ).readings (axesAt k δ) goal_limited_async) goal_limited_async)

/-- The **model** of the variant "Limited visibility, asynchronous" of the family `convergence`,
in k-ASYNC and from a connected start: see the module docstring.  An instance is a stopping
distance `δ > 0` and an instance of `modelAt k δ`; an algorithm is one program, uniform in the
team and in `δ`. -/
def model (k : ℕ) : Formalization.Model where
  assumptions := (modelAt k 1).assumptions
  World := Σ δ : { δ : ℝ // 0 < δ }, (modelAt k δ.1).World
  Algo := PlaneUniformProgram (axesAt k 1)
  goal p w := (modelAt k w.1.1).goal (runAt p w.1.1) w.2
  Solves p w := (modelAt k w.1.1).Solves (runAt p w.1.1) w.2
  team w := (modelAt k w.1.1).team w.2
  size w := (modelAt k w.1.1).size w.2
  edges w := (modelAt k w.1.1).edges w.2
  degree w := (modelAt k w.1.1).degree w.2
  -- The declared team is not read: the team of a run is `teamAt`, as in `composeT`.
  agents p := (modelAt k 1).agents (runAt p 1)
  colours p := (partsAt k 1).memory.colours p.c
  bits p w := (modelAt k w.1.1).bits (runAt p w.1.1) w.2
  time p w := (modelAt k w.1.1).time (runAt p w.1.1) w.2
  admits p w := (modelAt k w.1.1).admits (runAt p w.1.1) w.2
  timeBounded p w := (modelAt k w.1.1).timeBounded (runAt p w.1.1) w.2
  teamAt p w := (modelAt k w.1.1).teamAt (runAt p w.1.1) w.2
  coloursAt p w := (modelAt k w.1.1).coloursAt (runAt p w.1.1) w.2

/-- The **assumptions** of the model: the survey's list for the variant, and the scheduler the
survey's list omits. -/
theorem model_assumptions (k : ℕ) :
    (model k).assumptions =
      Claims.convergence.assumptions_limited_async ++ [("scheduler", "k-async")] := by
  change axesToAssumptions (axesAt k 1) goal_limited_async = _
  rfl

/-- The model's assumption list is not the survey's list. -/
theorem model_assumptions_ne (k : ℕ) :
    (model k).assumptions ≠ Claims.convergence.assumptions_limited_async := by
  rw [model_assumptions]
  decide

/-- The team belongs to the instance. -/
theorem model_teamAt (k : ℕ) (p : (model k).Algo) (w : (model k).World) :
    (model k).teamAt p w = (model k).team w := rfl

/-- Every program has `0` colours. -/
theorem colours_eq_zero (k : ℕ) (p : (model k).Algo) : (model k).colours p = 0 := rfl

/-- Every program admits every instance (the team comes from the instance). -/
theorem admits_all {k : ℕ} (p : (model k).Algo) (w : (model k).World) : (model k).admits p w :=
  composeT_admits (partsAt k w.1.1) rfl (runAt p w.1.1) w.2

/-! ## The survey's rows over the model (stated only) -/

/-- **[Katreniak2011Convergence] Theorem 7** (p. 135), the survey's result row over the model with
`k = 1`: one program with `0` colours solves every instance.  STATED ONLY: the proof is a follow-up
task. -/
def katreniakRow : Prop :=
  Claim (model 1) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **[Kirkpatrick2024Separating]**, the survey's result row: for every bound `k ≥ 1` some program
with `0` colours, which may depend on `k` (p. 6: "scale the motion function ... by a factor of
1/k"), solves every instance in k-ASYNC.  STATED ONLY: the proof is a follow-up task. -/
def kirkpatrickRow : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Claim (model k) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- The row for every `k ≥ 1` contains the row for `k = 1`. -/
theorem katreniakRow_of_kirkpatrickRow (h : kirkpatrickRow) : katreniakRow := h 1 le_rfl

/-! ## Instances -/

/-- The instance of `n ≥ 2` robots, all at the origin, with the stopping distance `δ`. -/
def togetherWorld (k n : ℕ) (hn : 2 ≤ n) (δ : { δ : ℝ // 0 < δ }) : (model k).World :=
  ⟨δ, ⟨⟨n, ⟨fun _ => origin, 0⟩⟩,
    ⟨hn, trivial, connected_const (lt_of_lt_of_le two_pos hn) 1 zero_le_one origin⟩⟩⟩

/-- **A row over the model gives the row for every fixed stopping distance** `δ > 0`: the unknown
`δ` makes the statement stronger. -/
theorem claim_modelAt_of_claim {k : ℕ}
    (h : Claim (model k) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite)
      (Bound.finite)) {δ : ℝ} (hδ : 0 < δ) :
    Claim (modelAt k δ) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite)
      (Bound.finite) := by
  obtain ⟨p, -, -, -, -, -, hs⟩ := h
  refine ⟨runAt p δ, trivial, fun _ => le_rfl, trivial, trivial,
    ⟨(togetherWorld k 2 le_rfl ⟨δ, hδ⟩).2, admits_all p (togetherWorld k 2 le_rfl ⟨δ, hδ⟩)⟩,
    fun w _ => ?_⟩
  exact hs ⟨⟨δ, hδ⟩, w⟩ (admits_all p ⟨⟨δ, hδ⟩, w⟩)

/-- The start of two robots at the origin and at the point `(d, 0)`. -/
def pairStart (d : ℝ) : Config 2 := ![!₂[0, 0], !₂[d, 0]]

/-- The two robots of `pairStart d` are at distance `|d|`. -/
theorem dist_pairStart (d : ℝ) : dist (pairStart d 0) (pairStart d 1) = |d| := by
  change dist (!₂[0, 0] : P) (!₂[d, 0] : P) = |d|
  rw [dist_planePoints, zero_sub, abs_neg]

/-- Two robots at distance at most `1` are a connected start. -/
theorem connected_pair {d : ℝ} (hd : |d| ≤ 1) :
    (Survey.Scattering.visibilityGraph 1 (pairStart d)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun j => ?_⟩
  by_cases h : (0 : Fin 2) = j
  · subst j
    exact SimpleGraph.Reachable.rfl
  · obtain rfl : j = 1 := by omega
    apply SimpleGraph.Adj.reachable
    refine ⟨h, Or.inl ?_⟩
    change dist (pairStart d 0) (pairStart d 1) ≤ 1
    rw [dist_pairStart]
    exact hd

/-- **Two robots at distance above the visibility radius are not a start of the model.** -/
theorem not_connected_pair {d : ℝ} (hd : 1 < |d|) :
    ¬ (Survey.Scattering.visibilityGraph 1 (pairStart d)).Connected := by
  intro h
  obtain ⟨p⟩ := h.preconnected 0 1
  cases p with
  | @cons _ v _ hadj _ =>
    obtain ⟨hne, hsee⟩ := hadj
    obtain rfl : v = 1 := by omega
    have hle : dist (pairStart d 0) (pairStart d 1) ≤ 1 := by
      rcases hsee with h1 | h1
      · exact h1
      · rw [dist_comm]
        exact h1
    rw [dist_pairStart] at hle
    exact absurd hle (not_le.mpr hd)

/-- The instance of two robots at distance `|d| ≤ 1`, with the stopping distance `δ`. -/
def pairWorld (k : ℕ) {d : ℝ} (hd : |d| ≤ 1) (δ : { δ : ℝ // 0 < δ }) : (model k).World :=
  ⟨δ, ⟨⟨2, ⟨pairStart d, 0⟩⟩, ⟨le_rfl, trivial, connected_pair hd⟩⟩⟩

/-! ## Admitted k-ASYNC event runs -/

/-- The fully synchronous round execution of an algorithm from `c₀`, every robot measuring in the
global frame. -/
def syncExec {k n : ℕ} {δ : ℝ} (alg : PlaneAlgo (axesAt k δ) n)
    (c₀ : Configuration (PlaneAlgo.system (axesAt k δ) alg) (planeState (axesAt k δ).memory)) :
    WExecution (PlaneAlgo.system (axesAt k δ) alg) (PlaneAlgo.algorithm (axesAt k δ) alg)
      (planePaths (axesAt k δ) alg) where
  conf t := Nat.rec c₀ (fun _ c => stepW (PlaneAlgo.algorithm (axesAt k δ) alg)
    (planePaths (axesAt k δ) alg) Set.univ (compassAdv n) c) t
  sched _ := Set.univ
  adv _ := compassAdv n
  step_eq _ := rfl

/-- **Every program has an admitted k-ASYNC event run from every configuration**, for `k ≥ 1`: the
event run of the fully synchronous execution, in which every other robot looks at most once in an
active interval of a robot. -/
theorem exists_admitted_kAsyncRun {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) (δ : ℝ)
    (alg : PlaneAlgo (axesAt k δ) n)
    (c₀ : Configuration (PlaneAlgo.system (axesAt k δ) alg) (planeState (axesAt k δ).memory)) :
    ∃ (r : PlaneEventRun (axesAt k δ) alg) (d : PlaneEventCrash r),
      (partsAt k δ).eventAdmitted (axesAt k δ) c₀ r d := by
  have hasync := Parts.eventAdmitted_wrun
    { partsAt k δ with scheduler := Model.Scheduler.Async.meaning } hn rfl
    (PlaneAlgo.noHalt_of_axes alg rfl) (syncExec alg c₀) (c₀ := c₀) rfl
    (fun i T => ⟨T, le_rfl, Set.mem_univ i⟩)
    (by
      change ∀ (_ : ℕ) (_ : Fin n), _ ∈ Common.Plane.noAgreement.frames
      exact fun _ _ => Subgroup.mem_top _)
  exact ⟨_, _, (Model.Scheduler.KAsync.eventAdmitted_iff rfl).2
    ⟨hasync.core, PlaneEventRun.kBoundedOn_of_kBounded _ ((syncExec alg c₀).run_kBounded hn hk)⟩⟩

/-! ## The idle program -/

/-- **The idle program**: every robot stays where it is. -/
def idleU (k : ℕ) : (model k).Algo :=
  PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo (axesAt k 1) 0))

/-- The idle program run by a team the family allows, with any stopping distance, is the idle
algorithm of that team. -/
theorem idle_uniformRun (k : ℕ) (δ : ℝ) (n : ℕ) (hn : TeamOk goal_limited_async.team n) :
    uniformRun (axesAt k δ) goal_limited_async
      ((partsAt k δ).readings (axesAt k δ) goal_limited_async)
      ((partsAt k δ).admitsIdle (axesAt k δ) goal_limited_async rfl) (runAt (idleU k) δ) () n =
    ⟨n, PlaneProgram.ofAlgo (idlePlaneAlgo (axesAt k δ) n),
      (partsAt k δ).admitsIdle (axesAt k δ) goal_limited_async rfl n hn⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hn _ _ _

/-- A run that never moves converges exactly when all the robots stand on one point. -/
theorem converges_const_iff {n : ℕ} (hn : 0 < n) (c : Config n) :
    Specs.Converges (fun _ : ℕ => c) ↔ ∀ i j, c i = c j := by
  constructor
  · rintro ⟨p, hp⟩ i j
    by_contra hne
    have hd : 0 < dist (c i) (c j) := dist_pos.mpr hne
    obtain ⟨T, hT⟩ := hp _ (half_pos hd)
    have hi : dist (c i) p < dist (c i) (c j) / 2 := hT T le_rfl i
    have hj : dist (c j) p < dist (c i) (c j) / 2 := hT T le_rfl j
    have := dist_triangle_right (c i) (c j) p
    linarith
  · intro h
    refine ⟨c ⟨0, hn⟩, fun ε hε => ⟨0, fun _ _ i => ?_⟩⟩
    change dist (c i) (c ⟨0, hn⟩) < ε
    rw [h i ⟨0, hn⟩, dist_self]
    exact hε

/-- **What the idle program solves** in k-ASYNC, `k ≥ 1`: exactly the instances whose robots all
start on one point. -/
theorem idle_solves_iff {k : ℕ} (hk : 1 ≤ k) (w : (model k).World) :
    (model k).Solves (idleU k) w ↔ ∀ i j, w.2.1.2.start i = w.2.1.2.start j := by
  obtain ⟨⟨δ, hδ⟩, w⟩ := w
  change (compose (axesAt k δ) goal_limited_async (partsAt k δ)).Solves
    (uniformRun (axesAt k δ) goal_limited_async
      ((partsAt k δ).readings (axesAt k δ) goal_limited_async)
      ((partsAt k δ).admitsIdle (axesAt k δ) goal_limited_async rfl) (runAt (idleU k) δ) ()
      w.1.1) w ↔ ∀ i j, w.1.2.start i = w.1.2.start j
  have hn : 0 < w.1.1 := teamOk_pos w.2.1
  rw [idle_uniformRun k δ _ w.2.1, ← converges_const_iff hn]
  have hev : ((partsAt k δ).readings (axesAt k δ) goal_limited_async).events := ⟨rfl, rfl⟩
  let c₀ := PlaneInstance.initialConf (axesAt k δ) (idlePlaneAlgo (axesAt k δ) w.1.1) rfl w.1.2
  have hpos : ∀ (r : PlaneEventRun (axesAt k δ) (idlePlaneAlgo (axesAt k δ) w.1.1))
      (d : PlaneEventCrash r), (partsAt k δ).eventAdmitted (axesAt k δ) c₀ r d →
      r.posAt = fun _ => w.1.2.start := by
    intro r d ha
    funext t i
    rw [idle_event_pos (axesAt k δ) r t i]
    change (r.c₀ i).1.1 = _
    rw [ha.core.1]
    rfl
  constructor
  · rintro ⟨-, hs⟩
    simp only [hev, ite_true] at hs
    obtain ⟨r, d, ha⟩ := exists_admitted_kAsyncRun hk hn δ
      (idlePlaneAlgo (axesAt k δ) w.1.1) c₀
    have hc : Specs.Converges r.posAt := hs rfl r d ha
    rwa [hpos r d ha] at hc
  · intro hc
    refine ⟨rfl, ?_⟩
    simp only [hev, ite_true]
    intro _ r d ha
    exact (congrArg Specs.Converges (hpos r d ha)).mpr hc

/-! ## Sanity of the model -/

/-- **A program that meets the goal on an admitted world**: the idle program, on any number of
robots that start on one point. -/
theorem idle_solves_together {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (hn : 2 ≤ n) (δ : { δ : ℝ // 0 < δ }) :
    (model k).admits (idleU k) (togetherWorld k n hn δ) ∧
      (model k).Solves (idleU k) (togetherWorld k n hn δ) :=
  ⟨admits_all _ _, (idle_solves_iff hk _).mpr fun _ _ => rfl⟩

/-- **A program that fails on an admitted world**: idle robots at distance `1` see each other and
stay apart in an admitted k-ASYNC event run. -/
theorem idle_fails_pair {k : ℕ} (hk : 1 ≤ k) (δ : { δ : ℝ // 0 < δ }) :
    (model k).admits (idleU k) (pairWorld k (abs_one (α := ℝ)).le δ) ∧
      ¬ (model k).Solves (idleU k) (pairWorld k (abs_one (α := ℝ)).le δ) := by
  refine ⟨admits_all _ _, fun h => ?_⟩
  have h01 : pairStart 1 0 = pairStart 1 1 := (idle_solves_iff hk _).mp h (0 : Fin 2) (1 : Fin 2)
  have hd : dist (pairStart 1 0) (pairStart 1 1) = 1 := by rw [dist_pairStart, abs_one]
  rw [h01, dist_self] at hd
  exact zero_ne_one hd

end

end MobilityMatters.Survey.Convergence.LimitedAsyncModel
