module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.Goal
public import MobilityMatters.Survey.NearGathering.Goal

@[expose] public section

/-!
# The goal of the family `near-gathering`

The robots, starting on distinct points whose visibility graph is connected, come within the
**goal radius** `V` of one another, never collide, and then stand still
(`Survey.NearGathering.GoalTerminating`).  Hub task 723 (#295 G0), Step 2 of the contract
approved by the coordinator on 6 Dec 2026.

**The goal radius.**  `Family.Goal.Meaning` has no radius argument, and the radius is not
always the visibility of the axes: in [Castenow2022Unifying] the viewing range is `V + τ` while
the goal radius is the connectivity range `V`.  The reading is therefore **parametrised**:
`meaningAt V s`, with `V` the goal radius and `s : NearStart` the start condition.  The
coordinator's ruling fixes `V = 1` by scaling in the generated models (both papers take any
`V > 0`, and the algorithms are similarity-invariant); the `PlaneGoal` fields and the dispatch
`meaning` are coordinator work (2b).

**The start.**
* `NearStart.strong σ` ([Pagli2015Near] p. 6, Assumption 1): `0 < σ`, distinct points, and the
  *strong* distance graph of the start (pairs at distance at most `D = V - σ`) is connected.
  That `D` is known to the robots is a knowledge axiom of the algorithm, not a start condition
  (NOTE).
* `NearStart.connected` ([Castenow2022Unifying] §2, p. 23:6): distinct points and the graph
  `UBG_V` of the start is connected.
"No robot is moving at time 0" ([Pagli2015Near] p. 6) holds **by construction**: the
configuration at time 0 of a run is `PlaneInstance.initialConf`, the start positions with the
initial light and state of the algorithm and no pending move; it is not a start conjunct.

**The goal on a run.**  `GoalTerminating V` on the positions of the robots: no collision at any
time, and from some time `T` on all pairwise distances are at most `V` and the configuration
stays the one of time `T`.  Termination is read as this stationary tail; the simultaneous
termination detection of [Castenow2022Unifying] and the `ε`/`τ` precision stay a NOTE (#295
ruling).  The goal from the time `T` on is the time-`T` witness (`AtFrom`); a witness exists
exactly when the goal holds (`exists_atFrom_iff`).  The family is failure-free in both
variants, and the two readings of `ifNone` are the same goal.

| source | Lean name | status |
|---|---|---|
| [Pagli2015Near] Def. 1 p. 5; [Castenow2022Unifying] p. 23:6 | `meaningAt` (`holdsRun`, `holdsEv`) | DEFINED |
| the goal from `T` on | `AtFrom`, `meaningAt` (`holdsRunFrom`, `holdsEvFrom`) | DEFINED |
| [Pagli2015Near] p. 6, Assumption 1 | `NearStart.strong`, `startCond` | DEFINED |
| [Castenow2022Unifying] p. 23:6, connected `UBG_V` | `NearStart.connected`, `startCond` | DEFINED |
| a witness from some `T` iff the goal | `exists_atFrom_iff` | PROVED |
| bridge: reading on a world's run = `GoalTerminating V` | `holdsRun_iff`, `holdsEv_iff` | PROVED |
| bridge: reading → survey goal `Goal V` | `holdsRun_goal`, `holdsEv_goal` | PROVED |
| start → survey instance (`V > 0`) | `startCond_connected`, `toInstance` | PROVED |
| sanity: two robots, `V = 1`, standing still | `start_twoRobots`, `holdsEv_twoRobots` | PROVED |
| sanity: three in a row, `V = 1`, standing still | `start_threeInARow`, `not_holdsEv_threeInARow` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.NearGathering.Goal

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane

noncomputable section

/-- The **start condition** of a variant of near-gathering. -/
inductive NearStart where
  /-- [Pagli2015Near] Assumption 1: the strong distance graph (radius `V - σ`) is connected -/
  | strong (σ : ℝ)
  /-- [Castenow2022Unifying]: the graph `UBG_V` of the start is connected -/
  | connected

/-- The **start condition** for the goal radius `V`, on a start configuration. -/
def startCond {k : ℕ} (V : ℝ) : NearStart → Config k → Prop
  | .strong σ, c => 0 < σ ∧ Function.Injective c ∧
      (Survey.NearGathering.VisibilityGraph (V - σ) c).Connected
  | .connected, c => Function.Injective c ∧ (Survey.NearGathering.VisibilityGraph V c).Connected

/-- The terminating goal **witnessed at the time `T`**: no collision ever, all pairwise distances
at most `V` at `T`, and the configuration stays the one of time `T`. -/
def AtFrom {k : ℕ} (V : ℝ) (pos : ℕ → Config k) (T : ℕ) : Prop :=
  (∀ t, Function.Injective (pos t)) ∧ (∀ i j, dist (pos T i) (pos T j) ≤ V) ∧
    ∀ t ≥ T, pos t = pos T

/-- A witness at some time exists exactly when the terminating goal holds. -/
theorem exists_atFrom_iff {k : ℕ} (V : ℝ) (pos : ℕ → Config k) :
    (∃ T, AtFrom V pos T) ↔ Survey.NearGathering.GoalTerminating V pos := by
  constructor
  · rintro ⟨T, hinj, hclose, hstay⟩
    exact ⟨hinj, T, hclose, hstay⟩
  · rintro ⟨hinj, T, hclose, hstay⟩
    exact ⟨T, hinj, hclose, hstay⟩

/-- **The goal of the family `near-gathering`**, for the goal radius `V` and the start `s`. -/
def meaningAt (V : ℝ) (s : NearStart) : Family.Goal.Meaning where
  start _ _ w := startCond V s w.2.start
  holdsRun F {_} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (Survey.NearGathering.GoalTerminating V pos)
      (Survey.NearGathering.GoalTerminating V pos)
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (AtFrom V pos T) (AtFrom V pos T)
  holdsEv F {_} pos _ _ _ :=
    F.ifNone (Survey.NearGathering.GoalTerminating V pos)
      (Survey.NearGathering.GoalTerminating V pos)
  holdsEvFrom F {_} pos _ _ _ T :=
    F.ifNone (AtFrom V pos T) (AtFrom V pos T)

/-! ## The bridge to the survey's goal -/

/-- **Bridge (round runs)**: when both readings of `ifNone` are the goal itself (as for every
fault model, `ComposeFacts`), the reading on a run is `GoalTerminating V` on its positions. -/
theorem holdsRun_iff (V : ℝ) (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaningAt V s).holdsRun F e pat ↔
      Survey.NearGathering.GoalTerminating V (fun t i => (e.conf t i).1.1) :=
  hf _

/-- **Bridge (round runs, from `T`)**: the reading from `T` is the time-`T` witness. -/
theorem holdsRunFrom_iff (V : ℝ) (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaningAt V s).holdsRunFrom F e pat T ↔ AtFrom V (fun t i => (e.conf t i).1.1) T :=
  hf _

/-- **Bridge (round runs → survey)**: the reading on a run gives the survey's goal
`Survey.NearGathering.Goal V` on its positions. -/
theorem holdsRun_goal (V : ℝ) (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (pat : Multiset P)
    (h : (meaningAt V s).holdsRun F e pat) :
    Survey.NearGathering.Goal V (fun t i => (e.conf t i).1.1) :=
  Survey.NearGathering.goalTerminating_goal ((holdsRun_iff V s F hf e pat).1 h)

/-- **Bridge (event runs)**: the reading on the positions of an event run is
`GoalTerminating V`. -/
theorem holdsEv_iff (V : ℝ) (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) {k : ℕ} (pos : ℕ → Config k) (C : Set (Fin k))
    (d : Fin k → ℕ) (pat : Multiset P) :
    (meaningAt V s).holdsEv F pos C d pat ↔ Survey.NearGathering.GoalTerminating V pos :=
  hf _

/-- **Bridge (event runs, from `T`)**: the reading from `T` is the time-`T` witness. -/
theorem holdsEvFrom_iff (V : ℝ) (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) {k : ℕ} (pos : ℕ → Config k) (C : Set (Fin k))
    (d : Fin k → ℕ) (pat : Multiset P) (T : ℕ) :
    (meaningAt V s).holdsEvFrom F pos C d pat T ↔ AtFrom V pos T :=
  hf _

/-- **Bridge (event runs → survey)**. -/
theorem holdsEv_goal (V : ℝ) (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) {k : ℕ} (pos : ℕ → Config k) (C : Set (Fin k))
    (d : Fin k → ℕ) (pat : Multiset P) (h : (meaningAt V s).holdsEv F pos C d pat) :
    Survey.NearGathering.Goal V pos :=
  Survey.NearGathering.goalTerminating_goal ((holdsEv_iff V s F hf pos C d pat).1 h)

/-! ## The start and the survey's instances -/

/-- Both start conditions give distinct points and a connected visibility graph of radius `V`
(the strong graph of radius `V - σ` is a subgraph of it). -/
theorem startCond_connected {k : ℕ} {V : ℝ} {s : NearStart} {c : Config k}
    (h : startCond V s c) :
    Function.Injective c ∧ (Survey.NearGathering.VisibilityGraph V c).Connected := by
  cases s with
  | strong σ =>
    obtain ⟨hσ, hinj, hconn⟩ := h
    refine ⟨hinj, hconn.mono ?_⟩
    intro i j hij
    rw [Survey.NearGathering.visibilityGraph_adj] at hij ⊢
    exact ⟨hij.1, by linarith [hij.2]⟩
  | connected => exact h

/-- **The survey's instance** of a world that meets the start condition, for a positive goal
radius. -/
def toInstance (V : ℝ) (hV : 0 < V) (s : NearStart) (axes : PlaneAxes)
    (vis : Model.Visibility.Meaning) (w : PlaneWorld) (h : (meaningAt V s).start axes vis w) :
    Survey.NearGathering.Instance w.1 where
  V := V
  V_pos := hV
  start := w.2.start
  start_distinct := (startCond_connected h).1
  start_connected := (startCond_connected h).2

/-! ## Sanity: the reading can be met, and not by every program -/

/-- The world of **two robots a unit apart**. -/
def twoRobotsWorld : PlaneWorld := ⟨2, ⟨Survey.NearGathering.row, 0⟩⟩

/-- The world of **three robots in a row**, a unit apart. -/
def threeInARowWorld : PlaneWorld := ⟨3, ⟨Survey.NearGathering.row, 0⟩⟩

/-- The two-robot world is admitted for `V = 1` by the connected start. -/
theorem start_twoRobots (axes : PlaneAxes) (vis : Model.Visibility.Meaning) :
    (meaningAt 1 .connected).start axes vis twoRobotsWorld :=
  ⟨Survey.NearGathering.row_injective, Survey.NearGathering.twoRobots_connected 1 le_rfl⟩

/-- The three-in-a-row world is admitted for `V = 1` by the connected start. -/
theorem start_threeInARow (axes : PlaneAxes) (vis : Model.Visibility.Meaning) :
    (meaningAt 1 .connected).start axes vis threeInARowWorld :=
  ⟨Survey.NearGathering.row_injective, Survey.NearGathering.threeRobots_connected 1 le_rfl⟩

/-- **The reading can be met**: the two robots standing still (the run of the stay program)
meet it at `V = 1`. -/
theorem holdsEv_twoRobots (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) (C : Set (Fin 2)) (d : Fin 2 → ℕ) (pat : Multiset P) :
    (meaningAt 1 s).holdsEv F (Goals.constRun (Survey.NearGathering.row : Config 2)) C d pat :=
  (holdsEv_iff 1 s F hf _ C d pat).2 Survey.NearGathering.goalTerminating_of_twoRobots

/-- **The reading is not trivial**: the three robots in a row standing still never meet it at
`V = 1`. -/
theorem not_holdsEv_threeInARow (s : NearStart) (F : Model.Faults.Meaning)
    (hf : ∀ p : Prop, F.ifNone p p ↔ p) (C : Set (Fin 3)) (d : Fin 3 → ℕ) (pat : Multiset P) :
    ¬ (meaningAt 1 s).holdsEv F (Goals.constRun (Survey.NearGathering.row : Config 3)) C d pat :=
  fun h => Survey.NearGathering.not_goalTerminating_of_threeInARow
    ((holdsEv_iff 1 s F hf _ C d pat).1 h)


/-- The start of a goal record's near-gathering fields: `some σ` the strong start, `none` the
connected one (hub task 723). -/
def startOf (sigma : Option ℝ) : NearStart :=
  match sigma with
  | some σ => .strong σ
  | none => .connected

/-- **The goal of a near-gathering goal record** (hub task 723, coordinator 2b of 11 Dec 2026):
`meaningAt` at the record's radius `nearRadius` and start `nearSigma`.  The plane engine has no
`PlaneFamily` value for near-gathering (it would make `Compose.compose_instances_exist` false: no
injective start has a connected visibility graph of a radius `≤ 0`, nor fat discs one of radius
`< 2`), so a generated model names this meaning in its parts directly. -/
def meaning (goal : PlaneGoal) : Family.Goal.Meaning :=
  meaningAt goal.nearRadius (startOf goal.nearSigma)

theorem meaning_eq (goal : PlaneGoal) :
    meaning goal = meaningAt goal.nearRadius (startOf goal.nearSigma) := rfl

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.NearGathering.Goal
