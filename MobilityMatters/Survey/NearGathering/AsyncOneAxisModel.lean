module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.NearGathering.Goal
public import MobilityMatters.Formalization.Claims.NearGathering.AsyncOneAxis
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Assemble.Plane.EventRunExists
public import MobilityMatters.Survey.NearGathering.OneAxis.EventRuns
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.OneAxis
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous

/-!
# Near-gathering, ASYNC, one common axis: the model, and [Pagli2015Near] Corollary 5

Hub task 6836 (contract approved by the coordinator on 24 Dec 2026).  This file holds the leaf model
of the variant `near-gathering/async-one-axis`, its sanity theorems, the statement of Corollary 5, and
the implications to the survey rows.  **Neither survey row is proved in this file**; the proofs are in
`Rows/AsyncOneAxis.lean`.

## Source

[Pagli2015Near] Corollary 5, p. 23: "The Near-Gathering problem is solvable under Assumption 1 even if
the robots agree only on the direction of one of the two axes."  The problem is Definition 1 (p. 5),
Assumption 1 is on p. 6, the protocol is Figure 2 (p. 10), turned by 45 degrees (proof of
Corollary 5).  The program used for the rows is Figure 2 with a corrected stop test; the changed line
(p. 10) is "If ∀r1, r2 ∈ Z, dist(Pos[r1], Pos[r2]) ≤ ε0 Then Terminate".  Theorem 4 (p. 22) is not
proved as printed.

| source | Lean name | status |
|---|---|---|
| the model, for a margin `σ` | `axesAt`, `partsAt`, `modelAt`, `model` | DEFINED |
| the variant's model, `σ = 1/4` | `model_async_one_axis` | DEFINED |
| the survey's assumptions of the variant | `model_async_one_axis_assumptions` | PROVED |
| Corollary 5, one `σ` and one `ε` | `Corollary5At` | STATED ONLY here; proof in `Rows/AsyncOneAxis.lean` |
| row `obligation_Pagli2015Near_async_one_axis_0` | the claims file | STATED ONLY here, same pointer |
| row `obligation_optimal_colours_async_one_axis` | the claims file | STATED ONLY here, same pointer |
| `Corollary5At (1/4) ε`, `ε ≤ 1`, implies the result row | `row_of_corollary5` | PROVED (the implication) |
| the result row implies the colours row | `colours_of_row` | PROVED (the implication) |
| the conjecture without a common axis, p. 23 | none | NOT STATED (an open problem in the paper) |
| `Solves` is the goal in every admitted event run | `solves_iff` | PROVED |
| sanity: every program has an admitted run | `exists_admittedRun` | PROVED |
| sanity: an admitted instance and a solver on it | `still_solves_pair` | PROVED |
| sanity: a failing program | `still_fails_line` | PROVED |
| sanity: exactly the starts that `stillU` solves | `still_solves_iff` | PROVED |

## The model

* **Assumption 1 is in `World`, not in `admits`**: distinct points with a connected strong distance
  graph at distance `D = V - σ`; every program admits every instance (`admits_all`).
* **Radii.**  `V = 1`.  The closed model has `σ = 1/4`, that is `D = 3/4`; `Corollary5At` takes every
  `σ`.  The program knows `V` and `D`, as in Figure 2.
* **`δ` is in the instance.**  A stopped move covers at least `δ`.  The robots do not know `δ`:
  `withStop` copies the program, so it cannot read the value.
* **Declared deviation: frames.**  The robots share the North direction and the unit.  The reflection
  of the other axis may change at every Look, which is more than the paper's fixed one, so the upper
  bound is for a stronger adversary.
* **Declared deviation: movement.**  The survey's list for the variant does not record the movement,
  so the axes carry `unrecorded := ["movement"]`.  The moves are non-rigid, as in the paper.
* Fair ASYNC event runs, oblivious robots, points, transparent, no multiplicity detection, no faults.
  Survey instances have `n ≥ 2` robots.
* **Goal.**  `GoalTerminating 1`: no collision at any time, and from some time on all distances are at
  most `1` and nobody moves.  `Corollary5At` also says that every robot terminates.
* **Time.**  No bound on the epochs is claimed, and the paper gives none.  The field `time` is the junk
  value 0 where `timeBounded` fails.
* **Colours.**  Oblivious robots have no colours, so the lower half of the colours row is trivial.
* `goalRecord.family` is only a label; the goal is the field `goal` of `partsAt`.
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.AsyncOneAxisModel

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.NearGathering.OneAxis

noncomputable section

/-- The axes, for the least travelled distance `δ` of a stopped move (unit: the radius `V`). -/
def axesAt (δ : ℝ) : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .oblivious
  frames := .oneAxis
  movement := .nonRigid δ
  multiplicity := .none
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known
  terminate := true
  unrecorded := ["movement"]

def goalRecord (σ : ℝ) : PlaneGoal where
  family := .convergence
  reading := .goal
  measure := .rounds
  team := .any
  nearRadius := 1
  nearSigma := some σ

def partsAt (σ δ : ℝ) : Compose.Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.Async.meaning
  memory := Model.Memory.Oblivious.meaning
  frames := Model.Frames.OneAxis.meaning
  movement := Model.Movement.NonRigid.meaning δ
  multiplicity := Model.Multiplicity.None.meaning
  visibility := Model.Visibility.Limited.meaning 1
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.None.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := Family.NearGathering.Goal.meaning (goalRecord σ)

theorem partsAt_fits (σ δ : ℝ) : (partsAt σ δ).Fits (axesAt δ) where
  access := rfl
  state := rfl
  level := rfl
  visibility := rfl
  movement := rfl
  opacity := rfl
  sight := fun _ _ _ => rfl

def modelAt (σ δ : ℝ) : Formalization.Model :=
  Compose.composeT (axesAt δ) (goalRecord σ) (partsAt σ δ) rfl

/-- The same program for another `δ`: every field is copied, so the program cannot read `δ`. -/
def withStop {δ₀ : ℝ} (p : PlaneUniformProgram (axesAt δ₀)) (δ : ℝ) :
    PlaneUniformProgram (axesAt δ) where
  c := p.c
  init := p.init
  initLight := p.initLight
  compute := p.compute
  keep := p.keep
  halt := p.halt

def runAt (σ : ℝ) (p : PlaneUniformProgram (axesAt 1)) (δ : ℝ) : (modelAt σ δ).Algo :=
  (⟨withStop p δ, Parts.uniform_admissible (partsAt σ δ) (axesAt δ) (goalRecord σ) rfl _⟩ :
    UniformAlgo ((partsAt σ δ).readings (axesAt δ) (goalRecord σ)) (goalRecord σ))

def model (σ : ℝ) : Formalization.Model where
  assumptions := (modelAt σ 1).assumptions
  World := Σ δ : { δ : ℝ // 0 < δ }, (modelAt σ δ.1).World
  Algo := PlaneUniformProgram (axesAt 1)
  goal p w := (modelAt σ w.1.1).goal (runAt σ p w.1.1) w.2
  Solves p w := (modelAt σ w.1.1).Solves (runAt σ p w.1.1) w.2
  team w := (modelAt σ w.1.1).team w.2
  size w := (modelAt σ w.1.1).size w.2
  edges w := (modelAt σ w.1.1).edges w.2
  degree w := (modelAt σ w.1.1).degree w.2
  agents p := (modelAt σ 1).agents (runAt σ p 1)
  colours p := (partsAt σ 1).memory.colours p.c
  bits p w := (modelAt σ w.1.1).bits (runAt σ p w.1.1) w.2
  time p w := (modelAt σ w.1.1).time (runAt σ p w.1.1) w.2
  admits p w := (modelAt σ w.1.1).admits (runAt σ p w.1.1) w.2
  timeBounded p w := (modelAt σ w.1.1).timeBounded (runAt σ p w.1.1) w.2
  teamAt p w := (modelAt σ w.1.1).teamAt (runAt σ p w.1.1) w.2
  coloursAt p w := (modelAt σ w.1.1).coloursAt (runAt σ p w.1.1) w.2

def model_async_one_axis : Formalization.Model := model (1 / 4)

theorem model_async_one_axis_assumptions : model_async_one_axis.assumptions = Claims.near_gathering.assumptions_async_one_axis := by
  decide

theorem colours_eq_zero (σ : ℝ) (p : (model σ).Algo) : (model σ).colours p = 0 := rfl

/-- The model reads its runs as event runs. -/
theorem events_on (σ δ : ℝ) : ((partsAt σ δ).readings (axesAt δ) (goalRecord σ)).events :=
  ⟨Model.Scheduler.Async.eventGuard_iff.2 trivial, rfl⟩

theorem colours_of_row
    (h : Claims.near_gathering.obligation_Pagli2015Near_async_one_axis_0
      model_async_one_axis model_async_one_axis_assumptions) :
    Claims.near_gathering.obligation_optimal_colours_async_one_axis
      model_async_one_axis model_async_one_axis_assumptions := by
  obtain ⟨a, -, h2, -, -, h5, h6⟩ := h
  exact ⟨⟨a, h2 h5.choose, h5, h6⟩, fun _ _ => Nat.zero_le _⟩

/-! ## The admitted runs and what the model asks of them -/

/-- The program `p` run by the `k` robots of the instance `w` with the least stopped distance `δ`. -/
abbrev algAt (p : PlaneUniformProgram (axesAt 1)) (δ : ℝ) {k : ℕ} (w : PlaneInstance k) :
    PlaneAlgo (axesAt δ) k := ((withStop p δ).run k).at w.pattern

/-- The **admitted event runs** of `p` on `w`: fair ASYNC runs from the start of `w`, with frames that
share the North direction and the unit, no crash, and no event of a robot after it terminated. -/
def AdmittedRun (σ δ : ℝ) (p : PlaneUniformProgram (axesAt 1)) {k : ℕ} (w : PlaneInstance k)
    (r : PlaneEventRun (axesAt δ) (algAt p δ w)) (d : PlaneEventCrash r) : Prop :=
  (partsAt σ δ).eventAdmittedCore (axesAt δ)
    (PlaneInstance.initialConf (axesAt δ) (algAt p δ w) rfl w) r d

/-- `Solves` is the terminating goal in every admitted event run. -/
theorem solves_iff (σ : ℝ) (p : (model σ).Algo) (w : (model σ).World) :
    (model σ).Solves p w ↔ ∀ r d, AdmittedRun σ w.1.1 p w.2.1.2 r d →
      GoalTerminating 1 r.posAt := by
  classical
  obtain ⟨δ, w⟩ := w
  change (compose (axesAt δ) (goalRecord σ) (partsAt σ δ)).Solves
    (uniformRun (axesAt δ) (goalRecord σ) ((partsAt σ δ).readings (axesAt δ) (goalRecord σ))
      ((partsAt σ δ).admitsIdle (axesAt δ) (goalRecord σ) rfl) (runAt σ p δ) () w.1.1) w ↔ _
  have hk : uniformRun (axesAt δ) (goalRecord σ)
      ((partsAt σ δ).readings (axesAt δ) (goalRecord σ))
      ((partsAt σ δ).admitsIdle (axesAt δ) (goalRecord σ) rfl) (runAt σ p δ) () w.1.1 =
      ⟨w.1.1, (withStop p δ).run w.1.1, (runAt σ p δ).2 _ w.2.1⟩ := by
    unfold uniformRun
    exact @dite_eq_left _ (Classical.propDecidable _) w.2.1 _ _ _
  rw [hk]
  change (_ ∧ (if ((partsAt σ δ).readings (axesAt δ) (goalRecord σ)).events then _ else _)) ↔ _
  rw [ite_eq_left (events_on σ δ)]
  exact ⟨fun h r d hr => h.2 rfl r d hr, fun h => ⟨rfl, fun _ r d hr => h r d hr⟩⟩

/-- Every program admits every instance of the model. -/
theorem admits_all (σ : ℝ) (p : (model σ).Algo) (w : (model σ).World) : (model σ).admits p w := by
  classical
  obtain ⟨δ, w⟩ := w
  change (uniformRun (axesAt δ) (goalRecord σ) ((partsAt σ δ).readings (axesAt δ) (goalRecord σ))
    ((partsAt σ δ).admitsIdle (axesAt δ) (goalRecord σ) rfl) (runAt σ p δ) () w.1.1).1 = w.1.1
  simp [uniformRun, w.2.1]

/-- Every program has an admitted run on every instance. -/
theorem exists_admittedRun (σ δ : ℝ) (p : PlaneUniformProgram (axesAt 1)) {k : ℕ}
    (w : PlaneInstance k) : ∃ r d, AdmittedRun σ δ p w r d := by
  obtain ⟨r, d, h, -⟩ := exists_admitted_eventRun_core (partsAt σ δ)
    (PlaneInstance.initialConf (axesAt δ) (algAt p δ w) rfl w)
  exact ⟨r, d, h⟩

/-! ## The statement of Corollary 5 -/

/-- **[Pagli2015Near] Corollary 5 (p. 23)**, at `V = 1`, for one margin `σ` and one precision `ε`: one
program, which knows neither the team nor `δ`, such that in every admitted run from distinct points
with a connected strong graph (distances at most `D = 1 - σ`) no two robots ever meet, every robot
terminates, and from some time on nobody moves and all distances are at most `ε` (so the team lies in
a disc of radius `ε`, Definition 1, p. 5). -/
def Corollary5At (σ ε : ℝ) : Prop :=
  ∃ p : PlaneUniformProgram (axesAt 1), ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (w : PlaneInstance k), 0 < k →
    Function.Injective w.start → (VisibilityGraph (1 - σ) w.start).Connected →
    ∀ r d, AdmittedRun σ δ p w r d →
      (∀ t, Function.Injective (r.posAt t)) ∧ (∀ i, r.Halts i) ∧
        ∃ T, (∀ t ≥ T, r.posAt t = r.posAt T) ∧ ∀ i j, dist (r.posAt T i) (r.posAt T j) ≤ ε

/-! ## Sanity: the program that terminates at once -/

/-- The program that terminates at the first Look. -/
def stillU : PlaneUniformProgram (axesAt 1) where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), v.own)
  halt := fun _ _ => true

theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  have := stopPoint_mem_segment p p τ δ
  rwa [segment_same, Set.mem_singleton_iff] at this

/-- In a run of `stillU` nobody moves. -/
theorem still_pos {σ δ : ℝ} {k : ℕ} (hk : 0 < k) {w : PlaneInstance k} {r d}
    (h : AdmittedRun σ δ stillU w r d) (t : ℕ) : r.posAt t = w.start := by
  refine ((posAt_const r hk (fun t i => ?_) t).1).trans ?_
  · change stopPoint (r.posAt t i) (((show PlaneAdv k from r.adv t).frames i).toGlobal
      (((show PlaneAdv k from r.adv t).frames i).toLocal (r.posAt t i))) _ δ = _
    rw [Frame.toGlobal_toLocal, stopPoint_self]
  · funext i
    exact congrArg (fun c => ((c i).1.1 : P)) h.1

/-- `stillU` solves exactly the instances of diameter at most `1`. -/
theorem still_solves_iff (σ : ℝ) (w : (model σ).World) :
    (model σ).Solves stillU w ↔ ∀ i j, dist (w.2.1.2.start i) (w.2.1.2.start j) ≤ 1 := by
  have hk : 0 < w.2.1.1 := lt_of_lt_of_le Nat.two_pos w.2.2.1
  refine (solves_iff σ stillU w).trans ?_
  constructor
  · intro h
    obtain ⟨r, d, hr⟩ := exists_admittedRun σ w.1.1 stillU w.2.1.2
    obtain ⟨-, T, hT, -⟩ := h r d hr
    rwa [still_pos hk hr T] at hT
  · intro h r d hr
    have hp := still_pos hk hr
    refine ⟨fun t => ?_, 0, ?_, fun t _ => by rw [hp, hp]⟩
    · rw [hp]; exact w.2.2.2.2.2.1
    · rw [hp]; exact h

/-- Robots in a row at distances `a`. -/
def spaced (a : ℝ) {n : ℕ} : Config n := fun i => !₂[a * i.val, 0]

theorem dist_spaced (a : ℝ) {n : ℕ} (i j : Fin n) :
    dist (spaced a i) (spaced a j) = |a * i.val - a * j.val| := dist_onAxis _ _

theorem spaced_injective {a : ℝ} (ha : 0 < a) {n : ℕ} :
    Function.Injective (spaced a : Config n) := by
  intro i j h
  have h2 := dist_spaced a i j
  rw [h, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at h2
  exact Fin.ext (by exact_mod_cast mul_left_cancel₀ ha.ne' h2)

theorem spaced_connected {a V : ℝ} (ha : 0 < a) (haV : a ≤ V) (m : ℕ) :
    (VisibilityGraph V (spaced a : Config (m + 1))).Connected := by
  have h0 : ∀ i : Fin (m + 1), (VisibilityGraph V (spaced a : Config (m + 1))).Reachable 0 i := by
    intro i
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ i ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ((visibilityGraph_adj V _ _).2
          ⟨(Fin.castSucc_lt_succ (i := i)).ne, ?_⟩))
        rw [dist_spaced]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rw [show a * (i.val : ℝ) - a * (i.val + 1) = -a by ring, abs_neg, abs_of_pos ha]
        exact haV
  exact { preconnected := fun i j => (h0 i).symm.trans (h0 j), nonempty := ⟨0⟩ }

/-- `m + 2` robots in a row at distances `a ≤ 1 - σ`, with the least stopped distance `1`. -/
def spacedWorld {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) (haσ : a ≤ 1 - σ) (m : ℕ) : (model σ).World :=
  ⟨⟨1, one_pos⟩, ⟨⟨m + 1 + 1, ⟨spaced a, 0⟩⟩,
    ⟨by change 2 ≤ m + 1 + 1; omega, trivial, hσ, spaced_injective ha,
      spaced_connected ha haσ (m + 1)⟩⟩⟩

/-- An admitted instance and a solver on it: two robots at distance `1/2`. -/
theorem still_solves_pair :
    let w := spacedWorld (σ := 1 / 4) (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 0
    model_async_one_axis.admits stillU w ∧ model_async_one_axis.Solves stillU w := by
  refine ⟨admits_all _ _ _, (still_solves_iff _ _).2 fun i j => ?_⟩
  change dist (spaced (1 / 2) i) (spaced (1 / 2) j) ≤ 1
  rw [dist_spaced, abs_le]
  have hi : ((i.val : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hj : ((j.val : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hi0 : (0 : ℝ) ≤ (i.val : ℕ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j.val : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- A failing program: `stillU` does not solve three robots in a row at distances `3/4`. -/
theorem still_fails_line :
    let w := spacedWorld (σ := 1 / 4) (a := 3 / 4) (by norm_num) (by norm_num) (by norm_num) 1
    model_async_one_axis.admits stillU w ∧ ¬ model_async_one_axis.Solves stillU w := by
  refine ⟨admits_all _ _ _, fun h => ?_⟩
  have h2 := (still_solves_iff _ _).1 h (2 : Fin 3) (0 : Fin 3)
  change dist (spaced (3 / 4) (2 : Fin 3)) (spaced (3 / 4) (0 : Fin 3)) ≤ 1 at h2
  rw [dist_spaced, abs_le] at h2
  have := h2.2
  norm_num at this

/-! ## The rows follow from Corollary 5 -/

/-- Corollary 5 at `σ = 1/4` and some `ε ≤ 1` gives the survey's result row (the implication). -/
theorem row_of_corollary5 {ε : ℝ} (hε : ε ≤ 1) (h : Corollary5At (1 / 4) ε) :
    Claims.near_gathering.obligation_Pagli2015Near_async_one_axis_0
      model_async_one_axis model_async_one_axis_assumptions := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, trivial, fun _ => le_of_eq rfl, trivial, trivial,
    ⟨spacedWorld (σ := 1 / 4) (a := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 0,
      admits_all _ _ _⟩, fun w _ => (solves_iff _ p w).2 fun r d hr => ?_⟩
  obtain ⟨h1, -, T, h2, h3⟩ := hp w.1.1 w.1.2 _ w.2.1.2 (lt_of_lt_of_le Nat.two_pos w.2.2.1)
    w.2.2.2.2.2.1 w.2.2.2.2.2.2 r d hr
  exact ⟨h1, T, fun i j => (h3 i j).trans hε, h2⟩

end

end MobilityMatters.Survey.NearGathering.AsyncOneAxisModel
