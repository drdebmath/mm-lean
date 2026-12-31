module

public import MobilityMatters.Common.Round
public import MobilityMatters.Graphs.Topology

@[expose] public section

/-!
# Luminous robots on a graph

The **luminous robots on graphs** model of the survey: a finite anonymous graph,
every robot standing on a node and carrying a light of one of `c` colours, and
every robot performing one atomic *Look–Compute–Move* cycle per round
([Suzuki1999Formation], §2).  This file gives the *Look–Compute–Move* engine of
`MobilityMatters.Common.Round` its graph incarnation, and fixes once and for all
the assumptions that the graph models of the survey use.

* The **φ-hop view** ([Das2016Lights], §1; the survey's `visibility` axis): in
  *Look*, a robot at node `v` sees, for every node within distance `φ` of `v`,
  the multiset of the colours of the robots standing on it.  The robot sees the
  *number* of robots on each node as well, because the view is a multiset: this
  is **strong multiplicity detection** ([Prencipe2007Impossibility], §3; the
  axis itself is in `MobilityMatters.Common.Multiplicity`).
* The **local orientation** (the survey's `chirality` axis): the adversary gives
  each robot, in each round, a *frame*, that is, a symmetry of the graph, and
  the robot's view is written in that frame.  On a ring this is the choice
  between the two directions ([Blin2010Exclusive], [Bramas2023Chirality]); the
  adversary may choose a new frame in every round (*self-inconsistent* robots,
  [Darwich2023Torus], §2) or keep the frame of the robot (*self-consistent*,
  [Rauch2021Chirality]).  The general treatment of frames is in
  `MobilityMatters.Common.Frames`.
* The **exclusivity** of the robots: with **towers allowed** several robots may
  stand on the same node, with **exclusive** robots no two robots ever share a
  node or traverse an edge together ([Blin2010Exclusive]; the survey's
  `assumes` lists of the ring and torus variants).
* The **scheduler**, which is not settled here but is read off the executions of
  the engine: `IsFSync` (every robot acts in every round) and `IsSSync` (a fair
  adversary chooses a non-empty subset of the robots in every round) are the
  values of the survey's `scheduler` axis ([Datta2013Local], [Ooshita2022Ring]).

## What is modelled here, and what is not

The model is deliberately small: it is the *environment* of the graph models, not
the algorithms.  It is written with Mathlib's `SimpleGraph` and a distance
parameter, so that it does not depend on the port-labelled topology of
`MobilityMatters.Graphs.Topology`: the port choice of the adversary is
represented here by the *frame* (a permutation of the nodes of the graph), which
is all the model needs.  Three modelling decisions are worth spelling out.

* **The local names.**  A frame is a permutation of the nodes of the graph, so
  the *local name* of a node is a node of the graph.  The robot does not know
  which global node a local name stands for: the frame is chosen by the
  adversary and is not told to the robot.  This is the usual reading of
  "a robot sees no node identifiers" (the survey's `visibility` axis, value
  `phi-1`): what the robot may use is the *local* structure, and the adversary's
  frame hides the global one.  A formalisation that forbade the robot from
  using the local names as global identifiers would have to replace `V` by an
  abstract type of local coordinates; nothing in the engine below depends on the
  choice.
* **The distance.**  The φ-hop view needs the graph distance.  It is a
  parameter of the system, `HopDistance`, so that the model is agnostic about
  how the distance is represented: Mathlib's `SimpleGraph.dist` is one
  instance, and the ring's own distance is another.
* **The colours.**  The light of a robot is an element of an arbitrary type `C`
  of colours; the survey's *oblivious* robots are the case `C = Unit` and a
  robot with `c` colours is the case `C = Fin c`.

The file ends with the worked example of the survey's figure: three robots on a
ring of eight nodes, all white, and one fully synchronous round in which every
robot turns its light green and steps to the next node.
-/

namespace MobilityMatters.Graphs

open MobilityMatters.Common
open MobilityMatters.Schedule

-- The `letI` occurrences below introduce the `NeZero` instance that the additive
-- group of the nodes of a ring needs; the linter suggests `let`, which would not
-- register the instance.
set_option linter.style.haveILetI false

variable {V : Type*} {ι : Type*}

/-! ## The graph and its distance -/

/-- A **hop distance** on a graph `G`: the number of hops between two nodes.

The model uses three of the properties of a distance: a node is at distance zero
from itself, the distance is symmetric, and adjacent nodes are at distance one.
Mathlib's graph distance (`SimpleGraph.dist`, the length of a shortest path) has
them, and so has the distance on a ring defined below.  The triangle inequality
is not needed by the model, and is not required here. -/
structure HopDistance (G : SimpleGraph V) where
  /-- the number of hops between two nodes -/
  dist : V → V → ℕ
  /-- a node is at distance zero from itself -/
  self : ∀ v, dist v v = 0
  /-- the distance is symmetric -/
  comm : ∀ v w, dist v w = dist w v
  /-- two adjacent nodes are at distance one -/
  adj : ∀ (v w : V), G.Adj v w → dist v w = 1

/-- Mathlib's graph distance is a hop distance: `SimpleGraph.dist` is the length
of a shortest path, so it is zero on the diagonal
([SimpleGraph.dist_self]), symmetric ([SimpleGraph.dist_comm]) and one on an
edge ([SimpleGraph.dist_eq_one_iff_adj]). -/
noncomputable def SimpleGraph.hopDistance (G : SimpleGraph V) : HopDistance G where
  dist := G.dist
  self := by intro v; simp
  comm := by intro v w; rw [SimpleGraph.dist_comm]
  adj := fun _ _ h => (SimpleGraph.dist_eq_one_iff_adj).2 h

/-- The **φ-ball** of a node: the nodes within distance `φ` of it.  These are
exactly the nodes a robot standing there sees. -/
def HopBall {G : SimpleGraph V} (d : HopDistance G) (φ : ℕ) (v : V) : Set V :=
  {w | d.dist v w ≤ φ}

/-! ## The local orientation: the frame -/

/-- A **frame** of the graph: a change of frame, that is, a permutation of the
nodes of the graph which is a symmetry of it.

The adversary chooses one frame per robot per round: this is the *orientation*
(and, through it, the *port numbering*) part of the adversary.  The **local
name** of a node `w` is the node `frame.toFun w`: the robot sees the graph
through the frame, and does not know which global node a local name stands for. -/
structure Frame (G : SimpleGraph V) where
  /-- the change of frame: a map of the nodes -/
  toFun : V → V
  /-- the inverse of the change of frame -/
  invFun : V → V
  /-- the change of frame is injective -/
  left_inv : ∀ v, invFun (toFun v) = v
  /-- the change of frame is surjective -/
  right_inv : ∀ v, toFun (invFun v) = v
  /-- a frame is a symmetry of the graph: it preserves adjacency -/
  adj : ∀ (a b : V), G.Adj a b ↔ G.Adj (toFun a) (toFun b)

namespace Frame

/-- The **identity frame**: the robot sees the graph as it is. -/
def identity (G : SimpleGraph V) : Frame G where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  adj := fun _ _ => Iff.rfl

/-- The identity frame leaves every local name where it is. -/
theorem identity_apply {G : SimpleGraph V} (a : V) : (identity G : Frame G).toFun a = a := rfl

/-- The identity frame leaves every global node where it is. -/
theorem identity_symm_apply {G : SimpleGraph V} (a : V) :
    (identity G : Frame G).invFun a = a := rfl

/-- The **composition** of two frames: the change of frame of the composition of
the two changes of frame.  The composition of two symmetries of a graph is a
symmetry of it. -/
def comp (f g : Frame G) : Frame G where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun x => g.invFun (f.invFun x)
  left_inv := by
    intro x
    rw [f.left_inv, g.left_inv]
  right_inv := by
    intro x
    rw [g.right_inv, f.right_inv]
  adj := by
    intro a b
    constructor
    · intro h
      have h1 : G.Adj (g.toFun a) (g.toFun b) := (g.adj a b).mp h
      exact (f.adj (g.toFun a) (g.toFun b)).mp h1
    · intro h
      have h1 : G.Adj (g.toFun a) (g.toFun b) := (f.adj (g.toFun a) (g.toFun b)).mpr h
      exact (g.adj a b).mpr h1

end Frame

/-! ## The view -/

/-- The **multiset of colours** of the robots standing on the node `w`. -/
def coloursAt {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (c : ι → V × C) (w : V) : Multiset C :=
  (Finset.univ.val.filter (fun j => (c j).1 = w)).map (fun j => (c j).2)

/-- The **φ-hop view** of the configuration, as a robot sees it in *Look*: for
every node within distance `φ` of its own node, the multiset of the colours of
the robots standing on that node, written in the robot's local frame.

* `visible` is the set of the local names of the nodes the robot sees: the
  φ-ball around its own node.
* `colours` is the multiset of the colours of the robots on each visible node;
  the multiset is empty on the nodes the robot does not see.
* `origin` is the local name of the robot's own node. -/
structure HopView (V C : Type*) where
  /-- the local names of the nodes the robot sees -/
  visible : Set V
  /-- the multiset of the colours of the robots on each node -/
  colours : V → Multiset C
  /-- the local name of the robot's own node -/
  origin : V

/-- The **φ-hop view** of a configuration, as the robot `i` sees it through its
frame `adv i`.  The robot sees the multiset of the colours of the robots on
every node within distance `φ` of its own node ([Das2016Lights], §1). -/
def hopView {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableEq V] (d : HopDistance G) (φ : ℕ)
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) : HopView V C where
  visible := {x | d.dist (c i).1 ((adv i).invFun x) ≤ φ}
  colours := fun x =>
    if d.dist (c i).1 ((adv i).invFun x) ≤ φ then
      coloursAt c ((adv i).invFun x)
    else 0
  origin := (adv i).toFun (c i).1

/-- The robot sees its own node: the local name of its own node is one of the
visible ones, because a node is at distance zero from itself. -/
theorem hopView_origin_mem_visible {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ : ℕ}
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) :
    (hopView G d φ adv c i).origin ∈ (hopView G d φ adv c i).visible := by
  simp [hopView, d.self, Frame.left_inv]

/-- The robot sees its own colour: the multiset of the colours of the robots on
the robot's own node contains the robot's own light.  This is the *luminous*
part of the model: a robot reads its own light as well as the lights of the
other robots ([Das2016Lights], §1). -/
theorem hopView_own_colour_mem {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ : ℕ}
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) :
    (c i).2 ∈ (hopView G d φ adv c i).colours (hopView G d φ adv c i).origin := by
  have hcond : d.dist (c i).1 ((adv i).invFun ((adv i).toFun (c i).1)) ≤ φ := by
    rw [(adv i).left_inv]
    simp [d.self]
  have hmem : (c i).2 ∈ coloursAt c ((adv i).invFun ((adv i).toFun (c i).1)) := by
    simp only [coloursAt]
    refine Multiset.mem_map.mpr ⟨i, ?_, rfl⟩
    refine Multiset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_univ i
    · rw [(adv i).left_inv]
  have hview : (hopView G d φ adv c i).colours (hopView G d φ adv c i).origin
      = coloursAt c ((adv i).invFun ((adv i).toFun (c i).1)) := by
    simp only [hopView]
    rw [ite_eq_left hcond]
  rw [hview]
  exact hmem

/-- The number of robots on a node is the cardinality of the multiset of the
colours the robot sees there.  The view therefore gives **strong multiplicity
detection** (the survey's `multiplicity` axis, value `strong`): the robot sees
how many robots each node holds. -/
theorem hopView_card {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ : ℕ}
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) (x : V)
    (hx : x ∈ (hopView G d φ adv c i).visible) :
    ((hopView G d φ adv c i).colours x).card =
      (Finset.univ.filter (fun j => (c j).1 = (adv i).invFun x)).card := by
  have hcond : d.dist (c i).1 ((adv i).invFun x) ≤ φ := by
    simpa [hopView] using hx
  have hview : (hopView G d φ adv c i).colours x = coloursAt c ((adv i).invFun x) := by
    simp only [hopView]
    rw [ite_eq_left hcond]
  rw [hview]
  simp only [coloursAt]
  rw [Multiset.card_map]
  rfl

/-- The strong view of the configuration -- the exact number of robots at every
node -- is read off the φ-hop view.  This is the inclusion between the values of
the survey's `multiplicity` axis: the strong view determines the weak view (a
node holds one robot or more than one) and the view without multiplicity
detection, so a robot with the view above has everything a robot with a weaker
view has.  The axis itself is fixed in `MobilityMatters.Common.Multiplicity`. -/
theorem hopView_determines_count {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ : ℕ}
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) (x : V)
    (hx : x ∈ (hopView G d φ adv c i).visible) :
    ((hopView G d φ adv c i).colours x).card =
      (Finset.univ.filter (fun j => (c j).1 = (adv i).invFun x)).card :=
  hopView_card adv c i x hx

/-- A robot that stands alone on its node reads exactly one light there: its own.
This is the non-vacuity of the view, and the simplest case of the survey's
`multiplicity` axis (a node holds one robot). -/
theorem hopView_alone_card {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ : ℕ}
    (adv : ι → Frame G) (c : ι → V × C) (i : ι)
    (h : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) :
    ((hopView G d φ adv c i).colours (hopView G d φ adv c i).origin).card = 1 := by
  have hnode : (adv i).invFun (hopView G d φ adv c i).origin = (c i).1 := by
    simp [hopView, Frame.left_inv]
  have hset : Finset.univ.filter
      (fun j : ι => (c j).1 = (adv i).invFun (hopView G d φ adv c i).origin) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      exact h j hne (hj.trans hnode)
    · intro hj
      rw [hj, hnode]
  rw [hopView_card adv c i _ (hopView_origin_mem_visible adv c i), hset]
  simp

/-! ## The action -/

/-- The **action** a robot's *Compute* produces: stay where you are, or step to
the node of the local frame named `dest`.  A step to a node that is not adjacent
to the robot's own node is not a legal move, and is ignored (the robot stays). -/
inductive RobotAct (V : Type*) where
  /-- stay at the current node -/
  | stay : RobotAct V
  /-- move to the node of the local frame named `dest` -/
  | step (dest : V) : RobotAct V
  deriving DecidableEq, Repr

/-! ## The system -/

/-- The **system of luminous robots on a graph**.

* `Pos` is a node of the graph.
* `Light` is a colour.
* `Snap` is the φ-hop view (`HopView`).
* `Act` is *stay* or *step to a node of the local frame* (`RobotAct`).
* `Adv` is the adversary's per-round choice: the local orientation (the frame) of
  each robot.
* `look` returns the φ-hop view of the configuration, seen through the frame of
  the robot.
* `move` interprets the action in the frame of the robot: a step leads to the
  node of the local frame named by the action, if that node is adjacent to the
  robot's own node, and is ignored otherwise. -/
def robotSystem (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (d : HopDistance G) (φ : ℕ) (C : Type*) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    System ι where
  Pos := V
  Light := C
  Snap := HopView V C
  Act := RobotAct V
  Adv := ι → Frame G
  look := fun adv c i => hopView G d φ adv c i
  move := fun adv c i a =>
    match a with
    | .stay => (c i).1
    | .step x => if G.Adj (c i).1 ((adv i).invFun x) then (adv i).invFun x else (c i).1

/-- A robot that computes *stay* does not move. -/
theorem robotSystem_move_stay {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {d : HopDistance G}
    {φ : ℕ} {C ι : Type*} [Fintype ι] [DecidableEq ι]
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) :
    (robotSystem G d φ C ι).move adv c i .stay = (c i).1 := rfl

/-- A robot that computes a step to a node of its local frame moves to that
node, if the node is adjacent to its own node, and stays otherwise. -/
theorem robotSystem_move_step {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {d : HopDistance G}
    {φ : ℕ} {C ι : Type*} [Fintype ι] [DecidableEq ι]
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) (x : V) :
    (robotSystem G d φ C ι).move adv c i (.step x) =
      if G.Adj (c i).1 ((adv i).invFun x) then (adv i).invFun x else (c i).1 := rfl

/-- A robot that moves to a node of its local frame ends on a node of the graph
adjacent to the node it came from: a robot never leaves the graph, and never
teleports. -/
theorem robotSystem_move_adj {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
    {d : HopDistance G}
    {φ : ℕ} {C ι : Type*} [Fintype ι] [DecidableEq ι]
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) (x : V)
    (h : G.Adj (c i).1 ((adv i).invFun x)) :
    G.Adj (c i).1 ((robotSystem G d φ C ι).move adv c i (.step x)) := by
  rw [robotSystem_move_step, ite_eq_left h]
  exact h

/-- **An idle program never moves.**  A program whose *Compute* returns the
state and the colour of the robot and the action *stay* leaves every robot
exactly where it is, whatever the schedule and whatever the frames the
adversary uses.  This is the lemma the *model is not vacuous* statements of the
assembler use. -/
theorem robotSystem_idle_step {V : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj] {d : HopDistance G}
    {φ : ℕ} {C : Type*} {S : Type*}
    (alg : Algorithm (robotSystem G d φ C ι) S)
    (hcompute : ∀ (adv : (robotSystem G d φ C ι).Adv)
      (cfg : Configuration (robotSystem G d φ C ι) S) (i : ι),
      alg.compute (cfg i).2 ((robotSystem G d φ C ι).look adv (fun j => (cfg j).1) i) =
        ((cfg i).2, alg.initLight, .stay))
    (active : Set ι) (adv : (robotSystem G d φ C ι).Adv)
    (cfg : Configuration (robotSystem G d φ C ι) S) {i : ι} (hi : i ∈ active) :
    step (robotSystem G d φ C ι) alg active adv cfg i =
      (((cfg i).1.1, alg.initLight), (cfg i).2) := by
  have hpos : (step (robotSystem G d φ C ι) alg active adv cfg i).1.1 = (cfg i).1.1 := by
    rw [step_active_position _ _ _ _ _ hi, hcompute]
    simp [robotSystem]
  have hlight : (step (robotSystem G d φ C ι) alg active adv cfg i).1.2 = alg.initLight := by
    rw [step_active_light _ _ _ _ _ hi, hcompute]
  have hstate : (step (robotSystem G d φ C ι) alg active adv cfg i).2 = (cfg i).2 := by
    rw [step_active _ _ _ _ _ hi, hcompute]
  apply Prod.ext
  · apply Prod.ext
    · exact hpos
    · exact hlight
  · exact hstate

/-! ## The visibility axis: a robot that sees further sees more -/

/-- **A robot that sees further sees everything a nearer-sighted robot sees.**
The φ-ball of a node is contained in the φ'-ball when `φ ≤ φ'`, so the view at
range `φ'` determines the view at range `φ`.  This is the inclusion between the
values of the survey's `visibility` axis, and it is why an algorithm written for
`φ = 2` works for every larger `φ` (the survey's `visibility` axis, value
`phi-2`). -/
theorem hopView_visible_mono {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ φ' : ℕ} (h : φ ≤ φ')
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) :
    (hopView G d φ adv c i).visible ⊆ (hopView G d φ' adv c i).visible := by
  intro x hx
  simp only [hopView, Set.mem_ofPred_eq] at hx ⊢
  exact le_trans hx h

/-- The colours the robot reads on a node it sees at range `φ` are the colours it
reads on the same node at any larger range: the view at range `φ'` determines the
view at range `φ` node by node. -/
theorem hopView_colours_mono {C : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ φ' : ℕ} (h : φ ≤ φ')
    (adv : ι → Frame G) (c : ι → V × C) (i : ι) (x : V)
    (hx : x ∈ (hopView G d φ adv c i).visible) :
    (hopView G d φ' adv c i).colours x = (hopView G d φ adv c i).colours x := by
  have hx' : d.dist (c i).1 ((adv i).invFun x) ≤ φ := by
    simpa [hopView] using hx
  have hx'' : d.dist (c i).1 ((adv i).invFun x) ≤ φ' := le_trans hx' h
  simp [hopView, hx', hx'']

/-- The view at range `φ'` **determines** the view at range `φ` when `φ ≤ φ'`:
this is the inclusion between the values of the survey's `visibility` axis,
written the way the multiplicity axis writes it
(`Multiplicity.Determines` in `MobilityMatters.Common.Multiplicity`). -/
def HopView.Determines (C ι : Type*) [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] (d : HopDistance G) (φ φ' : ℕ) : Prop :=
  ∀ (adv : ι → Frame G) (c : ι → V × C) (i : ι),
    (hopView G d φ adv c i).visible ⊆ (hopView G d φ' adv c i).visible ∧
      ∀ x, x ∈ (hopView G d φ adv c i).visible →
        (hopView G d φ' adv c i).colours x = (hopView G d φ adv c i).colours x

/-- The inclusion between the values of the `visibility` axis: the view at range
`φ'` determines the view at range `φ` when `φ ≤ φ'`. -/
theorem HopView.determines_of_le {C ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableEq V] {d : HopDistance G} {φ φ' : ℕ} (h : φ ≤ φ') :
    HopView.Determines C ι d φ φ' :=
  fun adv c i =>
    ⟨hopView_visible_mono h adv c i, fun x hx => hopView_colours_mono h adv c i x hx⟩

/-! ## Exclusivity: towers allowed, or exclusive robots -/

/-- The **exclusivity** axis: whether two robots may stand on the same node.

* `towers`: **towers allowed** -- several robots may stand on the same node.
  This is the value that assumes nothing.
* `exclusive`: **exclusive** -- no two robots ever stand on the same node, and
  no two robots ever traverse an edge together ([Blin2010Exclusive]; the survey's
  `assumes` lists of the ring and torus variants). -/
inductive Exclusivity where
  /-- **Towers allowed**: several robots may stand on the same node -/
  | towers : Exclusivity
  /-- **Exclusive**: no two robots ever stand on the same node -/
  | exclusive : Exclusivity
  deriving DecidableEq, Repr

instance : AtlasAxis Exclusivity where
  level | .towers => 0 | .exclusive => 1
  none := .towers
  level_eq_zero_iff a := by cases a <;> simp

/-- **Towers allowed**: nothing is assumed about the positions of the robots;
several of them may stand on the same node. -/
def TowersAllowed (_pos : ι → V) : Prop := True

/-- **Exclusive**: no two robots stand on the same node. -/
def Exclusive (pos : ι → V) : Prop := ∀ i j, i ≠ j → pos i ≠ pos j

/-- **Edge exclusive**: no two robots traverse the same edge in the same round. -/
def EdgeExclusive {G : SimpleGraph V} (before after : ι → V) : Prop :=
  ∀ i j, i ≠ j → ¬ (G.Adj (before i) (after i) ∧ G.Adj (before j) (after j) ∧
    (after i = before j ∨ after j = before i))

/-- An exclusive configuration is a configuration in which towers are allowed:
the **exclusive** value of the axis assumes at least as much as the **towers
allowed** value, which assumes nothing.  This is the inclusion between the two
values of the axis: the environment of the exclusive model is contained in the
environment of the towers-allowed model, so an algorithm that is correct for
every configuration with towers is correct for every exclusive one. -/
theorem Exclusive.towersAllowed {pos : ι → V} (_h : Exclusive pos) : TowersAllowed pos :=
  trivial

/-- The two values of the exclusivity axis are different: two robots standing on
the same node is a tower, which the exclusive model forbids. -/
theorem not_exclusive_of_tower {pos : ι → V} {i j : ι} (hij : i ≠ j)
    (h : pos i = pos j) : ¬ Exclusive pos := by
  intro he
  exact (he i j hij h).elim

/-- A configuration in which every robot stands on its own node is exclusive:
the exclusive model is not vacuous. -/
theorem exclusive_of_injective {pos : ι → V} (h : Function.Injective pos) : Exclusive pos :=
  fun _ _ hij heq => hij (h heq)

/-- A configuration in which two robots share a node is allowed by the
towers-allowed model: that model is not vacuous either. -/
theorem towersAllowed_of_tower {pos : ι → V} {i j : ι} (_h : pos i = pos j) :
    TowersAllowed pos :=
  trivial

/-! ## The chirality axis -/

/-- The **chirality** axis: whether the robots agree on the orientation of their
views.

* `none`: **no agreement** -- the adversary may use any frame, so a robot cannot
  tell its two directions apart ([Blin2010Exclusive]).
* `common`: **common chirality** -- the adversary's frames preserve the
  orientation, so the robots agree on the clockwise direction
  ([Bramas2023Chirality], [Rauch2021Chirality]). -/
inductive Chirality where
  /-- **No agreement**: the adversary may use any frame -/
  | none : Chirality
  /-- **Common chirality**: the adversary's frames preserve the orientation -/
  | common : Chirality
  deriving DecidableEq, Repr

instance : AtlasAxis Chirality where
  level | .none => 0 | .common => 1
  none := .none
  level_eq_zero_iff a := by cases a <;> simp

/-! ## The ring -/

/-- The **ring** of `n` nodes: Mathlib's cycle graph `SimpleGraph.cycleGraph n`,
which for `n ≥ 2` is the cycle `0 – 1 – 2 – … – n-1 – 0`.  The ring is the
network of the survey's `network` axis, value `ring`
([Flocchini2013Ring], [Ooshita2022Ring]). -/
abbrev RingGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.cycleGraph n

/-- The **distance on a ring**: the shorter of the two ways round the ring.

This is `Graphs.Topology.cycleDist`: the two definitions of the ring distance are
merged, the one of the lower layer (`Graphs/Topology.lean`) being the definition, and
this one the name the robots use. -/
abbrev ringDist (n : ℕ) (x y : Fin n) : ℕ := cycleDist n x y

/-- The distance on a ring is zero on the diagonal. -/
theorem ringDist_self (n : ℕ) (x : Fin n) : ringDist n x x = 0 :=
  cycleDist_self x

/-- The distance on a ring is symmetric. -/
theorem ringDist_comm (n : ℕ) (x y : Fin n) : ringDist n x y = ringDist n y x :=
  cycleDist_comm x y

section Ring

variable (n : ℕ) (hn : 2 ≤ n)

include hn

open scoped Fin.CommRing

/-- The **successor** of a node on a ring: the clockwise neighbour. -/
def ringSucc (x : Fin n) : Fin n := x + ⟨1, by omega⟩

/-- Two adjacent nodes of a ring are at distance one. -/
theorem ringDist_adj {x y : Fin n} (h : (RingGraph n).Adj x y) : ringDist n x y = 1 :=
  cycleDist_adj hn h

/-- The distance on a ring is a **hop distance** of the ring. -/
def ringDist_isHopDistance : HopDistance (RingGraph n) where
  dist := ringDist n
  self := ringDist_self n
  comm := ringDist_comm n
  adj := fun _ _ h => ringDist_adj n hn h

/-- A **rotation** of a ring is a symmetry of the ring: rotating the ring does not
change which nodes are adjacent. -/
theorem ringRotation_adj {a x y : Fin n} :
    (RingGraph n).Adj x y ↔ (RingGraph n).Adj (x + a) (y + a) := by
  letI : NeZero n := ⟨by omega⟩
  rw [RingGraph, SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj']
  constructor
  · rintro (h | h)
    · left
      have hxy : (x + a) - (y + a) = x - y := by ring
      rw [← congrArg Fin.val hxy] at h
      exact h
    · right
      have hyx : (y + a) - (x + a) = y - x := by ring
      rw [← congrArg Fin.val hyx] at h
      exact h
  · rintro (h | h)
    · left
      have hxy : (x + a) - (y + a) = x - y := by ring
      rw [congrArg Fin.val hxy] at h
      exact h
    · right
      have hyx : (y + a) - (x + a) = y - x := by ring
      rw [congrArg Fin.val hyx] at h
      exact h

/-- The **flip** of a ring is a symmetry of the ring: traversing the ring the
other way round does not change which nodes are adjacent.  The flip reverses the
two directions, so the clockwise neighbour of a node becomes its
counter-clockwise neighbour. -/
theorem ringFlip_adj {x y : Fin n} :
    (RingGraph n).Adj x y ↔ (RingGraph n).Adj (-x) (-y) := by
  letI : NeZero n := ⟨by omega⟩
  rw [RingGraph, SimpleGraph.cycleGraph_adj', SimpleGraph.cycleGraph_adj']
  constructor
  · rintro (h | h)
    · right
      have hyx : (-y) - (-x) = x - y := by ring
      rw [← congrArg Fin.val hyx] at h
      exact h
    · left
      have hxy : (-x) - (-y) = y - x := by ring
      rw [← congrArg Fin.val hxy] at h
      exact h
  · rintro (h | h)
    · right
      have hxy : (-x) - (-y) = y - x := by ring
      rw [congrArg Fin.val hxy] at h
      exact h
    · left
      have hyx : (-y) - (-x) = x - y := by ring
      rw [congrArg Fin.val hyx] at h
      exact h

/-- The rotation of a ring by `a` nodes, as a map of the nodes. -/
def ringRotationFun (a : Fin n) : Fin n → Fin n := fun x => x + a

/-- The flip of a ring, as a map of the nodes: the ring traversed the other way
round. -/
def ringFlipFun : Fin n → Fin n := fun x => -x

/-- The **rotation** of a ring by `a` nodes: the frame of a robot that knows
which way the ring goes round.  A rotation is a symmetry of the ring. -/
def ringRotation (a : Fin n) : Frame (RingGraph n) where
  toFun := ringRotationFun n a
  invFun := fun x => x - a
  left_inv := by
    letI : NeZero n := ⟨by omega⟩
    intro x
    simp only [ringRotationFun]
    ring
  right_inv := by
    letI : NeZero n := ⟨by omega⟩
    intro x
    simp only [ringRotationFun]
    ring
  adj := by
    letI : NeZero n := ⟨by omega⟩
    intro x y
    exact (ringRotation_adj n hn (a := a) (x := x) (y := y))

/-- The **flip** of a ring: the frame of a robot that cannot tell the two
directions apart, because the ring is traversed the other way round
([Blin2010Exclusive]; the survey's `chirality` axis, value `none`).  The flip is
a symmetry of the ring, and it exchanges the two directions. -/
def ringFlip : Frame (RingGraph n) where
  toFun := ringFlipFun n
  invFun := ringFlipFun n
  left_inv := by
    letI : NeZero n := ⟨by omega⟩
    intro x
    simp only [ringFlipFun]
    ring
  right_inv := by
    letI : NeZero n := ⟨by omega⟩
    intro x
    simp only [ringFlipFun]
    ring
  adj := by
    letI : NeZero n := ⟨by omega⟩
    intro x y
    exact (ringFlip_adj n hn (x := x) (y := y))

/-- The flip exchanges the two directions of the ring: the clockwise neighbour of
a node becomes its counter-clockwise neighbour.  This is the content of the
survey's `chirality` axis: a robot whose frame is the flip cannot tell the two
directions apart. -/
theorem ringFlip_exchanges {x : Fin n} :
    (ringFlip n hn).toFun (ringSucc n hn x) =
      (ringFlip n hn).toFun x - ⟨1, by omega⟩ := by
  letI : NeZero n := ⟨by omega⟩
  simp only [ringFlip, ringFlipFun, ringSucc]
  ring

/-- The frames of a ring that preserve the orientation: the frames that send the
successor of a node to the successor of its image.  These are the frames the
adversary may use when the robots have **common chirality**. -/
def ringRotations : Set (Frame (RingGraph n)) :=
  {f | ∀ x, f.toFun (ringSucc n hn x) = ringSucc n hn (f.toFun x)}

/-- The frames the adversary may use, under each value of the chirality axis on a
ring: with **no agreement** it may use any frame, with **common chirality** only
the frames that preserve the orientation. -/
def RingChirality.Allowed : Chirality → Set (Frame (RingGraph n))
  | .none => Set.univ
  | .common => ringRotations n hn

/-- **The inclusion between the values of the chirality axis**: the frames of
common chirality are among the frames of no agreement, since the latter is
every frame. -/
theorem RingChirality.allowed_common_le_none :
    RingChirality.Allowed n hn .common ⊆ RingChirality.Allowed n hn .none :=
  fun _ _ => Set.mem_univ _

/-- The **rotations** of a ring preserve its orientation: a rotation sends the
successor of a node to the successor of its image. -/
theorem ringRotation_mem_rotations (a : Fin n) : ringRotation n hn a ∈ ringRotations n hn := by
  intro x
  simp only [ringRotation, ringSucc, ringRotationFun]
  letI : NeZero n := ⟨by omega⟩
  ring

omit hn in
/-- On a ring of at least three nodes, the negation of the successor of a node is
not the successor itself: the two directions of the ring are different. -/
theorem neg_one_ne_one (hn3 : 3 ≤ n) :
    (-(⟨1, by omega⟩ : Fin n) : Fin n) ≠ ⟨1, by omega⟩ := by
  intro hh
  have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
  have hval : (n - 1) % n = 1 := by
    simpa [Fin.neg_def] using congrArg Fin.val hh
  have : n - 1 = 1 := by rw [← hmod]; exact hval
  omega

/-- The two values of the chirality axis give the adversary different powers: the
**flip** does not preserve the orientation of the ring (it exchanges the two
directions, by `ringFlip_exchanges`), while the rotations do.  So the robots with
common chirality cannot be given the flip. -/
theorem ringFlip_not_preserving (hn3 : 3 ≤ n) :
    ringFlip n hn ∉ ringRotations n hn := by
  intro h
  have hsucc := h (⟨0, by omega⟩)
  have hexch := ringFlip_exchanges n hn (x := ⟨0, by omega⟩)
  have h2 : (ringFlip n hn).toFun (⟨0, by omega⟩) - ⟨1, by omega⟩
      = ringSucc n hn ((ringFlip n hn).toFun (⟨0, by omega⟩)) := by
    rw [← hexch, hsucc]
  have h3 : (-(⟨1, by omega⟩ : Fin n) : Fin n) = ⟨1, by omega⟩ := by
    have hh := congrArg (fun z : Fin n => z - (ringFlip n hn).toFun (⟨0, by omega⟩)) h2
    have e1 : ((ringFlip n hn).toFun (⟨0, by omega⟩) - ⟨1, by omega⟩)
        - (ringFlip n hn).toFun (⟨0, by omega⟩) = -(⟨1, by omega⟩ : Fin n) := by
      letI : NeZero n := ⟨by omega⟩
      ring
    have e2 : (ringSucc n hn ((ringFlip n hn).toFun (⟨0, by omega⟩)))
        - (ringFlip n hn).toFun (⟨0, by omega⟩) = (⟨1, by omega⟩ : Fin n) := by
      letI : NeZero n := ⟨by omega⟩
      simp only [ringSucc]
      ring
    rw [e1, e2] at hh
    exact hh
  exact neg_one_ne_one n hn3 h3

end Ring

/-! ## The grid

The **grid** of `a` rows and `b` columns is the graph `gridGraph a b` of
`Graphs/Dynamics.lean`.  It has

* a **distance**, the *Manhattan distance* (`gridDist` of `Graphs/Topology.lean`),
  which is a hop distance of the grid (`gridDist_isHopDistance` below); and
* a **group of frames**, the symmetries of the grid: the four rotations and the
  four reflections of the square.  A grid that is not square has fewer of them:
  the symmetries that reverse the two axes separately -- the identity, the two
  flips and the half turn -- are symmetries of every grid, while the quarter
  turns and the diagonal reflections need the grid to be a square.

The frames of the grid are what the `chirality` axis of the survey is about for
the grid variants ([Nagahama2022Grid], [Rauch2021Chirality]): the robots that
agree on the orientation of the grid are given the rotations, and the others
may be given any frame. -/

/-- The **distance on a grid** is a hop distance of the grid: it is zero on the
diagonal, it is symmetric, and two adjacent nodes are at distance one. -/
def gridDist_isHopDistance (a b : ℕ) : HopDistance (gridGraph a b) where
  dist := gridDist
  self := gridDist_self
  comm := gridDist_comm
  adj := fun _ _ h => gridDist_adj h

/-- The **identity** frame of a grid: the robot sees the grid as it is
labelled. -/
def gridIdentity (a b : ℕ) : Frame (gridGraph a b) := Frame.identity (gridGraph a b)

/-- The **flip in the first axis** of a grid: the frame that reverses the rows
of the grid.  It is a symmetry of every grid. -/
def gridFlipFirst (a b : ℕ) : Frame (gridGraph a b) where
  toFun := fun x => (pathRev a x.1, x.2)
  invFun := fun x => (pathRev a x.1, x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · exact pathRev_involutive a x.1
    · rfl
  right_inv := by
    intro x
    apply Prod.ext
    · exact pathRev_involutive a x.1
    · rfl
  adj := by
    intro x y
    exact gridGraph_adj_map (f := pathRev a) (g := id) (fun u v => pathRev_eq_iff)
      (fun u v => Iff.refl _) (fun u v => pathRev_step (n := a) (i := u) (j := v))
      (fun u v => Iff.refl _) x y

/-- The **flip in the second axis** of a grid: the frame that reverses the
columns of the grid.  It is a symmetry of every grid. -/
def gridFlipSecond (a b : ℕ) : Frame (gridGraph a b) where
  toFun := fun x => (x.1, pathRev b x.2)
  invFun := fun x => (x.1, pathRev b x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · rfl
    · exact pathRev_involutive b x.2
  right_inv := by
    intro x
    apply Prod.ext
    · rfl
    · exact pathRev_involutive b x.2
  adj := by
    intro x y
    exact gridGraph_adj_map (f := id) (g := pathRev b) (fun u v => Iff.refl _)
      (fun u v => pathRev_eq_iff) (fun u v => Iff.refl _)
      (fun u v => pathRev_step (n := b) (i := u) (j := v)) x y

/-- The **half turn** of a grid: the frame that reverses both axes of the grid.
It is a symmetry of every grid. -/
def gridRot180 (a b : ℕ) : Frame (gridGraph a b) :=
  (gridFlipFirst a b).comp (gridFlipSecond a b)

/-- The **transpose** of a square grid: the frame that exchanges the two axes
of the grid.  It is a symmetry of the square grid only. -/
def gridTranspose (a b : ℕ) (h : a = b) : Frame (gridGraph a b) where
  toFun := fun x => (⟨x.2.val, by
    have h2 := x.2.isLt
    omega⟩, ⟨x.1.val, by
    have h1 := x.1.isLt
    omega⟩)
  invFun := fun x => (⟨x.2.val, by
    have h2 := x.2.isLt
    omega⟩, ⟨x.1.val, by
    have h1 := x.1.isLt
    omega⟩)
  left_inv := by
    intro x
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Fin.ext
      rfl
  right_inv := by
    intro x
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Fin.ext
      rfl
  adj := by
    intro x y
    rw [gridGraph_adj_iff, gridGraph_adj_iff]
    constructor
    · intro h
      rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr h2⟩
    · intro h
      rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · exact Or.inr ⟨h1, Or.inr h2⟩
      · exact Or.inl ⟨h1, Or.inl h2⟩
      · exact Or.inl ⟨h1, Or.inr h2⟩

/-- The **quarter turn** of a square grid: the frame that turns the grid by a
quarter.  It is a symmetry of the square grid only, and it preserves the
orientation of the grid. -/
def gridRot90 (a b : ℕ) (h : a = b) : Frame (gridGraph a b) :=
  (gridFlipSecond a b).comp (gridTranspose a b h)

/-- The **three-quarter turn** of a square grid: the frame that turns the grid
by three quarters.  It is a symmetry of the square grid only, and it preserves
the orientation of the grid. -/
def gridRot270 (a b : ℕ) (h : a = b) : Frame (gridGraph a b) :=
  (gridFlipFirst a b).comp (gridTranspose a b h)

/-- The **reflection in the anti-diagonal** of a square grid: the frame that
exchanges the two axes and reverses both of them.  It is a symmetry of the
square grid only, and it reverses the orientation of the grid. -/
def gridReflAntiDiag (a b : ℕ) (h : a = b) : Frame (gridGraph a b) :=
  (gridFlipFirst a b).comp ((gridFlipSecond a b).comp (gridTranspose a b h))

/-- The **rotations of a grid**: the frames of the grid that preserve its
orientation.  For a grid that is not square these are the identity and the half
turn; for a square grid the two quarter turns are rotations as well, so that
the group of rotations has four elements, as the group of the square has. -/
def gridRotations (a b : ℕ) : Set (Frame (gridGraph a b)) :=
  {gridIdentity a b, gridRot180 a b} ∪
    (if h : a = b then {gridRot90 a b h, gridRot270 a b h} else ∅)

/-- The frames the adversary may use on a grid, under each value of the
chirality axis: with **no agreement** it may use any frame, with **common
chirality** only the rotations of the grid ([Nagahama2022Grid];
[Rauch2021Chirality]). -/
def GridChirality.Allowed (a b : ℕ) : Chirality → Set (Frame (gridGraph a b))
  | .none => Set.univ
  | .common => gridRotations a b

/-- **The inclusion between the values of the chirality axis on a grid**: the
rotations of the grid are among the frames of no agreement, since the latter is
every frame. -/
theorem GridChirality.allowed_common_le_none (a b : ℕ) :
    GridChirality.Allowed a b .common ⊆ GridChirality.Allowed a b .none :=
  fun _ _ => Set.mem_univ _

/-! ## The torus

The **torus** with sides `m` and `n` is the graph `torusGraph m n` of
`Graphs/Topology.lean`.  It has

* a **distance**, the sum of the two ring distances (`torusDist` of
  `Graphs/Topology.lean`), which is a hop distance of the torus
  (`torusDist_isHopDistance` below); and
* a **group of frames**, the symmetries of the torus: the translations and the
  reflections.  The translations are the frames that preserve the orientation of
  the torus, and the reflections reverse it ([Darwich2023Torus], §2: the
  adversary may give the robots any frame of the torus, and the robots that
  agree on the chirality may not be flipped). -/

/-- The **flip of a ring** is injective: the flip is its own inverse. -/
theorem ringFlipFun_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (ringFlipFun n) := by
  intro u v h
  have hflip : ∀ w : Fin n, ringFlipFun n (ringFlipFun n w) = w := by
    intro w
    exact (ringFlip n hn).left_inv w
  have huv : u = v := by
    calc u = ringFlipFun n (ringFlipFun n u) := (hflip u).symm
      _ = ringFlipFun n (ringFlipFun n v) := by rw [h]
      _ = v := hflip v
  exact huv

/-- The **distance on a torus** is a hop distance of the torus: it is zero on
the diagonal, it is symmetric, and two adjacent nodes are at distance one. -/
def torusDist_isHopDistance {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    HopDistance (torusGraph m n) where
  dist := torusDist
  self := torusDist_self
  comm := torusDist_comm
  adj := fun _ _ h => torusDist_adj hm hn h

/-- **A symmetry of the torus that acts on the two sides separately.**  If `f`
and `g` are symmetries of the two rings the torus is made of, then the map
`(i, j) ↦ (f i, g j)` is a symmetry of the torus. -/
theorem torusGraph_adj_map {m n : ℕ} [NeZero m] [NeZero n]
    (f : Fin m → Fin m) (g : Fin n → Fin n)
    (hfeq : ∀ u v : Fin m, f u = f v ↔ u = v)
    (hgeq : ∀ u v : Fin n, g u = g v ↔ u = v)
    (hf : ∀ u v : Fin m, (RingGraph m).Adj u v ↔ (RingGraph m).Adj (f u) (f v))
    (hg : ∀ u v : Fin n, (RingGraph n).Adj u v ↔ (RingGraph n).Adj (g u) (g v)) :
    ∀ x y : Fin m × Fin n,
      (torusGraph m n).Adj x y ↔ (torusGraph m n).Adj (f x.1, g x.2) (f y.1, g y.2) := by
  intro x y
  rw [torusGraph]
  constructor
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val ((hgeq x.2 y.2).mpr (Fin.ext_iff.mpr h1)),
        (hf x.1 y.1).mp h2⟩
    · exact Or.inr ⟨congrArg Fin.val ((hfeq x.1 y.1).mpr (Fin.ext_iff.mpr h1)),
        (hg x.2 y.2).mp h2⟩
  · intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val ((hgeq _ _).mp (Fin.ext_iff.mpr h1)),
        (hf x.1 y.1).mpr h2⟩
    · exact Or.inr ⟨congrArg Fin.val ((hfeq _ _).mp (Fin.ext_iff.mpr h1)),
        (hg x.2 y.2).mpr h2⟩

/-- The **translation** of a torus: the frame that shifts the torus by `(a, b)`.
A translation preserves the orientation of the torus. -/
def torusTranslation {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (a : Fin m) (b : Fin n) : Frame (torusGraph m n) where
  toFun := fun x => (ringRotationFun m a x.1, ringRotationFun n b x.2)
  invFun := fun x => (x.1 - a, x.2 - b)
  left_inv := by
    intro x
    apply Prod.ext
    · exact (ringRotation m (by omega) a).left_inv x.1
    · exact (ringRotation n (by omega) b).left_inv x.2
  right_inv := by
    intro x
    apply Prod.ext
    · exact (ringRotation m (by omega) a).right_inv x.1
    · exact (ringRotation n (by omega) b).right_inv x.2
  adj := by
    intro x y
    exact torusGraph_adj_map (f := ringRotationFun m a) (g := ringRotationFun n b)
      (fun u v => by
        rw [ringRotationFun, ringRotationFun]
        constructor
        · intro h
          exact add_right_cancel h
        · intro h
          exact congrArg (fun w : Fin m => w + a) h)
      (fun u v => by
        rw [ringRotationFun, ringRotationFun]
        constructor
        · intro h
          exact add_right_cancel h
        · intro h
          exact congrArg (fun w : Fin n => w + b) h)
      (fun u v => ringRotation_adj m (by omega) (a := a) (x := u) (y := v))
      (fun u v => ringRotation_adj n (by omega) (a := b) (x := u) (y := v)) x y

/-- The **flip of the first side** of a torus: the frame that reverses the first
side of the torus.  It reverses the orientation of the torus. -/
def torusFlipFirst {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (_hn : 3 ≤ n) :
    Frame (torusGraph m n) where
  toFun := fun x => (ringFlipFun m x.1, x.2)
  invFun := fun x => (ringFlipFun m x.1, x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · exact (ringFlip m (by omega)).left_inv x.1
    · rfl
  right_inv := by
    intro x
    apply Prod.ext
    · exact (ringFlip m (by omega)).right_inv x.1
    · rfl
  adj := by
    intro x y
    exact torusGraph_adj_map (f := ringFlipFun m) (g := id)
      (fun u v => ⟨fun h => ringFlipFun_injective (n := m) (by omega) h, fun h => by rw [h]⟩)
      (fun u v => Iff.refl _)
      (fun u v => ringFlip_adj m (by omega) (x := u) (y := v)) (fun u v => Iff.refl _) x y

/-- The **flip of the second side** of a torus: the frame that reverses the
second side of the torus.  It reverses the orientation of the torus. -/
def torusFlipSecond {m n : ℕ} [NeZero m] [NeZero n] (_hm : 3 ≤ m) (hn : 3 ≤ n) :
    Frame (torusGraph m n) where
  toFun := fun x => (x.1, ringFlipFun n x.2)
  invFun := fun x => (x.1, ringFlipFun n x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · rfl
    · exact (ringFlip n (by omega)).left_inv x.2
  right_inv := by
    intro x
    apply Prod.ext
    · rfl
    · exact (ringFlip n (by omega)).right_inv x.2
  adj := by
    intro x y
    exact torusGraph_adj_map (f := id) (g := ringFlipFun n)
      (fun u v => Iff.refl _)
      (fun u v => ⟨fun h => ringFlipFun_injective (n := n) (by omega) h, fun h => by rw [h]⟩)
      (fun u v => Iff.refl _) (fun u v => ringFlip_adj n (by omega) (x := u) (y := v)) x y

/-- The **flip of both sides** of a torus: the frame that reverses both sides of
the torus.  It preserves the orientation of the torus. -/
def torusFlipBoth {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Frame (torusGraph m n) where
  toFun := fun x => (ringFlipFun m x.1, ringFlipFun n x.2)
  invFun := fun x => (ringFlipFun m x.1, ringFlipFun n x.2)
  left_inv := by
    intro x
    apply Prod.ext
    · exact (ringFlip m (by omega)).left_inv x.1
    · exact (ringFlip n (by omega)).left_inv x.2
  right_inv := by
    intro x
    apply Prod.ext
    · exact (ringFlip m (by omega)).right_inv x.1
    · exact (ringFlip n (by omega)).right_inv x.2
  adj := by
    intro x y
    exact torusGraph_adj_map (f := ringFlipFun m) (g := ringFlipFun n)
      (fun u v => ⟨fun h => ringFlipFun_injective (n := m) (by omega) h, fun h => by rw [h]⟩)
      (fun u v => ⟨fun h => ringFlipFun_injective (n := n) (by omega) h, fun h => by rw [h]⟩)
      (fun u v => ringFlip_adj m (by omega) (x := u) (y := v))
      (fun u v => ringFlip_adj n (by omega) (x := u) (y := v)) x y

/-- The **translations of a torus**: the frames that shift the torus.  These are
the frames that preserve the orientation of the torus. -/
def torusTranslations {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Set (Frame (torusGraph m n)) :=
  {f | ∃ a : Fin m, ∃ b : Fin n, f = torusTranslation hm hn a b}

/-- The frames the adversary may use on a torus, under each value of the
chirality axis: with **no agreement** it may use any frame, with **common
chirality** only the translations of the torus ([Darwich2023Torus], §2;
[Bramas2023Chirality]). -/
def TorusChirality.Allowed {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Chirality → Set (Frame (torusGraph m n))
  | .none => Set.univ
  | .common => torusTranslations hm hn

/-- **The inclusion between the values of the chirality axis on a torus**: the
translations of the torus are among the frames of no agreement, since the
latter is every frame. -/
theorem TorusChirality.allowed_common_le_none {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    TorusChirality.Allowed hm hn .common ⊆ TorusChirality.Allowed hm hn .none :=
  fun _ _ => Set.mem_univ _

/-! ## The example: three robots on a ring, one fully synchronous round -/

open scoped Fin.CommRing

/-- The **colours** of the example: white (`0`) and green (`1`), as in the
figure of the survey (the terminating ring exploration of
[Ooshita2022Ring], Algorithm 2). -/
abbrev RingColour := Fin 2

/-- The **ring** of the example: eight nodes. -/
abbrev ExampleRing : SimpleGraph (Fin 8) := RingGraph 8

/-- The **distance** of the example: the distance on the ring of eight nodes. -/
def exampleDist : HopDistance ExampleRing := ringDist_isHopDistance 8 (by decide)

/-- The **system** of the example: three robots on a ring of eight nodes, with
visibility one and two colours. -/
def exampleSys : System (Fin 3) := robotSystem ExampleRing exampleDist 1 RingColour (Fin 3)

/-- The **frames** of the example: every robot uses the identity frame, so the
robot sees the ring as it is labelled.  (The adversary may use any frame; see
the chirality discussion above.) -/
def exampleAdv : Fin 3 → Frame ExampleRing := fun _ => Frame.identity ExampleRing

/-- The node at which the robot `i` of the example starts: the three robots start
on three consecutive nodes of the ring. -/
def exampleNode (i : Fin 3) : Fin 8 := ⟨i.val, by omega⟩

/-- The node that follows `x` on the ring of the example. -/
def exampleSucc (x : Fin 8) : Fin 8 := x + 1

/-- The **initial configuration** of the example: three robots on three
consecutive nodes of the ring, all white, as in the first frame of the survey's
figure. -/
def exampleConf0 : Configuration exampleSys Unit :=
  fun i => ((exampleNode i, (0 : RingColour)), ())

/-- The **algorithm** of the example: every robot turns its light green and
steps to the next node of its own frame.  A robot that cannot tell the two
directions apart (the `chirality` axis, value `none`) does not know whether the
node it steps to is the clockwise or the counter-clockwise neighbour. -/
def exampleAlg : Algorithm exampleSys Unit where
  init := ()
  initLight := (0 : RingColour)
  compute := fun _ v => ((), (1 : RingColour), .step (exampleSucc v.origin))

/-- **One fully synchronous round.**  Every robot is activated, the adversary
uses the identity frame, and the three robots of the example turn their lights
green and step to the next node. -/
noncomputable def exampleStep : Configuration exampleSys Unit :=
  step exampleSys exampleAlg Set.univ exampleAdv exampleConf0

/-- After the round, the robot `i` stands on the node that follows the node it
stood on, and its light is green. -/
theorem exampleStep_position (i : Fin 3) :
    (exampleStep i).1.1 = exampleSucc (exampleNode i) := by
  have hadj : ExampleRing.Adj (exampleNode i) (exampleSucc (exampleNode i)) := by
    fin_cases i <;> decide
  simp [exampleStep, step, exampleSys, robotSystem, hopView, exampleAlg, exampleConf0, exampleAdv,
    Frame.identity_apply, Frame.identity_symm_apply, hadj]

/-- After the round, the light of every robot is green. -/
theorem exampleStep_light (i : Fin 3) : (exampleStep i).1.2 = (1 : RingColour) := by
  simp [exampleStep, step, exampleSys, robotSystem, hopView, exampleAlg, exampleConf0, exampleAdv,
    Frame.identity_apply, Frame.identity_symm_apply]

/-- The successor of a node is adjacent to it on the ring of the example. -/
theorem exampleSucc_adj (x : Fin 8) : ExampleRing.Adj x (exampleSucc x) := by
  rw [ExampleRing, RingGraph, SimpleGraph.cycleGraph_adj']
  right
  have h : exampleSucc x - x = 1 := by
    simp only [exampleSucc]
    letI : NeZero 8 := ⟨by decide⟩
    ring
  simpa using congrArg Fin.val h

/-- The configuration of the example after `t` rounds: every robot has walked `t`
nodes clockwise, and its light is green. -/
def exampleConf (t : ℕ) : Configuration exampleSys Unit :=
  fun i => ((exampleSucc^[t] (exampleNode i), (1 : RingColour)), ())

/-- The **fully synchronous execution** of the example: in every round every
robot acts, the adversary always uses the identity frame, and the three robots
walk round the ring, all green.  This is an execution under the survey's
`scheduler` axis, value `fsync`. -/
noncomputable def exampleExec : Execution exampleSys exampleAlg where
  conf := exampleConf
  sched := fun _ => Set.univ
  adv := fun _ => exampleAdv
  step_eq := by
    intro t
    funext i
    have hiter : exampleSucc^[t] (exampleSucc (exampleNode i))
        = exampleSucc (exampleSucc^[t] (exampleNode i)) := by
      rw [← Function.iterate_succ_apply' (f := exampleSucc) (n := t) (x := exampleNode i),
        Function.iterate_succ_apply (f := exampleSucc) (n := t) (x := exampleNode i)]
    simp [exampleConf, step, exampleSys, robotSystem, hopView, exampleAlg, exampleAdv,
      Frame.identity_apply, Frame.identity_symm_apply, exampleSucc_adj, hiter]

/-- The execution of the example is fully synchronous: every robot acts in every
round. -/
theorem exampleExec_isFSync : ExecUnder IsFSync exampleExec := by
  simp [ExecUnder, exampleExec, IsFSync]

end MobilityMatters.Graphs
