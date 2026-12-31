module

public import MobilityMatters.Common.Round
public import MobilityMatters.Matter.Amoebots

@[expose] public section

/-!
# The amoebot model as a Look–Compute–Move system

This file turns the amoebot model of programmable matter into a
`MobilityMatters.Common.System`, so that the generic Look–Compute–Move engine of
`MobilityMatters.Common.Round` applies to it.

In the amoebot model ([Derakhshandeh2014Amoebot], §2; [Derakhshandeh2015Leader], §2)
the world is the **triangular lattice** `G_Δ`: an infinite graph whose **nodes** are
the corners of a tiling of the plane by equal triangles, every node having six
**neighbours**.  A **particle** is an anonymous computing unit of constant size that
occupies one node (**contracted**) or two neighbouring nodes (**expanded**).  A
particle moves by an **expansion** into an empty neighbouring node and a
**contraction** into one of the two nodes it occupies; a pair of neighbouring
particles may combine the two into a **handover**, in which one particle contracts
out of a node while the other expands into it ([Derakhshandeh2014Amoebot], §2,
Figure 3; the *pull* handover of [Derakhshandeh2015Leader], §2).  An **adversary**
activates the particles, one at a time in the classical model ("only one particle can
be active at a time", [Derakhshandeh2015Leader], §2); the *scheduler* axis of the
survey has the three values `weak`, `strong` and `sequential`
(`MobilityMatters.Matter.Amoebots`).

The correspondence with the engine is:

| engine (`Common.Round`) | amoebot model |
|---|---|
| entity | a **particle** |
| `Pos` | the shape of the particle: **contracted** (one node) or **expanded** (two neighbouring nodes) |
| `Light` | trivial: the particles are **silent** ([DAngelo2020Silent]) |
| `Snap` | the **view**: the state of the six neighbouring nodes, in the particle's own local orientation |
| `Act` | **expansion**, **contraction** (into the head or into the tail), **handover**, stay |
| `Adv` | the local orientation (the *orientation* axis) of every particle in the round |
| `look` | the **Look** phase: the state of the neighbouring nodes |
| `move` | the **Move** phase: the new shape of the particle |

The main result of the file is the **exclusion invariant**: under a **sequential**
schedule (exactly one particle acts per round) the nodes occupied by distinct
particles stay disjoint.  An **expansion** into an empty neighbour is the only action
that adds a node, and the emptiness is tested against the configuration at the
beginning of the round, which is why the sequential scheduler is exactly what is
needed.  The last section shows that the hypothesis cannot be dropped: under the
fully synchronous scheduler two particles may expand into the same empty node in the
same round.
-/

namespace MobilityMatters.Matter

open MobilityMatters.Common
open MobilityMatters.Schedule

/-! ## The shape of a particle -/

/-- The **shape** of a particle: the node it occupies (its *head*) and, when it is
expanded, the second node it occupies (its *tail*).

A particle is **contracted** when it occupies a single node and **expanded** when it
occupies two neighbouring nodes: "If a particle occupies one node, it can expand into
an unoccupied adjacent node to occupy two nodes.  If a particle occupies two nodes,
it can contract out of one of these nodes to occupy only a single node"
([Derakhshandeh2014Amoebot], §2). -/
structure Amp where
  /-- The head node of the particle: the node it occupies when contracted. -/
  head : Node
  /-- The tail node of an expanded particle; `none` for a contracted particle. -/
  tail : Option Node

namespace Amp

/-- The **nodes occupied** by a particle. -/
def occupied (a : Amp) : Finset Node :=
  match a.tail with
  | none => {a.head}
  | some t => {a.head, t}

/-- A particle is **contracted** when it occupies a single node. -/
def contracted (a : Amp) : Prop := a.tail = none

/-- A particle is **expanded** when it occupies two nodes. -/
def expanded (a : Amp) : Prop := ∃ t, a.tail = some t

/-- The tail node of an expanded particle (the head itself for a contracted one). -/
def tailNode (a : Amp) : Node := a.tail.getD a.head

/-- A particle is **well formed** when it is contracted, or expanded into a node
adjacent to its head: the two nodes of an expanded particle are always neighbours on
the triangular lattice ([Derakhshandeh2014Amoebot], §2, Figure 1). -/
def WellFormed (a : Amp) : Prop :=
  match a.tail with
  | none => True
  | some t => lattice.Adj a.head t

@[simp] theorem mem_occupied_head (a : Amp) : a.head ∈ a.occupied := by
  cases h : a.tail <;> simp [occupied, h]

@[simp] theorem mem_occupied_tail (a : Amp) (t : Node) (h : a.tail = some t) :
    t ∈ a.occupied := by
  simp [occupied, h]

@[simp] theorem occupied_of_contracted (a : Amp) (h : a.tail = none) :
    a.occupied = {a.head} := by
  simp [occupied, h]

@[simp] theorem occupied_of_expanded (a : Amp) (t : Node) (h : a.tail = some t) :
    a.occupied = {a.head, t} := by
  simp [occupied, h]

/-- A contracted particle occupies exactly one node. -/
@[simp] theorem occupied_card_contracted (a : Amp) (h : a.contracted) :
    (a.occupied).card = 1 := by
  have h' : a.tail = none := h
  simp [occupied, h']

/-- A particle occupies at most two nodes. -/
@[simp] theorem occupied_card_le (a : Amp) : (a.occupied).card ≤ 2 := by
  cases h : a.tail with
  | none => simp [occupied, h]
  | some t =>
      rw [occupied_of_expanded a t h]
      calc (({a.head, t} : Finset Node)).card ≤ ({t} : Finset Node).card + 1 :=
        Finset.card_insert_le _ _
        _ = 2 := by simp

/-- The tail node of an expanded particle is one of the nodes it occupies. -/
@[simp] theorem mem_occupied_tailNode (a : Amp) (h : a.expanded) :
    a.tailNode ∈ a.occupied := by
  obtain ⟨t, ht⟩ := h
  have h' : a.tail = some t := ht
  simp [tailNode, occupied, h']

/-- The node that a particle of shape `a` sees in the local direction `d`.  The local
label `d` is the global direction `rot + d` of the particle's local orientation, or
`rot - d` when the particle is reflected ([Derakhshandeh2014Amoebot], §2: the edges
leaving a particle are labelled counter-clockwise from an arbitrary edge). -/
def neighbour (a : Amp) (o : LocalOrientation) (d : ZMod 6) : Node :=
  a.head + dirVec (o.toGlobal d)

/-- The node a particle sees in a local direction is a **neighbour** of its head: an
expanded particle always occupies two neighbouring nodes of the triangular lattice
([Derakhshandeh2014Amoebot], §2, Figure 1). -/
theorem neighbour_adj (a : Amp) (o : LocalOrientation) (d : ZMod 6) :
    lattice.Adj a.head (a.neighbour o d) :=
  ⟨o.toGlobal d, rfl⟩

end Amp

/-- The **nodes occupied** by the particles of a configuration. -/
def occupiedNodes {ι : Type*} (c : ι → Amp) : Set Node := {x | ∃ i, x ∈ (c i).occupied}

/-! ## The view and the actions -/

/-- The state of a neighbouring node, as a particle sees it in its **Look** phase:
the node is empty; it is occupied by the particle itself (its tail); or it is occupied
by a neighbouring particle, which is contracted or expanded -- "A particle always
knows whether it is contracted or expanded and this information will be available to
neighboring particles" ([Derakhshandeh2015Leader], §2). -/
inductive NeighbourState where
  /-- The node is empty. -/
  | empty
  /-- The node is occupied by the particle itself (its tail). -/
  | own
  /-- The node is occupied by a contracted neighbouring particle. -/
  | otherContracted
  /-- The node is occupied by an expanded neighbouring particle. -/
  | otherExpanded
  deriving DecidableEq

/-- The **view** of a particle: the state of the six neighbouring nodes, indexed by the
particle's own local labels.  A local label `d` denotes the global direction
`rot + d`, or `rot - d` when the particle is reflected. -/
abbrev AmpView := ZMod 6 → NeighbourState

/-- The **actions** of a particle: the set of movements `M` of
[Derakhshandeh2014Amoebot], §2. -/
inductive AmpAction where
  /-- **Expansion**: the particle expands into the neighbour in the local direction `d`.
  The neighbour must be empty ([Derakhshandeh2014Amoebot], §2). -/
  | expand : ZMod 6 → AmpAction
  /-- **Contraction** into the head node. -/
  | contractHead : AmpAction
  /-- **Contraction** into the tail node. -/
  | contractTail : AmpAction
  /-- **Handover**: the particle contracts out of its tail, handing the freed node to
  the contracted neighbouring particle that occupies the node seen in the local
  direction `d` from the tail.  This is the *pull* handover of
  [Derakhshandeh2015Leader], §2: "an expanded particle can *pull* a neighboring
  contracted particle to a cell occupied by it thereby expanding that particle to that
  cell, which allows p to contract to its other cell". -/
  | handover : ZMod 6 → AmpAction
  /-- The particle does not move (**idle**, [Derakhshandeh2014Amoebot], §2). -/
  | stay : AmpAction

/-! ## The Look and Move phases -/

/-- The **Look** phase: the view of a particle of shape `p` with local orientation `o`,
given the configuration `c` of all particles. -/
noncomputable def lookFrom {ι : Type*} (c : ι → Amp) (p : Amp) (o : LocalOrientation) :
    AmpView := by
  classical
  exact fun j =>
    let x : Node := p.neighbour o j
    if x ∈ p.occupied then
      NeighbourState.own
    else if h : ∃ k, x ∈ (c k).occupied then
      if (c (Classical.choose h)).tail = none then
        NeighbourState.otherContracted
      else
        NeighbourState.otherExpanded
    else
      NeighbourState.empty

/-- The **Move** phase: the new shape of a particle of shape `p` with local
orientation `o` after the action `a`.

An action that is not enabled leaves the particle where it is: "if a movement is not
executable, the respective action is not enabled" ([Derakhshandeh2014Amoebot], §2).
So a particle that is already expanded cannot expand, and a particle cannot expand
into an occupied node.  The **handover** is realised in its *sequential* form: the
particle contracts out of its tail, and the neighbouring particle expands into the
freed node in a later round.  This is the only form available under the sequential
scheduler of the classical model, in which at most one particle is active at a time
([Derakhshandeh2015Leader], §2). -/
noncomputable def moveFrom {ι : Type*} (c : ι → Amp) (p : Amp) (o : LocalOrientation)
    (a : AmpAction) : Amp := by
  classical
  exact
    match a with
    | .stay => p
    | .contractHead => { p with tail := none }
    | .contractTail =>
        match p.tail with
        | none => p
        | some t => { head := t, tail := none }
    | .expand d =>
        match p.tail with
        | some _ => p
        | none =>
            if ∃ k, (p.neighbour o d) ∈ (c k).occupied then p
            else { head := p.head, tail := some (p.neighbour o d) }
    | .handover d =>
        match p.tail with
        | none => p
        | some t =>
            if (∃ k, (t + dirVec (o.toGlobal d)) ∈ (c k).occupied ∧ (c k).tail = none) ∧
                (t + dirVec (o.toGlobal d)) ∉ p.occupied then
              { head := p.head, tail := none }
            else
              p

/-- The **amoebot system**: the Look–Compute–Move system of the amoebot model on the
triangular lattice.

* the entities are the **particles**;
* the position of a particle is its **shape**: **contracted** (one node) or
  **expanded** (two neighbouring nodes);
* the light is trivial: the particles of the amoebot model are **silent**
  ([DAngelo2020Silent]);
* the **view** is the state of the six neighbouring nodes, in the particle's own local
  orientation;
* the **actions** are **expansion**, **contraction** (into the head or into the tail),
  **handover** and staying put;
* the adversary chooses, in every round, the local orientation of every particle:
  this is the *orientation* axis, whose weakest value lets every particle label the
  six directions in its own order ([Derakhshandeh2014Amoebot], §2). -/
@[reducible] noncomputable def amoebaSystem (ι : Type*) : System ι where
  Pos := Amp
  Light := Unit
  Snap := AmpView
  Act := AmpAction
  Adv := ι → LocalOrientation
  look := fun adv c i => lookFrom (fun j => (c j).1) (c i).1 (adv i)
  move := fun adv c i a => moveFrom (fun j => (c j).1) (c i).1 (adv i) a

/-- The **Look** phase of the amoebot system. -/
noncomputable def amoebaLook {ι : Type*} (adv : ι → LocalOrientation) (c : ι → Amp)
    (i : ι) : AmpView :=
  lookFrom c (c i) (adv i)

/-- The **Move** phase of the amoebot system. -/
noncomputable def amoebaMove {ι : Type*} (adv : ι → LocalOrientation) (c : ι → Amp)
    (i : ι) (a : AmpAction) : Amp :=
  moveFrom c (c i) (adv i) a

/-! ## The work of the actions

The survey measures several families of programmable matter by the **work** the
particles do: "total expansions and contractions (work)"
(`data/problems/scattering-amoebots.json`, §measures).  The work is read off the
**actions** of the Look–Compute–Move engine, so it belongs here, in the layer that
knows the actions; the families name it `Moves`, `roundWork` and `roundMoves`.

An **expansion** or a **contraction** costs one move; a particle that stays put
costs nothing.  The **handover** is the contraction half of the handover of
[Derakhshandeh2015Leader], §2: the neighbour's expansion into the freed node is
that particle's own action, and is counted in its own round. -/

/-- The **work** of an action: an **expansion** or a **contraction** costs one
**move**; a particle that stays put costs nothing. -/
def actionWork : AmpAction → ℕ
  | .expand _ => 1
  | .contractHead => 1
  | .contractTail => 1
  | .handover _ => 1
  | .stay => 0

/-- The **action** that the entity `i` performs in round `t` of an execution of the
Look–Compute–Move engine: the action its *Compute* outputs, computed from the
configuration at the beginning of the round. -/
noncomputable def actionOf {ι : Type*} {sys : System ι} {S : Type*}
    {alg : Algorithm sys S} (e : Execution sys alg) (t : ℕ) (i : ι) : sys.Act :=
  (alg.compute (e.conf t i).2 (sys.look (e.adv t) (fun j => (e.conf t j).1) i)).2.2

/-- The number of **moves** the entity `i` makes in round `t` of an execution of the
amoebot system: nothing when it is not activated in that round, and the work of its
action otherwise.

An action that is not **enabled** -- an expansion into a node that another
particle occupies, say -- is still counted: the particle performed the action, and
the engine leaves it where it is ([Derakhshandeh2014Amoebot], §2: "if a movement
is not executable, the respective action is not enabled").  This is the usual
reading of the **work** of the amoebot model, where every step of the algorithm
costs one step. -/
noncomputable def roundMoves {ι : Type*} {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} (e : Execution (amoebaSystem ι) alg)
    (t : ℕ) (i : ι) : ℕ :=
  open Classical in
  if i ∈ e.sched t then
    actionWork (actionOf e t i)
  else 0

/-- The **work** done by the particles in round `t` of an execution of the amoebot
system: the number of expansions and contractions of the particles that act in
that round. -/
noncomputable def roundWork {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (e : Execution (amoebaSystem (Fin n)) alg) (t : ℕ) : ℕ :=
  open Classical in
  ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ e.sched t),
    actionWork (actionOf e t i)

/-- The **work** done by the particles in the first `T` rounds: the survey's
`moves` measure, "total expansions and contractions (work)". -/
noncomputable def Moves {n : ℕ} {S : Type*} (alg : Algorithm (amoebaSystem (Fin n)) S)
    (e : Execution (amoebaSystem (Fin n)) alg) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, roundWork alg e t

/-- The **work** done by the particles of `particles` in the first `T` rounds. -/
noncomputable def MovesOf {ι : Type*} [DecidableEq ι] {S : Type*}
    {alg : Algorithm (amoebaSystem ι) S} (e : Execution (amoebaSystem ι) alg)
    (particles : Finset ι) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, ∑ i ∈ particles, roundMoves e t i

/-! ## Exclusion -/

/-- **Exclusion**: no two particles occupy the same node.  The occupied sets of
distinct particles are pairwise disjoint. -/
def Exclusive {ι : Type*} (c : ι → Amp) : Prop :=
  ∀ i j, i ≠ j → Disjoint (c i).occupied (c j).occupied

/-- A particle that acts stays **well formed**: it occupies one node, or two
neighbouring nodes.  So the model never lets a particle occupy two nodes that are
not joined by an edge of the lattice. -/
theorem moveFrom_wellFormed {ι : Type*} (c : ι → Amp) (p : Amp) (o : LocalOrientation)
    (a : AmpAction) (hp : p.WellFormed) : (moveFrom c p o a).WellFormed := by
  cases a with
  | stay => exact hp
  | contractHead =>
    simp only [moveFrom, Amp.WellFormed]
  | contractTail =>
    simp only [moveFrom]
    split
    · exact hp
    · simp only [Amp.WellFormed]
  | handover d =>
    simp only [moveFrom]
    split
    · exact hp
    · split
      · simp only [Amp.WellFormed]
      · exact hp
  | expand d =>
    simp only [moveFrom]
    split
    · exact hp
    · split
      · exact hp
      · simp only [Amp.WellFormed]
        exact Amp.neighbour_adj p o d

/-- The dichotomy of a single action: a particle either keeps a subset of the nodes it
occupied (a contraction, a handover or a stay), or it expands into a node that no
particle occupies. -/
theorem moveFrom_occupied {ι : Type*} (c : ι → Amp) (p : Amp) (o : LocalOrientation)
    (a : AmpAction) :
    ((moveFrom c p o a).occupied ⊆ p.occupied) ∨
      (∃ x, (moveFrom c p o a).occupied = p.occupied ∪ {x} ∧ ∀ k, x ∉ (c k).occupied) := by
  classical
  cases p with
  | mk h t =>
      cases t with
      | none =>
          cases a with
          | stay => exact Or.inl (by simp [moveFrom])
          | contractHead => exact Or.inl (by simp [moveFrom])
          | contractTail => exact Or.inl (by simp [moveFrom])
          | handover d => exact Or.inl (by simp [moveFrom])
          | expand d =>
              simp only [moveFrom]
              split
              · exact Or.inl (by simp [Amp.occupied])
              · rename_i hne
                refine Or.inr ⟨({ head := h, tail := none } : Amp).neighbour o d, ?_, ?_⟩
                · simp [Amp.occupied]
                · intro k hk
                  exact hne ⟨k, hk⟩
      | some t =>
          cases a with
          | stay => exact Or.inl (by simp [moveFrom])
          | contractHead => exact Or.inl (by simp [moveFrom])
          | contractTail => exact Or.inl (by simp [moveFrom])
          | expand d => exact Or.inl (by simp [moveFrom])
          | handover d =>
              simp only [moveFrom]
              split
              · exact Or.inl (by simp [Amp.occupied])
              · exact Or.inl (by simp [Amp.occupied])

/-- In a round in which a single particle acts, the other particles do not move. -/
theorem step_single_inactive {ι : Type*} {S : Type*} (alg : Algorithm (amoebaSystem ι) S)
    {a : ι} (adv : ι → LocalOrientation) (c : Configuration (amoebaSystem ι) S) {i : ι}
    (hi : i ≠ a) : (step (amoebaSystem ι) alg {a} adv c i).1.1 = (c i).1.1 := by
  have h : i ∉ ({a} : Set ι) := by
    simp only [Set.mem_singleton_iff]
    exact hi
  have h2 : step (amoebaSystem ι) alg {a} adv c i = c i :=
    step_inactive (amoebaSystem ι) alg {a} adv c h
  exact congrArg (fun z => z.1.1) h2

/-- In a round in which a single particle acts, that particle ends the round in the
position that its **Move** returns, computed from the configuration at the beginning
of the round. -/
theorem step_single_active {ι : Type*} {S : Type*} (alg : Algorithm (amoebaSystem ι) S)
    {a : ι} (adv : ι → LocalOrientation) (c : Configuration (amoebaSystem ι) S) :
    (step (amoebaSystem ι) alg {a} adv c a).1.1 =
      amoebaMove adv (fun j => (c j).1.1) a
        ((alg.compute (c a).2 ((amoebaSystem ι).look adv (fun j => (c j).1) a)).2.2) := by
  have h := step_active_position (amoebaSystem ι) alg {a} adv c (i := a) (by simp)
  rw [h]
  rfl

/-- The dichotomy of the acting particle of a sequential round: it either keeps a
subset of the nodes it occupied, or it expands into a node that no particle occupies. -/
theorem step_single_active_occupied {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) {a : ι} (adv : ι → LocalOrientation)
    (c : Configuration (amoebaSystem ι) S) :
    ((step (amoebaSystem ι) alg {a} adv c a).1.1).occupied ⊆ (c a).1.1.occupied ∨
      (∃ x, ((step (amoebaSystem ι) alg {a} adv c a).1.1).occupied =
          (c a).1.1.occupied ∪ {x} ∧ ∀ k, x ∉ (c k).1.1.occupied) := by
  rw [step_single_active]
  exact moveFrom_occupied _ _ _ _

/-- **Exclusion is preserved by a round in which a single particle acts.**

This is the exclusion invariant of the amoebot model under the sequential scheduler:
a particle that expands does so into a node that is empty in the configuration at the
beginning of the round, and no other particle moves during the round, so the occupied
sets of distinct particles remain disjoint. -/
theorem step_preserves_exclusive {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) {a : ι} (adv : ι → LocalOrientation)
    (c : Configuration (amoebaSystem ι) S) (h : Exclusive (fun i => (c i).1.1)) :
    Exclusive (fun i => (step (amoebaSystem ι) alg {a} adv c i).1.1) := by
  intro i j hij
  change Disjoint ((step (amoebaSystem ι) alg {a} adv c i).1.1).occupied
    ((step (amoebaSystem ι) alg {a} adv c j).1.1).occupied
  rw [Finset.disjoint_left]
  intro x hx
  by_cases hia : i = a
  · -- the particle `i` is the one that acts; `j` does not move
    have hne : a ≠ j := fun e => hij (calc
      i = a := hia
      _ = j := e)
    have hja : j ≠ a := Ne.symm hne
    have hnewj : (step (amoebaSystem ι) alg {a} adv c j).1.1 = (c j).1.1 :=
      step_single_inactive alg adv c hja
    rw [hnewj]
    rw [hia] at hx
    rcases step_single_active_occupied (alg := alg) (a := a) adv c with hsub | ⟨y, hy, hyfree⟩
    · exact (h a j hne).notMem_of_mem_left_finset (hsub hx)
    · rw [hy] at hx
      rcases Finset.mem_union.mp hx with hx' | hxy
      · exact (h a j hne).notMem_of_mem_left_finset hx'
      · have hxy' : x = y := Finset.mem_singleton.mp hxy
        subst hxy'
        exact hyfree j
  · by_cases hja : j = a
    · -- the particle `j` is the one that acts; `i` does not move
      have hne : i ≠ a := fun e => hij (calc
        i = a := e
        _ = j := hja.symm)
      have hnewi : (step (amoebaSystem ι) alg {a} adv c i).1.1 = (c i).1.1 :=
        step_single_inactive alg adv c hne
      rw [hnewi] at hx
      by_contra hcon
      rw [hja] at hcon
      rcases step_single_active_occupied (alg := alg) (a := a) adv c with hsub | ⟨y, hy, hyfree⟩
      · exact absurd (hsub hcon) ((h i a hne).notMem_of_mem_left_finset hx)
      · rw [hy] at hcon
        rcases Finset.mem_union.mp hcon with hcon' | hxy
        · exact absurd hcon' ((h i a hne).notMem_of_mem_left_finset hx)
        · have hxy' : x = y := Finset.mem_singleton.mp hxy
          subst hxy'
          exact absurd hx (hyfree i)
    · -- neither particle moves
      have hnewi : (step (amoebaSystem ι) alg {a} adv c i).1.1 = (c i).1.1 :=
        step_single_inactive alg adv c hia
      have hnewj : (step (amoebaSystem ι) alg {a} adv c j).1.1 = (c j).1.1 :=
        step_single_inactive alg adv c hja
      rw [hnewi] at hx
      rw [hnewj]
      exact (h i j hij).notMem_of_mem_left_finset hx

/-- **Exclusion is an invariant of every sequential execution.**  In an execution whose
schedule is sequential -- exactly one particle acts in every round -- the nodes
occupied by distinct particles are disjoint at every time. -/
theorem Execution.exclusive_of_sequential {ι : Type*} {S : Type*}
    (alg : Algorithm (amoebaSystem ι) S) {e : Execution (amoebaSystem ι) alg}
    (hs : ExecUnder IsSequential e) (h0 : Exclusive (fun i => (e.conf 0 i).1.1)) :
    ∀ t, Exclusive (fun i => (e.conf t i).1.1) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨a, ha⟩ := hs.1 t
    rw [e.step_eq t, ha]
    exact step_preserves_exclusive alg (e.adv t) (e.conf t) ih

/-- Two particles that expand into the same node in the same round end up sharing
that node.  The exclusion invariant is therefore *not* preserved when several
particles act in a round, so the sequential scheduler is essential: the emptiness of
the target node is tested against the configuration at the beginning of the round,
and under a fully synchronous schedule two particles can be expanding into the same
empty node at the same time. -/
theorem step_collision {ι : Type*} {S : Type*} (alg : Algorithm (amoebaSystem ι) S)
    (adv : ι → LocalOrientation) (c : Configuration (amoebaSystem ι) S) (p q : ι) (x : Node)
    (hm₁ : (step (amoebaSystem ι) alg (Set.univ : Set ι) adv c p).1.1.tail = some x)
    (hm₂ : (step (amoebaSystem ι) alg (Set.univ : Set ι) adv c q).1.1.tail = some x) :
    ¬ Disjoint ((step (amoebaSystem ι) alg (Set.univ : Set ι) adv c p).1.1).occupied
      ((step (amoebaSystem ι) alg (Set.univ : Set ι) adv c q).1.1).occupied := by
  intro hd
  rw [Finset.disjoint_left] at hd
  have h1 : x ∈ ((step (amoebaSystem ι) alg (Set.univ : Set ι) adv c p).1.1).occupied :=
    Amp.mem_occupied_tail (step (amoebaSystem ι) alg (Set.univ : Set ι) adv c p).1.1 x hm₁
  have h2 : x ∈ ((step (amoebaSystem ι) alg (Set.univ : Set ι) adv c q).1.1).occupied :=
    Amp.mem_occupied_tail (step (amoebaSystem ι) alg (Set.univ : Set ι) adv c q).1.1 x hm₂
  exact absurd h2 (hd h1)

/-! ## The schedulers -/

/-- The particle that acts in round `t` of a sequential schedule. -/
noncomputable def sequentialActor {ι : Type*} (σ : RoundSchedule ι) (h : IsSequential σ)
    (t : ℕ) : ι :=
  Classical.choose (h.1 t)

/-- The **activation run** of a sequential round schedule: in round `t` the unique
active particle acts during the interval `[t, t+1]`.  This is the run of activations
of the amoebot model of [Derakhshandeh2015Leader], §2 ("only one particle can be
active at a time"), written on the time line of the engine's rounds. -/
noncomputable def sequentialRun {ι : Type*} (σ : RoundSchedule ι) (h : IsSequential σ) :
    Run ι :=
  fun t =>
    let a := sequentialActor σ h t
    ⟨a, (t : ℝ), ((t + 1 : ℕ) : ℝ), by exact_mod_cast Nat.le_succ t⟩

/-- A sequential round schedule gives a sequential run of activations: the activations
happen one after the other, in order, and every particle is activated infinitely often.
This is the round-based and the activation-based statement of the same scheduler,
the *sequential* value of the survey's *scheduler* axis. -/
theorem sequentialRun_sequential {ι : Type*} {σ : RoundSchedule ι} (h : IsSequential σ) :
    SequentialScheduler (sequentialRun σ h) := by
  refine ⟨?_, ?_⟩
  · intro t
    show ((t + 1 : ℕ) : ℝ) ≤ ((t + 1 : ℕ) : ℝ)
    exact le_rfl
  · intro p t
    obtain ⟨t', ht', hp⟩ := h.2 p t
    have hspec : σ t' = {sequentialActor σ h t'} := Classical.choose_spec (h.1 t')
    have hpa : p = sequentialActor σ h t' := by
      have hp' : p ∈ ({sequentialActor σ h t'} : Set ι) := by rw [← hspec]; exact hp
      exact hp'
    refine ⟨t', ht', ?_⟩
    show sequentialActor σ h t' = p
    exact hpa.symm

/-- The round schedule induced by a run of activations: in every round the particle
that acts is the only active one. -/
def scheduleOfRun {ι : Type*} (r : Run ι) : RoundSchedule ι :=
  fun t => {(r t).particle}

/-- A sequential run of activations gives a sequential round schedule. -/
theorem scheduleOfRun_isSequential {ι : Type*} {r : Run ι} (h : SequentialScheduler r) :
    IsSequential (scheduleOfRun r) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact ⟨(r t).particle, rfl⟩
  · intro p t
    obtain ⟨t', ht', hp⟩ := h.2 p t
    refine ⟨t', ht', ?_⟩
    simp [scheduleOfRun, hp]

/-- The *sequential* scheduler implies the *strong* one: the sequential scheduler of
[Derakhshandeh2015Leader], §2 is a strong scheduler in the sense of [DiLuna2020Shape]
(atomic activations under a fair adversary).  This is the inclusion between the two
levels of the survey's *scheduler* axis. -/
theorem sequential_is_strong {ι : Type*} {r : Run ι} (h : SequentialScheduler r) :
    StrongScheduler r := h.strong

/-- The *weak* scheduler is the weakest value of the axis: it places no constraint at
all on the activations, so the strong scheduler implies it. -/
theorem strong_is_weak {ι : Type*} {r : Run ι} (_h : StrongScheduler r) : WeakScheduler r :=
  trivial

/-- An atomic run of activations is in particular a weakly scheduled one. -/
theorem atomic_is_weak {ι : Type*} {r : Run ι} (_h : Atomic r) : WeakScheduler r :=
  trivial

/-- A sequential schedule is semi-synchronous: in every round a non-empty set of
particles acts, and every particle acts infinitely often. -/
theorem isSequential_isSSync {ι : Type*} {σ : RoundSchedule ι} (h : IsSequential σ) :
    IsSSync σ :=
  h.isSSync

/-! ## An example: two particles on the lattice

The example is the *walker*: a particle that expands into the neighbour in the local
direction `0` and contracts into its tail, so that it moves one node east per round.
Two such particles start far apart on the lattice and take turns acting, which is the
sequential scheduler of [Derakhshandeh2015Leader], §2. -/

/-- The algorithm of a particle that walks east: it expands into the neighbour in the
local direction `0` when that neighbour is empty, and contracts into its tail
otherwise, so that it moves one node east per round. -/
def eastWalker (ι : Type*) : Algorithm (amoebaSystem ι) Unit where
  init := ()
  initLight := ()
  compute := fun _ s => ((), (), if s 0 = .own then .contractTail else .expand 0)

/-- The orientation of the particles of the example: they all label the local
direction `0` as east, so they share a common direction. -/
def eastOrientations (ι : Type*) : ι → LocalOrientation := fun _ => ⟨0, false⟩

/-- The initial configuration of the example: one particle at `(0,0)` and one at
`(0,5)`. -/
def twoStart : Configuration (amoebaSystem (Fin 2)) Unit :=
  fun i => match i with
    | ⟨0, _⟩ => (((⟨(0, 0), none⟩ : Amp), ()), ())
    | ⟨1, _⟩ => (((⟨(0, 5), none⟩ : Amp), ()), ())

/-- The schedule of the example: the two particles take turns, one activation per
round. -/
def twoSched : RoundSchedule (Fin 2) := fun t => {⟨t % 2, by omega⟩}

/-- The configurations of the example. -/
noncomputable def twoConf : ℕ → Configuration (amoebaSystem (Fin 2)) Unit
  | 0 => twoStart
  | Nat.succ t =>
      step (amoebaSystem (Fin 2)) (eastWalker (Fin 2)) (twoSched t)
        (eastOrientations (Fin 2)) (twoConf t)

/-- The example: two particles that walk east on the triangular lattice, one of them
acting in every round. -/
noncomputable def twoExec : Execution (amoebaSystem (Fin 2)) (eastWalker (Fin 2)) where
  conf := twoConf
  sched := twoSched
  adv := fun _ => eastOrientations (Fin 2)
  step_eq := by
    intro t
    rw [Nat.add_one, twoConf.eq_2]

/-- The schedule of the example is sequential: exactly one particle acts in every
round, and every particle acts infinitely often. -/
theorem twoSched_isSequential : IsSequential twoSched := by
  refine ⟨?_, ?_⟩
  · intro t
    exact ⟨⟨t % 2, by omega⟩, rfl⟩
  · intro p t
    fin_cases p
    · by_cases h : (0 : ℕ) = t % 2
      · refine ⟨t, le_rfl, ?_⟩
        simp [twoSched, h]
      · refine ⟨t + 1, by omega, ?_⟩
        simp [twoSched]
        omega
    · by_cases h : (1 : ℕ) = t % 2
      · refine ⟨t, le_rfl, ?_⟩
        simp [twoSched, h]
      · refine ⟨t + 1, by omega, ?_⟩
        simp [twoSched]
        omega

/-- The example runs under the sequential scheduler. -/
theorem twoExec_isSequential : ExecUnder IsSequential twoExec := by
  exact twoSched_isSequential

/-- The initial configuration of the example is exclusive: the two particles occupy
different nodes. -/
theorem twoStart_exclusive : Exclusive (fun i => (twoStart i).1.1) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp [twoStart, Amp.occupied]
  · simp [twoStart, Amp.occupied]
  · exact (hij rfl).elim

/-- **The exclusion invariant holds in the example at every round.** -/
theorem twoExec_exclusive : ∀ t, Exclusive (fun i => (twoExec.conf t i).1.1) :=
  Execution.exclusive_of_sequential (eastWalker (Fin 2)) twoExec_isSequential
    twoStart_exclusive

/-! ## The sequential scheduler is essential

Under the fully synchronous schedule two particles may expand into the same empty
node in the same round, and then they share that node.  The example below has two
particles facing each other with the node `(1,0)` between them. -/

/-- Two particles facing each other: the first at `(0,0)`, the second at `(2,0)`,
with the node `(1,0)` between them empty. -/
def facingConf : Configuration (amoebaSystem (Fin 2)) Unit :=
  fun i => match i with
    | ⟨0, _⟩ => (((⟨(0, 0), none⟩ : Amp), ()), ())
    | ⟨1, _⟩ => (((⟨(2, 0), none⟩ : Amp), ()), ())

/-- The orientations of the two facing particles: the first labels the local direction
`0` as east, the second as west, so that both expand towards the node between them. -/
def facingAdv : Fin 2 → LocalOrientation :=
  fun i => match i with
    | ⟨0, _⟩ => ⟨0, false⟩
    | ⟨1, _⟩ => ⟨3, false⟩

/-- The algorithm of the two facing particles: both expand into the local direction
`0`, that is, into the node between them. -/
def expandAlg : Algorithm (amoebaSystem (Fin 2)) Unit where
  init := ()
  initLight := ()
  compute := fun _ _ => ((), (), .expand 0)

/-- An **expansion** into a node that no particle occupies succeeds: the particle
occupies its head and the new node, and the new node was empty. -/
theorem moveFrom_expand_free {ι : Type*} (c : ι → Amp) (p : Amp) (o : LocalOrientation)
    (d : ZMod 6) (x : Node) (hpt : p.tail = none) (hx : p.neighbour o d = x)
    (hfree : ∀ k, x ∉ (c k).occupied) :
    moveFrom c p o (.expand d) = ⟨p.head, some x⟩ := by
  unfold moveFrom
  simp only [hpt]
  split
  · rename_i h
    exfalso
    obtain ⟨k, hk⟩ := h
    rw [hx] at hk
    exact hfree k hk
  · rw [hx]

/-- The first facing particle expands into the node `(1,0)` between them, which is
empty. -/
theorem facing_expand_0 :
    moveFrom (fun j => (facingConf j).1.1) ((facingConf ⟨0, by decide⟩).1.1)
      (facingAdv ⟨0, by decide⟩) (.expand 0) = ⟨(0, 0), some (1, 0)⟩ := by
  refine moveFrom_expand_free _ _ _ _ _ rfl rfl ?_
  intro k hk
  fin_cases k <;> simp [facingConf, Amp.occupied] at hk

/-- The second facing particle expands into the node `(1,0)` between them, which is
empty. -/
theorem facing_expand_1 :
    moveFrom (fun j => (facingConf j).1.1) ((facingConf ⟨1, by decide⟩).1.1)
      (facingAdv ⟨1, by decide⟩) (.expand 0) = ⟨(2, 0), some (1, 0)⟩ := by
  refine moveFrom_expand_free _ _ _ _ _ rfl rfl ?_
  intro k hk
  fin_cases k <;> simp [facingConf, Amp.occupied] at hk

/-- Under the fully synchronous schedule the two facing particles expand into the
same node `(1,0)` in the same round, and the exclusion invariant fails: the
sequential scheduler is exactly what the exclusion invariant needs. -/
theorem facing_collision :
    ¬ Exclusive (fun i => (step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2))
        facingAdv facingConf i).1.1) := by
  intro hexc
  have h0 : (step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2)) facingAdv
      facingConf ⟨0, by decide⟩).1.1 = ⟨(0, 0), some (1, 0)⟩ := by
    simp only [step, Set.mem_univ, amoebaSystem, expandAlg, ite_eq_left trivial]
    rw [facing_expand_0]
  have h1 : (step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2)) facingAdv
      facingConf ⟨1, by decide⟩).1.1 = ⟨(2, 0), some (1, 0)⟩ := by
    simp only [step, Set.mem_univ, amoebaSystem, expandAlg, ite_eq_left trivial]
    rw [facing_expand_1]
  have hd : Disjoint ((step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2)) facingAdv
      facingConf ⟨0, by decide⟩).1.1).occupied
      ((step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2)) facingAdv
        facingConf ⟨1, by decide⟩).1.1).occupied :=
    hexc ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  rw [Finset.disjoint_left] at hd
  have hp : (1, 0) ∈ ((step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2)) facingAdv
      facingConf ⟨0, by decide⟩).1.1).occupied := by
    rw [h0]
    exact Amp.mem_occupied_tail ⟨(0, 0), some (1, 0)⟩ (1, 0) rfl
  have hq : (1, 0) ∈ ((step (amoebaSystem (Fin 2)) expandAlg (Set.univ : Set (Fin 2)) facingAdv
      facingConf ⟨1, by decide⟩).1.1).occupied := by
    rw [h1]
    exact Amp.mem_occupied_tail ⟨(2, 0), some (1, 0)⟩ (1, 0) rfl
  exact absurd hq (hd hp)

end MobilityMatters.Matter
