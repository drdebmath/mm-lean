module

public import MobilityMatters.Assemble.Matter.Core
public import MobilityMatters.Survey.HybridShapeFormation.Goal

@[expose] public section

/-!
# Hybrid programmable matter: one finite-state agent on passive tiles (hub task 146)

The engine of the family `hybrid-shape-formation`: a single **agent**, a deterministic finite
automaton, rearranges `n` passive **tiles** on a lattice.  One engine serves both variants of
the family: the lattice is a parameter (`Lattice`), with the triangular lattice `planar` (space
`2d`) and the face-centred cubic lattice `fcc` (space `3d`).  The step-1 contract of task 146
(posted 4 Dec 2026, approved by the coordinator on 6 Dec 2026, items E1–E9) is implemented
here; the restated rows of the family are the coordinator's step 2b.

## The model, and where each rule comes from

| rule | source | Lean |
|---|---|---|
| one agent, a deterministic finite automaton with `q` states, constant in `n` | [Gmyr2020Tile] §1.1; [Friemel2026Tile] §2 p. 3; [Hinnenthal2024Shape3D] §1.3 p. 4 | `Program` (`bits = Nat.clog 2 q`) |
| look: the agent's node and its `k` neighbours (tiled or not), whether it carries a tile | the same | `View`, `view` |
| the agent also sees which of these nodes are target nodes | [Friemel2026Tile] §2.1 p. 4 | `Parts.sensesTarget` (`View.tgtHere`, `View.tgtNbr`) |
| one round = move to an adjacent node (always `Legal`), lift the tile at its node (not carrying), place the carried tile at its node (untiled), or terminate | all three | `Action`, `Legal`, `Config.act`, `next` |
| an illegal action or a broken connectivity makes the run **invalid** (it is not skipped) | contract Q3, ruling of 6 Dec 2026 | `Valid` |
| connectivity: `T ∪ {p}` connected when carrying, `T` connected otherwise | [Gmyr2020Tile] §1.1 | `ConnRule.withCarried` |
| connectivity: `T` connected, or carrying and `T ∪ {p}` connected | [Friemel2026Tile] §2 p. 3; [Hinnenthal2024Shape3D] §1.3 p. 4 | `ConnRule.tilesOrCarried` |
| the agent stands on or next to a tile (not a legality condition of a move: part of the invariant `Ok`, checked on every configuration by `Valid`) | [Gmyr2020Tile] §1.1 | `Parts.nearTile`, `Ok` |
| the agent initially carries a tile | [Hinnenthal2024Shape3D] §1.3 p. 5 | `Parts.startsCarrying` |
| the agent starts on a tile of a connected start structure | all three | `World.p0_mem`, `World.initial_connected` |
| the goal is read on the tiled nodes `T` (the papers' `T^T`, `T^ℓ`) | all three | `tilesAt`, `Formed` |
| exact target ([Friemel2026Tile] §2.1 p. 4), target up to translation, or a class of shapes of the world's tile count (a line of `n` tiles, an icicle) | the sources | `Placement`, `totalTiles` |
| the agent terminates, carrying no tile (every tile placed) | [Gmyr2020Tile] §1.1; [Hinnenthal2024Shape3D] §1.4 p. 5 | `Parts.mustHalt`, `GoalAt` |

Three of the flags (`conn`, `nearTile`, `startsCarrying`) were added to the contract's `Parts` at
implementation, after reading the three sources' model sections (the `IsIcicle` note on task
146): the sources differ on these points, and each row must read its own source's model.  With
`startsCarrying` the agent carries one tile in addition to the `n` tiles of `World.initial`, so
the world has `totalTiles = n + 1` tiles ([Hinnenthal2024Shape3D] §1.3 p. 5: the icicle row's
class reads `n + 1`); otherwise `totalTiles = n`.  A class placement `Placement.inClass C` is read
as `C (totalTiles P w)` on the tiled nodes, so the line row reads `IsNSLine n`, and a run whose
agent terminates while carrying a tile never meets a terminating goal (`GoalAt`).

## Source predicates

| source | Lean | status |
|---|---|---|
| [Gmyr2020Tile] Thm 1: a tile whose removal keeps the structure connected | `SafelyRemovable` | definition |
| [Gmyr2020Tile] Thm 1: finding one without lifting a tile | `SafelyRemovableSearch`, `NoSafelyRemovableSearch` | STATED ONLY (definition, no proof) |
| [Hinnenthal2024Shape3D] §1.4 p. 5: icicle | `IsIcicle` (definition posted on task 146, 8 Dec 2026) | definition, `isIcicle_single` |

## Sanity (E9), all PROVED

| item | Lean |
|---|---|
| (a) one tile, the halting program (agent starting without a tile): the goal holds (exact and translate), time `0` (or `1` when the agent must terminate) | `haltProg_oneTile`, `haltProg_time` |
| (b) two tiles, target = start: the halting program solves it | `haltProg_twoTile` |
| (c) non-triviality: a start that does not meet the target is not solved by the halting program | `haltProg_not_solves`, `haltProg_solves_iff` |
| (d) lifting the middle tile of a line of three and walking away is invalid | `liftWalk_not_valid` |
| (e) the fcc directions keep the lattice nodes | `fcc_dir_mem` |
| (f) the triangular lattice embeds into the fcc lattice, adjacency preserved | `triToFCC_adj` |
| (Q3) `Valid` is not vacuous: a program that lifts, moves and places a tile is valid and forms an exact target | `moveProg_valid`, `moveProg_solves` |
| a terminating goal is never met by an agent that terminates carrying a tile | `GoalAt.carry_false` |
| the planar lattice is `Matter.lattice` | `planar_graph_eq`, `planar_conn_iff` |

[Gmyr2020Tile]: https://doi.org/10.1007/s11047-019-09774-2
[Hinnenthal2024Shape3D]: https://doi.org/10.4230/LIPIcs.SAND.2024.15
-/

namespace MobilityMatters.Assemble.Matter.Hybrid

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
open MobilityMatters.Survey.HybridShapeFormation (FCC FCCNodes Goal FormsShapeIn FormsExact)

/-! ## E2 The lattice -/

/-- A **lattice** for the tiles: an additive group of points, `k` unit directions (closed under
negation, none zero), and the set of the lattice's nodes, closed under the directions. -/
structure Lattice where
  /-- the points -/
  V : Type
  /-- the points form an additive group -/
  [grp : AddCommGroup V]
  /-- the number of directions (the degree of the lattice) -/
  k : ℕ
  /-- the unit directions -/
  dir : Fin k → V
  /-- no direction is zero -/
  dir_ne : ∀ i, dir i ≠ 0
  /-- the opposite of a direction is a direction -/
  dir_neg : ∀ i, ∃ j, dir j = -dir i
  /-- the nodes of the lattice -/
  nodes : Set V
  /-- a step along a direction stays on the lattice -/
  nodes_add : ∀ x i, x ∈ nodes → x + dir i ∈ nodes

attribute [instance] Lattice.grp

namespace Lattice

/-- The lattice as a graph: `x` and `y` are adjacent when `y = x + dir i`. -/
def graph (L : Lattice) : SimpleGraph L.V where
  Adj x y := ∃ i, y = x + L.dir i
  symm := ⟨fun x y => by
    rintro ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := L.dir_neg i
    exact ⟨j, by rw [hj]; abel⟩⟩
  loopless := ⟨fun x => by
    rintro ⟨i, hi⟩
    apply L.dir_ne i
    have h : x + L.dir i = x + 0 := by rw [← hi, add_zero]
    exact add_left_cancel h⟩

/-- A set of nodes is **connected** when it induces a connected subgraph of the lattice. -/
def Conn (L : Lattice) (S : Set L.V) : Prop := (L.graph.induce S).Connected

/-- A single node is connected. -/
theorem conn_singleton (L : Lattice) (x : L.V) : L.Conn {x} := by
  have hne : Nonempty ({x} : Set L.V) := ⟨⟨x, Set.mem_singleton_iff.mpr rfl⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  have huv : u = v := by
    have hu : u.1 = x := Set.mem_singleton_iff.mp u.2
    have hv : v.1 = x := Set.mem_singleton_iff.mp v.2
    exact Subtype.ext (hu.trans hv.symm)
  subst huv
  exact SimpleGraph.Reachable.refl u

/-- Adding a node adjacent to a node of a connected set keeps it connected. -/
theorem conn_insert (L : Lattice) {S : Set L.V} {x y : L.V} (hS : L.Conn S) (hy : y ∈ S)
    (hxy : L.graph.Adj x y) : L.Conn (insert x S) := by
  have hsub : S ⊆ insert x S := Set.subset_insert x S
  have key : ∀ u : (insert x S : Set L.V),
      (L.graph.induce (insert x S)).Reachable ⟨y, hsub hy⟩ u := by
    rintro ⟨u, hu⟩
    rcases hu with hu | hu
    · have hadj : L.graph.Adj u y := by rw [hu]; exact hxy
      exact (SimpleGraph.Adj.reachable (G := L.graph.induce (insert x S))
        (u := ⟨u, Set.mem_insert_iff.mpr (Or.inl hu)⟩) (v := ⟨y, hsub hy⟩) hadj).symm
    · exact (hS.preconnected ⟨y, hy⟩ ⟨u, hu⟩).map (L.graph.induceHomOfLE hsub).toHom
  have hne : Nonempty (insert x S : Set L.V) := ⟨⟨x, Set.mem_insert x S⟩⟩
  refine SimpleGraph.Connected.mk (preconnected := ?_) (nonempty := hne)
  intro u v
  exact (key u).symm.trans (key v)

/-- Two adjacent nodes are connected. -/
theorem conn_pair (L : Lattice) {x y : L.V} (h : L.graph.Adj x y) : L.Conn {x, y} :=
  L.conn_insert (L.conn_singleton y) rfl h

/-- A set with a node adjacent to none of its other nodes, and another node, is not
connected. -/
theorem not_conn_of_isolated (L : Lattice) {S : Set L.V} {x y : L.V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) (hiso : ∀ z ∈ S, ¬ L.graph.Adj x z) : ¬ L.Conn S := by
  intro hc
  obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have key : ∀ (u v : S), (L.graph.induce S).Walk u v → u ≠ v →
      ∃ z ∈ S, L.graph.Adj u.1 z := by
    intro u v p hne
    cases p with
    | nil => exact absurd rfl hne
    | @cons a b c h _ => exact ⟨b.1, b.2, h⟩
  obtain ⟨z, hz, hadj⟩ := key ⟨x, hx⟩ ⟨y, hy⟩ p (fun h => hxy (congrArg Subtype.val h))
  exact hiso z hz hadj

end Lattice

/-- The six directions of the triangular lattice, counter-clockwise from East (the values of
`Matter.dirVec`). -/
def planarDir : Fin 6 → Matter.Node
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 1) | 3 => (-1, 0) | 4 => (0, -1) | 5 => (1, -1)

/-- **The triangular lattice** (space `2d`): the nodes `Matter.Node`, six directions. -/
abbrev planar : Lattice where
  V := Matter.Node
  k := 6
  dir := planarDir
  dir_ne := by decide
  dir_neg := by decide
  nodes := Set.univ
  nodes_add := fun _ _ _ => Set.mem_univ _

/-- The twelve directions of the face-centred cubic lattice: the permutations of
`(±1, ±1, 0)`. -/
def fccDir : Fin 12 → FCC
  | 0 => (1, 1, 0) | 1 => (1, -1, 0) | 2 => (-1, 1, 0) | 3 => (-1, -1, 0)
  | 4 => (1, 0, 1) | 5 => (1, 0, -1) | 6 => (-1, 0, 1) | 7 => (-1, 0, -1)
  | 8 => (0, 1, 1) | 9 => (0, 1, -1) | 10 => (0, -1, 1) | 11 => (0, -1, -1)

/-- Every fcc direction has an even coordinate sum. -/
theorem fccDir_even (i : Fin 12) : Even ((fccDir i).1 + (fccDir i).2.1 + (fccDir i).2.2) := by
  fin_cases i <;> decide

/-- **(E9 e)** A step along an fcc direction keeps the nodes of the fcc lattice
(`FCCNodes`, even coordinate sum). -/
theorem fcc_dir_mem (x : FCC) (i : Fin 12) (hx : x ∈ FCCNodes) : x + fccDir i ∈ FCCNodes := by
  have hx' : Even (x.1 + x.2.1 + x.2.2) := hx
  have h := hx'.add (fccDir_even i)
  show Even ((x + fccDir i).1 + (x + fccDir i).2.1 + (x + fccDir i).2.2)
  simp only [Prod.fst_add, Prod.snd_add]
  convert h using 1
  ring

/-- **The face-centred cubic lattice** (space `3d`): the points of even coordinate sum,
twelve directions ([Hinnenthal2024Shape3D] §1.3). -/
abbrev fcc : Lattice where
  V := FCC
  k := 12
  dir := fccDir
  dir_ne := by decide
  dir_neg := by decide
  nodes := FCCNodes
  nodes_add := fcc_dir_mem

/-- `planarDir` is `Matter.dirVec`. -/
theorem planarDir_dirVec : ∀ i : Fin 6, ∃ d : ZMod 6, planarDir i = Matter.dirVec d := by
  decide

/-- `Matter.dirVec` is `planarDir`. -/
theorem dirVec_planarDir : ∀ d : ZMod 6, ∃ i : Fin 6, Matter.dirVec d = planarDir i := by
  decide

/-- The graph of `planar` is the triangular lattice of the library, `Matter.lattice`. -/
theorem planar_graph_eq : planar.graph = Matter.lattice := by
  ext x y
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨d, hd⟩ := planarDir_dirVec i
    exact ⟨d, by rw [← hd]⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨i, hi⟩ := dirVec_planarDir d
    exact ⟨i, by rw [hi]⟩

/-- Connectivity in `planar` is `Matter.ConnectedShape`. -/
theorem planar_conn_iff (S : Set Matter.Node) : planar.Conn S ↔ Matter.ConnectedShape S := by
  unfold Lattice.Conn Matter.ConnectedShape Matter.induced
  rw [planar_graph_eq]

/-- The fcc image of each planar direction is an fcc direction. -/
theorem triToFCC_planarDir : ∀ i : Fin 6, ∃ j : Fin 12,
    fccDir j = Problems.triToFCC (planarDir i) := by
  decide

/-- **(E9 f)** The embedding `Problems.triToFCC` of the triangular lattice into the fcc lattice
preserves adjacency. -/
theorem triToFCC_adj {x y : Matter.Node} (h : planar.graph.Adj x y) :
    fcc.graph.Adj (Problems.triToFCC x) (Problems.triToFCC y) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, hj⟩ := triToFCC_planarDir i
  refine ⟨j, ?_⟩
  show Problems.triToFCC (x + planarDir i) = Problems.triToFCC x + fccDir j
  rw [hj]
  exact Survey.HybridShapeFormation.triToFCC_add x (planarDir i)

/-! ## E3 Configurations, E4 views and programs -/

/-- A **configuration**: the tiled nodes, the agent's node, whether it carries a tile, its
state, and whether it has terminated. -/
structure Config (L : Lattice) (Q : Type) where
  /-- the tiled nodes `T` -/
  tiles : Set L.V
  /-- the agent's node `p` -/
  pos : L.V
  /-- the agent carries a tile -/
  carry : Bool
  /-- the agent's state -/
  state : Q
  /-- the agent has terminated -/
  halted : Bool

/-- The **structure** (the survey's term): the tiles, the carried tile counted at the agent's
node. -/
def Config.shape {L : Lattice} {Q : Type} (c : Config L Q) : Set L.V :=
  c.tiles ∪ (if c.carry then {c.pos} else ∅)

/-- The **actions** of a round. -/
inductive Action (k : ℕ) where
  /-- move to the adjacent node in direction `i` -/
  | move (i : Fin k)
  /-- lift the tile at the agent's node -/
  | lift
  /-- place the carried tile at the agent's node -/
  | place
  /-- terminate -/
  | halt

/-- The **view** of the agent: its node and the `k` adjacent nodes (tiled or not), whether it
carries a tile, and -- when the variant lets it sense the target -- which of these nodes are
target nodes. -/
structure View (k : ℕ) where
  /-- the agent's node is tiled -/
  here : Bool
  /-- the adjacent node in direction `i` is tiled -/
  nbr : Fin k → Bool
  /-- the agent carries a tile -/
  carry : Bool
  /-- the agent's node is a target node (`none` when the agent does not sense the target) -/
  tgtHere : Option Bool
  /-- the adjacent target nodes (`none` when the agent does not sense the target) -/
  tgtNbr : Option (Fin k → Bool)

/-- A **program**: a deterministic finite automaton with `q` states, the same for every `n`. -/
structure Program (L : Lattice) where
  /-- the number of states -/
  q : ℕ
  /-- the initial state -/
  init : Fin q
  /-- the transition: from a state and a view, an action and the next state -/
  step : Fin q → View L.k → Action L.k × Fin q

/-! ## E6 Worlds, E7 the parts of a variant -/

/-- A **world**: a connected start structure of `n` tiles on the lattice, a target of `n`
nodes, and the agent's start node, a tiled node. -/
structure World (L : Lattice) where
  /-- the number of tiles -/
  n : ℕ
  /-- the initial tiled nodes -/
  initial : Set L.V
  /-- the target nodes -/
  target : Set L.V
  /-- the agent's start node -/
  p0 : L.V
  /-- the agent starts on a tile -/
  p0_mem : p0 ∈ initial
  /-- the start is finite -/
  initial_finite : initial.Finite
  /-- the target is finite -/
  target_finite : target.Finite
  /-- `n` tiles -/
  initial_card : initial.ncard = n
  /-- `n` target nodes -/
  target_card : target.ncard = n
  /-- the start is connected -/
  initial_connected : L.Conn initial
  /-- the tiles are on the lattice -/
  initial_nodes : initial ⊆ L.nodes
  /-- the target is on the lattice -/
  target_nodes : target ⊆ L.nodes

/-- How the formed structure must match the target. -/
inductive Placement (V : Type) where
  /-- exactly the target nodes ([Friemel2026Tile] §2.1) -/
  | exact
  /-- a translate of the target -/
  | translate
  /-- some shape of a class, given the world's total number of tiles (a line of `n` tiles, an
  icicle); the target is not read -/
  | inClass (C : ℕ → Set V → Prop)

/-- The structure `S` meets the target `F` under a placement, in a world of `N` tiles in all. -/
def Placement.Meets {V : Type} [Add V] : Placement V → ℕ → Set V → Set V → Prop
  | .exact, _, S, F => S = F
  | .translate, _, S, F => ∃ v, S = (· + v) '' F
  | .inClass C, N, S, _ => C N S

/-- The **connectivity rule** of the source. -/
inductive ConnRule where
  /-- [Gmyr2020Tile] §1.1: `T` connected, or `T ∪ {p}` when the agent carries a tile -/
  | withCarried
  /-- [Friemel2026Tile] §2, [Hinnenthal2024Shape3D] §1.3: `T` connected, or the agent carries
  a tile and `T ∪ {p}` is connected -/
  | tilesOrCarried

/-- The connectivity rule, read on a configuration. -/
def ConnRule.holds (r : ConnRule) (L : Lattice) {Q : Type} (c : Config L Q) : Prop :=
  match r with
  | .withCarried => L.Conn c.shape
  | .tilesOrCarried => L.Conn c.tiles ∨ (c.carry = true ∧ L.Conn (insert c.pos c.tiles))

/-- The **parts** of a variant: the lattice and the source's reading of the model and goal. -/
structure Parts where
  /-- the lattice -/
  L : Lattice
  /-- the agent sees which nodes are target nodes -/
  sensesTarget : Bool
  /-- how the tiles must match the target -/
  placement : Placement L.V
  /-- the agent must terminate -/
  mustHalt : Bool
  /-- the agent starts carrying a tile -/
  startsCarrying : Bool
  /-- the connectivity rule -/
  conn : ConnRule
  /-- the agent must stay on or next to a tile -/
  nearTile : Bool

/-! ## E5 Rounds and runs -/

variable {L : Lattice} {Q : Type}

/-- The **legal** actions in a configuration: a lift needs a tile at the agent's node and no
carried tile, a place needs a carried tile and an untiled node. -/
def Legal (c : Config L Q) : Action L.k → Prop
  | .move _ => True
  | .lift => c.pos ∈ c.tiles ∧ c.carry = false
  | .place => c.carry = true ∧ c.pos ∉ c.tiles
  | .halt => True

/-- The effect of an action. -/
def Config.act (c : Config L Q) : Action L.k → Config L Q
  | .move i => { c with pos := c.pos + L.dir i }
  | .lift => { c with tiles := c.tiles \ {c.pos}, carry := true }
  | .place => { c with tiles := insert c.pos c.tiles, carry := false }
  | .halt => { c with halted := true }

/-- The model's invariant on every configuration: the source's connectivity rule, and (when
the source asks it) the agent on or next to a tile. -/
def Ok (P : Parts) (c : Config P.L Q) : Prop :=
  P.conn.holds P.L c ∧
    (P.nearTile = true → c.carry = true ∨ c.pos ∈ c.tiles ∨ ∃ i, c.pos + P.L.dir i ∈ c.tiles)

/-- What the agent sees. -/
noncomputable def view (P : Parts) (w : World P.L) (c : Config P.L Q) : View P.L.k := by
  classical
  exact
    { here := decide (c.pos ∈ c.tiles)
      nbr := fun i => decide (c.pos + P.L.dir i ∈ c.tiles)
      carry := c.carry
      tgtHere := if P.sensesTarget then some (decide (c.pos ∈ w.target)) else none
      tgtNbr := if P.sensesTarget then
          some (fun i => decide (c.pos + P.L.dir i ∈ w.target)) else none }

/-- One **round**: a terminated agent does nothing; otherwise it looks, computes and acts. -/
noncomputable def next (P : Parts) (alg : Program P.L) (w : World P.L)
    (c : Config P.L (Fin alg.q)) : Config P.L (Fin alg.q) :=
  if c.halted then c else
    let r := alg.step c.state (view P w c)
    { c.act r.1 with state := r.2 }

/-- The start configuration. -/
def start (P : Parts) (alg : Program P.L) (w : World P.L) : Config P.L (Fin alg.q) where
  tiles := w.initial
  pos := w.p0
  carry := P.startsCarrying
  state := alg.init
  halted := false

/-- The **run** of a program in a world. -/
noncomputable def run (P : Parts) (alg : Program P.L) (w : World P.L) :
    ℕ → Config P.L (Fin alg.q)
  | 0 => start P alg w
  | t + 1 => next P alg w (run P alg w t)

/-- The action the agent chooses in round `t`. -/
noncomputable def action (P : Parts) (alg : Program P.L) (w : World P.L) (t : ℕ) :
    Action P.L.k :=
  (alg.step (run P alg w t).state (view P w (run P alg w t))).1

/-- The run is **valid**: every action of a running agent is legal and every configuration
satisfies the model's invariant.  An illegal action or a disconnection is not skipped: it makes
the run invalid (contract Q3). -/
def Valid (P : Parts) (alg : Program P.L) (w : World P.L) : Prop :=
  ∀ t, ((run P alg w t).halted = false → Legal (run P alg w t) (action P alg w t)) ∧
    Ok P (run P alg w t)

/-! ## E7 The goal, the time and the model -/

/-- The **total number of tiles** of a world: the `n` tiles of `World.initial`, plus the tile the
agent carries at the start when `startsCarrying` ([Hinnenthal2024Shape3D] §1.3 p. 5). -/
def totalTiles (P : Parts) (w : World P.L) : ℕ := w.n + if P.startsCarrying then 1 else 0

/-- The tiled nodes at each round. -/
noncomputable def tilesAt (P : Parts) (alg : Program P.L) (w : World P.L) : ℕ → Set P.L.V :=
  fun t => (run P alg w t).tiles

/-- At round `T` the structure `S` meets the target `F` (in a world of `N` tiles), and it stays
frozen from then on. -/
def Formed (P : Parts) (N : ℕ) (S : ℕ → Set P.L.V) (F : Set P.L.V) (T : ℕ) : Prop :=
  P.placement.Meets N (S T) F ∧ ∀ t ≥ T, S t = S T

/-- The goal is met at round `T`: the tiles are formed and frozen, and, when the source asks
it, the agent has terminated without carrying a tile (contract E7: every tile is placed). -/
def GoalAt (P : Parts) (alg : Program P.L) (w : World P.L) (T : ℕ) : Prop :=
  Formed P (totalTiles P w) (tilesAt P alg w) w.target T ∧
    (P.mustHalt = true → (run P alg w T).halted = true ∧ (run P alg w T).carry = false)

/-- When the source asks for termination, an agent that meets the goal carries no tile: a run
that terminates carrying a tile (leaving `n - 1` tiles placed) does not meet the goal. -/
theorem GoalAt.carry_false {P : Parts} {alg : Program P.L} {w : World P.L} {T : ℕ}
    (hg : GoalAt P alg w T) (h : P.mustHalt = true) : (run P alg w T).carry = false :=
  (hg.2 h).2

/-- **The goal**: a valid run that meets the goal at some round. -/
def goalOf (P : Parts) (alg : Program P.L) (w : World P.L) : Prop :=
  Valid P alg w ∧ ∃ T, GoalAt P alg w T

/-- A valid run meets the goal within `m` rounds. -/
def TimeBound (P : Parts) (alg : Program P.L) (w : World P.L) (m : ℕ) : Prop :=
  Valid P alg w ∧ ∃ T ≤ m, GoalAt P alg w T

/-- **The time**: the first round at which the goal is met, `0` if none. -/
noncomputable def time (P : Parts) (alg : Program P.L) (w : World P.L) : ℕ := by
  classical
  exact if h : ∃ T, GoalAt P alg w T then Nat.find h else 0

/-- The goal of the family, with its measure (rounds). -/
def hybridGoal : MatterGoal where
  family := .hybridShapeFormation
  measure := .rounds

/-- **The assembler of the family `hybrid-shape-formation`**: worlds on the lattice of the
parts, programs of finite automata, the goal `goalOf`, the time in rounds; one agent, whose
memory is the logarithm of its number of states (constant in `n`). -/
noncomputable def assembleT (axes : MatterAxes) (goal : MatterGoal) (P : Parts) : Model :=
  { assumptions := axesToAssumptions axes goal
    World := World P.L
    Algo := Program P.L
    goal := goalOf P
    Solves := goalOf P
    team := fun w => w.n
    size := fun w => w.n
    edges := fun _ => 0
    degree := fun _ => P.L.k
    agents := fun _ => 1
    colours := fun _ => 0
    bits := fun alg _ => Nat.clog 2 alg.q
    time := time P
    timeBounded := fun alg w => ∃ m, TimeBound P alg w m
    teamAt := fun _ w => w.n }

@[simp] theorem assembleT_assumptions (axes : MatterAxes) (goal : MatterGoal) (P : Parts) :
    (assembleT axes goal P).assumptions = axesToAssumptions axes goal := rfl

/-- The goal under the exact placement is `FormsExact` of the survey's goal file. -/
theorem exists_formed_exact (P : Parts) (h : P.placement = .exact) (N : ℕ) (S : ℕ → Set P.L.V)
    (F : Set P.L.V) : (∃ T, Formed P N S F T) ↔ FormsExact S F := by
  simp only [Formed, h, Placement.Meets, FormsExact]

/-- The goal under the translate placement is `Goal` of the survey's goal file. -/
theorem exists_formed_translate (P : Parts) (h : P.placement = .translate) (N : ℕ)
    (S : ℕ → Set P.L.V) (F : Set P.L.V) : (∃ T, Formed P N S F T) ↔ Goal S F := by
  simp only [Formed, h, Placement.Meets, Goal]

/-- The goal under a class placement is `FormsShapeIn` of the survey's goal file, for the class
at the world's tile count `N`. -/
theorem exists_formed_inClass (P : Parts) (C : ℕ → Set P.L.V → Prop)
    (h : P.placement = .inClass C) (N : ℕ) (S : ℕ → Set P.L.V) (F : Set P.L.V) :
    (∃ T, Formed P N S F T) ↔ FormsShapeIn S (C N) := by
  simp only [Formed, h, Placement.Meets, FormsShapeIn]

/-! ## E8 Source predicates -/

/-- A tile is **safely removable** when the rest of the structure stays connected
([Gmyr2020Tile] Theorem 1). -/
def SafelyRemovable (L : Lattice) (F : Set L.V) (x : L.V) : Prop :=
  x ∈ F ∧ L.Conn (F \ {x})

/-- The agent **finds a safely removable tile**: a valid run in which it terminates on a
safely removable tile, never having lifted a tile ([Gmyr2020Tile] Theorem 1). -/
def SafelyRemovableSearch (P : Parts) (alg : Program P.L) (w : World P.L) : Prop :=
  Valid P alg w ∧ ∃ T, (run P alg w T).halted = true ∧
    SafelyRemovable P.L (run P alg w T).tiles (run P alg w T).pos ∧
    ∀ t ≤ T, (run P alg w t).carry = false ∧ (run P alg w t).tiles = w.initial

/-- **[Gmyr2020Tile] Theorem 1, the statement (STATED ONLY)**: no program finds a safely
removable tile in every world. -/
def NoSafelyRemovableSearch (P : Parts) : Prop :=
  ∀ alg : Program P.L, ∃ w : World P.L, ¬ SafelyRemovableSearch P alg w

/-- The fcc direction **n** (north): `triToFCC (Matter.dirVec 0)`. -/
def fccN : FCC := (1, 0, -1)

/-- The fcc direction **se** (south-east): `triToFCC (Matter.dirVec 2)`. -/
def fccSE : FCC := (-1, 1, 0)

/-- The fcc direction **une** (up north-east); its opposite is **dsw**. -/
def fccUNE : FCC := (1, 1, 0)

/-- The tiles of a (partially filled) **parallelogram** of [Hinnenthal2024Shape3D] §1.4:
columns `c_0, …, c_m` along `n`, their southernmost tiles `v + i • se`; the columns `1..m` have
`h` tiles, column `c_0` has `h0 ≤ h`. -/
def parallelogram (v : FCC) (m h h0 : ℕ) : Set FCC :=
  {u | ∃ i j : ℕ, u = v + (i : ℤ) • fccSE + (j : ℤ) • fccN ∧
    ((i = 0 ∧ j < h0) ∨ (1 ≤ i ∧ i ≤ m ∧ j < h))}

/-- **An icicle** ([Hinnenthal2024Shape3D] §1.4, p. 5): "a connected set of towers whose
uppermost tiles are contained within the same (partially filled) parallelogram"; a tower is a
maximal consecutive array of tiles in direction une/dsw.  Read: `F` is connected, a
parallelogram lies in `F`, no tile of it has a tile at `une`, and from every tile of `F` the
tiles at `une` lead up to the parallelogram.  (The compass of §1.3 has an arbitrary rotation and
chirality: one frame is fixed here.) -/
def IsIcicle (F : Set FCC) : Prop :=
  fcc.Conn F ∧ ∃ (v : FCC) (m h h0 : ℕ), 0 < h0 ∧ h0 ≤ h ∧
    parallelogram v m h h0 ⊆ F ∧ (∀ u ∈ parallelogram v m h h0, u + fccUNE ∉ F) ∧
    ∀ x ∈ F, ∃ k : ℕ, x + (k : ℤ) • fccUNE ∈ parallelogram v m h h0 ∧
      ∀ j ≤ k, x + (j : ℤ) • fccUNE ∈ F

/-- The parallelogram of one tile. -/
theorem parallelogram_single (v : FCC) : parallelogram v 0 1 1 = {v} := by
  ext u
  simp only [parallelogram, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, j, rfl, (⟨rfl, hj⟩ | ⟨h1, h2, -⟩)⟩
    · have : j = 0 := by omega
      subst this
      simp
    · omega
  · rintro rfl
    exact ⟨0, 0, by simp, Or.inl ⟨rfl, by omega⟩⟩

/-- **An icicle exists**: one tile is an icicle. -/
theorem isIcicle_single (v : FCC) : IsIcicle {v} := by
  refine ⟨fcc.conn_singleton v, v, 0, 1, 1, by omega, le_rfl, ?_, ?_, ?_⟩
  · rw [parallelogram_single]
  · intro u hu
    rw [parallelogram_single, Set.mem_singleton_iff] at hu
    subst hu
    rw [Set.mem_singleton_iff]
    intro h
    have : fccUNE = 0 := by
      have h' : u + fccUNE = u + 0 := by rw [h, add_zero]
      exact add_left_cancel h'
    simp [fccUNE, Prod.ext_iff] at this
  · intro x hx
    refine ⟨0, ?_, ?_⟩
    · rw [parallelogram_single]; simpa using hx
    · intro j hj
      have : j = 0 := by omega
      subst this
      simpa using hx

/-! ## E9 Sanity -/

/-- The program that terminates at once. -/
def haltProg (L : Lattice) : Program L where
  q := 1
  init := 0
  step := fun _ _ => (.halt, 0)

/-- A configuration whose tiles are the start and whose agent is on its start node satisfies
the model's invariant. -/
theorem ok_initial (P : Parts) (w : World P.L) (c : Config P.L Q) (ht : c.tiles = w.initial)
    (hp : c.pos = w.p0) : Ok P c := by
  have hmem : c.pos ∈ c.tiles := by rw [ht, hp]; exact w.p0_mem
  have hshape : c.shape = c.tiles := by
    unfold Config.shape
    split
    · rw [Set.union_singleton, Set.insert_eq_of_mem hmem]
    · rw [Set.union_empty]
  refine ⟨?_, fun _ => Or.inr (Or.inl hmem)⟩
  have : ∀ r : ConnRule, r.holds P.L c := by
    intro r
    cases r with
    | withCarried =>
      show P.L.Conn c.shape
      rw [hshape, ht]; exact w.initial_connected
    | tilesOrCarried =>
      left
      show P.L.Conn c.tiles
      rw [ht]; exact w.initial_connected
  exact this _

/-- The run of the halting program: the start, then the start terminated. -/
theorem run_haltProg (P : Parts) (w : World P.L) (t : ℕ) :
    run P (haltProg P.L) w (t + 1) = { start P (haltProg P.L) w with halted := true } := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show next P (haltProg P.L) w (run P (haltProg P.L) w (t + 1)) = _
    rw [ih]
    rfl

/-- Under the halting program the tiles never move. -/
theorem tilesAt_haltProg (P : Parts) (w : World P.L) (t : ℕ) :
    tilesAt P (haltProg P.L) w t = w.initial := by
  cases t with
  | zero => rfl
  | succ t => show (run P (haltProg P.L) w (t + 1)).tiles = _; rw [run_haltProg]; rfl

/-- The halting program's run is valid. -/
theorem haltProg_valid (P : Parts) (w : World P.L) : Valid P (haltProg P.L) w := by
  intro t
  refine ⟨fun _ => ?_, ?_⟩
  · show Legal _ Action.halt
    trivial
  · cases t with
    | zero => exact ok_initial P w _ rfl rfl
    | succ t => rw [run_haltProg]; exact ok_initial P w _ rfl rfl

/-- The goal of the halting program at round `1`, for an agent that starts without a tile (one
that starts carrying would terminate carrying it). -/
theorem haltProg_goalAt_one (P : Parts) (hc : P.startsCarrying = false) (w : World P.L)
    (hm : P.placement.Meets (totalTiles P w) w.initial w.target) :
    GoalAt P (haltProg P.L) w 1 := by
  refine ⟨⟨?_, fun t _ => ?_⟩, fun _ => ?_⟩
  · rw [tilesAt_haltProg]; exact hm
  · rw [tilesAt_haltProg, tilesAt_haltProg]
  · rw [run_haltProg]; exact ⟨rfl, hc⟩

/-- **(E9 c)** The halting program solves a world exactly when the start already meets the
target (the agent starting without a tile). -/
theorem haltProg_solves_iff (P : Parts) (hc : P.startsCarrying = false) (w : World P.L) :
    goalOf P (haltProg P.L) w ↔ P.placement.Meets (totalTiles P w) w.initial w.target := by
  constructor
  · rintro ⟨-, T, ⟨hT, -⟩, -⟩
    rw [tilesAt_haltProg] at hT
    exact hT
  · intro hm
    exact ⟨haltProg_valid P w, 1, haltProg_goalAt_one P hc w hm⟩

/-- **(E9 c) Non-triviality**: a world whose start does not meet the target (for the translate
placement: is not a translate of it) is not solved by the halting program. -/
theorem haltProg_not_solves (P : Parts) (w : World P.L)
    (h : ¬ P.placement.Meets (totalTiles P w) w.initial w.target) :
    ¬ goalOf P (haltProg P.L) w := by
  rintro ⟨-, T, ⟨hT, -⟩, -⟩
  rw [tilesAt_haltProg] at hT
  exact h hT

/-- **(E9 a)** The time of the halting program on a world it solves: `0`, or `1` when the agent
must terminate (the agent starting without a tile). -/
theorem haltProg_time (P : Parts) (hc : P.startsCarrying = false) (w : World P.L)
    (hm : P.placement.Meets (totalTiles P w) w.initial w.target) :
    time P (haltProg P.L) w = if P.mustHalt = true then 1 else 0 := by
  have h1 := haltProg_goalAt_one P hc w hm
  have h0 : GoalAt P (haltProg P.L) w 0 ↔ P.mustHalt = false := by
    constructor
    · rintro ⟨-, hh⟩
      cases hmh : P.mustHalt
      · rfl
      · exact absurd (hh hmh).1 (by simp [run, start])
    · intro hmh
      refine ⟨⟨?_, fun t _ => ?_⟩, fun h => ?_⟩
      · rw [tilesAt_haltProg]; exact hm
      · rw [tilesAt_haltProg, tilesAt_haltProg]
      · rw [hmh] at h; exact absurd h (by simp)
  classical
  unfold time
  split
  swap
  · rename_i hn; exact absurd ⟨1, h1⟩ hn
  cases hmh : P.mustHalt
  · simp only [Bool.false_eq_true, ite_false]
    rw [Nat.find_eq_zero]
    exact h0.mpr hmh
  · simp only [ite_true]
    rw [Nat.find_eq_iff]
    refine ⟨h1, fun k hk => ?_⟩
    have : k = 0 := by omega
    subst this
    intro hg
    have := h0.mp hg
    rw [hmh] at this
    exact absurd this (by simp)

/-- The world of **one tile** at a node `x` of the lattice, the target that tile. -/
def oneTile (L : Lattice) (x : L.V) (hx : x ∈ L.nodes) : World L where
  n := 1
  initial := {x}
  target := {x}
  p0 := x
  p0_mem := rfl
  initial_finite := Set.finite_singleton x
  target_finite := Set.finite_singleton x
  initial_card := Set.ncard_singleton x
  target_card := Set.ncard_singleton x
  initial_connected := L.conn_singleton x
  initial_nodes := Set.singleton_subset_iff.mpr hx
  target_nodes := Set.singleton_subset_iff.mpr hx

/-- A start that is the target meets it, under the exact and the translate placements. -/
theorem meets_self (P : Parts) (N : ℕ) (S : Set P.L.V)
    (h : P.placement = .exact ∨ P.placement = .translate) : P.placement.Meets N S S := by
  rcases h with h | h
  · rw [h]; rfl
  · rw [h]; exact ⟨0, by simp⟩

/-- **(E9 a)** One tile: the halting program meets the goal (exact or translate placement, the
agent starting without a tile). -/
theorem haltProg_oneTile (P : Parts) (hc : P.startsCarrying = false) (x : P.L.V)
    (hx : x ∈ P.L.nodes) (h : P.placement = .exact ∨ P.placement = .translate) :
    goalOf P (haltProg P.L) (oneTile P.L x hx) :=
  (haltProg_solves_iff P hc _).mpr (meets_self P _ _ h)

/-- The world of **two adjacent tiles** `x`, `x + dir i`, the target the same two nodes. -/
def twoTile (L : Lattice) (x : L.V) (i : Fin L.k) (hx : x ∈ L.nodes) : World L where
  n := 2
  initial := {x, x + L.dir i}
  target := {x, x + L.dir i}
  p0 := x
  p0_mem := Set.mem_insert _ _
  initial_finite := Set.toFinite _
  target_finite := Set.toFinite _
  initial_card := Set.ncard_pair (fun h => L.dir_ne i (by
    have h' : x + 0 = x + L.dir i := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm))
  target_card := Set.ncard_pair (fun h => L.dir_ne i (by
    have h' : x + 0 = x + L.dir i := by rw [add_zero]; exact h
    exact (add_left_cancel h').symm))
  initial_connected := L.conn_pair ⟨i, rfl⟩
  initial_nodes := Set.insert_subset_iff.mpr
    ⟨hx, Set.singleton_subset_iff.mpr (L.nodes_add x i hx)⟩
  target_nodes := Set.insert_subset_iff.mpr
    ⟨hx, Set.singleton_subset_iff.mpr (L.nodes_add x i hx)⟩

/-- **(E9 b)** Two tiles, target = start: the halting program solves it (the agent starting
without a tile). -/
theorem haltProg_twoTile (P : Parts) (hc : P.startsCarrying = false) (x : P.L.V)
    (i : Fin P.L.k) (hx : x ∈ P.L.nodes) (h : P.placement = .exact ∨ P.placement = .translate) :
    goalOf P (haltProg P.L) (twoTile P.L x i hx) :=
  (haltProg_solves_iff P hc _).mpr (meets_self P _ _ h)

/-! ### (E9 d) Connectivity bites -/

/-- The line of three tiles `(-1, 0), (0, 0), (1, 0)`. -/
def line3 : Set Matter.Node := {(-1, 0), (0, 0), (1, 0)}

/-- The line of three has three nodes. -/
theorem line3_ncard : line3.ncard = 3 := by
  unfold line3
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- The world of the line of three tiles, the agent on the middle one. -/
def line3World : World planar where
  n := 3
  initial := line3
  target := line3
  p0 := (0, 0)
  p0_mem := by simp [line3]
  initial_finite := by unfold line3; exact Set.toFinite _
  target_finite := by unfold line3; exact Set.toFinite _
  initial_card := line3_ncard
  target_card := line3_ncard
  initial_connected :=
    planar.conn_insert (planar.conn_pair ⟨0, by decide⟩) (Set.mem_insert _ _) ⟨0, by decide⟩
  initial_nodes := fun _ _ => Set.mem_univ _
  target_nodes := fun _ _ => Set.mem_univ _

/-- The program that lifts the tile at its node, then walks north-east forever. -/
def liftWalk : Program planar where
  q := 2
  init := 0
  step := fun s _ => if s.val = 0 then (.lift, 1) else (.move 1, 1)

/-- A set of the nodes `(-1, 0)`, `(1, 0)`, `(0, 1)` holding the first two is not connected:
`(-1, 0)` is adjacent to none of them. -/
theorem not_conn_three (S : Set Matter.Node) (h1 : ((-1, 0) : Matter.Node) ∈ S)
    (h2 : ((1, 0) : Matter.Node) ∈ S)
    (hS : ∀ z ∈ S, z = ((-1, 0) : Matter.Node) ∨ z = (1, 0) ∨ z = (0, 1)) :
    ¬ planar.Conn S := by
  refine planar.not_conn_of_isolated h1 h2 (by decide) fun z hz hadj => ?_
  obtain ⟨i, hi⟩ := hadj
  rcases hS z hz with rfl | rfl | rfl <;> revert i <;> decide

/-- **(E9 d)** Lifting the middle tile of a line of three and walking away breaks the
connectivity: the run is not valid, under either connectivity rule. -/
theorem liftWalk_not_valid (s : Bool) (pl : Placement Matter.Node) (mh : Bool) (cr : ConnRule)
    (nt : Bool) :
    ¬ Valid ⟨planar, s, pl, mh, false, cr, nt⟩ liftWalk line3World := by
  intro hv
  have h := (hv 2).2.1
  have hmem : ∀ z, z ∈ line3 \ {((0, 0) : Matter.Node)} →
      z = ((-1, 0) : Matter.Node) ∨ z = (1, 0) ∨ z = (0, 1) := by
    rintro z ⟨hz, hz0⟩
    simp only [line3, Set.mem_insert_iff, Set.mem_singleton_iff] at hz hz0
    rcases hz with rfl | rfl | rfl
    · left; rfl
    · exact absurd rfl hz0
    · right; left; rfl
  have hm1 : ((-1, 0) : Matter.Node) ∈ line3 \ {((0, 0) : Matter.Node)} := by
    simp [line3]
  have hm2 : ((1, 0) : Matter.Node) ∈ line3 \ {((0, 0) : Matter.Node)} := by
    simp [line3]
  have hpos : ((0, 0) : Matter.Node) + planarDir 1 = (0, 1) := by decide
  cases cr with
  | withCarried =>
    change planar.Conn ((line3 \ {(0, 0)}) ∪ {((0, 0) : Matter.Node) + planarDir 1}) at h
    rw [hpos] at h
    refine not_conn_three _ (Or.inl hm1) (Or.inl hm2) (fun z hz => ?_) h
    rcases hz with hz | hz
    · exact hmem z hz
    · right; right; exact hz
  | tilesOrCarried =>
    change planar.Conn (line3 \ {(0, 0)}) ∨
      (true = true ∧ planar.Conn (insert (((0, 0) : Matter.Node) + planarDir 1)
        (line3 \ {(0, 0)}))) at h
    rw [hpos] at h
    rcases h with h | ⟨-, h⟩
    · exact not_conn_three _ hm1 hm2 (fun z hz => hmem z hz) h
    · refine not_conn_three _ (Or.inr hm1) (Or.inr hm2) (fun z hz => ?_) h
      rcases hz with hz | hz
      · right; right; exact hz
      · exact hmem z hz

/-! ### (Q3) `Valid` is not vacuous for a moving program -/

/-- The start `{(0, 0), (1, 0)}`, the target `{(0, 0), (0, 1)}`, the agent at `(1, 0)`. -/
def pairWorld : World planar where
  n := 2
  initial := {(0, 0), (1, 0)}
  target := {(0, 0), (0, 1)}
  p0 := (1, 0)
  p0_mem := by simp
  initial_finite := Set.toFinite _
  target_finite := Set.toFinite _
  initial_card := Set.ncard_pair (by decide)
  target_card := Set.ncard_pair (by decide)
  initial_connected := planar.conn_pair ⟨0, by decide⟩
  initial_nodes := fun _ _ => Set.mem_univ _
  target_nodes := fun _ _ => Set.mem_univ _

/-- The program that lifts the tile at its node, moves north-west, places the tile and
terminates. -/
def moveProg : Program planar where
  q := 4
  init := 0
  step := fun s _ => match s.val with
    | 0 => (.lift, 1)
    | 1 => (.move 2, 2)
    | 2 => (.place, 3)
    | _ => (.halt, 3)

/-- The configurations of the run of `moveProg` on `pairWorld`. -/
def moveCfg (sc : Bool) : ℕ → Config planar (Fin 4)
  | 0 => ⟨{(0, 0), (1, 0)}, (1, 0), sc, 0, false⟩
  | 1 => ⟨{(0, 0), (1, 0)} \ {(1, 0)}, (1, 0), true, 1, false⟩
  | 2 => ⟨{(0, 0), (1, 0)} \ {(1, 0)}, (1, 0) + planarDir 2, true, 2, false⟩
  | 3 => ⟨insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)}), (1, 0) + planarDir 2,
      false, 3, false⟩
  | _ => ⟨insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)}), (1, 0) + planarDir 2,
      false, 3, true⟩

/-- The parts of a planar variant with the agent starting without a tile. -/
abbrev planarParts (s : Bool) (pl : Placement Matter.Node) (mh : Bool) (cr : ConnRule)
    (nt : Bool) : Parts :=
  ⟨planar, s, pl, mh, false, cr, nt⟩

/-- The run of `moveProg` on `pairWorld`, for any flags `s pl mh cr nt` of `planarParts` (the agent starting without a tile), is at every round `t` the explicit configuration `moveCfg false t`. -/
theorem run_moveProg (s : Bool) (pl : Placement Matter.Node) (mh : Bool) (cr : ConnRule)
    (nt : Bool) (t : ℕ) :
    run (planarParts s pl mh cr nt) moveProg pairWorld t = moveCfg false t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show next (planarParts s pl mh cr nt) moveProg pairWorld
      (run (planarParts s pl mh cr nt) moveProg pairWorld t) = _
    rw [ih]
    match t with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | t + 4 => rfl

/-- Removing the node `(1, 0)` from the start `{(0, 0), (1, 0)}` leaves exactly `{(0, 0)}`. -/
theorem pair_diff : ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node) = {(0, 0)} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h | h, hz⟩
    · exact h
    · exact absurd h hz
  · rintro rfl
    exact ⟨Or.inl rfl, by decide⟩

/-- Moving from `(1, 0)` along the planar direction `2` (north-west) reaches the node `(0, 1)`. -/
theorem pair_moved : ((1, 0) : Matter.Node) + planarDir 2 = (0, 1) := by decide

/-- **(Q3 sanity)** The program that lifts, moves and places a tile has a valid run, under
either connectivity rule, with or without the near-tile rule. -/
theorem moveProg_valid (s : Bool) (pl : Placement Matter.Node) (mh : Bool) (cr : ConnRule)
    (nt : Bool) : Valid (planarParts s pl mh cr nt) moveProg pairWorld := by
  have hc00 : planar.Conn ({(0, 0)} : Set Matter.Node) := planar.conn_singleton _
  have hc01 : planar.Conn ({(0, 1), (0, 0)} : Set Matter.Node) :=
    planar.conn_pair ⟨4, by decide⟩
  intro t
  have hact : action (planarParts s pl mh cr nt) moveProg pairWorld t =
      (moveProg.step (moveCfg false t).state
        (view (planarParts s pl mh cr nt) pairWorld (moveCfg false t))).1 := by
    unfold action; rw [run_moveProg]; rfl
  rw [hact, run_moveProg]
  match t with
  | 0 =>
    refine ⟨fun _ => ⟨by simp [moveCfg], rfl⟩, ?_⟩
    exact ok_initial _ pairWorld _ rfl rfl
  | 1 =>
    refine ⟨fun _ => trivial, ?_, fun _ => Or.inl rfl⟩
    cases cr with
    | withCarried =>
      show planar.Conn (({(0, 0), (1, 0)} \ {(1, 0)}) ∪ {((1, 0) : Matter.Node)})
      rw [pair_diff, Set.union_singleton]
      exact planar.conn_pair ⟨3, by decide⟩
    | tilesOrCarried =>
      left
      show planar.Conn ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)
      rw [pair_diff]; exact hc00
  | 2 =>
    refine ⟨fun _ => ⟨rfl, ?_⟩, ?_, fun _ => Or.inl rfl⟩
    · show ((1, 0) : Matter.Node) + planarDir 2 ∉ ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)
      rw [pair_diff, pair_moved]; decide
    cases cr with
    | withCarried =>
      show planar.Conn (({(0, 0), (1, 0)} \ {(1, 0)}) ∪ {((1, 0) : Matter.Node) + planarDir 2})
      rw [pair_diff, pair_moved, Set.union_singleton]
      exact hc01
    | tilesOrCarried =>
      left
      show planar.Conn ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)
      rw [pair_diff]; exact hc00
  | 3 =>
    have hmem : ((1, 0) : Matter.Node) + planarDir 2 ∈
        insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node) :=
      Set.mem_insert _ _
    refine ⟨fun _ => trivial, ?_, fun _ => Or.inr (Or.inl hmem)⟩
    have hconn : planar.Conn
        (insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)) := by
      rw [pair_diff, pair_moved]; exact hc01
    cases cr with
    | withCarried =>
      show planar.Conn ((insert ((1, 0) + planarDir 2)
        ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)) ∪ ∅)
      rw [Set.union_empty]; exact hconn
    | tilesOrCarried => exact Or.inl hconn
  | t + 4 =>
    have hmem : ((1, 0) : Matter.Node) + planarDir 2 ∈
        insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node) :=
      Set.mem_insert _ _
    refine ⟨fun h => absurd h (by simp [moveCfg]), ?_, fun _ => Or.inr (Or.inl hmem)⟩
    have hconn : planar.Conn
        (insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)) := by
      rw [pair_diff, pair_moved]; exact hc01
    cases cr with
    | withCarried =>
      show planar.Conn ((insert ((1, 0) + planarDir 2)
        ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node)) ∪ ∅)
      rw [Set.union_empty]; exact hconn
    | tilesOrCarried => exact Or.inl hconn

/-- **(Q3 sanity)** The moving program forms the exact target `{(0, 0), (0, 1)}` and
terminates: `goalOf` holds under the exact placement, whatever the other flags. -/
theorem moveProg_solves (s : Bool) (mh : Bool) (cr : ConnRule) (nt : Bool) :
    goalOf (planarParts s .exact mh cr nt) moveProg pairWorld := by
  have hfinal : ∀ t, tilesAt (planarParts s .exact mh cr nt) moveProg pairWorld (t + 4) =
      {(0, 0), (0, 1)} := by
    intro t
    show (run (planarParts s .exact mh cr nt) moveProg pairWorld (t + 4)).tiles = _
    rw [run_moveProg]
    show insert ((1, 0) + planarDir 2) ({(0, 0), (1, 0)} \ {(1, 0)} : Set Matter.Node) = _
    rw [pair_diff, pair_moved, Set.pair_comm]
  refine ⟨moveProg_valid s .exact mh cr nt, 4, ⟨?_, fun t ht => ?_⟩, fun _ => ?_⟩
  · exact hfinal 0
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
    rw [hfinal k, hfinal 0]
  · rw [run_moveProg]; exact ⟨rfl, rfl⟩

end MobilityMatters.Assemble.Matter.Hybrid
