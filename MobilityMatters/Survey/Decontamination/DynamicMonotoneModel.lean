module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.Claims.Decontamination.DynamicMonotone
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Decontamination.Goal
public import Mathlib.Data.Nat.Size
public import Mathlib.Combinatorics.SimpleGraph.Basic

@[expose] public section

/-!
# Decontamination of dynamic graphs, monotone strategies: the model

Hub task #6907; the Step-1 contract was approved by the coordinator on 24 Dec 2026.  This file
holds the hand-written leaf model of the variant `decontamination/dynamic-monotone`, general
lemmas about its runs, and its witnesses.  The lower bounds are in `DynamicMonotoneWheel.lean`, the
strategy on `K_{p,p}` in `DynamicMonotoneBiclique.lean`.

Source: [Bar2026Monotone], model p. 4, Definition 5 p. 5, Theorem 1 p. 6-7, Theorem 2 p. 7-8,
Corollary 1 p. 8.

| source | Lean name | status |
|---|---|---|
| the model, p. 4 | `model_dynamic_monotone` | DEFINED |
| the survey's assumptions of the variant | `model_dynamic_monotone_assumptions` | PROVED |
| the runs obey the contamination rules of `Goal.lean` | `dmDyn_rules` | PROVED |
| Definition 5, p. 5, without a connectivity condition | `DMSource` | DEFINED |
| the family's goal `DynAllGoal` and Definition 5 agree in this model | `dmSolves_iff_source` | PROVED |
| the finite edge reappearance model (FTEA), p. 4 | `FTEA` | DEFINED |
| a run that leaves no node before all its edges are crossed is monotone (ours) | `dmSolves_of_careful` | PROVED |
| sanity: an admitted instance, the two-node path with two agents | `pathWorld` | DEFINED |
| sanity: an algorithm that solves it | `crossOnce_solves` | PROVED |
| sanity: an algorithm that fails on it | `idleAlgo_fails` | PROVED |

## The model

* **Worlds** (`DMWorld`): a finite footprint graph with port numbers, a team of `k ≥ 1` agents with
  distinct identifiers, all on one node, and one connected subgraph of the footprint for each round
  (1-interval connectivity, p. 4).  An edge may stay missing for ever; `FTEA` is a predicate.
* **Algorithms** (`DMAlgo`): deterministic, one program for all agents, states in `ℕ`.  The program
  is not told `n`, `m` or the degree; the theorems choose the algorithm after `n` and `k`, so it may
  depend on them.
* **View** (`DMView`): the degree of the node in the footprint, the entry port, which incident edges
  are present, which present ones are contaminated, and the identifiers and states of the agents on
  the node (face-to-face communication, p. 4).
* **Round**: synchronous look, compute, move.  A move succeeds only through a port whose edge is
  present in the round.  The contamination changes by the rules of `Goal.lean`.
* **Measures**: `team` and `teamAt` count the agents of the instance, `size` its nodes, `edges` the
  footprint edges, `degree` the largest footprint degree, `diameter` that of the footprint; `time` is
  the first round at which all nodes and all recurrent edges are clean and `timeBounded` says that
  there is one; `bits` is the length of the largest state up to that round.  `colours` is `0`: the
  agents have no lights.  `agents` is `0` because the field sees the algorithm only; **no row of this
  variant reads it**, they read `teamAt`.

## Deviations

* **D1**: the adversary chooses the port numbers.  The source says "port-labeled" and its agents know
  nothing about the graph.  Whether Theorem 2 holds on a wheel whose port numbers the algorithm knows
  is OPEN here.
* **D2**: states are natural numbers, so memory is unbounded, but it is counted in `bits`.
* **D3**: the goal is read at a round; no termination is asked, as in Definition 5.
* **D4**: at the start the contaminated set holds every pair of distinct nodes.  A pair that is not
  an edge is never present, so it is never read.
* The entry port is our addition to the view; it only helps the agents.
* The connectivity clause of `DynAllGoal` is not in Definition 5.  `dm_cleanConnected` proves that
  every monotone run in this model has it.
-/

namespace MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Decontamination
open MobilityMatters.Specs (recontaminate)

/-- What an agent reads at its node in one round. -/
structure DMView where
  /-- degree of the node in the footprint -/
  deg : ℕ
  /-- port it entered by, `none` before its first move -/
  entry : Option ℕ
  /-- is the edge behind port `p` present in this round? -/
  present : ℕ → Bool
  /-- is that edge present and contaminated? -/
  dirty : ℕ → Bool
  /-- identifiers and states of the agents on the node, itself included -/
  here : Finset (ℕ × ℕ)

/-- A deterministic algorithm; states in `ℕ`. -/
structure DMAlgo where
  /-- the first state, from the agent's own identifier -/
  init : ℕ → ℕ
  /-- the new state and the port to leave by, from the identifier, the state and the view -/
  step : ℕ → ℕ → DMView → ℕ × Option ℕ

/-- A dynamic graph with its team. -/
structure DMWorld where
  /-- the footprint, its port numbers, the team, the start nodes and the identifiers -/
  inst : GraphAgentInstance
  /-- distinct identifiers -/
  labels_inj : Function.Injective inst.labels
  /-- co-located start -/
  rooted : ∀ i j, inst.start i = inst.start j
  /-- the graph of every round -/
  round : ℕ → SimpleGraph (Fin inst.n)
  /-- it is a subgraph of the footprint -/
  round_le : ∀ t, round t ≤ inst.H
  /-- 1-interval connectivity -/
  connected : Graphs.OneIntervalConnected round

/-- State of the run: node, entry port and memory of every agent, and the contamination. -/
structure DMConf (k n : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → Fin n
  /-- the port through which every agent entered its node -/
  entry : Fin k → Option ℕ
  /-- the memory of every agent -/
  mem : Fin k → ℕ
  /-- the contaminated nodes -/
  nodes : Set (Fin n)
  /-- the contaminated edges -/
  edges : Set (Sym2 (Fin n))

/-- The neighbour of `v` behind port `p`, if `v` has that port. -/
def dmNbr (w : DMWorld) (v : Fin w.inst.n) (p : ℕ) : Option (Fin w.inst.n × ℕ) :=
  if h : p < w.inst.G.degree v then
    let q : Fin w.inst.D := ⟨p, lt_of_lt_of_le h (w.inst.G.degree_le v)⟩
    some (w.inst.G.nbr v q, (w.inst.G.rev v q).val)
  else none

open Classical in
/-- The view of agent `i` in round `t`. -/
noncomputable def dmView (w : DMWorld) (t : ℕ) (c : DMConf w.inst.team w.inst.n) (i : Fin w.inst.team) : DMView where
  deg := w.inst.G.degree (c.pos i)
  entry := c.entry i
  present p := decide (∃ u q, dmNbr w (c.pos i) p = some (u, q) ∧ (w.round t).Adj (c.pos i) u)
  dirty p := decide (∃ u q, dmNbr w (c.pos i) p = some (u, q) ∧ (w.round t).Adj (c.pos i) u ∧
    s(c.pos i, u) ∈ c.edges)
  here := (Finset.univ.filter fun j => c.pos j = c.pos i).image fun j => (w.inst.labels j, c.mem j)

open Classical in
/-- A move goes through a port whose edge is present; otherwise the agent stays. -/
noncomputable def dmMove (w : DMWorld) (t : ℕ) (v : Fin w.inst.n) (e : Option ℕ) (o : Option ℕ) :
    Fin w.inst.n × Option ℕ :=
  match o.bind (dmNbr w v) with
  | some (u, q) => if (w.round t).Adj v u then (u, some q) else (v, e)
  | none => (v, e)

/-- One round on the graph `G`: the agents go to `m`, with the new states `s`; the contamination
changes by the rules of `Goal.lean`. -/
def dmApply {k n : ℕ} (G : SimpleGraph (Fin n)) (c : DMConf k n) (m : Fin k → Fin n × Option ℕ)
    (s : Fin k → ℕ) : DMConf k n :=
  let left : Set (Sym2 (Fin n)) := c.edges \ {e | ∃ i, G.Adj (c.pos i) (m i).1 ∧
    e = s(c.pos i, (m i).1)}
  let nodes := recontaminate G (c.nodes ∪ presentEnds G left) (Set.range fun i => (m i).1)
  ⟨fun i => (m i).1, fun i => (m i).2, s, nodes,
    left ∪ {e | e ∈ G.edgeSet ∧ ∃ v ∈ e, v ∈ nodes}⟩

/-- What agent `i` decides in round `t` at the configuration `c`: new state and port. -/
noncomputable def dmDecide (a : DMAlgo) (w : DMWorld) (t : ℕ) (c : DMConf w.inst.team w.inst.n)
    (i : Fin w.inst.team) : ℕ × Option ℕ :=
  a.step (w.inst.labels i) (c.mem i) (dmView w t c i)

/-- The run: look, compute, move, all agents at once. -/
noncomputable def dmRun (a : DMAlgo) (w : DMWorld) : ℕ → DMConf w.inst.team w.inst.n
  | 0 => ⟨w.inst.start, fun _ => none, fun i => a.init (w.inst.labels i),
      (Set.range w.inst.start)ᶜ, {e | ¬ e.IsDiag}⟩
  | t + 1 => dmApply (w.round t) (dmRun a w t)
      (fun i => dmMove w t ((dmRun a w t).pos i) ((dmRun a w t).entry i)
        (dmDecide a w t (dmRun a w t) i).2)
      (fun i => (dmDecide a w t (dmRun a w t) i).1)

/-- The run read by the goals of `Goal.lean`. -/
noncomputable def dmDyn (a : DMAlgo) (w : DMWorld) : DynRun (Fin w.inst.n) w.inst.team :=
  fun t => ⟨(dmRun a w t).pos, (dmRun a w t).nodes, (dmRun a w t).edges⟩

/-- the run obeys the rules by construction -/
theorem dmDyn_rules (a : DMAlgo) (w : DMWorld) :
    DynInitiallyContaminated (dmDyn a w) ∧ DynRecontamination w.round (dmDyn a w) :=
  ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩

/-- Definition 5 of the source, with no connectivity condition. -/
def DMSource (a : DMAlgo) (w : DMWorld) : Prop :=
  DynMonotone (dmDyn a w) ∧ ∃ T, (dmDyn a w T).contaminated = ∅ ∧
    ∀ e, Recurrent w.round e → e ∉ (dmDyn a w T).contaminatedEdges

/-- The goal of the model: `DynAllGoal` of the family. -/
def DMSolves (a : DMAlgo) (w : DMWorld) : Prop := DynAllGoal w.round (dmDyn a w)

theorem dmSolves_source {a : DMAlgo} {w : DMWorld} (h : DMSolves a w) : DMSource a w :=
  ⟨h.2.2.1, h.2.2.2.2⟩

/-- FTEA: some `T` bounds every absence of every footprint edge. -/
def FTEA (w : DMWorld) : Prop :=
  ∃ T, ∀ e ∈ w.inst.H.edgeSet, ∀ t, ∃ s, t ≤ s ∧ s ≤ t + T ∧ e ∈ (w.round s).edgeSet

/-- The axes of the variant. -/
def dmAxes : GraphAgentAxes where
  dynamics := .oneInterval
  direction := .undirected
  count := .any
  ids := .unique
  algorithm := .deterministic
  faults := .none
  communication := .local
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .rooted
  orientation := .unoriented
  knowledge := .unknown
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .countable
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The assumptions the survey writes down for the variant. -/
def dmAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionOf "direction" (Direction.id axes.direction) (Direction.id .directed) ++
    assumptionOf "dynamics" (dynamicsId axes.dynamics) (dynamicsId .temporal) ++
    assumptionAlways "knowledge" (Knowledge.id axes.knowledge) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async)

/-- All nodes and all recurrent edges are clean at round `T`. -/
def DMDoneAt (a : DMAlgo) (w : DMWorld) (T : ℕ) : Prop :=
  (dmDyn a w T).contaminated = ∅ ∧ ∀ e, Recurrent w.round e → e ∉ (dmDyn a w T).contaminatedEdges

open Classical in
/-- The first round at which everything is clean (`0` if there is none, see `timeBounded`). -/
noncomputable def dmTime (a : DMAlgo) (w : DMWorld) : ℕ :=
  if h : ∃ T, DMDoneAt a w T then Nat.find h else 0

/-- The length of the largest state up to that round. -/
noncomputable def dmBits (a : DMAlgo) (w : DMWorld) : ℕ :=
  Finset.univ.sup fun i : Fin w.inst.team =>
    (Finset.range (dmTime a w + 1)).sup fun s => Nat.size ((dmRun a w s).mem i)

/-- **The model of the variant `dynamic-monotone`.**  `agents` is `0`: the field cannot see the
instance, and no row of this variant reads it; the rows read `teamAt`, the team of the run.
`colours` is `0`: the agents have no lights, and the states they show are counted in `bits`. -/
noncomputable def model_dynamic_monotone : Model where
  assumptions := dmAssumptions dmAxes
  World := DMWorld
  Algo := DMAlgo
  goal a w := DMSolves a w
  Solves a w := DMSolves a w
  team w := w.inst.team
  size w := w.inst.n
  edges w := instanceEdges w.inst
  degree w := Finset.univ.sup w.inst.G.degree
  agents _ := 0
  teamAt _ w := w.inst.team
  colours _ := 0
  bits := dmBits
  time := dmTime
  timeBounded a w := ∃ T, DMDoneAt a w T
  diameter w := graphDiameter w.inst.H

theorem model_dynamic_monotone_assumptions : model_dynamic_monotone.assumptions = Claims.decontamination.assumptions_dynamic_monotone := by decide

/-! ### Runs: what one round does -/

section Run

variable {a : DMAlgo} {w : DMWorld}

theorem dmMove_spec (w : DMWorld) (t : ℕ) (v : Fin w.inst.n) (e o : Option ℕ) :
    (dmMove w t v e o).1 = v ∨ (w.round t).Adj v (dmMove w t v e o).1 := by
  unfold dmMove
  split
  · split
    · right; assumption
    · left; rfl
  · left; rfl

/-- A move through a present port. -/
theorem dmMove_go {t p q : ℕ} {v u : Fin w.inst.n} {e : Option ℕ}
    (h : dmNbr w v p = some (u, q)) (hu : (w.round t).Adj v u) :
    dmMove w t v e (some p) = (u, some q) := by
  unfold dmMove
  rw [Option.bind_some, h]
  exact ite_eq_left hu

/-- An absent port leads nowhere. -/
theorem dmMove_absent {t p q : ℕ} {v u : Fin w.inst.n} {e : Option ℕ}
    (h : dmNbr w v p = some (u, q)) (hu : ¬ (w.round t).Adj v u) :
    dmMove w t v e (some p) = (v, e) := by
  unfold dmMove
  rw [Option.bind_some, h]
  exact ite_eq_right hu

/-- Neither does a number that is not a port. -/
theorem dmMove_noPort {t p : ℕ} {v : Fin w.inst.n} {e : Option ℕ} (h : dmNbr w v p = none) :
    dmMove w t v e (some p) = (v, e) := by
  unfold dmMove
  rw [Option.bind_some, h]

/-- An agent that does not move keeps its entry port. -/
theorem dmMove_stay {t : ℕ} {v : Fin w.inst.n} {e o : Option ℕ} (h : (dmMove w t v e o).1 = v) :
    dmMove w t v e o = (v, e) := by
  cases o with
  | none => rfl
  | some p =>
    rcases hb : dmNbr w v p with _ | ⟨u, q⟩
    · exact dmMove_noPort hb
    · by_cases hu : (w.round t).Adj v u
      · rw [dmMove_go hb hu] at h; exact absurd h hu.ne'
      · exact dmMove_absent hb hu

theorem dmMove_none (t : ℕ) (v : Fin w.inst.n) (e : Option ℕ) :
    dmMove w t v e none = (v, e) := rfl

theorem dmRun_pos_succ (t : ℕ) (i : Fin w.inst.team) :
    (dmRun a w (t + 1)).pos i = (dmMove w t ((dmRun a w t).pos i) ((dmRun a w t).entry i)
      (dmDecide a w t (dmRun a w t) i).2).1 := rfl

theorem dmRun_entry_succ (t : ℕ) (i : Fin w.inst.team) :
    (dmRun a w (t + 1)).entry i = (dmMove w t ((dmRun a w t).pos i) ((dmRun a w t).entry i)
      (dmDecide a w t (dmRun a w t) i).2).2 := rfl

theorem dmRun_mem_succ (t : ℕ) (i : Fin w.inst.team) :
    (dmRun a w (t + 1)).mem i =
      (dmDecide a w t (dmRun a w t) i).1 := rfl

/-- An agent stays or crosses an edge present in the round. -/
theorem dmRun_pos_step (t : ℕ) (i : Fin w.inst.team) :
    (dmRun a w (t + 1)).pos i = (dmRun a w t).pos i ∨
      (w.round t).Adj ((dmRun a w t).pos i) ((dmRun a w (t + 1)).pos i) := by
  rw [dmRun_pos_succ]; exact dmMove_spec _ _ _ _ _

variable (a w) in
/-- The edges crossed in round `t`. -/
def dmCrossed (t : ℕ) : Set (Sym2 (Fin w.inst.n)) :=
  {e | ∃ i, (dmRun a w t).pos i ≠ (dmRun a w (t + 1)).pos i ∧
    e = s((dmRun a w t).pos i, (dmRun a w (t + 1)).pos i)}

theorem dmRun_left (t : ℕ) :
    (dmRun a w t).edges \ {e | ∃ i, (w.round t).Adj ((dmRun a w t).pos i)
      ((dmRun a w (t + 1)).pos i) ∧ e = s((dmRun a w t).pos i, (dmRun a w (t + 1)).pos i)} =
    (dmRun a w t).edges \ dmCrossed a w t := by
  congr 1
  ext e
  constructor
  · rintro ⟨i, h, rfl⟩; exact ⟨i, h.ne, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, (dmRun_pos_step t i).resolve_left (fun h' => h h'.symm), rfl⟩

theorem dmRun_nodes_succ (t : ℕ) :
    (dmRun a w (t + 1)).nodes = recontaminate (w.round t)
      ((dmRun a w t).nodes ∪ presentEnds (w.round t) ((dmRun a w t).edges \ dmCrossed a w t))
      (Set.range (dmRun a w (t + 1)).pos) := by
  rw [← dmRun_left]; rfl

theorem dmRun_edges_succ (t : ℕ) :
    (dmRun a w (t + 1)).edges = ((dmRun a w t).edges \ dmCrossed a w t) ∪
      {e | e ∈ (w.round t).edgeSet ∧ ∃ v ∈ e, v ∈ (dmRun a w (t + 1)).nodes} := by
  rw [← dmRun_left]; rfl

/-- A contaminated node that nobody enters stays contaminated. -/
theorem dmRun_dirty_stays {t : ℕ} {v : Fin w.inst.n} (h : v ∈ (dmRun a w t).nodes)
    (hv : ∀ i, (dmRun a w (t + 1)).pos i ≠ v) : v ∈ (dmRun a w (t + 1)).nodes := by
  rw [dmRun_nodes_succ]
  have hv' : v ∉ Set.range (dmRun a w (t + 1)).pos := by rintro ⟨i, hi⟩; exact hv i hi
  exact ⟨hv', v, Or.inl h, hv', .refl⟩

/-- An edge that is not crossed keeps its contamination. -/
theorem dmRun_edge_stays {t : ℕ} {e : Sym2 (Fin w.inst.n)} (h : e ∈ (dmRun a w t).edges)
    (he : e ∉ dmCrossed a w t) : e ∈ (dmRun a w (t + 1)).edges := by
  rw [dmRun_edges_succ]; exact Or.inl ⟨h, he⟩

/-- A present contaminated edge that is not crossed contaminates its unguarded end. -/
theorem dmRun_dirty_of_edge {t : ℕ} {u v : Fin w.inst.n} (h : s(u, v) ∈ (dmRun a w t).edges)
    (huv : (w.round t).Adj u v) (he : s(u, v) ∉ dmCrossed a w t)
    (hu : ∀ i, (dmRun a w (t + 1)).pos i ≠ u) : u ∈ (dmRun a w (t + 1)).nodes := by
  rw [dmRun_nodes_succ]
  have hu' : u ∉ Set.range (dmRun a w (t + 1)).pos := by rintro ⟨i, hi⟩; exact hu i hi
  exact ⟨hu', u, Or.inr ⟨s(u, v), ⟨h, he⟩, huv, Sym2.mem_mk_left _ _⟩, hu', .refl⟩

theorem dmRun_pos_clean (t : ℕ) (i : Fin w.inst.team) :
    (dmRun a w t).pos i ∉ (dmRun a w t).nodes := by
  cases t with
  | zero => exact fun h => h ⟨i, rfl⟩
  | succ t => rw [dmRun_nodes_succ]; exact fun h => h.1 ⟨i, rfl⟩

/-! ### Monotone runs keep the clean part connected -/

/-- In a monotone run a node an agent has visited is clean for ever. -/
theorem dm_visited_clean (hm : DynMonotone (dmDyn a w)) {s t : ℕ} (hst : s ≤ t)
    (i : Fin w.inst.team) : (dmRun a w s).pos i ∉ (dmRun a w t).nodes := by
  induction t, hst using Nat.le_induction with
  | base => exact dmRun_pos_clean s i
  | succ t _ ih => exact fun h => ih ((hm t).1 h)

/-- A clean node has been visited. -/
theorem dm_clean_visited {t : ℕ} {v : Fin w.inst.n} (h : v ∉ (dmRun a w t).nodes) :
    ∃ s ≤ t, ∃ i, (dmRun a w s).pos i = v := by
  induction t with
  | zero =>
    have : v ∈ Set.range w.inst.start := by
      by_contra h'; exact h h'
    obtain ⟨i, hi⟩ := this
    exact ⟨0, le_rfl, i, hi⟩
  | succ t ih =>
    by_cases h1 : ∃ i, (dmRun a w (t + 1)).pos i = v
    · obtain ⟨i, hi⟩ := h1; exact ⟨t + 1, le_rfl, i, hi⟩
    · push Not at h1
      obtain ⟨s, hs, i, hi⟩ := ih fun h' => h (dmRun_dirty_stays h' h1)
      exact ⟨s, by omega, i, hi⟩

/-- **The clean part of a monotone run is connected**: the agents start together and walk. -/
theorem dm_cleanConnected (hm : DynMonotone (dmDyn a w)) :
    DynCleanConnected w.round (dmDyn a w) := by
  intro t
  let r := fun x y => (∃ s ≤ t, (w.round s).Adj x y) ∧ x ∉ (dmDyn a w t).contaminated ∧
    y ∉ (dmDyn a w t).contaminated
  have hs : Std.Symm r := ⟨fun x y ⟨⟨s, h, h'⟩, hx, hy⟩ => ⟨⟨s, h, h'.symm⟩, hy, hx⟩⟩
  have key : ∀ s, s ≤ t → ∀ i, Relation.ReflTransGen r (w.inst.start i) ((dmRun a w s).pos i) := by
    intro s
    induction s with
    | zero => intro _ i; exact .refl
    | succ s ih =>
      intro hst i
      rcases dmRun_pos_step (a := a) (w := w) s i with h | h
      · rw [h]; exact ih (by omega) i
      · exact (ih (by omega) i).tail
          ⟨⟨s, by omega, h⟩, dm_visited_clean hm (by omega) i, dm_visited_clean hm hst i⟩
  intro u v hu hv
  obtain ⟨s, hs1, i, rfl⟩ := dm_clean_visited hu
  obtain ⟨s', hs2, j, rfl⟩ := dm_clean_visited hv
  refine (Relation.ReflTransGen.stdSymm.symm _ _ (key s hs1 i)).trans ?_
  rw [w.rooted i j]; exact key s' hs2 j

/-- In this model the goal of the family and Definition 5 of the source agree. -/
theorem dmSolves_iff_source : DMSolves a w ↔ DMSource a w :=
  ⟨dmSolves_source, fun h => ⟨(dmDyn_rules a w).1, (dmDyn_rules a w).2, h.1,
    dm_cleanConnected h.1, h.2⟩⟩

/-! ### The history criterion: no node is left before all its edges are crossed -/

variable (a w) in
/-- The edge `e` has been crossed before round `t`. -/
def DMHist (t : ℕ) (e : Sym2 (Fin w.inst.n)) : Prop := ∃ s < t, e ∈ dmCrossed a w s

variable (a w) in
/-- The node `v` has been visited by round `t`. -/
def DMVisited (t : ℕ) (v : Fin w.inst.n) : Prop := ∃ s ≤ t, ∃ i, (dmRun a w s).pos i = v

theorem DMHist.mono {s t : ℕ} (h : s ≤ t) {e : Sym2 (Fin w.inst.n)} (he : DMHist a w s e) :
    DMHist a w t e := by
  obtain ⟨r, hr, h'⟩ := he; exact ⟨r, by omega, h'⟩

theorem DMHist.visited {t : ℕ} {u v : Fin w.inst.n} (h : DMHist a w t s(u, v)) :
    DMVisited a w t u := by
  obtain ⟨s, hs, i, -, he⟩ := h
  rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact ⟨s, by omega, i, h1.symm⟩
  · exact ⟨s + 1, by omega, i, h1.symm⟩

theorem dmHist_succ {t : ℕ} {e : Sym2 (Fin w.inst.n)} :
    DMHist a w (t + 1) e ↔ DMHist a w t e ∨ e ∈ dmCrossed a w t := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h' | rfl
    · exact Or.inl ⟨s, h', h⟩
    · exact Or.inr h
  · rintro (⟨s, hs, h⟩ | h)
    · exact ⟨s, by omega, h⟩
    · exact ⟨t, by omega, h⟩

theorem dmVisited_succ {t : ℕ} {v : Fin w.inst.n} :
    DMVisited a w (t + 1) v ↔ DMVisited a w t v ∨ ∃ i, (dmRun a w (t + 1)).pos i = v := by
  constructor
  · rintro ⟨s, hs, h⟩
    rcases Nat.le_succ_iff.mp hs with h' | rfl
    · exact Or.inl ⟨s, h', h⟩
    · exact Or.inr h
  · rintro (⟨s, hs, h⟩ | h)
    · exact ⟨s, by omega, h⟩
    · exact ⟨t + 1, le_rfl, h⟩

variable (a w) in
/-- Whenever a node is left empty, all its edges have been crossed. -/
def DMCareful : Prop := ∀ t v, (∃ i, (dmRun a w t).pos i = v) →
  (∀ i, (dmRun a w (t + 1)).pos i ≠ v) → ∀ u, w.inst.H.Adj v u → DMHist a w (t + 1) s(v, u)

theorem dm_history (h : DMCareful a w) (t : ℕ) :
    (dmRun a w t).nodes = {v | ¬ DMVisited a w t v} ∧
    (dmRun a w t).edges = {e | ¬ e.IsDiag ∧ ¬ DMHist a w t e} ∧
    ∀ v, DMVisited a w t v → (∀ i, (dmRun a w t).pos i ≠ v) → ∀ u, w.inst.H.Adj v u →
      DMHist a w t s(v, u) := by
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · ext v
      constructor
      · rintro hv ⟨s, hs, i, hi⟩
        obtain rfl : s = 0 := by omega
        exact hv ⟨i, hi⟩
      · rintro hv ⟨i, hi⟩; exact hv ⟨0, le_rfl, i, hi⟩
    · ext e
      constructor
      · intro he; exact ⟨he, fun ⟨s, hs, _⟩ => by omega⟩
      · intro he; exact he.1
    · rintro v ⟨s, hs, i, hi⟩ hv
      obtain rfl : s = 0 := by omega
      exact absurd hi (hv i)
  | succ t ih =>
    obtain ⟨hN, hE, hU⟩ := ih
    have hleft : (dmRun a w t).edges \ dmCrossed a w t =
        {e | ¬ e.IsDiag ∧ ¬ DMHist a w (t + 1) e} := by
      rw [hE]; ext e
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, dmHist_succ]; tauto
    have hK : ∀ v, DMVisited a w (t + 1) v → (∀ i, (dmRun a w (t + 1)).pos i ≠ v) →
        ∀ u, w.inst.H.Adj v u → DMHist a w (t + 1) s(v, u) := by
      intro v hv hv' u hu
      rcases dmVisited_succ.mp hv with h1 | ⟨i, hi⟩
      · by_cases h2 : ∃ i, (dmRun a w t).pos i = v
        · exact h t v h2 hv' u hu
        · push Not at h2; exact (hU v h1 h2 u hu).mono (by omega)
      · exact absurd hi (hv' i)
    have hnodes : (dmRun a w (t + 1)).nodes = {v | ¬ DMVisited a w (t + 1) v} := by
      ext v
      constructor
      · rw [dmRun_nodes_succ, hleft]
        rintro ⟨hv, src, hsrc, hso, hpath⟩
        have h0 : ¬ DMVisited a w (t + 1) src := by
          intro hvis
          rcases hsrc with h1 | ⟨e, ⟨-, he⟩, hp, hse⟩
          · rw [hN] at h1
            rcases dmVisited_succ.mp hvis with h2 | h2
            · exact h1 h2
            · exact hso h2
          · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hse
            exact he (hK src hvis (fun i hi => hso ⟨i, hi⟩) y (w.round_le t hp))
        clear hv
        induction hpath with
        | refl => exact h0
        | tail _ hxy ihp =>
          intro hy
          exact ihp (DMHist.visited (Sym2.eq_swap ▸
            hK _ hy (fun i hi => hxy.2.2 ⟨i, hi⟩) _ (w.round_le t hxy.1).symm))
      · intro hv
        refine dmRun_dirty_stays ?_ fun i hi => hv (dmVisited_succ.mpr (Or.inr ⟨i, hi⟩))
        rw [hN]; exact fun h' => hv (dmVisited_succ.mpr (Or.inl h'))
    refine ⟨hnodes, ?_, hK⟩
    rw [dmRun_edges_succ, hleft, hnodes]
    ext e
    constructor
    · rintro (h1 | ⟨h1, v, hv, hv'⟩)
      · exact h1
      · refine ⟨(w.round t).not_isDiag_of_mem_edgeSet h1, fun hh => hv' ?_⟩
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hv
        exact hh.visited
    · exact Or.inl

/-- **A careful run that crosses every footprint edge meets the goal.** -/
theorem dmSolves_of_careful (h : DMCareful a w) {T : ℕ} (hv : ∀ v, DMVisited a w T v)
    (he : ∀ u v, w.inst.H.Adj u v → DMHist a w T s(u, v)) : DMSolves a w := by
  refine dmSolves_iff_source.mpr ⟨fun t => ⟨?_, ?_⟩, T, ?_, ?_⟩
  · change (dmRun a w (t + 1)).nodes ⊆ (dmRun a w t).nodes
    rw [(dm_history h t).1, (dm_history h (t + 1)).1]
    exact fun v hv hv' => hv (dmVisited_succ.mpr (Or.inl hv'))
  · change (dmRun a w (t + 1)).edges ⊆ (dmRun a w t).edges
    rw [(dm_history h t).2.1, (dm_history h (t + 1)).2.1]
    exact fun e hh => ⟨hh.1, fun h' => hh.2 (dmHist_succ.mpr (Or.inl h'))⟩
  · change (dmRun a w T).nodes = ∅
    rw [(dm_history h T).1]
    ext v; simpa using hv v
  · intro e hr
    change e ∉ (dmRun a w T).edges
    rw [(dm_history h T).2.1]
    obtain ⟨t, -, ht⟩ := hr 0
    induction e using Sym2.ind with
    | _ u v => exact fun hh => hh.2 (he u v (w.round_le t ht))

end Run

/-! ### Witnesses: the two-node path -/

/-- The two-node path with two agents on node `0`, nothing ever missing. -/
abbrev pathWorld : DMWorld where
  inst :=
    { n := 2, D := 1
      G :=
        { degree := fun _ => 1
          degree_le := fun _ => le_rfl
          nbr := fun v _ => v + 1
          nbr_inj := fun _ p q _ _ h => absurd (Subsingleton.elim p q) h
          rev := fun _ _ => 0
          rev_valid := fun _ _ _ => Nat.one_pos
          rev_spec := fun v _ _ => by revert v; decide }
      H := ⊤
      hAdj := inferInstance
      compat := by
        intro v u
        simp only [SimpleGraph.top_adj]
        revert v u; decide
      team := 2
      hteam := by norm_num
      start := fun _ => 0
      labels := Fin.val
      blackHole := 0
      goodCount := 2
      hgoodCount := le_rfl
      weights := fun _ => 1
      treasure := 0 }
  labels_inj := Fin.val_injective
  rooted _ _ := rfl
  round _ := ⊤
  round_le _ := le_rfl
  connected _ := SimpleGraph.connected_top

/-- The agent with identifier `1` crosses port `0` once; the other stays. -/
def crossOnce : DMAlgo where
  init l := l
  step _ s _ := (0, if s = 1 then some 0 else none)

/-- Nobody ever moves. -/
def idleAlgo : DMAlgo where
  init _ := 0
  step _ _ _ := (0, none)

theorem crossOnce_run (t : ℕ) : (dmRun crossOnce pathWorld t).pos (0 : Fin 2) = (0 : Fin 2) ∧
    (dmRun crossOnce pathWorld t).mem (0 : Fin 2) = 0 ∧
    (dmRun crossOnce pathWorld (t + 1)).pos (1 : Fin 2) = (1 : Fin 2) ∧
    (dmRun crossOnce pathWorld (t + 1)).mem (1 : Fin 2) = 0 := by
  induction t with
  | zero =>
    refine ⟨rfl, rfl, ?_, rfl⟩
    rw [dmRun_pos_succ]
    exact congrArg Prod.fst (dmMove_go (w := pathWorld) (t := 0) (p := 0) (q := 0)
      (v := (0 : Fin 2)) (u := (1 : Fin 2)) (e := none) rfl (show (0 : Fin 2) ≠ 1 by decide))
  | succ t ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have k1 : ∀ s (i : Fin 2), (dmRun crossOnce pathWorld s).mem i = 0 →
        (dmRun crossOnce pathWorld (s + 1)).pos i = (dmRun crossOnce pathWorld s).pos i := by
      intro s i hi
      have hd : (dmDecide crossOnce pathWorld s (dmRun crossOnce pathWorld s) i).2 = none := by
        change (if (dmRun crossOnce pathWorld s).mem i = 1 then some 0 else none) = none
        rw [hi]; rfl
      rw [dmRun_pos_succ, hd]; rfl
    exact ⟨(k1 t 0 h2).trans h1, rfl, (k1 (t + 1) 1 h4).trans h3, rfl⟩

/-- **A solver**: two agents clean the two-node path. -/
theorem crossOnce_solves : model_dynamic_monotone.Solves crossOnce pathWorld := by
  have hv : ∀ v : Fin 2, ∀ t, ∃ i, (dmRun crossOnce pathWorld (t + 1)).pos i = v := by
    intro v t
    fin_cases v
    · exact ⟨(0 : Fin 2), (crossOnce_run (t + 1)).1⟩
    · exact ⟨(1 : Fin 2), (crossOnce_run t).2.2.1⟩
  have hc : DMHist crossOnce pathWorld 1 s((0 : Fin 2), (1 : Fin 2)) := by
    refine ⟨0, by omega, (1 : Fin 2), ?_, ?_⟩
    · rw [(crossOnce_run 0).2.2.1]; exact show (0 : Fin 2) ≠ 1 by decide
    · rw [(crossOnce_run 0).2.2.1]; rfl
  refine dmSolves_of_careful (T := 1) (fun t v _ h => ?_) (fun v => ?_) ?_
  · obtain ⟨i, hi⟩ := hv v t; exact absurd hi (h i)
  · obtain ⟨i, hi⟩ := hv v 0; exact ⟨1, le_rfl, i, hi⟩
  · intro u v huv
    change Fin 2 at u v
    have huv' : u ≠ v := huv
    fin_cases u <;> fin_cases v
    · exact absurd rfl huv'
    · exact hc
    · exact Sym2.eq_swap ▸ hc
    · exact absurd rfl huv'

/-- **A failing algorithm** on the same world: node `1` stays contaminated. -/
theorem idleAlgo_fails : ¬ model_dynamic_monotone.Solves idleAlgo pathWorld := by
  intro h
  obtain ⟨T, hT, -⟩ := (dmSolves_source h).2
  have hp : ∀ t i, (dmRun idleAlgo pathWorld t).pos i = (0 : Fin 2) := by
    intro t i
    induction t with
    | zero => rfl
    | succ t ih => exact ih
  have : ∀ t, (1 : Fin 2) ∈ (dmRun idleAlgo pathWorld t).nodes := by
    intro t
    induction t with
    | zero => rintro ⟨i, hi⟩; exact absurd hi (show (0 : Fin 2) ≠ 1 by decide)
    | succ t ih =>
      refine dmRun_dirty_stays ih fun i hi => ?_
      rw [hp] at hi; exact absurd hi (show (0 : Fin 2) ≠ 1 by decide)
  have h1 := this T
  rw [show (dmRun idleAlgo pathWorld T).nodes = ∅ from hT] at h1
  exact h1

end MobilityMatters.Survey.Decontamination.DynamicMonotoneModel

namespace MobilityMatters.Survey.Decontamination.DynamicMonotoneMany

open MobilityMatters.Assemble.GraphAgents

/-! ### Sites: the graph of [Bar2026Monotone], Theorem 1 (hub task 7368, used by the row) -/

/-- A graph on `n` nodes with its port numbers and the home. -/
structure Site (n : ℕ) where
  /-- a bound on the number of ports -/
  D : ℕ
  /-- the port numbers -/
  G : Graphs.AgentsRound.PortGraph (Fin n) D
  /-- the footprint -/
  H : SimpleGraph (Fin n)
  /-- ports and footprint agree -/
  compat : ∀ v u, H.Adj v u ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = u
  /-- the home of the agents -/
  home : Fin n

/-- `k` agents with the identifiers `lab` on the home of `S`. -/
noncomputable abbrev Site.inst {n : ℕ} (S : Site n) (k : ℕ) (hk : 1 ≤ k) (lab : Fin k → ℕ) :
    GraphAgentInstance where
  n := n
  D := S.D
  G := S.G
  H := S.H
  hAdj := Classical.decRel _
  compat := S.compat
  team := k
  hteam := hk
  start := fun _ => S.home
  labels := lab
  blackHole := S.home
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 1
  treasure := S.home

end MobilityMatters.Survey.Decontamination.DynamicMonotoneMany
