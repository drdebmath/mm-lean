module

public import MobilityMatters.Graphs.Topology
public import MobilityMatters.Common.Memory
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Dispersion of mobile agents on graphs: a faithful model and the two classical lower bounds

This file gives one model of **deterministic dispersion** of `k` mobile agents (the papers say
*robots*) on an anonymous port-labelled graph, in synchronous rounds with local communication,
and proves in it the two classical lower bounds of the family `dispersion`:

* the **memory lower bound** of Augustine and Moses Jr. (*Dispersion of Mobile Robots: A Study
  of Memory-Time Trade-offs*, arXiv:1707.05629v4 / ICDCN 2018, `Augustine2018Tradeoffs`,
  **Theorem 2, p. 6**): "Assuming all robots are given the same amount of memory, robots
  require `Ω(log n)` bits of memory each for any deterministic algorithm to achieve dispersion
  on a graph" (stated there for `k = n`; Kshemkalyani and Ali, `Kshemkalyani2019Efficient`,
  p. 5, and Kshemkalyani, Molla and Sharma, `Kshemkalyani2019Fast`, Table 1-2, quote it as
  `Ω(log k)` for `k ≤ n`);
* the **time lower bounds**: `Ω(D)` (Augustine and Moses Jr., §3.1, p. 5: "the initial
  configuration where all robots are located on the same node and there exists a node at a
  distance of `D` away from that node") and `Ω(k)` (Kshemkalyani and Ali,
  `Kshemkalyani2019Efficient`, **Theorem 2.1, p. 5**: "Consider a line graph and all `k`
  robots colocated at one end node in the initial configuration. In order for the robots to
  dock at distinct nodes, some robot must travel `k − 1` hops").

## The model (Augustine–Moses §2.1, Kshemkalyani–Ali §2)

* **The graph** is a simple graph `G` on a node type `V`; the nodes are **anonymous**; the
  edges at a node `v` carry the ports `0, …, deg v - 1`, numbered independently at the two
  ends: a `PortLabelling G` of the common base (`Graphs/Topology.lean`).
* **An agent** has a **state** in a type `Q`: its whole persistent memory.  Its memory in bits
  is `Common.bits Q = ⌈log₂ |Q|⌉`.  The agents carry distinct **labels** taken from a type
  `L`; an algorithm fixes the initial state `init ℓ` of the agent with label `ℓ`.  The label
  is therefore stored in the memory, exactly as Augustine–Moses count it ("Each robot's state
  space is then `2^{o(log n)}`").  The algorithm is the same for all the agents.
* **A round** (synchronous, global clock): every agent at a node `v` computes, from its own
  state, the degree of `v`, the port through which it entered `v` (if any), and the
  **multiset of the (state, entry port) pairs of all the agents at `v`** (this is the local
  communication: everything a co-located agent can tell it is a function of that agent's state
  and entry port, and two agents in the same state are indistinguishable to everyone), a new
  state and either "stay" or a port of `v`; then all the agents move at once.  Any number of
  agents may cross an edge in a round.  An agent that moves learns the port through which it
  enters the new node; an agent that stays keeps its entry port.  (`Algo`, `view`, `move`,
  `localStep`, `step`, `run`.)
* **Knowledge.**  The papers' agents know `n` and `m` (Augustine–Moses) or `k` (Kshemkalyani–
  Ali).  Every theorem below is about one algorithm on one instance, so an algorithm that knows
  `n`, `m`, `k` or the whole graph is covered: it is just a different `Algo` for each instance.
  The view is also more generous than the papers' (unbounded local computation over the whole
  multiset), which only strengthens the lower bounds.
* **The start** is an arbitrary map `x : Fin k → V` (the adversary's choice); the *rooted*
  start puts every agent on one node `r`.
* **The goal.**  A configuration is **dispersed** when no two agents share a node
  (`Dispersed`: the positions are injective; "at most one robot at any node", Kshemkalyani–Ali;
  with `k = n` this is "exactly one robot on each node", Augustine–Moses).  The weakest goal is
  to *reach* a dispersed configuration (`ReachesDispersion`); the strongest is to reach one and
  then never change again (`DispersesAndStops`).  The lower bounds below are proved against
  the weakest goal, the witness algorithm meets the strongest.

## The proofs, as in the papers

**Theorem 2 (memory).**  The paper's proof: with `o(log n)` bits there are fewer states than
robots, so by pigeonhole two robots `u ≠ v` start in the same state; put all robots on one
node; "since all robots run the same deterministic algorithm and `u` and `v` are co-located
initially, they will perform the same moves … there is no way for `u` and `v` to settle down on
two different nodes."  In Lean:
1. two agents at the same node, in the same state, with the same entry port take the same
   step (`step_twins`), hence stay twins for ever (`run_twins`);
2. so twins are never on distinct nodes and the run is never dispersed (`sticky`);
3. hence a run from a rooted start that reaches dispersion starts with pairwise distinct
   states (`init_injective_of_reaches`), so `k ≤ |Q|` (`card_le_of_reaches`) and
   `⌈log₂ k⌉ ≤ bits Q` (`theorem2_bits`), i.e. `⌈log₂ k⌉ ≤ M` for an `M`-bit memory
   (`theorem2`); contrapositively, with fewer than `k` states no algorithm ever disperses the
   rooted start (`theorem2_impossible`).

**Time.**  An agent moves along at most one edge per round (`move_fst`, `step_pos`), so after
`t` rounds it is joined to its start by a walk of length at most `t` (`exists_walk_run`).
* **`Ω(D)`** (Augustine–Moses §3.1, `k = n`): when all the `n` nodes must be occupied, every
  node is within distance `T` of the root (`dist_le_of_dispersed_all`), so for the root at an
  end of a diameter, `T ≥ D` (`omegaD`).  (The paper writes "at least `D − 1` rounds"; the
  bound proved here, `D`, is the stronger one.)
* **`Ω(k)`** (Kshemkalyani–Ali Theorem 2.1): on the path, rooted at the end `0`, after `t`
  rounds every agent is at a node of index `≤ t` (`path_val_le_run`), so a dispersed
  configuration of `k` agents needs `k ≤ T + 1` (`theorem2_1`).  On any graph, the `k` agents
  of a dispersed configuration sit on `k` distinct nodes of the ball of radius `T` around the
  root (`card_le_ball`).

**Non-vacuity and tightness.**  The **walker** algorithm (`walker`) has the state type
`Fin k`, so `|Q| = k` and `bits Q = ⌈log₂ k⌉` exactly; the agent with label `ℓ` walks `ℓ`
steps away from the end `0` of the path with `k` nodes, leaving every node through the port
other than the one it entered by, and then stops.  For **every** port labelling of the path and
**every** injective labelling of the agents it reaches a dispersed configuration at round
`k − 1` and never changes again (`walker_disperses`).  So the memory bound is attained
(`theorem2_tight`) and the time bound `k − 1` of Theorem 2.1 is attained (`theorem2_1_tight`);
both lower bounds are therefore proved in a model where the smaller values exist and some
algorithm meets the goal.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| Augustine–Moses §2.1 / Kshemkalyani–Ali §2: the anonymous port-labelled graph | `PortLabelling` (common base) | DEFINED |
| §2.1 / §2: synchronous rounds, local communication, the entry port, the move | `Algo`, `Cfg`, `view`, `move`, `localStep`, `step`, `start`, `run` | DEFINED |
| §2.1: the memory of a robot | `Common.bits` | DEFINED |
| §2.2 / §2: the goal of dispersion | `Dispersed`, `ReachesDispersion`, `DispersesAndStops` | DEFINED |
| Augustine–Moses Thm 2, p. 6: co-located robots in the same state perform the same moves | `step_twins`, `run_twins` | PROVED |
| Augustine–Moses Thm 2, p. 6: "no way for `u` and `v` to settle down on two different nodes" | `sticky` | PROVED |
| Augustine–Moses Thm 2, p. 6: `Ω(log n)` bits (`k = n`); quoted as `Ω(log k)` for `k ≤ n` | `init_injective_of_reaches`, `card_le_of_reaches`, `theorem2_bits`, `theorem2`, `theorem2_impossible`, `theorem2_solves` | PROVED |
| (non-vacuity) the bound is attained: `⌈log₂ k⌉` bits suffice on the rooted path | `walker`, `walker_disperses`, `theorem2_tight` | PROVED |
| Augustine–Moses §3.1, p. 5: `Ω(D)` rounds (`k = n`, all robots on one node) | `exists_walk_run`, `dist_le_run`, `dist_le_of_dispersed_all`, `omegaD` | PROVED |
| Kshemkalyani–Ali Thm 2.1, p. 5: `Ω(k)` steps (line graph, all robots at one end) | `path_val_le_run`, `theorem2_1` | PROVED |
| Das et al. 2021, abstract (a theorem of Molla–Moses): anonymous deterministic robots cannot disperse | `anonymous_impossible` | PROVED (rooted start, `k ≥ 2`) |
| Kshemkalyani–Ali Thm 2.1, any graph: `k` nodes in the ball of radius `T` | `card_le_ball` | PROVED (generalisation) |
| (non-vacuity) the bounds `k − 1` and `D` are attained on the path | `theorem2_1_tight`, `dist_path_end`, `path_portLabelling_exists` | PROVED |
| Augustine–Moses Thm 1, p. 5: `Ω(n)` rounds on the dumbbell graph | — | NOT STATED here (see `Augustine2018Tradeoffs.lean`, CONDITIONAL) |

## Remarks on the papers

* Augustine–Moses §2.1 says that "each robot has a unique label taken from the range
  `[1, c log n]`" (checked twice with `pdftotext`, with and without `-layout`).  Read literally
  this gives fewer than `n` labels for `n` robots; the intended reading is presumably labels of
  `c log n` bits.  Nothing below depends on the range of the labels (`L` is arbitrary).
* The memory bound is a bound on the **states**, not on the labels: the theorem says nothing if
  the labels were kept outside the memory.  This is the papers' convention (Kshemkalyani–Ali:
  "a unique `⌈log k⌉`-bit label"), and it is the reason the bound is `log k`, not `log n`, when
  `k < n`.
* `theorem2_solves` is the form "an algorithm that disperses every configuration needs
  `⌈log₂ k⌉` bits".  Its non-vacuity for `k ≥ 2` (an algorithm with `O(log k)` bits that
  disperses *every* configuration of some graph class) is not formalised here; the non-vacuity
  of the per-instance theorems is (`walker_disperses`).
-/

namespace MobilityMatters.Papers.DispersionModel

open SimpleGraph MobilityMatters.Graphs

/-! ## The model -/

/-- An algorithm with labels in `L` and states in `Q`.  `init ℓ` is the initial state of the
agent with label `ℓ`.  `act q d e w` is the step of an agent in state `q` at a node of degree
`d`, which entered that node through the port `e` (`none` before its first move), when the
multiset of the (state, entry port) pairs of the agents at its node is `w`: a new state, and
`none` (stay) or a port of the node. -/
structure Algo (L Q : Type*) where
  init : L → Q
  act : Q → (d : ℕ) → Option ℕ → Multiset (Q × Option ℕ) → Q × Option (Fin d)

/-- A configuration of `k` agents: the node, the state and the entry port of every agent. -/
@[ext]
structure Cfg (V Q : Type*) (k : ℕ) where
  pos : Fin k → V
  st : Fin k → Q
  entry : Fin k → Option ℕ

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {L Q : Type*} {k : ℕ}

/-- What the agents at the node `v` tell each other: the multiset of their (state, entry port)
pairs. -/
def view (c : Cfg V Q k) (v : V) : Multiset (Q × Option ℕ) :=
  ((Finset.univ.filter fun j => c.pos j = v).val).map fun j => (c.st j, c.entry j)

/-- The move of an agent at `v` with entry port `e`: stay (and keep `e`), or cross the edge of
port `p` and learn the port of the new node through which it enters. -/
noncomputable def move (P : PortLabelling G) (v : V) (e : Option ℕ) :
    Option (Fin (G.degree v)) → V × Option ℕ
  | none => (v, e)
  | some p => (P.neighbour v p, some (P.reverse v (P.neighbour v p) (P.adj v p)).val)

/-- The step of one agent at `v`, in state `q`, with entry port `e`, in the configuration `c`. -/
noncomputable def localStep (A : Algo L Q) (P : PortLabelling G) (c : Cfg V Q k) (v : V) (q : Q)
    (e : Option ℕ) : Q × V × Option ℕ :=
  let r := A.act q (G.degree v) e (view c v)
  (r.1, move P v e r.2)

/-- One synchronous round: every agent takes its step at once. -/
noncomputable def step (A : Algo L Q) (P : PortLabelling G) (c : Cfg V Q k) : Cfg V Q k where
  pos i := (localStep A P c (c.pos i) (c.st i) (c.entry i)).2.1
  st i := (localStep A P c (c.pos i) (c.st i) (c.entry i)).1
  entry i := (localStep A P c (c.pos i) (c.st i) (c.entry i)).2.2

/-- The initial configuration: the agent `i` has the label `lab i` and starts at `x i`. -/
def start (A : Algo L Q) (lab : Fin k → L) (x : Fin k → V) : Cfg V Q k :=
  ⟨x, fun i => A.init (lab i), fun _ => none⟩

/-- The run of `A` on the port-labelled graph `P` from the start `x` with the labels `lab`. -/
noncomputable def run (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (x : Fin k → V) :
    ℕ → Cfg V Q k
  | 0 => start A lab x
  | t + 1 => step A P (run A P lab x t)

/-- A configuration is dispersed when no two agents share a node. -/
def Dispersed (c : Cfg V Q k) : Prop := Function.Injective c.pos

/-- The weakest goal: the run reaches a dispersed configuration. -/
def ReachesDispersion (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (x : Fin k → V) :
    Prop :=
  ∃ T, Dispersed (run A P lab x T)

/-- The strongest goal: the run reaches a dispersed configuration and never changes again. -/
def DispersesAndStops (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (x : Fin k → V) :
    Prop :=
  ∃ T, Dispersed (run A P lab x T) ∧ ∀ t, T ≤ t → run A P lab x t = run A P lab x T

/-- `A` solves dispersion of `k` agents on `P`: from every start, with every injective
labelling, it reaches a dispersed configuration. -/
def Solves (A : Algo L Q) (P : PortLabelling G) (k : ℕ) : Prop :=
  ∀ (lab : Fin k → L), Function.Injective lab → ∀ x : Fin k → V, ReachesDispersion A P lab x

/-! ## Theorem 2 of Augustine–Moses: the sticky agents -/

/-- Two agents are twins in `c` when they share the node, the state and the entry port. -/
def Twins (c : Cfg V Q k) (i j : Fin k) : Prop :=
  c.pos i = c.pos j ∧ c.st i = c.st j ∧ c.entry i = c.entry j

/-- Twins take the same step ("they will perform the same moves"). -/
theorem step_twins (A : Algo L Q) (P : PortLabelling G) (c : Cfg V Q k) {i j : Fin k}
    (h : Twins c i j) : Twins (step A P c) i j := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [Twins, step, h1, h2, h3]

/-- Two co-located agents in the same initial state stay twins for ever. -/
theorem run_twins (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (r : V) {i j : Fin k}
    (h : A.init (lab i) = A.init (lab j)) :
    ∀ t, Twins (run A P lab (fun _ => r) t) i j := by
  intro t
  induction t with
  | zero => exact ⟨rfl, h, rfl⟩
  | succ t ih => exact step_twins A P _ ih

/-- "There is no way for `u` and `v` to settle down on two different nodes": with two distinct
agents in the same initial state, the rooted run is never dispersed. -/
theorem sticky (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (r : V) {i j : Fin k}
    (hij : i ≠ j) (h : A.init (lab i) = A.init (lab j)) (t : ℕ) :
    ¬ Dispersed (run A P lab (fun _ => r) t) := fun hd => hij (hd (run_twins A P lab r h t).1)

/-- A rooted run that reaches dispersion starts with pairwise distinct states. -/
theorem init_injective_of_reaches {A : Algo L Q} {P : PortLabelling G} {lab : Fin k → L} {r : V}
    (h : ReachesDispersion A P lab (fun _ => r)) : Function.Injective fun i => A.init (lab i) := by
  intro i j hij
  by_contra hne
  obtain ⟨T, hT⟩ := h
  exact sticky A P lab r hne hij T hT

/-- Hence the state space has at least `k` elements. -/
theorem card_le_of_reaches [Fintype Q] {A : Algo L Q} {P : PortLabelling G} {lab : Fin k → L}
    {r : V} (h : ReachesDispersion A P lab (fun _ => r)) : k ≤ Fintype.card Q := by
  simpa using Fintype.card_le_of_injective _ (init_injective_of_reaches h)

/-- **Theorem 2 (Augustine–Moses), in bits**: `⌈log₂ k⌉ ≤ bits Q`. -/
theorem theorem2_bits [Fintype Q] {A : Algo L Q} {P : PortLabelling G} {lab : Fin k → L}
    {r : V} (h : ReachesDispersion A P lab (fun _ => r)) :
    Nat.clog 2 k ≤ Common.bits (S := Q) :=
  Nat.clog_mono_right 2 (card_le_of_reaches h)

/-- **Theorem 2 (Augustine–Moses)**: an algorithm whose agents have `M` bits of memory
(`|Q| ≤ 2^M`) and that disperses `k` agents from a rooted start has `M ≥ ⌈log₂ k⌉`. -/
theorem theorem2 [Fintype Q] {A : Algo L Q} {P : PortLabelling G} {lab : Fin k → L}
    {r : V} (M : ℕ) (hM : Fintype.card Q ≤ 2 ^ M) (h : ReachesDispersion A P lab (fun _ => r)) :
    Nat.clog 2 k ≤ M :=
  Nat.clog_le_of_le_pow ((card_le_of_reaches h).trans hM)

/-- The paper's form: with fewer states than agents, no algorithm ever disperses the agents
started on one node, whatever the graph, the port labelling and the labels. -/
theorem theorem2_impossible [Fintype Q] (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L)
    (r : V) (hQ : Fintype.card Q < k) (t : ℕ) : ¬ Dispersed (run A P lab (fun _ => r) t) :=
  fun hd => absurd (card_le_of_reaches ⟨t, hd⟩) (by omega)

/-- The form "an algorithm that solves dispersion needs `⌈log₂ k⌉` bits": it suffices that
there are `k` labels and one node. -/
theorem theorem2_solves [Fintype Q] [Nonempty V] {A : Algo L Q} {P : PortLabelling G}
    (h : Solves A P k) (lab : Fin k ↪ L) : Nat.clog 2 k ≤ Common.bits (S := Q) :=
  theorem2_bits (h lab lab.injective (fun _ => Classical.arbitrary V))

/-- **Anonymous deterministic agents cannot disperse** (the claim of Das et al. 2021's abstract,
a theorem of Molla and Moses): if all the agents start in the same state (no labels), then two
or more agents started on one node are never dispersed. -/
theorem anonymous_impossible (A : Algo Unit Q) (P : PortLabelling G) (r : V) (hk : 2 ≤ k)
    (t : ℕ) : ¬ Dispersed (run A P (fun (_ : Fin k) => ()) (fun _ => r) t) :=
  sticky A P (fun (_ : Fin k) => ()) r (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (fun h => by simp [Fin.ext_iff] at h) rfl t

/-! ## The time lower bounds -/

omit [DecidableEq V] in
/-- An agent stays or crosses one edge. -/
theorem move_fst (P : PortLabelling G) (v : V) (e : Option ℕ) (o : Option (Fin (G.degree v))) :
    (move P v e o).1 = v ∨ G.Adj v (move P v e o).1 := by
  cases o with
  | none => exact Or.inl rfl
  | some p => exact Or.inr (P.adj v p)

theorem step_pos (A : Algo L Q) (P : PortLabelling G) (c : Cfg V Q k) (i : Fin k) :
    (step A P c).pos i = c.pos i ∨ G.Adj (c.pos i) ((step A P c).pos i) :=
  move_fst P _ _ _

/-- After `t` rounds an agent is joined to its start by a walk of length at most `t`. -/
theorem exists_walk_run (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (x : Fin k → V)
    (i : Fin k) : ∀ t, ∃ p : G.Walk (x i) ((run A P lab x t).pos i), p.length ≤ t := by
  intro t
  induction t with
  | zero => exact ⟨Walk.nil, le_refl _⟩
  | succ t ih =>
    obtain ⟨p, hp⟩ := ih
    show ∃ q : G.Walk (x i) ((step A P (run A P lab x t)).pos i), q.length ≤ t + 1
    rcases step_pos A P (run A P lab x t) i with h | h
    · exact ⟨p.copy rfl h.symm, by rw [Walk.length_copy]; omega⟩
    · exact ⟨p.concat h, by rw [Walk.length_concat]; omega⟩

/-- After `t` rounds from the root `r`, every agent is at distance at most `t` from `r`. -/
theorem dist_le_run (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (r : V) (i : Fin k)
    (t : ℕ) : G.dist r ((run A P lab (fun _ => r) t).pos i) ≤ t := by
  obtain ⟨p, hp⟩ := exists_walk_run A P lab (fun _ => r) i t
  exact (dist_le p).trans hp

open Classical in
/-- **Kshemkalyani–Ali Theorem 2.1, any graph**: the `k` agents of a dispersed configuration
reached at round `T` from the root `r` occupy `k` distinct nodes of the ball of radius `T`. -/
theorem card_le_ball [Fintype V] (A : Algo L Q) (P : PortLabelling G) (lab : Fin k → L) (r : V)
    (T : ℕ) (hd : Dispersed (run A P lab (fun _ => r) T)) :
    k ≤ (Finset.univ.filter fun v => G.Reachable r v ∧ G.dist r v ≤ T).card := by
  classical
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.univ.filter
    fun v => G.Reachable r v ∧ G.dist r v ≤ T) (fun i => (run A P lab (fun _ => r) T).pos i)
    (by
      intro i _
      obtain ⟨p, _⟩ := exists_walk_run A P lab (fun _ => r) i T
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨⟨p⟩, dist_le_run A P lab r i T⟩)
    (fun i _ j _ h => hd h)
  simpa using this

/-- With `k = n` agents, a dispersed configuration occupies every node, so every node is within
distance `T` of the root. -/
theorem dist_le_of_dispersed_all [Fintype V] (A : Algo L Q) (P : PortLabelling G)
    (lab : Fin (Fintype.card V) → L) (r : V) (T : ℕ)
    (hd : Dispersed (run A P lab (fun _ => r) T)) (v : V) : G.dist r v ≤ T := by
  have hb : Function.Bijective (run A P lab (fun _ => r) T).pos :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hd, by simp⟩
  obtain ⟨i, rfl⟩ := hb.2 v
  exact dist_le_run A P lab r i T

/-- **`Ω(D)` (Augustine–Moses §3.1)**: on every graph with `n` nodes there is a root `r` (an
end of a diameter) such that every algorithm needs at least `D` rounds to disperse `n` agents
started at `r`. -/
theorem omegaD [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] :
    ∃ r : V, ∀ {L Q : Type*} (A : Algo L Q) (P : PortLabelling G)
      (lab : Fin (Fintype.card V) → L) (T : ℕ),
      Dispersed (run A P lab (fun _ => r) T) → G.diam ≤ T := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  exact ⟨u, fun A P lab T hd => huv ▸ dist_le_of_dispersed_all A P lab u T hd v⟩

/-! ## Kshemkalyani–Ali Theorem 2.1 on the path -/

/-- On the path, a walk from `u` to `v` has length at least `v - u`. -/
theorem path_walk_val_le {n : ℕ} {u v : Fin n} (p : (pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    simp only [Walk.length_cons]
    omega

/-- On the path, rooted at the end `0`, after `t` rounds every agent is at a node `≤ t`. -/
theorem path_val_le_run {n : ℕ} [(pathGraph n).LocallyFinite] (hn : 0 < n) (A : Algo L Q)
    (P : PortLabelling (pathGraph n)) (lab : Fin k → L) (i : Fin k) (t : ℕ) :
    ((run A P lab (fun _ => (⟨0, hn⟩ : Fin n)) t).pos i).val ≤ t := by
  obtain ⟨p, hp⟩ := exists_walk_run A P lab (fun _ => (⟨0, hn⟩ : Fin n)) i t
  have := path_walk_val_le p
  simp at this
  omega

/-- **Kshemkalyani–Ali Theorem 2.1**: on the path with all `k` agents at one end, a dispersed
configuration reached at round `T` has `k ≤ T + 1`, i.e. `T ≥ k − 1`. -/
theorem theorem2_1 {n : ℕ} [(pathGraph n).LocallyFinite] (hn : 0 < n) (A : Algo L Q)
    (P : PortLabelling (pathGraph n)) (lab : Fin k → L) (T : ℕ)
    (hd : Dispersed (run A P lab (fun _ => (⟨0, hn⟩ : Fin n)) T)) : k ≤ T + 1 := by
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
    (t := Finset.range (T + 1)) (fun i => ((run A P lab (fun _ => (⟨0, hn⟩ : Fin n)) T).pos i).val)
    (by
      intro i _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := path_val_le_run hn A P lab i T
      omega)
    (fun i _ j _ h => hd (Fin.ext h))
  simpa using this

/-! ## The witness: the walker algorithm on the path -/

/-- Leave through the port other than the entry port: port `1` if one entered through `0`,
port `0` otherwise. -/
def fwdPort (d : ℕ) (e : Option ℕ) : Option (Fin d) :=
  if e = some 0 then (if h : 1 < d then some ⟨1, h⟩ else none)
  else (if h : 0 < d then some ⟨0, h⟩ else none)

/-- The walker: the state is the number of steps still to walk, initially the label. -/
def walker (k : ℕ) : Algo (Fin k) (Fin k) where
  init ℓ := ℓ
  act q d e _ :=
    if q.val = 0 then (q, none)
    else (⟨q.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩, fwdPort d e)

section Witness

variable {n : ℕ} [(pathGraph n).LocallyFinite] (P : PortLabelling (pathGraph n))

/-- A port of `u` other than the port back to `u - 1` leads to `u + 1`. -/
theorem path_other_port {u : Fin n} (e' p : Fin ((pathGraph n).degree u))
    (he' : (P.neighbour u e').val + 1 = u.val) (hp : p ≠ e') :
    (P.neighbour u p).val = u.val + 1 := by
  have h := P.adj u p
  rw [pathGraph_adj] at h
  rcases h with h | h
  · exact h.symm
  · exfalso
    exact hp (P.injective u (Fin.ext (by omega)))

/-- The entry condition of the walker at `u`: no entry port at the end `0`, and otherwise the
entry port leads back to `u - 1`. -/
def EntryOK (u : Fin n) (e : Option ℕ) : Prop :=
  (u.val = 0 → e = none) ∧
    (0 < u.val → ∃ e' : Fin ((pathGraph n).degree u), e = some e'.val ∧
      (P.neighbour u e').val + 1 = u.val)

/-- At a node that is not the far end, the walker's port leads one step forward. -/
theorem fwdPort_ok {u : Fin n} (hu : u.val + 1 < n) {e : Option ℕ} (he : EntryOK P u e) :
    ∃ p, fwdPort ((pathGraph n).degree u) e = some p ∧ (P.neighbour u p).val = u.val + 1 := by
  have hadj : (pathGraph n).Adj u ⟨u.val + 1, hu⟩ := by rw [pathGraph_adj]; simp
  obtain ⟨pw, hpw⟩ := P.surjective u _ hadj
  have hpos : 0 < (pathGraph n).degree u := lt_of_le_of_lt (Nat.zero_le _) pw.isLt
  by_cases h0 : u.val = 0
  · rw [he.1 h0]
    refine ⟨⟨0, hpos⟩, by simp [fwdPort, hpos], ?_⟩
    have h := P.adj u ⟨0, hpos⟩
    rw [pathGraph_adj] at h
    omega
  · obtain ⟨e', rfl, he'⟩ := he.2 (Nat.pos_of_ne_zero h0)
    have hpw_ne : pw ≠ e' := by
      intro h
      subst h
      rw [hpw] at he'
      simp at he'
      omega
    by_cases hz : e'.val = 0
    · have h1 : 1 < (pathGraph n).degree u := by
        have : pw.val ≠ 0 := fun h => hpw_ne (Fin.ext (by omega))
        omega
      refine ⟨⟨1, h1⟩, by simp [fwdPort, hz, h1], ?_⟩
      exact path_other_port P e' _ he' (fun h => by
        have := congrArg Fin.val h; simp at this; omega)
    · refine ⟨⟨0, hpos⟩, by simp [fwdPort, hz, hpos], ?_⟩
      exact path_other_port P e' _ he' (fun h => hz (by
        have := congrArg Fin.val h; simp at this; omega))

/-- After crossing a forward port, the entry port leads back. -/
theorem entryOK_move {u : Fin n} (p : Fin ((pathGraph n).degree u))
    (hnext : (P.neighbour u p).val = u.val + 1) :
    EntryOK P (P.neighbour u p) (some (P.reverse u (P.neighbour u p) (P.adj u p)).val) := by
  refine ⟨fun h => by omega, fun _ => ⟨P.reverse u (P.neighbour u p) (P.adj u p), rfl, ?_⟩⟩
  rw [P.reverse_neighbour]
  omega

/-- A walker in state `0` stays, and keeps its state and entry port. -/
theorem walker_stay (c : Cfg (Fin n) (Fin k) k) (i : Fin k) (h : (c.st i).val = 0) :
    (step (walker k) P c).pos i = c.pos i ∧ (step (walker k) P c).st i = c.st i ∧
      (step (walker k) P c).entry i = c.entry i := by
  simp [step, localStep, walker, h, move]

/-- A walker in a nonzero state crosses the port chosen by `fwdPort`. -/
theorem walker_go (c : Cfg (Fin n) (Fin k) k) (i : Fin k) (h : (c.st i).val ≠ 0)
    (p : Fin ((pathGraph n).degree (c.pos i)))
    (hp : fwdPort ((pathGraph n).degree (c.pos i)) (c.entry i) = some p) :
    (step (walker k) P c).pos i = P.neighbour (c.pos i) p ∧
      ((step (walker k) P c).st i).val = (c.st i).val - 1 ∧
      (step (walker k) P c).entry i =
        some (P.reverse (c.pos i) (P.neighbour (c.pos i) p) (P.adj _ p)).val := by
  simp [step, localStep, walker, h, hp, move]

/-- The invariant of the walker: the agent with label `ℓ` is at node `min t ℓ` after `t`
rounds, with `ℓ - min t ℓ` steps still to walk, and a correct entry port. -/
theorem walker_inv (hn : 0 < n) (hk : k ≤ n) (lab : Fin k → Fin k) (i : Fin k) :
    ∀ t, ((run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) t).pos i).val = min t (lab i).val ∧
      ((run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) t).st i).val =
        (lab i).val - min t (lab i).val ∧
      EntryOK P ((run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) t).pos i)
        ((run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) t).entry i) := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp [run, start], by simp [run, start, walker], ?_, ?_⟩
    · intro _; rfl
    · intro h; simp [run, start] at h
  | succ t ih =>
    obtain ⟨hpos, hst, hent⟩ := ih
    set c := run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) t with hc
    have hrun : run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) (t + 1) = step (walker k) P c :=
      rfl
    rw [hrun]
    by_cases hle : (lab i).val ≤ t
    · have hm : min t (lab i).val = (lab i).val := min_eq_right hle
      have hm' : min (t + 1) (lab i).val = (lab i).val := min_eq_right (by omega)
      obtain ⟨h1, h2, h3⟩ := walker_stay P c i (by rw [hst, hm]; simp)
      rw [h1, h2, h3, hm']
      exact ⟨by rw [hpos, hm], by rw [hst, hm], hent⟩
    · have hm : min t (lab i).val = t := min_eq_left (by omega)
      have hm' : min (t + 1) (lab i).val = t + 1 := min_eq_left (by omega)
      have hlt : (c.pos i).val + 1 < n := by have := (lab i).isLt; omega
      obtain ⟨p, hp, hnext⟩ := fwdPort_ok P hlt hent
      obtain ⟨h1, h2, h3⟩ := walker_go P c i (by rw [hst, hm]; omega) p hp
      rw [hm']
      refine ⟨by rw [h1, hnext, hpos, hm], by rw [h2, hst, hm]; omega, ?_⟩
      rw [h1, h3]
      exact entryOK_move P p hnext

/-- When every walker is in state `0`, a round changes nothing. -/
theorem walker_step_eq (c : Cfg (Fin n) (Fin k) k) (h : ∀ i, (c.st i).val = 0) :
    step (walker k) P c = c := by
  ext i
  · exact congrArg Fin.val (walker_stay P c i (h i)).1
  · exact congrArg Fin.val (walker_stay P c i (h i)).2.1
  · rw [(walker_stay P c i (h i)).2.2]

/-- **The witness.**  For every port labelling of the path with `n ≥ k` nodes and every
injective labelling of the `k` agents by `Fin k`, the walker started at the end `0` reaches a
dispersed configuration at round `k − 1` and never changes again. -/
theorem walker_disperses (hn : 0 < n) (hk : k ≤ n) (lab : Fin k → Fin k)
    (hlab : Function.Injective lab) :
    Dispersed (run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) (k - 1)) ∧
      ∀ t, k - 1 ≤ t → run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) t =
        run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) (k - 1) := by
  have hmin : ∀ i t, k - 1 ≤ t → min t (lab i).val = (lab i).val := fun i t ht =>
    min_eq_right (by have := (lab i).isLt; omega)
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hi := (walker_inv P hn hk lab i (k - 1)).1
    have hj := (walker_inv P hn hk lab j (k - 1)).1
    rw [hmin i _ le_rfl] at hi
    rw [hmin j _ le_rfl] at hj
    rw [hij] at hi
    exact hlab (Fin.ext (hi.symm.trans hj))
  · intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      show step (walker k) P _ = _
      rw [walker_step_eq P _ (fun i => by
        rw [(walker_inv P hn hk lab i t).2.1, hmin i t ht]; simp)]
      exact ih

/-- **Non-vacuity and tightness of Theorem 2.**  For `1 ≤ k ≤ n`: the walker, with
`bits (Fin k) = ⌈log₂ k⌉` bits, disperses `k` agents from the end of the path with `n` nodes
for every port labelling and every injective labelling; and every algorithm with fewer than `k`
states never disperses them. -/
theorem theorem2_tight (hn : 0 < n) (hk : k ≤ n) :
    Common.bits (S := Fin k) = Nat.clog 2 k ∧
      (∀ lab : Fin k → Fin k, Function.Injective lab →
        DispersesAndStops (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n))) ∧
      (∀ {L' Q' : Type} [Fintype Q'] (A : Algo L' Q') (lab : Fin k → L'),
        Fintype.card Q' < k → ∀ t, ¬ Dispersed (run A P lab (fun _ => (⟨0, hn⟩ : Fin n)) t)) :=
  ⟨Common.bits_fin k, fun lab hlab => ⟨k - 1, walker_disperses P hn hk lab hlab⟩,
    fun A lab hQ t => theorem2_impossible A P lab _ hQ t⟩

/-- **Non-vacuity and tightness of Kshemkalyani–Ali Theorem 2.1.**  The walker disperses at
round `k − 1`, and no algorithm disperses before. -/
theorem theorem2_1_tight (hn : 0 < n) (hk : k ≤ n) (lab : Fin k → Fin k)
    (hlab : Function.Injective lab) :
    Dispersed (run (walker k) P lab (fun _ => (⟨0, hn⟩ : Fin n)) (k - 1)) ∧
      ∀ {L' Q' : Type} (A : Algo L' Q') (lab' : Fin k → L') (T : ℕ),
        Dispersed (run A P lab' (fun _ => (⟨0, hn⟩ : Fin n)) T) → k - 1 ≤ T :=
  ⟨(walker_disperses P hn hk lab hlab).1, fun A lab' T hd => by
    have := theorem2_1 hn A P lab' T hd; omega⟩

end Witness

/-- **Non-vacuity of the `Ω(D)` bound.**  On the path with `m + 1` nodes, with any port
labelling, the walker disperses `m + 1` agents from the end `0` at round `m`, and the far end is
at distance exactly `m`: the bound `T ≥ dist r v` of `dist_le_of_dispersed_all` is attained. -/
theorem dist_path_end (m : ℕ) [(pathGraph (m + 1)).LocallyFinite]
    (P : PortLabelling (pathGraph (m + 1))) :
    (pathGraph (m + 1)).dist ⟨0, by omega⟩ ⟨m, by omega⟩ = m ∧
      Dispersed (run (walker (m + 1)) P id (fun _ => (⟨0, by omega⟩ : Fin (m + 1))) m) := by
  have hdisp := walker_disperses P (k := m + 1) (by omega) le_rfl id Function.injective_id
  simp only [Nat.add_sub_cancel] at hdisp
  refine ⟨le_antisymm ?_ ?_, hdisp.1⟩
  · have h := dist_le_run (walker (m + 1)) P id ⟨0, by omega⟩ ⟨m, by omega⟩ m
    have hpos := (walker_inv P (k := m + 1) (by omega) le_rfl id ⟨m, by omega⟩ m).1
    simp only [id, min_self] at hpos
    have : (run (walker (m + 1)) P id (fun _ => (⟨0, by omega⟩ : Fin (m + 1))) m).pos
        ⟨m, by omega⟩ = ⟨m, by omega⟩ := Fin.ext hpos
    rwa [this] at h
  · obtain ⟨p, hp⟩ := ((pathGraph_connected m).preconnected ⟨0, by omega⟩ ⟨m, by omega⟩
      ).exists_walk_length_eq_dist
    have := path_walk_val_le p
    simp at this
    rw [← hp]
    exact this

/-- The instances of the witness exist: every path carries a port labelling (so the hypotheses
of `theorem2_tight`, `theorem2_1_tight` and `dist_path_end` can be met). -/
theorem path_portLabelling_exists (n : ℕ) :
    ∃ _ : (pathGraph n).LocallyFinite, Nonempty (PortLabelling (pathGraph n)) := by
  classical
  exact ⟨inferInstance, PortLabelling.exists⟩

end MobilityMatters.Papers.DispersionModel
