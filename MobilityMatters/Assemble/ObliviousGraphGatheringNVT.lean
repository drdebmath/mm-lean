module

public import MobilityMatters.Assemble.ObliviousGraphGathering
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse

@[expose] public section

/-!
# Gathering by oblivious robots on graphs that are not vertex-transitive, round robin (16 Nov 2026)

Task #51, step 2a (APPROVAL #51 (2/3), 15 Nov 2026).  The network `non-vertex-transitive` of
the family `gathering-oblivious-graphs` ([Cicerone2025NonVertexTransitive]), assembled by a new
engine, additive to `Assemble/ObliviousGraphGathering.lean` (whose `Network` has no value for
it: the engine writes the network into the assumptions itself, `axesToAssumptionsNet`).

* **Instance**: a finite connected graph `G` on the nodes `Fin n` that is **not
  vertex-transitive** (some two nodes are not exchanged by an automorphism), a team `k ≥ 1`,
  and the adversary's start `Fin k → Fin n` ([Cicerone2025NonVertexTransitive] §2: `G` simple,
  connected, finite; towers allowed at the start).
* **Snapshot** (§2: anonymous nodes, disoriented robots, no multiplicity detection): the robot
  sees the graph `G`, the occupied nodes and its own node **up to an automorphism of `G`**: the
  adversary chooses at every activation an automorphism `φ` (the frame), and the robot reads the
  node `z` of its frame as the node `φ z` of `G` (`nframe`).  The view at `z` is the number of
  robots at `φ z`, capped by the multiplicity axis (`cap`; `none`: occupied or not).
* **Rule**: a target node in the frame, from the size, the graph, the robot's own node in the
  frame and the view; the robot moves to its image if it is a neighbour and stays otherwise
  (one edge per move, §2).  One rule for every robot; the team is the instance's.
* **Scheduler**: the ring engine's `Scheduler.allows` (round robin: one fixed cyclic order,
  chosen by the adversary, repeated in every epoch).
* **Time**: epochs to a final configuration, worst case over the admitted executions, as in the
  hypercube engine.
* **`startDistance`**: the largest graph distance between two occupied start nodes,
  `startSpread` (the paper's `∆(C)`, p.3).

## What is proved here
* `startSpread` is positive on a start that is not gathered (`nvt_startDistance_pos`);
* `startSpread` is unbounded on admitted instances (`nvt_startDistance_unbounded`): the path
  `P_{m+3}` is connected and not vertex-transitive (`pathGraph_not_vertexTransitive`), and two
  robots at its ends are `m + 2` apart (`pathGraph_dist_ends`);
* an admitted instance exists (`nvt_admitted_exists`).
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Shared by the new engines -/

/-- The **assumptions** of a variant whose network the ring engine's `Network` does not have:
the axes of `axes` in the order of `axesToAssumptions`, with the network `net` (the field
`axes.network` is not read). -/
def axesToAssumptionsNet (net : String) (axes : GatherAxes) (_ : GatherGoal) : Assumptions :=
  [("direction", axes.direction.id), ("dynamics", axes.dynamics.id),
   ("faults", axes.faults.id), ("initial", axes.initial.id),
   ("multiplicity", multId axes.multiplicity), ("network", net)] ++
  (match axes.order with
   | .roundRobin => [("order", "round-robin")]
   | .arbitrary => []) ++
  [("scheduler", axes.scheduler.id)]

/-- The starts the variant admits, on any type of nodes (as `Initial.ok`). -/
def Initial.okAt {k : ℕ} {V : Type*} : Initial → (Fin k → V) → Prop
  | .arbitrary, _ => True
  | .dispersed, s => Function.Injective s

/-- **The spread of a start**: the largest graph distance between two occupied start nodes
(`∆(C)` of [Cicerone2025NonVertexTransitive] p.3 and [Cicerone2025Gathering] p.4). -/
noncomputable def startSpread {V : Type*} (G : SimpleGraph V) {k : ℕ} (s : Fin k → V) : ℕ :=
  Finset.univ.sup (fun p : Fin k × Fin k => G.dist (s p.1) (s p.2))

theorem dist_le_startSpread {V : Type*} (G : SimpleGraph V) {k : ℕ} (s : Fin k → V)
    (i j : Fin k) : G.dist (s i) (s j) ≤ startSpread G s :=
  Finset.le_sup (f := fun p : Fin k × Fin k => G.dist (s p.1) (s p.2)) (Finset.mem_univ (i, j))

/-- On a connected graph, a start that is not gathered has a positive spread. -/
theorem startSpread_pos {V : Type*} {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    {s : Fin k → V} (h : ¬ Gathered s) : 0 < startSpread G s := by
  simp only [Gathered, not_forall] at h
  obtain ⟨i, j, hij⟩ := h
  exact lt_of_lt_of_le (hG.pos_dist_of_ne hij) (dist_le_startSpread G s i j)

/-- **A walk is at least as long as the change of a `1`-Lipschitz potential.** -/
theorem walk_length_ge_of_lipschitz {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ 1) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i a b c
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    calc |f a - f c| = |(f a - f b) + (f b - f c)| := by ring_nf
      _ ≤ |f a - f b| + |f b - f c| := abs_add_le _ _
      _ ≤ 1 + p.length := add_le_add (hf _ _ h) ih
      _ = p.length + 1 := add_comm _ _

/-- **The distance is at least the change of a `1`-Lipschitz potential.** -/
theorem dist_ge_of_lipschitz {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ 1) {u v : V} (hr : G.Reachable u v) :
    |f u - f v| ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  rw [← hp]
  exact walk_length_ge_of_lipschitz f hf p

/-! ## The engine -/

/-- A graph is **vertex-transitive**: every node is sent to every other by an automorphism. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- An **instance** on a graph that is not vertex-transitive. -/
structure NInstance where
  n : ℕ
  G : SimpleGraph (Fin n)
  connected : G.Connected
  not_vt : ¬ IsVertexTransitive G
  k : ℕ
  one_le : 1 ≤ k
  start : Fin k → Fin n

/-- A **rule**: the target node in the frame, from the size, the graph, the robot's own node in
the frame and the view. -/
structure NRule where
  move : (n : ℕ) → SimpleGraph (Fin n) → Fin n → (Fin n → ℕ) → Fin n

/-- The number of robots at the node `x`. -/
def ncount {n k : ℕ} (c : Fin k → Fin n) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- The **view** through the frame `φ`: at the node `z` of the frame, the robots at `φ z`. -/
def nview (μ : Common.Multiplicity) {n k : ℕ} {G : SimpleGraph (Fin n)} (c : Fin k → Fin n)
    (φ : G ≃g G) : Fin n → ℕ :=
  fun z => cap μ (ncount c (φ z))

/-- The node a robot at `p` moves to: the image of its target if that is a neighbour, else `p`. -/
noncomputable def ndest (μ : Common.Multiplicity) {n k : ℕ} (G : SimpleGraph (Fin n))
    (u : NRule) (c : Fin k → Fin n) (p : Fin n) (φ : G ≃g G) : Fin n :=
  haveI := Classical.propDecidable (G.Adj p (φ (u.move n G (φ.symm p) (nview μ c φ))))
  if G.Adj p (φ (u.move n G (φ.symm p) (nview μ c φ))) then
    φ (u.move n G (φ.symm p) (nview μ c φ)) else p

/-- An **execution** of the rule on the instance under the axes. -/
structure NExecution (axes : GatherAxes) (w : NInstance) (u : NRule) where
  pos : ℕ → Fin w.k → Fin w.n
  active : RoundSchedule (Fin w.k)
  frame : ℕ → Fin w.k → (w.G ≃g w.G)
  start : pos 0 = w.start
  step_active : ∀ t j, j ∈ active t →
    pos (t + 1) j = ndest axes.multiplicity w.G u (pos t) (pos t j) (frame t j)
  step_idle : ∀ t j, j ∉ active t → pos (t + 1) j = pos t j
  sched : axes.scheduler.allows axes.order active

/-- The rule **solves** the instance: the start is admitted and every admitted execution
gathers. -/
def nSolves (axes : GatherAxes) (u : NRule) (w : NInstance) : Prop :=
  axes.initial.okAt w.start ∧ ∀ e : NExecution axes w u, Gathers e.pos

/-- The first round from which the robots are gathered for good, on any type of nodes. -/
noncomputable def gatherRoundOf {k : ℕ} {V : Type*} (pos : ℕ → Fin k → V) : ℕ :=
  sInf {T | ∃ x, ∀ t, T ≤ t → ∀ j, pos t j = x}

/-- The epochs an execution takes to gather. -/
noncomputable def nEpochTime {axes : GatherAxes} {w : NInstance} {u : NRule}
    (e : NExecution axes w u) : ℕ :=
  epochsWithin e.active (gatherRoundOf e.pos)

/-- Every admitted execution gathers within `B` epochs, for some `B`. -/
def nTimeBounded (axes : GatherAxes) (u : NRule) (w : NInstance) : Prop :=
  ∃ B, ∀ e : NExecution axes w u, Gathers e.pos ∧ nEpochTime e ≤ B

/-- The **time**: the least uniform bound on the epochs. -/
noncomputable def nTime (axes : GatherAxes) (u : NRule) (w : NInstance) : ℕ :=
  sInf {B | ∀ e : NExecution axes w u, Gathers e.pos ∧ nEpochTime e ≤ B}

/-- **The assembled model of a variant on graphs that are not vertex-transitive.** -/
noncomputable def assembleNVT (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := axesToAssumptionsNet "non-vertex-transitive" axes goal
  World := NInstance
  Algo := NRule
  goal u w := nSolves axes u w
  Solves u w := nSolves axes u w
  team w := w.k
  size w := w.n
  edges w := Nat.card w.G.edgeSet
  degree w := by classical exact w.G.maxDegree
  diameter w := graphDiameter w.G
  startDistance w := startSpread w.G w.start
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time u w := nTime axes u w
  admits _ w := axes.initial.okAt w.start
  timeBounded u w := nTimeBounded axes u w
  teamAt _ w := w.k

/-- The axes of the variant `non-vertex-transitive-rr` (the network is the engine's). -/
def nvtRrAxes : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  network := .ring
  order := .roundRobin
  scheduler := .sequential

@[simp] theorem assembleNVT_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assembleNVT axes goal).assumptions =
      axesToAssumptionsNet "non-vertex-transitive" axes goal := rfl

theorem assembleNVT_teamAt (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleNVT axes goal).Algo) (w : (assembleNVT axes goal).World) :
    (assembleNVT axes goal).teamAt u w = (assembleNVT axes goal).team w := rfl

theorem assembleNVT_startDistance (axes : GatherAxes) (goal : GatherGoal)
    (w : (assembleNVT axes goal).World) :
    (assembleNVT axes goal).startDistance w = startSpread w.G w.start := rfl

/-! ## Non-vacuity of `startDistance` -/

/-- **Fact 1**: on a start that is not gathered, `startDistance > 0`. -/
theorem nvt_startDistance_pos (axes : GatherAxes) (goal : GatherGoal) (w : NInstance)
    (h : ¬ Gathered w.start) : 0 < (assembleNVT axes goal).startDistance w :=
  startSpread_pos w.connected h

/-- The path is not vertex-transitive (from three nodes on): an automorphism sending the end
`0` to `1` would send the two neighbours `0, 2` of `1` back to two neighbours of `0`, which has
one. -/
theorem pathGraph_not_vertexTransitive (m : ℕ) :
    ¬ IsVertexTransitive (SimpleGraph.pathGraph (m + 3)) := by
  intro h
  obtain ⟨φ, hφ⟩ := h 0 1
  have adj0 : ∀ x : Fin (m + 3), (SimpleGraph.pathGraph (m + 3)).Adj 0 x → x = 1 := by
    intro x hx
    rw [SimpleGraph.pathGraph_adj] at hx
    apply Fin.ext
    simp only [Fin.val_zero, Fin.val_one] at hx ⊢
    omega
  have hs1 : φ.symm 1 = 0 := by rw [← hφ]; simp
  have h10 : (SimpleGraph.pathGraph (m + 3)).Adj 1 0 := by
    rw [SimpleGraph.pathGraph_adj]; simp
  have h12 : (SimpleGraph.pathGraph (m + 3)).Adj 1 ⟨2, by omega⟩ := by
    rw [SimpleGraph.pathGraph_adj]; simp
  have a0 := φ.symm.map_adj_iff.mpr h10
  have a2 := φ.symm.map_adj_iff.mpr h12
  rw [hs1] at a0 a2
  have e : φ.symm 0 = φ.symm ⟨2, by omega⟩ := (adj0 _ a0).trans (adj0 _ a2).symm
  have := φ.symm.injective e
  simp [Fin.ext_iff] at this

/-- The ends of the path `P_{m+3}` are `m + 2` apart (at least). -/
theorem pathGraph_dist_ends (m : ℕ) :
    m + 2 ≤ (SimpleGraph.pathGraph (m + 3)).dist 0 (Fin.last (m + 2)) := by
  have hr : (SimpleGraph.pathGraph (m + 3)).Reachable 0 (Fin.last (m + 2)) :=
    SimpleGraph.pathGraph_connected (m + 2) _ _
  have h := dist_ge_of_lipschitz (G := SimpleGraph.pathGraph (m + 3))
    (fun x => (x.val : ℤ)) (by
      intro u v huv
      rw [SimpleGraph.pathGraph_adj] at huv
      rw [abs_le]; constructor <;> omega) hr
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, zero_sub, abs_neg] at h
  have : ((m + 2 : ℕ) : ℤ) ≤ ((SimpleGraph.pathGraph (m + 3)).dist 0 (Fin.last (m + 2)) : ℤ) := by
    rw [abs_of_nonneg (by positivity)] at h; exact_mod_cast h
  exact_mod_cast this

/-- Two robots at the ends of the path `P_{m+3}`. -/
def pathInstance (m : ℕ) : NInstance where
  n := m + 3
  G := SimpleGraph.pathGraph (m + 3)
  connected := SimpleGraph.pathGraph_connected (m + 2)
  not_vt := pathGraph_not_vertexTransitive m
  k := 2
  one_le := by norm_num
  start := ![0, Fin.last (m + 2)]

theorem pathInstance_admitted (axes : GatherAxes) (m : ℕ) :
    axes.initial.okAt (pathInstance m).start := by
  cases h : axes.initial with
  | arbitrary => trivial
  | dispersed =>
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [pathInstance, Fin.ext_iff]

/-- **Fact 2**: `startDistance` is unbounded on the admitted instances (for every rule). -/
theorem nvt_startDistance_unbounded (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleNVT axes goal).Algo) (N : ℕ) :
    ∃ w, (assembleNVT axes goal).admits u w ∧ N ≤ (assembleNVT axes goal).startDistance w := by
  refine ⟨pathInstance N, pathInstance_admitted axes N, ?_⟩
  show N ≤ startSpread (SimpleGraph.pathGraph (N + 3)) ![0, Fin.last (N + 2)]
  have := dist_le_startSpread (SimpleGraph.pathGraph (N + 3)) ![0, Fin.last (N + 2)] 0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  have := pathGraph_dist_ends N
  omega

/-- **Fact 3**: an admitted instance exists, with a start that is not gathered. -/
theorem nvt_admitted_exists (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleNVT axes goal).Algo) :
    ∃ w, (assembleNVT axes goal).admits u w ∧ ¬ Gathered w.start := by
  refine ⟨pathInstance 0, pathInstance_admitted axes 0, fun h => ?_⟩
  have := h (0 : Fin 2) (1 : Fin 2)
  simp [pathInstance] at this

end MobilityMatters.Assemble.ObliviousGraphGathering
