module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Directed port graphs: the engine of the `directed` dispersion variants (12 Nov 2026)

Defect queue item 37 (audit item 1).  The graph-agent engine of `Assemble/GraphAgents.lean` has
only bidirected port graphs (every port has a reverse, and the view gives it), so it read the
value `directed` of the direction axis as undirected.  This engine is the model of
[Italiano2022Directed] (§2, read 12 Nov 2026):

* the graph is an **anonymous port-labelled directed graph**: the out-going ports of a node are
  distinguishable (`DiGraph.head v p`, `p < deg v`), the nodes are not; there are no in-ports and
  an agent **cannot traverse an arc backwards** (a move names an out-port; a name that is not an
  out-port leaves the agent where it is);
* the instances are **strongly connected** with `k ≤ n` agents placed **arbitrarily**; each agent
  has a **unique identifier** from `[0, k + k²)` (the source's `[1, k^{O(1)}]`, the exponent `2`
  as in `LABEL_SPACES`); the nodes have no memory;
* the setting is **synchronous** and fault-free (the variants' axes), so the run is determined by
  the instance (`run`);
* **communication** (the view, `DView`): the agent reads the out-degree of its node, its own
  label and memory, the labels and memories of the co-located agents (the local model), and in
  the **1-hop** model also those of the agents on its out-neighbours, by port;
* the **goal** of dispersion: from some round on the agents are on distinct nodes and stay;
* the **measures**: time in rounds; memory = the bits of the agent's register (a natural number)
  plus the bits of its identifier; the **degree** parameter is the maximum out-degree `Δ_out`, the
  **diameter** the largest directed distance.

The definitions now live in this core layer; the legacy builder is in `DirectedAgents.lean`.
The generated variants use `composeDirected`, definitionally equal to that builder.
Only communication.hHop of the sixteen recorded meanings affects the directed model;
synchrony, unique identifiers, k ≤ n, strong connectivity and no faults are fixed here.
The side builders composeDelay, composeDelayAnon, composeArbitrary, composeDirected,
composeCap and PlaneArbitraryLights.Compose.composeT have closed per-variant equalities
only; no general equality for every parts record and goal has been proved.
For dynamic models, composeCap receives capability literals from the generator DYN_CAPS
table, rather than from communication assumption files; faults remain fixed to NoFaults.
-/

namespace MobilityMatters.Assemble.DirectedAgents

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents (GraphAgentAxes GraphAgentGoal axesToAssumptions)

/-! ## Directed port graphs -/

/-- An anonymous port-labelled directed graph on `Fin n`: the out-degree of every node and the
head of each out-port. -/
structure DiGraph (n : ℕ) where
  /-- the out-degree -/
  deg : Fin n → ℕ
  /-- the head of the out-port `p` of `v` -/
  head : (v : Fin n) → Fin (deg v) → Fin n

/-- `u` is reachable from `v` along arcs. -/
inductive DiGraph.Reach {n : ℕ} (G : DiGraph n) : Fin n → Fin n → Prop
  | refl (v : Fin n) : G.Reach v v
  | step (v : Fin n) (p : Fin (G.deg v)) (u : Fin n) : G.Reach (G.head v p) u → G.Reach v u

/-- Every node reaches every node. -/
def DiGraph.StronglyConnected {n : ℕ} (G : DiGraph n) : Prop := ∀ u v, G.Reach u v

/-- The maximum out-degree `Δ_out`. -/
def DiGraph.maxOut {n : ℕ} (G : DiGraph n) : ℕ := Finset.univ.sup G.deg

/-- The number of arcs. -/
def DiGraph.arcs {n : ℕ} (G : DiGraph n) : ℕ := ∑ v, G.deg v

/-- `u` is reachable from `v` by a walk of `d` arcs. -/
inductive DiGraph.ReachIn {n : ℕ} (G : DiGraph n) : ℕ → Fin n → Fin n → Prop
  | refl (v : Fin n) : G.ReachIn 0 v v
  | step (d : ℕ) (v : Fin n) (p : Fin (G.deg v)) (u : Fin n) :
      G.ReachIn d (G.head v p) u → G.ReachIn (d + 1) v u

/-- The directed distance from `v` to `u` (`0` when `u` is unreachable). -/
noncomputable def DiGraph.dist {n : ℕ} (G : DiGraph n) (v u : Fin n) : ℕ := by
  classical
  exact if h : ∃ d, G.ReachIn d v u then Nat.find h else 0

/-- **The diameter**: the largest directed distance. -/
noncomputable def DiGraph.diameter {n : ℕ} (G : DiGraph n) : ℕ :=
  Finset.univ.sup fun v => Finset.univ.sup fun u => G.dist v u

/-! ## Instances, programs, runs -/

/-- An **instance**: the graph, the team, the start and the identifiers (the adversary's). -/
structure DInstance where
  n : ℕ
  G : DiGraph n
  team : ℕ
  hteam : 1 ≤ team
  start : Fin team → Fin n
  labels : Fin team → ℕ

/-- The instance is **well formed**: strongly connected, `k ≤ n`, distinct identifiers from
`[0, k + k²)`. -/
def InstanceOk (w : DInstance) : Prop :=
  w.G.StronglyConnected ∧ w.team ≤ w.n ∧ Function.Injective w.labels ∧
    ∀ i, w.labels i < w.team + w.team ^ 2

/-- **What an agent reads**: the out-degree of its node, its label and memory, the labels and
memories of the other agents on its node, and (1-hop model) those of the agents on the head of
each out-port. -/
structure DView where
  outDeg : ℕ
  label : ℕ
  own : ℕ
  others : Multiset (ℕ × ℕ)
  hop : List (Multiset (ℕ × ℕ))

/-- **A program**: the initial memory, and the step: the new memory and the out-port to leave by
(`none`: stay).  The same program runs every agent of every team. -/
structure DProgram where
  init : ℕ
  step : DView → ℕ × Option ℕ

/-- A configuration: the node and the memory of every agent. -/
abbrev DConf (w : DInstance) := Fin w.team → Fin w.n × ℕ

/-- The labels and memories of the agents on `v`, but `skip`. -/
noncomputable def agentsAt (w : DInstance) (c : DConf w) (v : Fin w.n) (skip : Option (Fin w.team)) :
    Multiset (ℕ × ℕ) := by
  classical
  exact ((Finset.univ.filter fun j => (c j).1 = v ∧ some j ≠ skip).val).map
    fun j => (w.labels j, (c j).2)

/-- The view of agent `i`. -/
noncomputable def view (hop : Bool) (w : DInstance) (c : DConf w) (i : Fin w.team) : DView where
  outDeg := w.G.deg (c i).1
  label := w.labels i
  own := (c i).2
  others := agentsAt w c (c i).1 (some i)
  hop := if hop then (List.finRange (w.G.deg (c i).1)).map fun p => agentsAt w c (w.G.head (c i).1 p) none
    else []

/-- The node an agent on `v` reaches by naming `p` (only out-ports move it). -/
def moveBy {n : ℕ} (G : DiGraph n) (v : Fin n) : Option ℕ → Fin n
  | none => v
  | some p => if h : p < G.deg v then G.head v ⟨p, h⟩ else v

/-- **One synchronous round**: every agent reads the configuration, then all move. -/
noncomputable def round (hop : Bool) (alg : DProgram) (w : DInstance) (c : DConf w) : DConf w :=
  fun i => (moveBy w.G (c i).1 (alg.step (view hop w c i)).2, (alg.step (view hop w c i)).1)

/-- **The run** of the program on the instance (synchronous and fault-free: determined). -/
noncomputable def run (hop : Bool) (alg : DProgram) (w : DInstance) : ℕ → DConf w
  | 0 => fun i => (w.start i, alg.init)
  | t + 1 => round hop alg w (run hop alg w t)

/-! ## Goal and measures -/

/-- **Dispersed from round `t`**: the agents are on distinct nodes and stay there. -/
def DispersedAt (hop : Bool) (alg : DProgram) (w : DInstance) (t : ℕ) : Prop :=
  Function.Injective (fun i => (run hop alg w t i).1) ∧
    ∀ t' ≥ t, ∀ i, (run hop alg w t' i).1 = (run hop alg w t i).1

/-- **A time bound** `T`: dispersed from some round `≤ T`. -/
def DTimeBound (hop : Bool) (alg : DProgram) (w : DInstance) (T : ℕ) : Prop :=
  ∃ t ≤ T, DispersedAt hop alg w t

/-- The time: the least time bound (`0` when there is none). -/
noncomputable def dTime (hop : Bool) (alg : DProgram) (w : DInstance) : ℕ := by
  classical
  exact if h : ∃ T, DTimeBound hop alg w T then Nat.find h else 0

/-- **A memory bound** `B`: every register of the run has at most `B` bits. -/
def MemBound (hop : Bool) (alg : DProgram) (w : DInstance) (B : ℕ) : Prop :=
  ∀ t i, Nat.size (run hop alg w t i).2 ≤ B

/-- The memory: the least register bound plus the bits of an identifier. -/
noncomputable def dBits (hop : Bool) (alg : DProgram) (w : DInstance) : ℕ := by
  classical
  exact (if h : ∃ B, MemBound hop alg w B then Nat.find h else 0) + Nat.clog 2 (w.team + w.team ^ 2)

/-- If some time bound exists and every round from which the agents are dispersed is at least `t₀`,
then `t₀ ≤ dTime`: the least time bound is attained by a dispersed round, which is at least `t₀`.
Used by the cycle lower-bound rows in `Survey/Dispersion/DirectedRows.lean` and
`DirectedModelRows.lean`, with `cycle_lower` as the `hlate` hypothesis. -/
theorem dTime_ge {hop : Bool} {alg : DProgram} {w : DInstance} (hb : ∃ T, DTimeBound hop alg w T)
    {t₀ : ℕ} (hlate : ∀ t, DispersedAt hop alg w t → t₀ ≤ t) : t₀ ≤ dTime hop alg w := by
  classical
  unfold dTime
  rw [dif_pos hb]
  obtain ⟨t, ht, hd⟩ := Nat.find_spec hb
  exact (hlate t hd).trans ht

/-- A time bound `T` bounds the time: `dTime ≤ T`, since `dTime` is the least time bound.  Used in
`Survey/Dispersion/DirectedBFS.lean` to pass from a bound on the dispersion round to `dTime`. -/
theorem dTime_le {hop : Bool} {alg : DProgram} {w : DInstance} {T : ℕ}
    (h : DTimeBound hop alg w T) : dTime hop alg w ≤ T := by
  classical
  unfold dTime
  rw [dif_pos ⟨T, h⟩]
  exact Nat.find_min' _ h

end MobilityMatters.Assemble.DirectedAgents
