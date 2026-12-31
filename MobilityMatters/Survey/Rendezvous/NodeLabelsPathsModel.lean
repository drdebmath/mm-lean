module

public import MobilityMatters.Assemble.GraphAgents.NodeLabelledView
public import MobilityMatters.Formalization.Claims.Rendezvous.NodeLabelsPaths
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Rendezvous.Models.Common
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Rendezvous on rings with labelled nodes: the model and the bounds of the two sources

Hub task #6842 (Step-1 contract approved by the coordinator on 24 Dec 2026; it keeps the audit
#882 and the rulings on #104).  This file holds the hand-written leaf model of the variant
`rendezvous/node-labels-paths`, its witnesses, and the sources' time bounds as propositions.
Since 27 Dec 2026 the generated rows have these bounds; before, they left time as `finite`.
**No survey row is proved here.**

## Sources

* [Bourreau2026Optimal] Theorem 1.1, p. 3 (the infinite line, `O(D log* ℓ_min)`), and
  Corollary 1.2, p. 3 (finite paths and cycles, `O(min(n, D log* ℓ_min))`; proof in section 5,
  p. 22).
* [Miller2025Fast] Theorem 5.31, p. 62 (lines, unknown `D`, arbitrary delay,
  `O(D² (log* ℓ)³)`), and section 1.3, p. 5: on finite lines and cycles
  `O(min(n, D² (log* ℓ)³))` for "a slightly modified version of" the algorithm, with no proof
  written there.  Lower bound: Lemma 4.9, p. 28, and Theorem 4.10, p. 29.

`D` is `startDistance` (`d` in the survey), `ℓ` is `sigmaMax`, `ℓ_min` is `sigmaMin 1`.

| source | Lean name | status |
|---|---|---|
| the model (Miller section 1.2; Bourreau p. 3 and section 2.2, p. 9) | `model_node_labels_paths` | DEFINED |
| the survey's assumptions of the variant | `model_node_labels_paths_assumptions` | PROVED |
| Bourreau Corollary 1.2, on rings | `bourreauUpper` | PROVED in `NodeLabels/Assembly.lean` (`bourreauUpper_holds`) |
| Miller Theorem 5.31 in the ring form of section 1.3 | `millerUpper` | PROVED in `NodeLabels/ArvNoD.lean` (`millerUpper_holds`) |
| Miller Lemma 4.9 and Theorem 4.10, in ring form | `millerLowerSimultaneous` | STATED ONLY |
| the same, only for algorithms that meet under every delay | `millerLower` | STATED ONLY |
| row 0, `obligation_Miller2025Fast_node_labels_paths_0` | the claims file | PROVED in `NodeLabels/ArvNoD.lean` |
| row 1, `obligation_Bourreau2026Optimal_node_labels_paths_1` | the claims file | PROVED in `NodeLabels/Assembly.lean` |
| row 2, `obligation_Miller2025Fast_node_labels_paths_2` (known `d`, Miller Theorem 4.2, p. 23) | none at this model | NOT STATED |
| `bourreauUpper` implies row 1 | `generated_of_bourreau` | PROVED (the implication) |
| `bourreauUpper` implies `millerUpper` (a remark, not Miller's algorithm) | `millerUpper_of_bourreauUpper` | PROVED (the implication) |
| `millerLowerSimultaneous` implies `millerLower` | `millerLower_of_simultaneous` | PROVED (the implication) |
| sanity: an admitted instance | `triInst_ok` | PROVED |
| sanity: an algorithm that solves this instance | `toZero_solves` | PROVED |
| sanity: an algorithm that fails on it | `idle_fails` | PROVED |

`toZero` is a witness on one labelled triangle only.  It is not a rendezvous algorithm for all
rings and is evidence for no row.  This file does not prove that one algorithm solves every
admitted instance; that is part of `bourreauUpper`.

## The model

* **Instances** (`NLWorld`): a ring, two agents, visible node labels, any port numbers, any start
  nodes.  The node labels are distinct because the instance type `GraphAgentInstance` carries the
  injectivity of `nodeLabel` as a field; `NLOk` does not repeat it.  The label `0` is allowed; the
  sources use positive labels.  `World` is the subtype of the admitted instances because
  `Bound.bigO` ranges over all of `World`.
* **Agents** (`NLAlgo`): anonymous, deterministic, the same algorithm for both.  An awake agent
  reads the label and the degree of its node and the port by which it entered.  It is told neither
  `n`, nor `d`, nor the delay.  Its state is a natural number, so memory is unbounded, as in both
  sources (Miller p. 2, Bourreau p. 9).
* **Time origin**: rounds are counted from the EARLIER wake-up (Miller section 1.2, p. 2;
  Bourreau Theorem 1.1 and section 2.2, p. 9), not from the later agent as in `composeDelay`.
* **Meeting**: both agents on one node in the same round.  A sleeping agent stands on its start
  node and can be met (Bourreau p. 9).  Crossing inside an edge is not a meeting (Miller p. 2,
  Bourreau p. 3).
* **Measures**: `time` is the least `T` such that for every delay the agents meet in a round
  `≤ T`; `bits` is the length of the largest state an agent takes in the rounds `0, …, time` of
  its own clock; `agents` is `2`, by the problem; `colours` is `0`, since the agents have no
  lights; `degree` is `2`, since the graph is a ring.

## Deviations

* Rings only.  Finite paths (also in Corollary 1.2) and the infinite line (Theorems 1.1, 5.31,
  Lemma 4.9, Theorem 4.10) are NOT FORMALISED: `GraphAgentInstance` is finite, and the variant's
  topology axis is `ring`.
* The radius of `ℓ_min` is `D` itself (`sigmaMin 1`).  The paper writes "within distance `O(D)`";
  its proof takes the minimum over the two balls of radius `D` (p. 20, before Lemma 4.4).
  An existential constant would allow radius `0`, which gives a weaker bound.
* `log*` in the upper bounds is `logStar1 = max 1 log*` (Bourreau footnote 1, p. 3).
* The family's assembler `rendezvousAssumptions` has no `node-ids` line, so the record is built
  by the local `nlAssumptions`.

## For the proof of `bourreauUpper`

Lemma 4.5 of [Bourreau2026Optimal], p. 20, states a meeting by round `T_{α,L} + 7L`, and its text
ends the first case at `T_{α,L} + 6L`.  By a hand check (not in Lean) the constant should be
`T_{α,L} + 8L`: `ZWalk(8R)` lasts `32 R ≤ 2L` rounds, so the first case ends by `T_{α,L} + 7L`,
and the symmetric case adds `τ ≤ 10 D ≤ L`.  The bound `O(L)` is unaffected.
-/

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.NodeLabelledView
open MobilityMatters.Assemble.GraphAgentsArbitraryLabels

/-- What an awake agent reads at its node. -/
structure NLView where
  /-- The label of the current node. -/
  label : ℕ
  /-- The degree of the current node. -/
  deg : ℕ
  /-- The port by which the agent entered the node; `none` before its first move. -/
  entry : Option ℕ

/-- A deterministic algorithm, the same for both agents, with states in `ℕ`. -/
structure NLAlgo where
  /-- The state at wake-up. -/
  init : ℕ
  /-- From the state and the view: the next state, and the port to leave by (`none`: stay). -/
  step : ℕ → NLView → ℕ × Option ℕ

/-- The admitted instances: a ring, two agents, visible node labels.  The labels are distinct by the
type `GraphAgentInstance`. -/
def NLOk (w : GraphAgentInstance) : Prop :=
  letI := w.hAdj
  Graphs.IsRing w.H ∧ w.team = 2 ∧ w.labelsVisible = true

/-- The worlds of the model: the admitted instances. -/
abbrev NLWorld := {w : GraphAgentInstance // NLOk w}

/-- One move from the node `v`, entered by the port `e`: through the port `p` if `v` has it, to the
neighbour and its entry port; otherwise the agent stays and nothing changes. -/
def nlMove (w : GraphAgentInstance) (v : Fin w.n) (e : Option ℕ) :
    Option ℕ → Fin w.n × Option ℕ
  | some p =>
    if h : p < w.G.degree v then
      (w.G.nbr v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩,
        some (w.G.rev v ⟨p, lt_of_lt_of_le h (w.G.degree_le v)⟩).val)
    else (v, e)
  | none => (v, e)

/-- The solo run from `s`, by the agent's own clock: node, entry port, state. -/
def nlRun (a : NLAlgo) (w : GraphAgentInstance) (s : Fin w.n) : ℕ → Fin w.n × Option ℕ × ℕ
  | 0 => (s, none, a.init)
  | t + 1 =>
    let c := nlRun a w s t
    let r := a.step c.2.2 ⟨w.nodeLabel c.1, w.G.degree c.1, c.2.1⟩
    let m := nlMove w c.1 c.2.1 r.2
    (m.1, m.2, r.1)

/-- Node of agent `i` in round `t`, woken in round `wake i`; asleep it stands on its start. -/
def nlPos (a : NLAlgo) (w : GraphAgentInstance) (wake : Fin w.team → ℕ) (t : ℕ)
    (i : Fin w.team) : Fin w.n :=
  (nlRun a w (w.start i) (t - wake i)).1

/-- For every wake-up pattern whose earlier agent wakes in round `0`, all agents stand on one
node in some round `t ≤ T`. -/
def NLMeetsBy (a : NLAlgo) (w : GraphAgentInstance) (T : ℕ) : Prop :=
  ∀ wake : Fin w.team → ℕ, (∃ i, wake i = 0) →
    ∃ t ≤ T, ∀ i j, nlPos a w wake t i = nlPos a w wake t j

/-- The goal: for every wake-up pattern whose earlier agent wakes in round `0`, all agents stand on
one node in some round. -/
def NLSolves (a : NLAlgo) (w : GraphAgentInstance) : Prop :=
  ∀ wake : Fin w.team → ℕ, (∃ i, wake i = 0) →
    ∃ t, ∀ i j, nlPos a w wake t i = nlPos a w wake t j

/-- Rendezvous time, counted from the earlier wake-up: the least bound that holds for every delay
(`0` if there is none; `timeBounded` of the model says that there is one). -/
noncomputable def nlTime (a : NLAlgo) (w : GraphAgentInstance) : ℕ :=
  open Classical in if h : ∃ T, NLMeetsBy a w T then Nat.find h else 0

/-- The length in bits of the largest state either agent takes in the rounds `0, …, nlTime a w` of
its own clock. -/
noncomputable def nlBits (a : NLAlgo) (w : GraphAgentInstance) : ℕ :=
  Finset.univ.sup fun i : Fin w.team =>
    (Finset.range (nlTime a w + 1)).sup fun s => Nat.size (nlRun a w (w.start i) s).2.2

/-- The axes of the variant `node-labels-paths`, as the survey records them. -/
def axes_node_labels_paths : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .labelled
  topology := .ring
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .locallyFinite
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The family's record with the `node-ids` axis, which `rendezvousAssumptions` omits. -/
def nlAssumptions (axes : GraphAgentAxes) : Assumptions :=
  assumptionAlways "direction" (Direction.id axes.direction) ++
    assumptionAlways "dynamics" (dynamicsId axes.dynamics) ++
    assumptionOf "graph-size" (GraphSize.id axes.graphSize) (GraphSize.id .countable) ++
    assumptionOf "ids" (idsId axes.ids) (idsId .anonymous) ++
    assumptionOf "node-ids" (NodeIds.id axes.nodeIds) (NodeIds.id .anonymous) ++
    assumptionOf "start" (Start.id axes.start) (Start.id .delay) ++
    assumptionOf "timing" (Timing.id axes.timing) (Timing.id .async) ++
    assumptionOf "topology" (Topology.id axes.topology) (Topology.id .arbitrary)

/-- **The model of `rendezvous/node-labels-paths`**: two anonymous agents on a ring with distinct
visible node labels, an adversarial delay, and time counted from the earlier wake-up. -/
noncomputable def model_node_labels_paths : Model where
  assumptions := nlAssumptions axes_node_labels_paths
  World := NLWorld
  Algo := NLAlgo
  goal a w := NLSolves a w.1
  Solves a w := NLSolves a w.1
  team w := w.1.team
  size w := w.1.n
  edges w := instanceEdges w.1
  degree _ := 2
  agents _ := 2
  colours _ := 0
  bits a w := nlBits a w.1
  time a w := nlTime a w.1
  timeBounded a w := ∃ T, NLMeetsBy a w.1 T
  startDistance w := startDistance w.1

/-- The model has exactly the assumptions the survey records for the variant. -/
theorem model_node_labels_paths_assumptions : model_node_labels_paths.assumptions = Claims.rendezvous.assumptions_node_labels_paths := by decide

/-- [Bourreau2026Optimal] Corollary 1.2, p. 3, on rings: one algorithm meets on every ring, under
every delay, within `O(min(n, d log* σ_min))` rounds from the earlier wake-up, where `σ_min` is the
smallest node label within distance `d` of a start node.  STATED ONLY. -/
def bourreauUpper : Prop :=
  Claim model_node_labels_paths .finite .finite .finite
    (.bigO fun w => min w.1.n (startDistance w.1 * logStar1 (sigmaMin 1 w.1)))

/-- [Miller2025Fast] Theorem 5.31, p. 62, in the ring form of section 1.3, p. 5: one algorithm that
does not know `d` meets on every ring, under every delay, within `O(min(n, d² (log* σ_max)³))`
rounds, where `σ_max` is the larger label of the start nodes.  STATED ONLY. -/
def millerUpper : Prop :=
  Claim model_node_labels_paths .finite .finite .finite
    (.bigO fun w => min w.1.n (startDistance w.1 ^ 2 * logStar1 (sigmaMax w.1) ^ 3))

/-- [Miller2025Fast] Lemma 4.9, p. 28 (`d = 1`), and Theorem 4.10, p. 29 (known `d > 1`), carried
to rings: for each distance `d`, fixed before the algorithm and so known to it, every algorithm
that meets on all rings at distance `d` under SIMULTANEOUS start needs `Ω(d log* σ_max)` rounds, on
rings with arbitrarily large `log* σ_max`.  STATED ONLY.

Both source results are on the infinite line.  The ring form with `n ≥ d log* σ_max`, where
`min(n, d log* σ_max)` is `d log* σ_max`, is the remark of section 1.3, p. 5, which has no written
proof. -/
def millerLowerSimultaneous : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → ∀ a : NLAlgo,
    (∀ w : NLWorld, startDistance w.1 = d →
      ∃ t : ℕ, ∀ i j, nlPos a w.1 (fun _ => 0) t i = nlPos a w.1 (fun _ => 0) t j) →
    ∀ N : ℕ, ∃ w : NLWorld, startDistance w.1 = d ∧ N ≤ logStar (sigmaMax w.1) ∧
      d * logStar (sigmaMax w.1) ≤ w.1.n ∧
      ∀ t : ℕ, (∀ i j, nlPos a w.1 (fun _ => 0) t i = nlPos a w.1 (fun _ => 0) t j) →
        d * logStar (sigmaMax w.1) ≤ c * t

/-- The lower bound of `millerLowerSimultaneous` for the algorithms that solve the model's problem,
that is, meet under EVERY delay; the bound still holds in the run with simultaneous start.  This is
the form of the approved contract.  It covers fewer algorithms than the source, whose Theorem 4.10
also covers algorithms that work only under simultaneous start.

As there, the ring form with `n ≥ d log* σ_max` is the remark of section 1.3, p. 5; Lemma 4.9 and
Theorem 4.10 are on the infinite line.  STATED ONLY. -/
def millerLower : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → ∀ a : NLAlgo,
    (∀ w : NLWorld, startDistance w.1 = d → NLSolves a w.1) →
    ∀ N : ℕ, ∃ w : NLWorld, startDistance w.1 = d ∧ N ≤ logStar (sigmaMax w.1) ∧
      d * logStar (sigmaMax w.1) ≤ w.1.n ∧
      ∀ t : ℕ, (∀ i j, nlPos a w.1 (fun _ => 0) t i = nlPos a w.1 (fun _ => 0) t j) →
        d * logStar (sigmaMax w.1) ≤ c * t

/-- The source's lower bound implies the one for algorithms that meet under every delay. -/
theorem millerLower_of_simultaneous (h : millerLowerSimultaneous) : millerLower := by
  obtain ⟨c, hc, H⟩ := h
  exact ⟨c, hc, fun d hd a ha =>
    H d hd a fun w hw => ha w hw (fun _ => 0) ⟨⟨0, w.1.hteam⟩, rfl⟩⟩

/-- Bourreau's bound is the generated row 1 (restated with this bound on 27 Dec 2026). -/
theorem generated_of_bourreau (h : bourreauUpper) :
    Claims.rendezvous.obligation_Bourreau2026Optimal_node_labels_paths_1
      model_node_labels_paths model_node_labels_paths_assumptions
      (fun w => logStar1 (sigmaMin 1 w.1)) := h

/-- Remark: Bourreau's bound is at most Miller's, since `σ_min ≤ σ_max` and `log* ≥ 1`.  The
algorithm behind this implication is Bourreau's, not Miller and Pelc's `Arv-noD`, so it is not a
proof of [Miller2025Fast] Theorem 5.31 and row 0 must not be booked from it. -/
theorem millerUpper_of_bourreauUpper (h : bourreauUpper) : millerUpper := by
  obtain ⟨a, h1, h2, h3, ⟨⟨C, hC⟩, hb⟩, h5, h6⟩ := h
  refine ⟨a, h1, h2, h3, ⟨⟨C, fun w => (hC w).trans ?_⟩, hb⟩, h5, h6⟩
  refine Nat.add_le_add_right (Nat.mul_le_mul_left C (min_le_min le_rfl ?_)) C
  exact Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _)
    ((logStar1_mono (sigmaMin_le_sigmaMax 1 w.1)).trans (Nat.le_self_pow three_ne_zero _))

/-! ## Witnesses: the labelled triangle -/

/-- The triangle with ports: port `0` leads to `v + 1`, port `1` to `v - 1`. -/
def triPG : Graphs.AgentsRound.PortGraph (Fin 3) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v p => if p.val = 0 then v + 1 else v - 1
  nbr_inj := by decide
  rev := fun _ p => if p.val = 0 then 1 else 0
  rev_valid := by decide
  rev_spec := by decide

/-- The triangle with the start nodes `0` and `1` and visible node labels; the label of the node `v`
is `v`, the default of the instance type. -/
def triInst : GraphAgentInstance where
  n := 3
  D := 2
  G := triPG
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by omega
  start := fun i => ⟨i.val, by omega⟩
  labels := fun i => i.val
  blackHole := 0
  goodCount := 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0
  labelsVisible := true

/-- The labelled triangle is an admitted instance. -/
theorem triInst_ok : NLOk triInst := by
  have h : Graphs.IsRing (⊤ : SimpleGraph (Fin 3)) :=
    ⟨SimpleGraph.connected_top, fun v => by simp⟩
  exact ⟨h, rfl, rfl⟩

/-- The labelled triangle as a world of the model. -/
def triWorld : NLWorld := ⟨triInst, triInst_ok⟩

/-- Walk by port `0` until the node labelled `0`, then stay.  A witness for `triWorld` only: with
other port numbers or labels it need not reach a node labelled `0`. -/
def toZero : NLAlgo where
  init := 0
  step := fun q v => (q, if v.label = 0 then none else some 0)

/-- The algorithm that never moves. -/
def idleNL : NLAlgo where
  init := 0
  step := fun q _ => (q, none)

/-- On the triangle `toZero` stands on the node `0` from round `2` of its own clock on. -/
theorem toZero_stays (s : Fin 3) (t : ℕ) : (nlRun toZero triInst s (t + 2)).1 = (0 : Fin 3) := by
  induction t with
  | zero => fin_cases s <;> rfl
  | succ t ih =>
    show (nlMove triInst (nlRun toZero triInst s (t + 2)).1 _
      (if (nlRun toZero triInst s (t + 2)).1.val = 0 then none else some 0)).1 = (0 : Fin 3)
    rw [ih]; rfl

/-- `toZero` solves the labelled triangle, under every delay. -/
theorem toZero_solves : model_node_labels_paths.Solves toZero triWorld := by
  intro wake _
  refine ⟨wake (0 : Fin 2) + wake (1 : Fin 2) + 2, ?_⟩
  have key : ∀ i : Fin 2,
      nlPos toZero triInst wake (wake (0 : Fin 2) + wake (1 : Fin 2) + 2) i = (0 : Fin 3) := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, wake (0 : Fin 2) + wake (1 : Fin 2) + 2 - wake i = k + 2 := by
      fin_cases i
      · exact ⟨wake (1 : Fin 2), by simp; omega⟩
      · exact ⟨wake (0 : Fin 2), by simp; omega⟩
    unfold nlPos
    rw [hk]
    exact toZero_stays _ k
  intro i j
  exact (key i).trans (key j).symm

/-- An idle agent stays on its start node. -/
theorem idle_run (w : GraphAgentInstance) (s : Fin w.n) (t : ℕ) :
    (nlRun idleNL w s t).1 = s := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- The idle algorithm does not solve the labelled triangle. -/
theorem idle_fails : ¬ model_node_labels_paths.Solves idleNL triWorld := by
  intro h
  obtain ⟨t, ht⟩ := h (fun _ => 0) ⟨(0 : Fin 2), rfl⟩
  have := ht (0 : Fin 2) (1 : Fin 2)
  unfold nlPos at this
  rw [idle_run, idle_run] at this
  exact absurd this (by decide)

end MobilityMatters.Survey.Rendezvous.Models
