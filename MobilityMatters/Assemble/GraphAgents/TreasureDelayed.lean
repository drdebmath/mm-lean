module

public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.TreasureHunt.Goal

@[expose] public section

/-!
# Treasure that appears after the start: delayed-target slot semantics (hub task 1364)

The generated model of `treasure-hunt/finite` places the treasure at round 0, and the family
reader `treasureHuntRead` ignores the round (`Family/TreasureHunt/Goal.lean`). Over that model
the finite results are the "easy" problem: [TaShma2014Deterministic] §1.2 p.2, the problem "can be
easily solved, if the treasure is present in the graph when the robot is activated"; its theorem
is about a treasure that appears later. This file is the engine component for the later treasure.

## The three sources

* [TaShma2014Deterministic] Thm 3.2 p.11: if universal exploration sequences of length
  `O(n^θ)` exist for `d`-regular graphs (`d ≥ 3`), there is an infinite strongly universal
  exploration sequence with cover time `O(n^{2θ})` from every suffix; §1.5 p.5 pads a graph to
  degree `n` with self-loops.
* [Xin2007Faster] Thm 4 p.14: for a fixed integer `λ ≫ 1`, cover time `O_λ(n^{θ(1+1/λ)})` under the
  same premise; general graphs by the note on p.5 and Remark 1 p.14.
* [Xin2026Faster] (preprint) Thm 1.1 p.2, Thm 6.1 p.10, Cor 8.1 p.12 ("Delayed treasure hunt ...
  within that many slots after the later activation"), Prop 8.2 p.12 (cubic simulation).

## The component

1. **One hunter.** The team meaning `loneHunter` admits the teams of exactly one agent.
2. **The activation round `t₀` of the treasure** is the adversary's: it is a quantifier of the goal
   (`delayedReadAll`: for every `t₀` the hunter is on the treasure at some round `t ≥ t₀`). The goal
   *from* `t₀` holds at the round `t` when `t₀ ≤ t` and the hunter is on the treasure at `t`
   (`OnTreasureAt`); the goal in a round (`meaning.holdsAt`) reads the hunter's position at that
   round. Time is counted from the **later activation**, `max t₀ (execDelay e)` (Xin2026 Cor 8.1):
   `DelayedTimeBound`, read by the model's `time` and `timeBounded`.
3. **The regular-degree guard** `RegularPortGraph d loops` (with `d = w.D`, the model's `degree`
   measure): every node has exactly `d ≥ 3` ports;
   with `loops = false` no port leads back to its own node (simple `d`-regular graphs), with
   `loops = true` a node may carry a self-loop, which is the padding of TaShma §1.5 p.5. (A port
   graph has at most one self-loop per node: distinct ports lead to distinct neighbours.) It is
   added to the topology meaning of the parts (`regularTopology`).
4. **Theorems.** `delayedRead_zero_iff_treasureHuntRead` (the activation round `0` is the current
   reader, by equivalence, without editing it); `model_satisfiable` (an admitted `3`-regular
   instance, `K₄`, and a program that meets the delayed goal on it); `model_idle_fails` and
   `initial_not_delayed` (non-triviality: the idle program fails, and a walk that is on the
   treasure at round `0` only meets the classical goal but misses a treasure appearing at round 1).

5. **Restated rows.** `UXSPremise d θ` (universal exploration sequences of length `O(n^θ)` for
   `d`-regular graphs) and `DelayedHuntBound` are what the generator patch of the task states the
   three rows with (`ownscratch/lane6/t1364/`), over `model axes_finite parts_finite true`.

`roundMeaning` is the round-sensitive version of the family goal (brief, "Also" item 1): it reads
the same goal on a run, and its `holdsAt` reads the hunter's position at the round. It is offered
as the replacement for `Family/TreasureHunt/Goal.lean` l.56, which this task does not edit.

**Not in scope: the hidden entry port** ("backtracking is not allowed", the open questions
`open_finite_treasure_hunt_0/1/2`). The component could carry it later as a further guard on the
programs (a `compute` that does not read the entry port of `AgentMem`), independent of the
delayed goal here: neither the guard nor the goal of this file reads the entry port.
-/

namespace MobilityMatters.Assemble.GraphAgents.TreasureDelayed

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-! ## The delayed goal on a trajectory -/

/-- The walk `pos` is on the treasure at some round `t ≥ t₀`: it finds a treasure that appears
at the round `t₀`. -/
def DelayedFinds {V : Type*} (pos : ℕ → V) (treasure : V) (t₀ : ℕ) : Prop :=
  ∃ t, t₀ ≤ t ∧ pos t = treasure

/-- The walk finds a treasure appearing at `t₀` within `T` rounds of the **later activation**,
`max t₀ a`, where `a` is the activation round of the hunter ([Xin2026Faster] Cor 8.1 p.12). -/
def DelayedFindsWithin {V : Type*} (pos : ℕ → V) (treasure : V) (t₀ a T : ℕ) : Prop :=
  ∃ t, t₀ ≤ t ∧ t ≤ max t₀ a + T ∧ pos t = treasure

/-- **A treasure present at round `0` is the classical one.** -/
theorem delayedFinds_zero_iff {V : Type*} (pos : ℕ → V) (treasure : V) :
    DelayedFinds pos treasure 0 ↔ Specs.FindsTreasure pos treasure := by
  unfold DelayedFinds Specs.FindsTreasure
  constructor
  · rintro ⟨t, -, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, Nat.zero_le t, ht⟩

/-- A later treasure is harder: finding it from `t₀` finds it from every earlier round. -/
theorem DelayedFinds.mono {V : Type*} {pos : ℕ → V} {treasure : V} {s t₀ : ℕ} (hs : s ≤ t₀)
    (h : DelayedFinds pos treasure t₀) : DelayedFinds pos treasure s := by
  obtain ⟨t, ht, hp⟩ := h
  exact ⟨t, le_trans hs ht, hp⟩

/-- A time bound gives the goal. -/
theorem DelayedFindsWithin.finds {V : Type*} {pos : ℕ → V} {treasure : V} {t₀ a T : ℕ}
    (h : DelayedFindsWithin pos treasure t₀ a T) : DelayedFinds pos treasure t₀ := by
  obtain ⟨t, ht, -, hp⟩ := h
  exact ⟨t, ht, hp⟩

/-- **Non-triviality on trajectories**: a walk that is on the treasure at round `0` and never
again finds the initial treasure, and misses the treasure that appears at round `1`. -/
theorem initial_not_delayed {V : Type*} (pos : ℕ → V) (treasure : V) (h0 : pos 0 = treasure)
    (hrest : ∀ t, 0 < t → pos t ≠ treasure) :
    Specs.FindsTreasure pos treasure ∧ ¬ DelayedFinds pos treasure 1 := by
  refine ⟨⟨0, h0⟩, ?_⟩
  rintro ⟨t, ht, hp⟩
  exact hrest t (by omega) hp

/-! ## The delayed goal on a run of the engine -/

/-- The hunter: the agent `0` of the team. -/
def hunter (a : GraphAgentAlgorithm) : Fin a.program.agents :=
  ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) a.program.hagents⟩

/-- The walk of the hunter in a run. -/
noncomputable def hunterPath {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : ℕ → Fin w.n :=
  fun t => agentPosition e t (hunter a)

/-- **The goal from `t₀` holds at the round `t`**: `t₀ ≤ t` and the hunter is on the treasure at
the round `t`. -/
def OnTreasureAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (t₀ : ℕ)
    (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  t₀ ≤ t ∧ hunterPath e t = w.treasure

/-- The run finds the treasure that appears at the round `t₀`. -/
def delayedRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (t₀ : ℕ)
    (e : GraphAgentExecution a w) : Prop :=
  DelayedFinds (hunterPath e) w.treasure t₀

/-- The run meets the goal from `t₀` in some round. -/
theorem delayedRead_iff {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (t₀ : ℕ)
    (e : GraphAgentExecution a w) : delayedRead t₀ e ↔ ∃ t, OnTreasureAt t₀ e t :=
  Iff.rfl

/-- **The delayed goal**: whatever round `t₀` the adversary chooses for the treasure, the hunter
is on it at some round `t ≥ t₀`. -/
def delayedReadAll {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  ∀ t₀, delayedRead t₀ e

/-- **Theorem (item 4.1): the activation round `0` recovers the current reader.** -/
theorem delayedRead_zero_iff_treasureHuntRead {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : delayedRead 0 e ↔ treasureHuntRead e := by
  unfold delayedRead
  rw [delayedFinds_zero_iff]
  exact Iff.rfl

/-- The delayed goal implies the classical one. -/
theorem treasureHuntRead_of_delayedReadAll {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (h : delayedReadAll e) : treasureHuntRead e :=
  (delayedRead_zero_iff_treasureHuntRead e).1 (h 0)

/-! ## The meanings -/

/-- **The delayed goal of the family**: the goal on a run is `delayedReadAll` (the adversary's
activation round is a quantifier of the goal); the goal in a round reads the hunter's position at
that round. -/
noncomputable def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (GraphAgentFamily.treasureHunt = .blackHoleSearch)
  isExploration := (GraphAgentFamily.treasureHunt = .exploration)
  isRendezvous := (GraphAgentFamily.treasureHunt = .rendezvous)
  holdsAt := fun _ _ _ {_} {w} e t => hunterPath e t = w.treasure
  read := fun _ _ _ _ _ e => delayedReadAll e

/-- **The round-sensitive goal of the family** ("Also" item 1 of the brief): the goal on a run is
the current one (`treasureHuntRead`), the goal in a round reads the hunter's position at that
round, so that a time bound reads the first visit and not round `0`. -/
noncomputable def roundMeaning : Family.Goal.Meaning :=
  { Family.TreasureHunt.Goal.meaning with
    holdsAt := fun _ _ _ {_} {w} e t => hunterPath e t = w.treasure }

/-- The round-sensitive goal reads the same goal on a run as the family's. -/
theorem roundMeaning_read (T : Family.Termination.Meaning) (K : Family.Knowledge.Meaning)
    (Tp : Model.Topology.Meaning) (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (e : GraphAgentExecution a w) :
    roundMeaning.read T K Tp a w e ↔ Family.TreasureHunt.Goal.meaning.read T K Tp a w e :=
  Iff.rfl

/-- The goal of a run is met exactly when the round-sensitive goal holds in some round. -/
theorem roundMeaning_read_iff_exists_holdsAt (T : Family.Termination.Meaning)
    (K : Family.Knowledge.Meaning) (Tp : Model.Topology.Meaning) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (e : GraphAgentExecution a w) :
    roundMeaning.read T K Tp a w e ↔ ∃ t, roundMeaning.holdsAt T K Tp e t :=
  Iff.rfl

/-- **The regular-degree guard**: every node has exactly `d ≥ 3` ports; without `loops` no port
leads back to its node. With `loops` a node may carry one self-loop: the padding of
[TaShma2014Deterministic] §1.5 p.5. -/
structure RegularPortGraph (d : ℕ) (loops : Bool) (w : GraphAgentInstance) : Prop where
  /-- the degree is at least `3` -/
  three_le : 3 ≤ d
  /-- the port bound of the instance is the degree, so the model's `degree` measure reads `d` -/
  D_eq : w.D = d
  /-- every node has exactly `d` ports -/
  degree_eq : ∀ v, w.G.degree v = d
  /-- no self-loop unless the variant allows them -/
  loopFree : loops = false → ∀ v (p : Fin w.D), p.val < w.G.degree v → w.G.nbr v p ≠ v

/-- The topology meaning with the regular-degree guard added: the instance is `d`-regular for
its port bound `d = w.D` (so a model built on it admits every fixed degree `d ≥ 3`, and a claim
fixes `d` through the model's `degree` measure). -/
def regularTopology (base : Model.Topology.Meaning) (loops : Bool) : Model.Topology.Meaning :=
  { base with ok := fun w => base.ok w ∧ RegularPortGraph w.D loops w }

/-- **One hunter**: the team meaning that admits the teams of exactly one agent. -/
def loneHunter : Family.Team.Meaning where
  ok := fun k _ => k = 1

/-- **The parts of the delayed variant**: the parts `X` with the regular-degree guard on the
topology, one hunter, and the delayed goal. -/
noncomputable def delayedParts (X : Parts) (loops : Bool) : Parts :=
  { X with
    topology := regularTopology X.topology loops
    team := loneHunter
    goal := meaning }

/-- **The delayed time bound**: in every admitted run, for every activation round `t₀` of the
treasure, the hunter is on it within `T` rounds of the later activation `max t₀ (execDelay e)`. -/
def DelayedTimeBound (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (T : ℕ) : Prop :=
  ∀ e : GraphAgentExecution a w,
    X.timing.predicate e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∀ t₀, DelayedFindsWithin (hunterPath e) w.treasure t₀ (execDelay e) T

/-- In a delayed time bound the goal holds in a round, from the activation round, within the
bound. -/
theorem DelayedTimeBound.onTreasureAt {X : Parts} {axes : GraphAgentAxes}
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} {h : a.program.agents = w.team} {T : ℕ}
    (hT : DelayedTimeBound X axes a w h T) (e : GraphAgentExecution a w)
    (hs : X.timing.predicate e.sched) (hi : e.conf 0 = X.initialConf w a.program h)
    (ho : X.execOk axes w h e) (t₀ : ℕ) :
    ∃ t, OnTreasureAt t₀ e t ∧ t ≤ max t₀ (execDelay e) + T := by
  obtain ⟨t, ht, hle, hp⟩ := hT e hs hi ho t₀
  exact ⟨t, ⟨ht, hp⟩, hle⟩

/-- **The delayed task**: the program runs one agent per member of the team, is silent when the
variant has no communication, and meets the delayed goal in every admitted run.

Unlike `Parts.graphTask` it does **not** ask for a register bounded on each instance
(`RegBoundedOn`): the hunters of the three sources follow an infinite exploration sequence, so
their position in it (a counter) grows without bound on every instance, and no source bounds the
memory ([TaShma2014Deterministic] §1.2, [Xin2026Faster] §1: the agent knows neither `n` nor when
the treasure appears). With the bound, a hunter would have to settle on one eventually periodic walk
on each instance. The memory measure `bits` of the model is the parts' (it is not read by the
restated rows). -/
def delayedTask (Y : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) : Prop :=
  a.program.agents = w.team ∧ (Y.communication.isNone → a.program.Silent) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      Y.timing.predicate e.sched →
        e.conf 0 = Y.initialConf w a.program h →
        Y.execOk axes w h e →
        delayedReadAll e

/-- The engine's task with the delayed goal implies the delayed task (it only drops the register
bound and the two guards of other families). -/
theorem delayedTask_of_graphTask {Y : Parts} {axes : GraphAgentAxes} {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (h : Y.graphTask axes a w (fun e => delayedReadAll e)) :
    delayedTask Y axes a w :=
  ⟨h.1, h.2.1.1, h.2.2.2.2⟩

/-- **The readings of the delayed variant**: the readings of the delayed parts, with the delayed
task, and the time counted from the later activation. -/
noncomputable def readings (axes : GraphAgentAxes) (X : Parts) (loops : Bool) : Readings :=
  { (delayedParts X loops).readings axes treasureHuntGoal false with
    task := fun a w => delayedTask (delayedParts X loops) axes a w
    time := fun a w => leastTime (DelayedTimeBound (delayedParts X loops) axes a w)
    timeBounded := fun a w =>
      ∃ h : a.program.agents = w.team, ∃ T, DelayedTimeBound (delayedParts X loops) axes a w h T }

/-- **The model of the delayed variant** over the parts `X`, on regular graphs of degree at
least `3` (with self-loops when `loops`). -/
noncomputable def model (axes : GraphAgentAxes) (X : Parts) (loops : Bool) : Model :=
  modelOf axes treasureHuntGoal (readings axes X loops)

/-- An algorithm with a delayed time bound meets the delayed goal in every admitted run. -/
theorem delayedReadAll_of_timeBound {X : Parts} {axes : GraphAgentAxes}
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} {h : a.program.agents = w.team} {T : ℕ}
    (hT : DelayedTimeBound X axes a w h T) (e : GraphAgentExecution a w)
    (hs : X.timing.predicate e.sched) (hi : e.conf 0 = X.initialConf w a.program h)
    (ho : X.execOk axes w h e) : delayedReadAll e :=
  fun t₀ => (hT e hs hi ho t₀).finds

/-! ## The premise and the shape of the restated rows

The three restated rows keep the premise of their sources: universal exploration sequences of
length `O(n^θ)` for `d`-regular graphs (`UXSPremise d θ`). A UXS is read in the convention of the
sources ([TaShma2014Deterministic] §3): at a node entered through the port `p`, the step `x`
leaves through the port `(p + x) mod d`. The sequence must visit every node of every connected
`d`-regular port graph (self-loops allowed) on at most `n` nodes, from every node and every entry
port. -/

/-- One step of an exploration sequence on the instance `w`: at the node `v`, entered through
the port `p`, the robot leaves through the port `(p + x) mod w.D` and arrives through the reverse
port. -/
def uxsStep (w : GraphAgentInstance) (vp : Fin w.n × ℕ) (x : ℕ) : Fin w.n × ℕ :=
  if hq : (vp.2 + x) % w.D < w.D then
    (w.G.nbr vp.1 ⟨(vp.2 + x) % w.D, hq⟩, (w.G.rev vp.1 ⟨(vp.2 + x) % w.D, hq⟩).val)
  else vp

/-- The nodes the exploration sequence `s` visits from the node `v`, entered through `p`. -/
def uxsWalk (w : GraphAgentInstance) (s : List ℕ) (v : Fin w.n) (p : ℕ) : List (Fin w.n) :=
  (s.scanl (uxsStep w) (v, p)).map Prod.fst

/-- `s` is a **universal exploration sequence** for the `d`-regular graphs on at most `n` nodes. -/
def IsUXS (d n : ℕ) (s : List ℕ) : Prop :=
  ∀ w : GraphAgentInstance, w.n ≤ n → RegularPortGraph d true w → w.H.Connected →
    ∀ (v : Fin w.n) (p : ℕ), p < d → ∀ u : Fin w.n, u ∈ uxsWalk w s v p

/-- The real power `x ^ θ`, as `exp (θ log x)` (`1` at `x = 0`, harmless in an `O`-bound). -/
noncomputable def realPow (x θ : ℝ) : ℝ := Real.exp (θ * Real.log x)

/-- The ceiling of `n ^ θ`. -/
noncomputable def ceilPow (n : ℕ) (θ : ℝ) : ℕ := ⌈realPow (n : ℝ) θ⌉₊

/-- **The premise of the three sources**: universal exploration sequences of length `O(n^θ)`
exist for the `d`-regular graphs. -/
def UXSPremise (d : ℕ) (θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∃ s : List ℕ, IsUXS d n s ∧ (s.length : ℝ) ≤ C * realPow (n : ℝ) θ

/-- **The shape of a restated row**: one hunter that, on every admitted instance of degree `d`,
meets the goal of the model and has a time bound, with the time at most `C · f(n) + C`, `n` the
number of nodes, and an admitted instance of degree `d` exists. Over the delayed model the goal is
`delayedReadAll` and the time is counted from the later activation (`DelayedTimeBound`). -/
def DelayedHuntBound (M : Model) (d : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ alg : M.Algo, M.agents alg = 1 ∧ (∃ w, M.admits alg w ∧ M.degree w = d) ∧
    (∀ w, M.admits alg w → M.degree w = d → M.Solves alg w ∧ M.timeBounded alg w) ∧
    ∃ C : ℕ, ∀ w, M.admits alg w → M.degree w = d → M.time alg w ≤ C * f (M.size w) + C

/-! ## Satisfiability and non-triviality, on `K₄` -/

/-- The axes of the variant `finite` of `treasure-hunt` (as generated in
`Survey/TreasureHunt/Models/Finite.lean`). -/
def axesFinite : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .finite
  start := .delay
  help := .none
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The model of the delayed variant of `finite`, on simple regular graphs. -/
noncomputable def modelFinite3 : Model := model axesFinite (partsOf axesFinite treasureHuntGoal) false

/-- The complete graph `K₄` as a port graph: port `p` of `v` leads to `v + p + 1 (mod 4)`. -/
def k4PortGraph : PortGraph (Fin 4) 3 where
  degree := fun _ => 3
  degree_le := by intro v; exact le_rfl
  nbr := fun v p => ⟨(v.val + p.val + 1) % 4, Nat.mod_lt _ (by omega)⟩
  nbr_inj := by decide
  rev := fun _ p => ⟨2 - p.val, by omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- The instance on `K₄`: one hunter on node `0`, the treasure on `treasure`. -/
def k4Instance (treasure : Fin 4) : GraphAgentInstance where
  n := 4
  D := 3
  G := k4PortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := treasure

/-- `K₄` is a simple `3`-regular port graph. -/
theorem k4_regular (treasure : Fin 4) : RegularPortGraph 3 false (k4Instance treasure) where
  three_le := le_rfl
  D_eq := rfl
  degree_eq := fun _ => rfl
  loopFree := fun _ => by
    show ∀ (v : Fin 4) (p : Fin 3), p.val < 3 → k4PortGraph.nbr v p ≠ v
    decide

/-- The `K₄` instances are admitted by the delayed model of `finite`. -/
theorem k4Instance_ok (treasure : Fin 4) :
    (delayedParts (partsOf axesFinite treasureHuntGoal) false).instanceOk axesFinite
      (k4Instance treasure) := by
  refine ⟨?_, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : 1 ≤ 1)
  · trivial
  · intro i
    exact i.isLt
  · trivial
  · exact ⟨(SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 4)).Connected), k4_regular treasure⟩
  · intro _
    exact (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin 4)).Connected)
  · intro _ u v huv
    exact huv.symm
  · rfl
  · exact graphSizeOf_ok_all .finite _
  · rfl

/-- The idle algorithm of one hunter, as an algorithm of the model. -/
noncomputable def idleAlgo : modelFinite3.Algo :=
  ⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩

/-- **Theorem (item 4.2): satisfiability.** The `K₄` instance with the treasure at the start is
admitted, and the hunter that stays there meets the delayed goal: whatever the round the treasure
appears, the hunter is on it. -/
theorem model_satisfiable :
    modelFinite3.admits idleAlgo (k4Instance 0) ∧ modelFinite3.Solves idleAlgo (k4Instance 0) := by
  refine ⟨⟨rfl, k4Instance_ok 0⟩, ?_⟩
  refine ⟨rfl, fun _ => idleProgram_silent 1 le_rfl, ?_⟩
  intro h e _ hinit hok t₀
  refine ⟨t₀, le_rfl, ?_⟩
  have hnf : Common.NoFaults e := hok.1
  have hconst := idle_position_const e (hunter (idleAlgorithm 1 le_rfl)) (fun t => hnf t _) t₀
  show (e.conf t₀ (hunter (idleAlgorithm 1 le_rfl))).1.1 = (k4Instance 0).treasure
  rw [hconst, hinit]
  rfl

/-- **Theorem (item 4.3): non-triviality.** On the `K₄` instance with the treasure away from the
start, the idle hunter does not meet the delayed goal (already for the activation round `0`). -/
theorem model_idle_fails :
    modelFinite3.admits idleAlgo (k4Instance 1) ∧ ¬ modelFinite3.Solves idleAlgo (k4Instance 1) := by
  refine ⟨⟨rfl, k4Instance_ok 1⟩, ?_⟩
  intro hs
  let Y := delayedParts (partsOf axesFinite treasureHuntGoal) false
  have hread := hs.2.2 rfl (Y.idleExecution (k4Instance 1)).toRelaxed
    (Y.idleExecution_isFSync (k4Instance 1)) rfl
    ⟨Y.idleExecution_noFaults (k4Instance 1), fun _ t v => Y.idleExecution_boards _ t v,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ 0
  obtain ⟨t, -, ht⟩ := hread
  have h01 : ¬ ((0 : Fin 4) = 1) := by decide
  exact h01 ht

end MobilityMatters.Assemble.GraphAgents.TreasureDelayed
