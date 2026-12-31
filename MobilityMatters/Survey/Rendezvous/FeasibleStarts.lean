module

public import MobilityMatters.Assemble.GraphAgents.Delay.AtLeastDistance
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Models.Anonymous

@[expose] public section

/-!
# Feasible starts of anonymous rendezvous (hub task #105, step 2, 8 Dec 2026)

NOT GENERATED.  New, additive module (contract of task #105, approved by the coordinator's ruling
of 8 Dec 2026, Q1–Q3 and conditions (a)–(e)).  Every existing model (`model_anonymous`,
`model_anonymous_trees_simultaneous`, `model_anonymous_far`,
`model_anonymous_trees_simultaneous_feasible`) is unchanged; this file only adds definitions.

**Why.**  `model_anonymous` admits two anonymous agents at symmetric start nodes with delay `0`, from
which no deterministic algorithm meets (`no_algorithm_meets_anonymous`,
`Survey/Rendezvous/Proofs.lean`, untouched), so its rows are false or vacuous (contract of
task #879).  The sources read their results on the feasible starts only:

* [Czyzowicz2012Forget] p.3 (after Lemma 1): an algorithm solves rendezvous "for any initial
  positions that are not symmetric", `V(u) ≠ V(v)`, for every delay `τ`; Lemma 1: equal views make
  rendezvous impossible with simultaneous start.  Read by `model_anonymous_nonsym`.
* [Pelc2019Time] Definition 3.1 (PDF p.5), Lemma 3.1 (p.5) and Corollary 3.1 (PDF p.9): the
  space-time initial configuration `[(u, v), δ]` is feasible iff `u, v` are nonsymmetric, or they
  are symmetric and `δ ≥ Shrink(u, v)`.  The condition depends on the delay, a quantity of the run,
  so it restricts the runs and not the instances: `model_anonymous_feasible`, built by
  `composeDelayAnonOn` with the run predicate `FeasibleRun`, which reads the delay **between the
  agents**, `execDelay e - firstWake e`.  `composeDelayAnonFar` is the case `R w f δ := d ≤ δ` of
  `composeDelayAnonOn` (`composeDelayAnonFar_eq_on`); it reads `execDelay e` alone, the later
  wake-up round, so it also admits runs in which both agents wake together at a round `≥ d`
  (finding of this task, posted as a note; `model_anonymous_far` is unchanged).  Since
  `Shrink ≤ dist` (`shrink_le_startDistance`), a delay `≥ d` between the agents is feasible
  (`feasibleDelay_of_startDistance_le`).

**Two agents.**  The team axis of the variant is `any`; the rendezvous task requires a team of
two (`X.goal.isRendezvous → w.team = 2` in the task).  `SymmetricStarts` and `shrink` are about the
start nodes of agents `0` and `1`, and the rows read on these models are two-agent rows.

**Views.**  `portTrace G u α` records, at every step of the port sequence `α` followed from `u`,
the degree of the current node and the entry port at the next node (`none` when the port does not
exist at the node, in which case the agent stays), and the degree of the last node: the view
`V(u)` of [Czyzowicz2012Forget] p.3 is determined by these traces, and two nodes have equal views
iff all their traces agree (`EqualViews`).  `EqualViews.step`: equal traces are preserved by one
common port step.

**Not formalised.**  The precondition "even with simultaneous start" of the lower bound of
[Czyzowicz2012Forget] (row `obligation_lb_Czyzowicz2012Forget_anonymous_0`): no delay-0 sibling
model (ruling Q2 of 8 Dec 2026).  The time `(n+τ)^{O(n+τ)}` of [Pelc2019Time] (`τ` is not a
model quantity).

| paper | Lean | status |
|---|---|---|
| port sequences, views ([Czyzowicz2012Forget] p.3) | `portStep`, `portTrace`, `portWalk`, `EqualViews` | DEFINED |
| equal views survive a common port step | `EqualViews.step`, `EqualViews.walk` | PROVED |
| symmetric start nodes (p.3) | `SymmetricStarts` | DEFINED |
| `Shrink(u, v)` ([Pelc2019Time] Def 3.1) | `shrink` | DEFINED |
| `Shrink ≤ dist` (Def 3.1, `α` empty) | `shrink_le_startDistance` | PROVED |
| feasible delay (Cor 3.1) | `FeasibleDelay` | DEFINED |
| readings over the runs `R w (firstWake e) (execDelay e)` | `Parts.taskDOn`, … , `composeDelayAnonOn` | DEFINED |
| `composeDelayAnonFar` as a special case | `composeDelayAnonFar_eq_on` | PROVED |
| the models | `model_anonymous_nonsym`, `model_anonymous_feasible` | DEFINED |
| the two-node path is symmetric, `Shrink = 1`, excluded from `model_anonymous_nonsym` | `symmetricStarts_twoPath`, `shrink_twoPath`, `model_anonymous_nonsym_not_solves_twoPath` | PROVED |
| the 3-node path, leaf and centre, is not symmetric | `pathLeafCentre`, `not_symmetricStarts_pathLeafCentre` | PROVED |

Every row read on these models stays STATED ONLY (the rebinding is the coordinator's generator
step 2b).
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgentsDelay
noncomputable section

/-- **The first wake-up round** of a run: the first round in which some agent acts (`0` if none
ever acts).  With `execDelay e`, the round by which every agent has acted, the delay between the
two agents of a delayed synchronous run is `execDelay e - firstWake e` ([Pelc2019Time] §2: "the
agent that wakes up later starts `δ` rounds after the earlier one"). -/
noncomputable def firstWake {ι : Type*} {sys : Common.System ι} {S : Type*}
    {alg : Common.Algorithm sys S} (e : Common.RelaxedExecution sys alg) : ℕ := by
  classical
  exact if h : ∃ t, ∃ i, i ∈ e.sched t then Nat.find h else 0

/-- The registers the agents hold, over the delayed runs whose delay satisfies `R`. -/
def Parts.usedRegsDOn (X : Parts) (axes : GraphAgentAxes) (R : GraphAgentInstance → ℕ → ℕ → Prop)
    (w : GraphAgentInstance) (p : GraphAgentProgram) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync (X.schedule e) ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ R w (firstWake e) (execDelay e) ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

/-- The register is bounded over the delayed runs whose delay satisfies `R`. -/
def Parts.RegBoundedOnDOn (X : Parts) (axes : GraphAgentAxes) (R : GraphAgentInstance → ℕ → ℕ → Prop)
    (w : GraphAgentInstance) (p : GraphAgentProgram) : Prop :=
  BddAbove (p.regBits '' X.usedRegsDOn axes R w p)

/-- **The task, over the delayed runs whose delay satisfies `R`.** -/
def Parts.taskDOn (X : Parts) (axes : GraphAgentAxes) (R : GraphAgentInstance → ℕ → ℕ → Prop)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (read : GraphAgentExecution a w → Prop) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ X.RegBoundedOnDOn axes R w a.program) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      IsDelayedFSync e.sched →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        R w (firstWake e) (execDelay e) →
        read e

/-- **The uniform bound on the time, over the delayed runs whose delay satisfies `R`**, from the
start of the later agent. -/
def Parts.TimeBoundDOn (X : Parts) (axes : GraphAgentAxes) (R : GraphAgentInstance → ℕ → ℕ → Prop)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    IsDelayedFSync e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    R w (firstWake e) (execDelay e) →
    ∃ r ≤ execDelay e + t, X.holdsAt e r

/-- **The time**: the least uniform bound over the delayed runs whose delay satisfies `R`. -/
noncomputable def Parts.instanceTimeDOn (X : Parts) (axes : GraphAgentAxes)
    (R : GraphAgentInstance → ℕ → ℕ → Prop)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : ℕ := by
  classical
  exact
    if h : a.program.agents = w.team then
      if h2 : ∃ t : ℕ, X.TimeBoundDOn axes R a w h t then Nat.find h2 else 0
      else 0

/-- The memory contents the agents take, over the delayed runs whose delay satisfies `R`. -/
noncomputable def Parts.usedMemoryDOn (X : Parts) (axes : GraphAgentAxes)
    (R : GraphAgentInstance → ℕ → ℕ → Prop) (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates × Option (Fin w.D)) := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync e.sched ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ R w (firstWake e) (execDelay e) ∧
        X.memoryHorizon e t ∧
        ((e.conf t i).2, (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry) = x

/-- The register bits, over the delayed runs whose delay satisfies `R`. -/
noncomputable def Parts.registerBitsDOn (X : Parts) (axes : GraphAgentAxes)
    (R : GraphAgentInstance → ℕ → ℕ → Prop) (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  sSup (p.regBits '' X.usedRegsDOn axes R w p)

/-- The memory measure, over the delayed runs whose delay satisfies `R`. -/
noncomputable def Parts.instanceBitsDOn (X : Parts) (axes : GraphAgentAxes)
    (R : GraphAgentInstance → ℕ → ℕ → Prop) (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemoryDOn axes R w p).card +
    X.registerBitsDOn axes R w p

/-- **The anonymous delayed model over the runs whose delay satisfies `R`**: `composeDelayAnon`
with the task, the time and the memory read on the runs `e` with `R w (firstWake e) (execDelay e)`
only, and the initial distance `startDistance` of `GraphAgentsArbitraryLabels` (as `composeDelayAnonFar`). -/
def composeDelayAnonOn (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts)
    (R : GraphAgentInstance → ℕ → ℕ → Prop) : Model :=
  { compose axes goal false X with
    goal := fun alg w => X.taskDOn axes R alg.1 w (fun e => X.read alg.1 w e)
    Solves := fun alg w => X.taskDOn axes R alg.1 w (fun e => X.read alg.1 w e)
    bits := fun alg w => X.instanceBitsDOn axes R w alg.1.program
    time := fun alg w => X.instanceTimeDOn axes R alg.1 w
    timeBounded := fun alg w =>
      ∃ h : alg.1.program.agents = w.team, ∃ t, X.TimeBoundDOn axes R alg.1 w h t
    startDistance := GraphAgentsArbitraryLabels.startDistance }

/-- **`composeDelayAnonFar` is `composeDelayAnonOn` with the delays at least the initial
distance** (ruling Q3 of 8 Dec 2026). -/
theorem composeDelayAnonFar_eq_on (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    composeDelayAnonFar axes goal X =
      composeDelayAnonOn axes goal X
        (fun w _ δ => GraphAgentsArbitraryLabels.startDistance w ≤ δ) :=
  rfl

end
end MobilityMatters.Assemble.GraphAgents.Compose

namespace MobilityMatters.Survey.Rendezvous.FeasibleStarts

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble MobilityMatters.Assemble.GraphAgents

variable {V : Type*} {D : ℕ}

/-- **One port step**: from `v`, take the port `p` if `v` has it, otherwise stay. -/
def portStep (G : PortGraph V D) (v : V) (p : ℕ) : V :=
  if h : p < G.degree v then G.nbr v ⟨p, lt_of_lt_of_le h (G.degree_le v)⟩ else v

/-- The port through which the step `portStep G v p` enters its node (`none` if `v` has no port
`p`). -/
def entryPort (G : PortGraph V D) (v : V) (p : ℕ) : Option ℕ :=
  if h : p < G.degree v then some (G.rev v ⟨p, lt_of_lt_of_le h (G.degree_le v)⟩).val else none

/-- **The trace of a port sequence** from `u`: at every step the degree of the current node and
the entry port at the next node, then the degree of the last node ([Czyzowicz2012Forget] p.3,
views). -/
def portTrace (G : PortGraph V D) : V → List ℕ → List (ℕ × Option ℕ)
  | v, [] => [(G.degree v, none)]
  | v, p :: ps => (G.degree v, entryPort G v p) :: portTrace G (portStep G v p) ps

/-- **The node reached** by following the port sequence `α` from `u` (`α(u)` of [Pelc2019Time]). -/
def portWalk (G : PortGraph V D) : V → List ℕ → V
  | v, [] => v
  | v, p :: ps => portWalk G (portStep G v p) ps

/-- **Equal views** ([Czyzowicz2012Forget] p.3): every port sequence gives the same trace from `u`
and from `v`. -/
def EqualViews (G : PortGraph V D) (u v : V) : Prop :=
  ∀ α : List ℕ, portTrace G u α = portTrace G v α

/-- **Equal views survive one common port step** (ruling condition (b)). -/
theorem EqualViews.step {G : PortGraph V D} {u v : V} (h : EqualViews G u v) (p : ℕ) :
    EqualViews G (portStep G u p) (portStep G v p) := by
  intro α
  have h' := h (p :: α)
  simp only [portTrace, List.cons.injEq] at h'
  exact h'.2

/-- Equal views survive a common port sequence. -/
theorem EqualViews.walk {G : PortGraph V D} : ∀ (α : List ℕ) {u v : V}, EqualViews G u v →
    EqualViews G (portWalk G u α) (portWalk G v α)
  | [], _, _, h => h
  | p :: ps, _, _, h => EqualViews.walk ps (h.step p)

/-- Nodes with equal views have the same degree. -/
theorem EqualViews.degree_eq {G : PortGraph V D} {u v : V} (h : EqualViews G u v) :
    G.degree u = G.degree v := by
  have h' := h []
  simp only [portTrace, List.cons.injEq, Prod.mk.injEq] at h'
  exact h'.1.1

/-- **Symmetric start nodes** ([Czyzowicz2012Forget] p.3, [Pelc2019Time] §2): the team has two
agents at least, and the start nodes of agents `0` and `1` have equal views. -/
def SymmetricStarts (w : GraphAgentInstance) : Prop :=
  ∃ h : 2 ≤ w.team, EqualViews w.G (w.start ⟨0, by omega⟩) (w.start ⟨1, h⟩)

/-- **`Shrink`** ([Pelc2019Time] Definition 3.1, PDF p.5): the least distance in the underlying
graph between the nodes reached from the start nodes of agents `0` and `1` by a common port
sequence; the set is nonempty (`α = []` gives the distance of the starts).  `0` when the team has
fewer than two agents. -/
noncomputable def shrink (w : GraphAgentInstance) : ℕ :=
  if h : 2 ≤ w.team then
    sInf {d | ∃ α : List ℕ,
      w.H.dist (portWalk w.G (w.start ⟨0, by omega⟩) α) (portWalk w.G (w.start ⟨1, h⟩) α) = d}
  else 0

/-- The set of `shrink` is nonempty. -/
theorem shrink_set_nonempty (w : GraphAgentInstance) (h : 2 ≤ w.team) :
    {d | ∃ α : List ℕ,
      w.H.dist (portWalk w.G (w.start ⟨0, by omega⟩) α)
        (portWalk w.G (w.start ⟨1, h⟩) α) = d}.Nonempty :=
  ⟨_, [], rfl⟩

/-- `Shrink(u, v) ≤ dist(u, v)` ([Pelc2019Time] Definition 3.1, the empty sequence). -/
theorem shrink_le_dist (w : GraphAgentInstance) (h : 2 ≤ w.team) :
    shrink w ≤ w.H.dist (w.start ⟨0, by omega⟩) (w.start ⟨1, h⟩) := by
  unfold shrink
  simp only [h, ↓reduceDIte]
  exact Nat.sInf_le ⟨[], rfl⟩

/-- **`Shrink ≤ d`**: `shrink` is at most the initial distance `startDistance`. -/
theorem shrink_le_startDistance (w : GraphAgentInstance) :
    shrink w ≤ GraphAgentsArbitraryLabels.startDistance w := by
  by_cases h : 2 ≤ w.team
  · refine (shrink_le_dist w h).trans ?_
    unfold GraphAgentsArbitraryLabels.startDistance
    exact Finset.le_sup (f := fun ij : Fin w.team × Fin w.team => w.H.dist (w.start ij.1)
      (w.start ij.2)) (Finset.mem_univ ((⟨0, by omega⟩, ⟨1, h⟩) : Fin w.team × Fin w.team))
  · unfold shrink
    simp only [h, ↓reduceDIte]
    exact Nat.zero_le _

/-- **A feasible delay** ([Pelc2019Time] Corollary 3.1, PDF p.9): the start nodes are not
symmetric, or the delay is at least `Shrink`. -/
def FeasibleDelay (w : GraphAgentInstance) (δ : ℕ) : Prop :=
  ¬ SymmetricStarts w ∨ shrink w ≤ δ

/-- A delay at least the initial distance is feasible. -/
theorem feasibleDelay_of_startDistance_le {w : GraphAgentInstance} {δ : ℕ}
    (h : GraphAgentsArbitraryLabels.startDistance w ≤ δ) : FeasibleDelay w δ :=
  Or.inr ((shrink_le_startDistance w).trans h)

/-- Every delay is feasible from nonsymmetric start nodes. -/
theorem feasibleDelay_of_not_symmetric {w : GraphAgentInstance} (h : ¬ SymmetricStarts w)
    (δ : ℕ) : FeasibleDelay w δ :=
  Or.inl h

/-- **A feasible run**: the delay between the two agents, the round `δ` by which both have woken
minus the first wake-up round `f`, is feasible. -/
def FeasibleRun (w : GraphAgentInstance) (f δ : ℕ) : Prop :=
  FeasibleDelay w (δ - f)

/-! ### The two-node path: symmetric, `Shrink = 1` -/

/-- On the two-node path every port sequence gives the same trace from both nodes. -/
theorem twoPath_trace : ∀ (α : List ℕ) (u v : Fin 2),
    portTrace ComposeFacts.twoPathPortGraph u α = portTrace ComposeFacts.twoPathPortGraph v α
  | [], _, _ => rfl
  | p :: ps, u, v => by
    simp only [portTrace]
    rw [twoPath_trace ps (portStep _ u p) (portStep _ v p)]
    rfl

/-- On the two-node path a common port sequence keeps two distinct nodes distinct. -/
theorem twoPath_walk_ne : ∀ (α : List ℕ) (u v : Fin 2), u ≠ v →
    portWalk ComposeFacts.twoPathPortGraph u α ≠ portWalk ComposeFacts.twoPathPortGraph v α
  | [], _, _, h => h
  | p :: ps, u, v, h => by
    apply twoPath_walk_ne ps
    unfold portStep
    have hd : ∀ x : Fin 2, ComposeFacts.twoPathPortGraph.degree x = 1 := fun _ => rfl
    by_cases hp : p < 1
    · simp only [hd, hp, ↓reduceDIte]
      intro he
      apply h
      have he' := congrArg Fin.val he
      simp only [ComposeFacts.twoPathPortGraph] at he'
      have := u.isLt
      have := v.isLt
      exact Fin.ext (by omega)
    · simp only [hd, hp, ↓reduceDIte]
      exact h

/-- **The start nodes of the two-node path are symmetric.** -/
theorem symmetricStarts_twoPath : SymmetricStarts ComposeFacts.twoPathInstance :=
  ⟨le_rfl, fun α => twoPath_trace α _ _⟩

/-- **`Shrink = 1` on the two-node path.** -/
theorem shrink_twoPath : shrink ComposeFacts.twoPathInstance = 1 := by
  have hd : ∀ α : List ℕ,
      ComposeFacts.twoPathInstance.H.dist
        (portWalk ComposeFacts.twoPathInstance.G (ComposeFacts.twoPathInstance.start ⟨0, Nat.zero_lt_two⟩) α)
        (portWalk ComposeFacts.twoPathInstance.G
          (ComposeFacts.twoPathInstance.start ⟨1, Nat.one_lt_two⟩) α)
        = 1 := by
    intro α
    rw [SimpleGraph.dist_eq_one_iff_adj]
    exact twoPath_walk_ne α _ _ (Fin.ne_of_val_ne (by decide))
  have h2 : 2 ≤ ComposeFacts.twoPathInstance.team := le_rfl
  unfold shrink
  simp only [h2, ↓reduceDIte]
  apply le_antisymm
  · exact Nat.sInf_le ⟨[], hd []⟩
  · exact le_csInf ⟨1, [], hd []⟩ (fun d ⟨α, hα⟩ => hα ▸ (hd α).ge)

/-! ### The 3-node path, one agent at a leaf and one at the centre -/

/-- The port graph of the path `0 - 1 - 2`: the leaves have the port `0`, the centre `1` has the
port `0` to `0` and the port `1` to `2`. -/
def pathLeafCentrePortGraph : PortGraph (Fin 3) 2 where
  degree := fun v => if v.val = 1 then 2 else 1
  degree_le := fun v => by split_ifs <;> omega
  nbr := fun v p => ⟨if v.val = 1 then (if p.val = 0 then 0 else 2) else 1, by split_ifs <;> omega⟩
  nbr_inj := by decide
  rev := fun v _ => ⟨if v.val = 2 then 1 else 0, by split_ifs <;> omega⟩
  rev_valid := by decide
  rev_spec := by decide

/-- **The 3-node path with one anonymous agent at the leaf `0` and one at the centre `1`**
(non-vacuity witness, contract (3/3) (i) and (iii); #880 W2). -/
def pathLeafCentre : GraphAgentInstance where
  n := 3
  D := 2
  G := pathLeafCentrePortGraph
  H := SimpleGraph.pathGraph 3
  hAdj := fun _ _ => decidable_of_iff _ SimpleGraph.pathGraph_adj.symm
  compat := by
    intro v w
    rw [SimpleGraph.pathGraph_adj]
    revert v w
    decide
  team := 2
  hteam := by decide
  start := fun i => ⟨i.val, by omega⟩
  labels := fun _ => 0
  blackHole := 0
  goodCount := 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- **The start nodes of `pathLeafCentre` are not symmetric**: their degrees differ. -/
theorem not_symmetricStarts_pathLeafCentre : ¬ SymmetricStarts pathLeafCentre := by
  rintro ⟨_, h⟩
  have h' : pathLeafCentrePortGraph.degree 0 = pathLeafCentrePortGraph.degree 1 := h.degree_eq
  exact absurd h' (by decide)

end MobilityMatters.Survey.Rendezvous.FeasibleStarts

namespace MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.FeasibleStarts

/-- **`anonymous` on nonsymmetric starts** ([Czyzowicz2012Forget] p.3): `model_anonymous` without
the instances whose start nodes are symmetric; every delay is kept. -/
noncomputable def model_anonymous_nonsym : Model :=
  model_anonymous.excluding fun _ w => ¬ SymmetricStarts w

/-- `model_anonymous_nonsym` has the same assumptions as `model_anonymous`: the exclusion of symmetric starts only removes instances and changes no assumption (holds by `rfl`). -/
theorem model_anonymous_nonsym_assumptions :
    model_anonymous_nonsym.assumptions = model_anonymous.assumptions := rfl

/-- **`anonymous` on feasible space-time starts** ([Pelc2019Time] Corollary 3.1, PDF p.9): the
task, the time and the memory read on the runs whose delay between the two agents (the later
wake-up round minus the earlier one) is feasible (`FeasibleRun`). -/
noncomputable def model_anonymous_feasible : Model :=
  Assemble.GraphAgents.Compose.composeDelayAnonOn axes_anonymous familyGoal parts_anonymous
    FeasibleRun

/-- `model_anonymous_feasible` has the same assumptions as `model_anonymous`: only the runs read are restricted, not the assumptions (holds by `rfl`). -/
theorem model_anonymous_feasible_assumptions :
    model_anonymous_feasible.assumptions = model_anonymous.assumptions := rfl

/-- `model_anonymous_feasible` admits the same algorithms and instances as `model_anonymous`: feasibility restricts the runs, not the instances (holds by `rfl`). -/
theorem model_anonymous_feasible_admits :
    model_anonymous_feasible.admits = model_anonymous.admits := rfl

/-- `model_anonymous_feasible` measures the initial distance with `GraphAgentsArbitraryLabels.startDistance` (holds by `rfl`). -/
theorem model_anonymous_feasible_startDistance :
    model_anonymous_feasible.startDistance = Assemble.GraphAgentsArbitraryLabels.startDistance :=
  rfl

/-- **Sanity (iv)**: the two-node path (symmetric starts, `Shrink = 1`) is excluded from
`model_anonymous_nonsym`: no algorithm is admitted or meets there. -/
theorem model_anonymous_nonsym_not_admits_twoPath (alg : model_anonymous_nonsym.Algo) :
    ¬ model_anonymous_nonsym.admits alg ComposeFacts.twoPathInstance :=
  fun h => h.2 symmetricStarts_twoPath

/-- No algorithm solves `model_anonymous_nonsym` on the two-node path: its start nodes are symmetric (`symmetricStarts_twoPath`), so the instance is excluded from the model. -/
theorem model_anonymous_nonsym_not_solves_twoPath (alg : model_anonymous_nonsym.Algo) :
    ¬ model_anonymous_nonsym.Solves alg ComposeFacts.twoPathInstance :=
  fun h => h.2 symmetricStarts_twoPath

end MobilityMatters.Survey.Rendezvous.Models
