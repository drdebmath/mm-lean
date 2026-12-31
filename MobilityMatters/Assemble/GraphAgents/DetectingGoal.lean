module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Goal
public import MobilityMatters.Survey.GatheringGraphs.Goal

@[expose] public section

/-!
# Detecting and halting after gathering in graphs

A good agent may declare only when the good team is gathered, and it stays at
its node from the round it declares. Completion requires a round when all good
agents are gathered and declare. For sources that require simultaneous declaration,
every round with a declaration by a good agent must have declarations by all
good agents.

| Source (PDF pages) | Lean name | Status |
| --- | --- | --- |
| Dieudonne2016Anonymous §1, pp. 2–3, Thm. 3.1, p. 6 | `DetectingGathers` | DEFINED (goal) |
| Molla2023Fast §1, p. 1, Thm. 16, p. 16 | `DetectingGathers` | DEFINED (goal, with stopping at declaration) |
| Bouchard2023Chatter §1, pp. 1–2, Thm. 4.1, p. 47 | `SimultaneousDetectingGathers` | DEFINED (goal) |
| Devismes2026Homonymous §2, pp. 3–4, Thms. 3.1 and 4.1, pp. 10 and 37 | `SimultaneousDetectingGathers` | DEFINED (goal) |
| Hub #1644, goal implications | `simultaneous_implies_detecting`, `detecting_implies_terminating`, `terminating_implies_detection`, `detection_implies_gathers` | PROVED |
| Hub #1644, two-node sanity facts | `Examples.correct_detection`, `Examples.early_flag`, `Examples.silent_gathering`, `idle_does_not_detect` | PROVED |

Molla et al. allow termination after the agents realize they have gathered.
This goal strengthens that reading by requiring each agent to stay starting in
the declaration round. Stopping is read as remaining at the node, and the
declaration itself may be transient. The paper's algorithmic theorems are
outside the scope of these goal definitions.
-/

namespace MobilityMatters.Assemble.GraphAgents.DetectingGoal

open MobilityMatters.Common
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.GatheringGraphs
open MobilityMatters.Assemble.GraphAgents.Assumptions

/-- The good agents declare together at a gathered round, and each declaration
is correct and commits that agent to staying at its node. -/
def DetectingGathers {V : Type*} {k : ℕ} (good : Finset (Fin k))
    (pos : ℕ → Fin k → V) (declares : ℕ → Fin k → Prop) : Prop :=
  (∃ t, GathersWithDetectionAt good pos declares t) ∧
  (∀ t, ∀ i ∈ good, declares t i → GatheredIn good (pos t)) ∧
  (∀ t, ∀ i ∈ good, declares t i → ∀ u ≥ t, pos u i = pos t i)

/-- In every round with a declaration, all the good agents declare. -/
def SimultaneousDetectingGathers {V : Type*} {k : ℕ} (good : Finset (Fin k))
    (pos : ℕ → Fin k → V) (declares : ℕ → Fin k → Prop) : Prop :=
  DetectingGathers good pos declares ∧
    (∀ t, (∃ i ∈ good, declares t i) → ∀ j ∈ good, declares t j)

section Implications

variable {V : Type*} {k : ℕ} {good : Finset (Fin k)}
  {pos : ℕ → Fin k → V} {declares : ℕ → Fin k → Prop}

theorem simultaneous_implies_detecting (h : SimultaneousDetectingGathers good pos declares) :
    DetectingGathers good pos declares :=
  h.1

theorem detecting_implies_terminating (h : DetectingGathers good pos declares) :
    TerminatingGathersWithDetection good pos declares := by
  obtain ⟨t, v, hpos, hdecl⟩ := h.1
  exact ⟨t, v, fun u hu i hi => (h.2.2 t i hi (hdecl i hi) u hu).trans (hpos i hi), hdecl⟩

theorem terminating_implies_detection (h : TerminatingGathersWithDetection good pos declares) :
    GathersWithDetection good pos declares := by
  obtain ⟨t, v, hpos, hdecl⟩ := h
  exact gathersWithDetection_iff_exists.mpr ⟨t, v, hpos t le_rfl, hdecl⟩

theorem detection_implies_gathers (h : GathersWithDetection good pos declares) :
    Gathers good pos := by
  obtain ⟨t, v, hpos, _⟩ := gathersWithDetection_iff_exists.mp h
  exact gathers_iff_exists.mpr ⟨t, v, hpos⟩

end Implications

/-- The detection flag an agent outputs in a round of the engine execution. -/
def declaresOf {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) (i : Fin a.program.agents) : Prop :=
  flagOf (algorithmOutput e t i) = true

/-- Read the detecting goal on an engine execution. -/
def readOf {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  DetectingGathers (goodTeam (a := a) (w := w)) (agentPosition e) (declaresOf e)

/-- Read the simultaneous detecting goal on an engine execution. -/
def readSimultaneousOf {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) : Prop :=
  SimultaneousDetectingGathers (goodTeam (a := a) (w := w)) (agentPosition e) (declaresOf e)

/-- The completion round used by the time measure. -/
def holdsAt {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (t : ℕ) : Prop :=
  GathersWithDetectionAt (goodTeam (a := a) (w := w)) (agentPosition e) (declaresOf e) t

/-- The goal itself imposes stopping at declaration. -/
def meaning : Family.Goal.Meaning where
  live := false
  isBlackHole := (GraphAgentFamily.gatheringGraphs = .blackHoleSearch)
  isExploration := (GraphAgentFamily.gatheringGraphs = .exploration)
  isRendezvous := (GraphAgentFamily.gatheringGraphs = .rendezvous)
  holdsAt := fun _ _ _ {_} {_} e t => holdsAt e t
  read := fun _ _ _ _ _ e => readOf e

/-- The goal additionally requires all good agents to declare simultaneously. -/
def meaningSimultaneous : Family.Goal.Meaning :=
  { meaning with read := fun _ _ _ _ _ e => readSimultaneousOf e }

namespace Examples

def otherNode (i : Fin 2) : Fin 2 :=
  ⟨1 - i.val, by omega⟩

def pathPorts : PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := fun _ => le_rfl
  nbr := fun i _ => otherNode i
  nbr_inj := by
    intro i p q _ _ hne _
    exact hne (Subsingleton.elim p q)
  rev := fun _ _ => 0
  rev_valid := fun _ _ _ => by decide
  rev_spec := by
    intro i p _
    have hi : ∀ j : Fin 2, otherNode (otherNode j) = j := by decide
    exact hi i

/-- Two good agents, with labels 0 and 1, start at opposite ends of the path. -/
abbrev path : GraphAgentInstance where
  n := 2
  D := 1
  G := pathPorts
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  start := id
  labels := Fin.val
  blackHole := 0
  goodCount := 2
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

abbrev program : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 2
  hstates := by decide
  dataStates := 1
  hdata := by decide
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D s snap =>
    (1, snap.own,
      if s = 0 ∧ snap.own.label = some 1 then
        if h : 0 < D then .leave ⟨0, h⟩ else .stay
      else .stay)

/-- Label 1 crosses port 0 in the first round. The output uses the local head
count unless the example is configured to declare even before gathering. -/
abbrev algorithm (alwaysFlag : Bool) : GraphAgentAlgorithm where
  program := program
  output := fun _ => ⟨fun _ snap => ⟨none, none, some (alwaysFlag || decide (snap.extra = 2)), none⟩⟩

def conf (t : ℕ) :
    Configuration (graphAgentSystem path program) program.stateType := fun i =>
  show (Fin 2 × GraphAgentMem 1 1) × Fin 2 from
  ((if t = 0 then path.start i else 0, ⟨⟨none, 0⟩, some (path.labels i), ()⟩),
    if t = 0 then 0 else 1)

/-- The fully synchronous execution, with the adversary's labels in the initial lights. -/
noncomputable def run (alwaysFlag : Bool) : GraphAgentExecution (algorithm alwaysFlag) path where
  conf := conf
  sched := fun _ => Set.univ
  adv := fun _ => ⟨fun _ => 0, ()⟩

theorem run_followsStep (alwaysFlag : Bool) (t : ℕ) (i : Fin 2) :
    (run alwaysFlag).FollowsStep t i := by
  unfold RelaxedExecution.FollowsStep
  change conf (t + 1) i =
    step (graphAgentSystem path program) (program.toAlgorithm path) Set.univ
      ((run alwaysFlag).adv t) (conf t) i
  unfold step
  erw [ite_eq_left (Set.mem_univ i)]
  cases t with
  | zero =>
    fin_cases i <;> rfl
  | succ t =>
    rfl

private theorem pos_zero (alwaysFlag : Bool) (i : Fin 2) :
    agentPosition (run alwaysFlag) 0 i = i := rfl

private theorem pos_later (alwaysFlag : Bool) {t : ℕ} (ht : t ≠ 0) (i : Fin 2) :
    agentPosition (run alwaysFlag) t i = 0 := by
  change (if t = 0 then path.start i else 0) = 0
  exact ite_eq_right ht

private theorem declares_zero (i : Fin 2) : ¬ declaresOf (run false) 0 i := by
  simp [declaresOf, algorithmOutput, flagOf, algorithm, run, graphAgentSystem,
    labelledAgentSystem, conf, path, id]
  have hfilter : ({x : Fin 2 | x = i} : Finset (Fin 2)) = {i} := by
    ext j
    simp
  simp [hfilter]

private theorem declares_later (alwaysFlag : Bool) {t : ℕ} (ht : t ≠ 0) (i : Fin 2) :
    declaresOf (run alwaysFlag) t i := by
  cases alwaysFlag <;>
    simp [declaresOf, algorithmOutput, flagOf, algorithm, run, graphAgentSystem,
      labelledAgentSystem, conf, ht]

/-- Declaring on a head count of two gives correct simultaneous detection. -/
theorem correct_detection : readSimultaneousOf (run false) := by
  refine ⟨⟨⟨1, 0, fun i _ => pos_later false (by decide) i,
    fun i _ => declares_later false (by decide) i⟩, ?_, ?_⟩, ?_⟩
  · intro t i _ h
    have ht : t ≠ 0 := fun he => declares_zero i (he ▸ h)
    exact ⟨0, fun j _ => pos_later false ht j⟩
  · intro t i _ h u hu
    have ht : t ≠ 0 := fun he => declares_zero i (he ▸ h)
    have hu' : u ≠ 0 := by omega
    rw [pos_later false ht, pos_later false hu']
  · rintro t ⟨i, _, h⟩ j _
    have ht : t ≠ 0 := fun he => declares_zero i (he ▸ h)
    exact declares_later false ht j

/-- This execution satisfies `TerminatingGathersWithDetection` with the same flag
reading (`declaresOf`), even though its round-zero flag is false as a declaration
of gathering (so `readOf` rejects it). -/
theorem early_flag :
    TerminatingGathersWithDetection (goodTeam (a := algorithm true) (w := path))
      (agentPosition (run true)) (declaresOf (run true)) ∧ ¬ readOf (run true) := by
  refine ⟨⟨1, 0, fun t ht i _ => pos_later true (by omega) i,
    fun i _ => declares_later true (by decide) i⟩, ?_⟩
  intro h
  have h0 : (0 : Fin 2) ∈ goodTeam (a := algorithm true) (w := path) := by decide
  have h1 : (1 : Fin 2) ∈ goodTeam (a := algorithm true) (w := path) := by decide
  have hflag : declaresOf (run true) 0 0 := rfl
  obtain ⟨v, hv⟩ := h.2.1 0 0 h0 hflag
  have he := (hv 0 h0).trans (hv 1 h1).symm
  rw [pos_zero, pos_zero] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

/-- An abstract execution can get together and stay together in silence, which
cannot meet the detecting goal for a nonempty good team. -/
theorem silent_gathering :
    Gathers (Finset.univ : Finset (Fin 2)) (agentPosition (run false)) ∧
      ¬ DetectingGathers Finset.univ (agentPosition (run false)) (fun _ _ => False) := by
  refine ⟨gathers_iff_exists.mpr ⟨1, 0, fun i _ => pos_later false (by decide) i⟩, ?_⟩
  rintro ⟨⟨_, _, _, hdecl⟩, _⟩
  exact hdecl 0 (Finset.mem_univ _)

end Examples

/-- An idle run with no declarations cannot meet the goal if there is a good agent. -/
theorem idle_does_not_detect {V : Type*} {k : ℕ} {good : Finset (Fin k)}
    (initial : Fin k → V) (hg : good.Nonempty) :
    ¬ DetectingGathers good (fun _ => initial) (fun _ _ => False) := by
  obtain ⟨i, hi⟩ := hg
  rintro ⟨⟨_, _, _, hdecl⟩, _⟩
  exact hdecl i hi

#print axioms simultaneous_implies_detecting
#print axioms detecting_implies_terminating
#print axioms terminating_implies_detection
#print axioms detection_implies_gathers
#print axioms Examples.run_followsStep
#print axioms Examples.correct_detection
#print axioms Examples.early_flag
#print axioms Examples.silent_gathering
#print axioms idle_does_not_detect

end MobilityMatters.Assemble.GraphAgents.DetectingGoal
