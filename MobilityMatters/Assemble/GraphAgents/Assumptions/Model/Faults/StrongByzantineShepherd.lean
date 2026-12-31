module

public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantine

@[expose] public section

/-!
# Faults `strong-byzantine` with a trusted shepherd

Hub task 385 (engine finding GA-shepherd, audit #215 N1; coordinator ruling of 4 Dec 2026).
[Moses2024Shepherd] (arXiv 2311.01511v1) p.2: "one of them is designated the shepherd. This robot
can never be Byzantine. All robots can detect if a co-located robot is the shepherd".

The graph-agent engine has no trusted, recognisable agent: programs are uniform and index-free
(`GraphUniformView`) and see co-located agents only through their lights, where a strongly Byzantine
agent may forge its label (`reportedLabel`).  This file adds the shepherd as a **faults-axis
meaning**, a restriction of strong-Byzantine faults (`StrongByzantine.meaning`, with the walking
conjunct of hub task 355), with no edit of the engine:

* **The shepherd is designated** (`IsShepherd`): exactly one agent `s` starts with the reserved
  label `shepherdLabel = 0` in the instance's identifiers `vis`.
* **The shepherd is never faulty**: `s ∉ F`.
* **Faulty agents cannot pass for the shepherd**: no agent of `F` ever reports the reserved label.

Everything else is strong-Byzantine unchanged: the faulty agents walk along the graph and may report
any other (forged) label.

**Readings declared** (ruling (3)).
* The source's unforgeable sensor signal ("can detect if a co-located robot is the shepherd") is read
  as a reserved label that faulty agents cannot show.  The shepherd itself is honest, so it shows the
  label exactly when its (uniform) program keeps it: a program that erases its own label loses the
  mark.  This is a reading, not the source's hardware sensor.
* The designation lives in the identifiers `vis`: under anonymous identifiers (`vis = none`) no agent
  carries the label and the meaning admits no run.  The model built on it must use labelled
  identifiers and must drop the instances without a shepherd with `Model.excluding` on
  `HasShepherd` (otherwise they are admitted with no run and trivially solved).
* Where `n` and `k` are told ([Moses2024Shepherd] Thm 2.1 p.6 and Cor 2.2 p.7: "known to the
  shepherd"), the engine's programs are uniform, so they are told to every agent, not only the
  shepherd: a strengthening of the hypothesis.  Telling them is not part of this file (hub task 141).

Not imported by the `Faults` aggregator (ruling (b)); it is reachable from the library root.
-/

namespace MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantineShepherd

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Problems
open MobilityMatters.Schedule
open MobilityMatters.Specs
open MobilityMatters.Assemble.GraphAgents

/-- The **reserved label** of the shepherd. -/
def shepherdLabel : ℕ := 0

/-- Agent `s` is **the shepherd** of the identifiers `vis` on `w`: it carries the reserved label,
and no other agent does. -/
def IsShepherd (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ) {w : GraphAgentInstance}
    {p : GraphAgentProgram} (h : p.agents = w.team) (s : Fin p.agents) : Prop :=
  vis w (Fin.cast h s) = some shepherdLabel ∧
    ∀ i : Fin p.agents, vis w (Fin.cast h i) = some shepherdLabel → i = s

/-- The instance `w` **has a shepherd** under the identifiers `vis`: exactly one agent carries the
reserved label.  The predicate of the `Model.excluding` of a shepherd model. -/
def HasShepherd (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    (w : GraphAgentInstance) : Prop :=
  ∃! s : Fin w.team, vis w s = some shepherdLabel

/-- **Faults `strong-byzantine` with a shepherd**: the strong-Byzantine body (budget, honest agents
follow the step, faulty agents are not good, faulty agents walk) for a fault set `F` that excludes
the designated shepherd `s`, and no faulty agent ever reports the reserved label. -/
def meaning : Meaning where
  isNone := False
  execOk := fun c vis {w} {p} h e => ∃ F : Set (Fin p.agents), ∃ s : Fin p.agents,
        IsShepherd vis h s ∧ s ∉ F ∧
        MobilityMatters.Common.AtMostFaulty c F ∧
          (∀ t i, i ∉ F → e.FollowsStep t i) ∧
          (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) ∧
          (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
            w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)) ∧
          (∀ t, ∀ i ∈ F, reportedLabel e t i ≠ some shepherdLabel)
  execOkG := fun b c vis {w} {p} h e => ∃ F : Set (Fin p.agents), ∃ s : Fin p.agents,
        IsShepherd vis h s ∧ s ∉ F ∧
        MobilityMatters.Common.AtMostFaulty c F ∧
          (∀ t i, i ∉ F → (e.viewAs b).FollowsStep t i) ∧
          (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := w)) ∧
          (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
            w.H.Adj (agentPosition e t i) (agentPosition e (t + 1) i)) ∧
          (∀ t, ∀ i ∈ F, reportedLabel e t i ≠ some shepherdLabel)

/-- The plain reading of the guard. -/
theorem isNone_iff : meaning.isNone ↔ False := Iff.rfl

/-- **The shepherd is never faulty**: an admitted run has a fault set within the budget that
excludes the designated shepherd, and no faulty agent shows the reserved label. -/
theorem shepherd_not_faulty {c : ℕ} {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOk c vis h e) :
    ∃ F : Set (Fin p.agents), ∃ s : Fin p.agents, IsShepherd vis h s ∧ s ∉ F ∧
      MobilityMatters.Common.AtMostFaulty c F ∧ (∀ t i, i ∉ F → e.FollowsStep t i) ∧
      (∀ t, ∀ i ∈ F, reportedLabel e t i ≠ some shepherdLabel) := by
  obtain ⟨F, s, hs, hsF, hF, hfol, -, -, hlab⟩ := he
  exact ⟨F, s, hs, hsF, hF, hfol, hlab⟩

/-- An admitted run's instance **has a shepherd**. -/
theorem hasShepherd_of_execOk {c : ℕ} {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOk c vis h e) : HasShepherd vis w := by
  obtain ⟨-, s, ⟨hs, huniq⟩, -⟩ := he
  refine ⟨Fin.cast h s, hs, fun j hj => ?_⟩
  have := huniq (Fin.cast h.symm j) (by simpa using hj)
  subst this
  simp

/-- `IsShepherd` from `HasShepherd`: the designated agent, read in the program's indices. -/
theorem exists_isShepherd {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (hs : HasShepherd vis w) : ∃ s : Fin p.agents, IsShepherd vis h s := by
  obtain ⟨s, hs, huniq⟩ := hs
  refine ⟨Fin.cast h.symm s, by simpa using hs, fun i hi => ?_⟩
  have := huniq _ hi
  subst this
  simp

/-- **A restriction of strong-Byzantine faults**: every admitted run of the shepherd meaning is an
admitted run of `StrongByzantine.meaning` (with its walking conjunct), so every upper bound proved
under strong-Byzantine faults holds with a shepherd. -/
theorem execOk_imp_strongByzantine {c : ℕ}
    {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOk c vis h e) : StrongByzantine.meaning.execOk c vis h e := by
  obtain ⟨F, -, -, -, hF, hfol, hgood, hwalk, -⟩ := he
  exact ⟨F, hF, hfol, hgood, hwalk⟩

/-- The same in a chosen view. -/
theorem execOkG_imp_strongByzantine {b : Bool} {c : ℕ}
    {vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ}
    {w : GraphAgentInstance} {p : GraphAgentProgram} {h : p.agents = w.team}
    {e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)}
    (he : meaning.execOkG b c vis h e) : StrongByzantine.meaning.execOkG b c vis h e := by
  obtain ⟨F, -, -, -, hF, hfol, hgood, hwalk, -⟩ := he
  exact ⟨F, hF, hfol, hgood, hwalk⟩

/-- **Fault-free runs with a shepherd are admitted**: on an instance with a shepherd, a run in which
every agent follows the step meets the meaning, with `F = ∅`. -/
theorem execOk_of_follows (c : ℕ) (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (hs : HasShepherd vis w)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) :
    meaning.execOk c vis h e := by
  obtain ⟨s, hs⟩ := exists_isShepherd h hs
  exact ⟨∅, s, hs, fun hi => hi, MobilityMatters.Common.AtMostFaulty.empty c,
    fun t i _ => hfol t i, fun _ hi => hi.elim, fun _ _ hi => hi.elim, fun _ _ hi => hi.elim⟩

/-- The same in a chosen view. -/
theorem execOkG_of_follows (b : Bool) (c : ℕ)
    (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (hs : HasShepherd vis w)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hfol : ∀ t i, (e.viewAs b).FollowsStep t i) :
    meaning.execOkG b c vis h e := by
  obtain ⟨s, hs⟩ := exists_isShepherd h hs
  exact ⟨∅, s, hs, fun hi => hi, MobilityMatters.Common.AtMostFaulty.empty c,
    fun t i _ => hfol t i, fun _ hi => hi.elim, fun _ _ hi => hi.elim, fun _ _ hi => hi.elim⟩

/-- The **honest run** from a configuration: every round is the engine's step under the given
schedule and adversary. -/
noncomputable def honestRun {w : GraphAgentInstance} {p : GraphAgentProgram}
    (c0 : Common.Configuration (graphAgentSystem w p) p.stateType)
    (sched : RoundSchedule (Fin p.agents)) (adv : ℕ → (graphAgentSystem w p).Adv) :
    Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf := fun t => Nat.rec c0
    (fun t c => Common.step (graphAgentSystem w p) (p.toAlgorithm w) (sched t) (adv t) c) t
  sched := sched
  adv := adv

/-- **Satisfiability** (ruling (2)): on every instance with a shepherd, from every start
configuration, under every schedule and adversary and every fault budget, the meaning admits a run
(the honest run). -/
theorem exists_execOk (c : ℕ) (vis : (w : GraphAgentInstance) → Fin w.team → Option ℕ)
    {w : GraphAgentInstance} {p : GraphAgentProgram} (h : p.agents = w.team)
    (hs : HasShepherd vis w)
    (c0 : Common.Configuration (graphAgentSystem w p) p.stateType)
    (sched : RoundSchedule (Fin p.agents)) (adv : ℕ → (graphAgentSystem w p).Adv) :
    ∃ e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w),
      e.conf 0 = c0 ∧ e.sched = sched ∧ meaning.execOk c vis h e :=
  ⟨honestRun c0 sched adv, rfl, rfl,
    execOk_of_follows c vis h hs _ (fun _ _ => rfl)⟩

/-- **Instances with a shepherd exist**: identifiers that give agent `j` the label `j`
designate agent `0` as the shepherd on every instance with at least one agent. -/
theorem hasShepherd_val (w : GraphAgentInstance) (hw : 0 < w.team) :
    HasShepherd (fun _ j => some j.val) w :=
  ⟨⟨0, hw⟩, rfl, fun j hj => Fin.ext (by simpa [shepherdLabel] using hj)⟩

end MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Faults.StrongByzantineShepherd
