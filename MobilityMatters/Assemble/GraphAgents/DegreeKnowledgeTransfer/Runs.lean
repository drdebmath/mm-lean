module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Start

@[expose] public section

/-!
# Degree-knowledge transfer (#2985): Runs

Piece of hub task #2985 (item 3, the core run transfer). See the parent file
`DegreeKnowledgeTransfer.lean`.  No paper statement is formalised here: these are engine lemmas
about the re-indexing `shrink` of #140.

For a blind algorithm, local communication (`X.communication.glob = false`), a faults meaning that
admits exactly the fault-free runs (`FaultFree`) and agreeing visible labels, the runs admitted by
`Parts.execOk` on `w` from the initial configuration are exactly the lifts of those admitted on
`shrink w`.  The guards of `execOk` (board, simultaneous start, black hole) read the adversary, the
schedule and the positions and the equality of configurations, all of which the lift keeps
(`liftConf` is injective agent by agent).

| Item | Lean name | Status |
|---|---|---|
| `execOk` of a lifted run | `parts_execOk_liftRun` | PROVED |
| (3) universal run transfer for the parts | `parts_forall_shrink_iff` | PROVED |
| (3) existential run transfer for the parts | `parts_exists_shrink_iff` | PROVED |

Faulty runs (a Byzantine light may hold a port `≥ trueDelta w`) and global communication are out
of scope: NOT FORMALISED (the hypotheses `hf` and `hlocal`).  Standard axioms only.
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-! ## The admitted runs of the parts on `w` and on `shrink w` -/

/-- **`execOk` of a lifted run**: with local communication and a fault-free faults meaning, the
lift of a run of `shrink w` is admitted on `w` exactly when the run is admitted on `shrink w`. -/
theorem parts_execOk_liftRun (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    {p : GraphAgentProgram} (hp : p.DegreeBlind) (h : p.agents = w.team)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (e : Common.RelaxedExecution (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w))) :
    X.execOk axes w h (liftRun e) ↔ X.execOk axes (shrink w) h e := by
  have hnf : Common.NoFaults (liftRun e) ↔ Common.NoFaults e :=
    forall_congr' fun t => forall_congr' fun i => run_lift hp e t i
  unfold Parts.execOk
  rw [hlocal]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(hf (shrink w) p h e).mpr (hnf.mp ((hf w p h (liftRun e)).mp h1)), h2, h3, ?_⟩
    intro hb t a ha t' ht'
    obtain ⟨hs, hc⟩ := h4 hb t a ha t' ht'
    exact ⟨hs, liftConf_apply_inj hc⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(hf w p h (liftRun e)).mpr (hnf.mpr ((hf (shrink w) p h e).mp h1)), h2, h3, ?_⟩
    intro hb t a ha t' ht'
    obtain ⟨hs, hc⟩ := h4 hb t a ha t' ht'
    exact ⟨hs, liftConf_congr hc⟩

/-- An admitted run of `w` (local communication, fault-free meaning) follows the algorithm. -/
theorem parts_execOk_followsStep (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    {p : GraphAgentProgram} (h : p.agents = w.team)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (hok : X.execOk axes w h e) : ∀ t i, e.FollowsStep t i := by
  have h1 := hok.1
  rw [hlocal] at h1
  exact (hf w p h e).mp h1

/-- **Universal run transfer for the parts**: for a blind algorithm, fault-free faults meaning,
local communication and agreeing visible labels, a predicate of the observables, outputs, schedule
and adversary holds of every admitted run of `w` from the initial configuration exactly when it
holds of every admitted run of `shrink w`. -/
theorem parts_forall_shrink_iff (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (a : GraphAgentAlgorithm) (hb : a.DegreeBlind) (h : a.program.agents = w.team)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (P : (ℕ → Fin a.program.agents → Obs w a.program) → (ℕ → Fin a.program.agents → AgentOutput) →
      Schedule.RoundSchedule (Fin a.program.agents) → (ℕ → AgentEnv (Fin w.n) ℕ Unit) → Prop) :
    (∀ e : GraphAgentExecution a w, e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e → P (obs e) (algorithmOutput e) e.sched e.adv) ↔
      (∀ e : GraphAgentExecution a (shrink w), e.conf 0 = X.initialConf (shrink w) a.program h →
        X.execOk axes (shrink w) h e → P (obs (w := shrink w) e) (algorithmOutput e) e.sched e.adv) := by
  have hinit := initialConf_lift hb.prog X h hv
  constructor
  · intro H e' h0 hok
    have h1 := H (liftRun e')
      (by show liftConf (e'.conf 0) = X.initialConf w a.program h; rw [h0]; exact hinit.symm)
      ((parts_execOk_liftRun X axes hb.prog h hlocal hf e').mpr hok)
    rw [obs_liftRun, algorithmOutput_liftRun a hb e'] at h1
    exact h1
  · intro H e h0 hok
    obtain ⟨e', -, h0', rfl⟩ := relaxed_lift hb.prog _ e (h0.trans hinit)
      (parts_execOk_followsStep X axes h hlocal hf e hok)
    have h1 := H e' h0' ((parts_execOk_liftRun X axes hb.prog h hlocal hf e').mp hok)
    rw [obs_liftRun, algorithmOutput_liftRun a hb e']
    exact h1

/-- **Existential run transfer for the parts** (same hypotheses). -/
theorem parts_exists_shrink_iff (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (a : GraphAgentAlgorithm) (hb : a.DegreeBlind) (h : a.program.agents = w.team)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (P : (ℕ → Fin a.program.agents → Obs w a.program) → (ℕ → Fin a.program.agents → AgentOutput) →
      Schedule.RoundSchedule (Fin a.program.agents) → (ℕ → AgentEnv (Fin w.n) ℕ Unit) → Prop) :
    (∃ e : GraphAgentExecution a w, e.conf 0 = X.initialConf w a.program h ∧
        X.execOk axes w h e ∧ P (obs e) (algorithmOutput e) e.sched e.adv) ↔
      (∃ e : GraphAgentExecution a (shrink w), e.conf 0 = X.initialConf (shrink w) a.program h ∧
        X.execOk axes (shrink w) h e ∧ P (obs (w := shrink w) e) (algorithmOutput e) e.sched e.adv) := by
  have hinit := initialConf_lift hb.prog X h hv
  constructor
  · rintro ⟨e, h0, hok, hP⟩
    obtain ⟨e', -, h0', rfl⟩ := relaxed_lift hb.prog _ e (h0.trans hinit)
      (parts_execOk_followsStep X axes h hlocal hf e hok)
    rw [obs_liftRun, algorithmOutput_liftRun a hb e'] at hP
    exact ⟨e', h0', (parts_execOk_liftRun X axes hb.prog h hlocal hf e').mp hok, hP⟩
  · rintro ⟨e', h0, hok, hP⟩
    refine ⟨liftRun e',
      by show liftConf (e'.conf 0) = X.initialConf w a.program h; rw [h0]; exact hinit.symm,
      (parts_execOk_liftRun X axes hb.prog h hlocal hf e').mpr hok, ?_⟩
    rw [obs_liftRun, algorithmOutput_liftRun a hb e']
    exact hP

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
