module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Runs
public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledgeTransfer.Bits

@[expose] public section

/-!
# Degree-knowledge transfer (#2985): TaskTime

Piece of hub task #2985 (item 3, the task and time transfer).  See the parent file
`DegreeKnowledgeTransfer.lean`.  No paper statement is formalised here: these are engine lemmas
about the re-indexing `shrink` of #140.

For a blind algorithm, local communication (`X.communication.glob = false`), a faults meaning that
admits exactly the fault-free runs (`FaultFree`), agreeing visible labels and an observational goal
(`GoalObservational`), the task and the time of `Parts.readings` agree on `w` and `shrink w`.
Every quantified run condition of the task and of the time bounds is a predicate of the
observables, the outputs and the schedule: the timing predicate reads `e.sched` or the live
schedule `bhSchedule e` (the schedule and the positions against the same black hole), `execDelay`
and `EpochsBy` read `e.sched` only, and the goal is read through `Rd` / `Hd`.  The universal run
transfer `parts_forall_shrink_iff` (Runs) then applies; `RegBoundedOn` agrees by
`parts_usedRegs_shrink` (Bits).  The time is the `leastTime` of pointwise equivalent bounds, hence
equal (`leastTime_eq_of_iff`, also when there is no bound or the team is wrong).

| Item | Lean name | Status |
|---|---|---|
| `execDelay` reads the schedule only | `execDelay_eq_schedDelay` | PROVED |
| `leastTime` of pointwise equivalent bounds | `leastTime_eq_of_iff` | PROVED |
| run transfer of a guarded run condition | `parts_forall_imp_shrink_iff` | PROVED |
| (3) the task agrees (`graphTask` / `bhTask`) | `parts_task_shrink_iff` | PROVED |
| (3) the time agrees (rounds, epochs, live schedule) | `parts_time_shrink` | PROVED |

Faulty runs (a Byzantine light may hold a port `≥ trueDelta w`) and global communication are out
of scope: NOT FORMALISED (the hypotheses `hf` and `hlocal`).  Standard axioms only.
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-- The delay of a schedule: the first round by which every agent has been activated (`0` when
there is none).  `execDelay` is this function of the run's schedule. -/
def schedDelay {ι : Type} (σ : Schedule.RoundSchedule ι) : ℕ := by
  classical
  exact if h : ∃ t, ∀ i, ∃ t' ≤ t, i ∈ σ t' then Nat.find h else 0

/-- `execDelay` reads the schedule only. -/
theorem execDelay_eq_schedDelay {w : GraphAgentInstance} {a : GraphAgentAlgorithm}
    (e : GraphAgentExecution a w) : execDelay e = schedDelay e.sched := by
  unfold execDelay schedDelay
  rfl

/-- **`leastTime` of pointwise equivalent bounds is equal** (the team test is the same since
`(shrink w).team = w.team`). -/
theorem leastTime_eq_of_iff {a : GraphAgentAlgorithm} {w w' : GraphAgentInstance}
    (hteam : w'.team = w.team) (B : a.program.agents = w.team → ℕ → Prop)
    (B' : a.program.agents = w'.team → ℕ → Prop)
    (H : ∀ (h : a.program.agents = w.team) (t : ℕ), B h t ↔ B' (h.trans hteam.symm) t) :
    Compose.leastTime B = Compose.leastTime B' := by
  classical
  unfold Compose.leastTime
  by_cases h : a.program.agents = w.team
  · have h' : a.program.agents = w'.team := h.trans hteam.symm
    rw [dite_eq_left h, dite_eq_left h']
    by_cases hx : ∃ t, B h t
    · have hy : ∃ t, B' h' t := let ⟨t, ht⟩ := hx; ⟨t, (H h t).mp ht⟩
      rw [dite_eq_left hx, dite_eq_left hy]
      exact le_antisymm (Nat.find_min' _ ((H h _).mpr (Nat.find_spec hy)))
        (Nat.find_min' _ ((H h _).mp (Nat.find_spec hx)))
    · have hy : ¬ ∃ t, B' h' t := fun ⟨t, ht⟩ => hx ⟨t, (H h t).mpr ht⟩
      rw [dite_eq_right hx, dite_eq_right hy]
  · rw [dite_eq_right h, dite_eq_right (fun h' => h (h'.trans hteam))]

/-- **Run transfer of a guarded run condition**: a condition `A e → B e` that is one predicate of
the observables, outputs, schedule and adversary on `w` and on `shrink w` holds of every admitted
run of `w` from the initial configuration exactly when it holds of every admitted run of
`shrink w`. -/
theorem parts_forall_imp_shrink_iff (X : Parts) (axes : GraphAgentAxes) {w : GraphAgentInstance}
    (a : GraphAgentAlgorithm) (hb : a.DegreeBlind) (h : a.program.agents = w.team)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (P : (ℕ → Fin a.program.agents → Obs w a.program) → (ℕ → Fin a.program.agents → AgentOutput) →
      Schedule.RoundSchedule (Fin a.program.agents) → (ℕ → AgentEnv (Fin w.n) ℕ Unit) → Prop)
    (A B : GraphAgentExecution a w → Prop) (A' B' : GraphAgentExecution a (shrink w) → Prop)
    (hP : ∀ e : GraphAgentExecution a w,
      (A e → B e) ↔ P (obs e) (algorithmOutput e) e.sched e.adv)
    (hP' : ∀ e : GraphAgentExecution a (shrink w),
      (A' e → B' e) ↔ P (obs (w := shrink w) e) (algorithmOutput e) e.sched e.adv) :
    (∀ e : GraphAgentExecution a w, A e → e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e → B e) ↔
      (∀ e : GraphAgentExecution a (shrink w), A' e →
        e.conf 0 = X.initialConf (shrink w) a.program h → X.execOk axes (shrink w) h e → B' e) := by
  have K := parts_forall_shrink_iff X axes a hb h hv hlocal hf P
  constructor
  · intro H e' hA h0 hok
    exact (hP' e').mpr (K.mp (fun e h0 hok => (hP e).mp (fun hA => H e hA h0 hok)) e' h0 hok) hA
  · intro H e hA h0 hok
    exact (hP e).mpr (K.mpr (fun e' h0 hok => (hP' e').mp (fun hA => H e' hA h0 hok)) e h0 hok) hA

/-! ## The task and the time of a blind algorithm on `w` and on `shrink w` -/

/-- **The task agrees.** -/
theorem parts_task_shrink_iff (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) {w : GraphAgentInstance} (a : GraphAgentAlgorithm) (hb : a.DegreeBlind)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (hg : GoalObservational X w) :
    (X.readings axes goal epochs).task a w ↔ (X.readings axes goal epochs).task a (shrink w) := by
  obtain ⟨Rd, Hd, hR, hR', -, -⟩ := hg
  have hreg : X.RegBoundedOn axes w a.program ↔ X.RegBoundedOn axes (shrink w) a.program := by
    unfold Parts.RegBoundedOn
    rw [parts_usedRegs_shrink X axes a.program hb.prog hv hlocal hf]
  have keyG : ∀ h : a.program.agents = w.team,
      (∀ e : GraphAgentExecution a w, X.timing.predicate e.sched →
        e.conf 0 = X.initialConf w a.program h → X.execOk axes w h e → X.read a w e) ↔
      (∀ e : GraphAgentExecution a (shrink w), X.timing.predicate e.sched →
        e.conf 0 = X.initialConf (shrink w) a.program h → X.execOk axes (shrink w) h e →
          X.read a (shrink w) e) := fun h =>
    parts_forall_imp_shrink_iff X axes a hb h hv hlocal hf
      (fun o out s adv => X.timing.predicate s → Rd a o out s adv)
      (fun e => X.timing.predicate e.sched) (fun e => X.read a w e)
      (fun e => X.timing.predicate e.sched) (fun e => X.read a (shrink w) e)
      (fun e => imp_congr_right fun _ => hR a e) (fun e => imp_congr_right fun _ => hR' a e)
  have keyB : ∀ h : a.program.agents = w.team,
      (∀ e : GraphAgentExecution a w, X.timing.predicate (bhSchedule e) →
        e.conf 0 = X.initialConf w a.program h → X.execOk axes w h e → X.read a w e) ↔
      (∀ e : GraphAgentExecution a (shrink w), X.timing.predicate (bhSchedule e) →
        e.conf 0 = X.initialConf (shrink w) a.program h → X.execOk axes (shrink w) h e →
          X.read a (shrink w) e) := fun h =>
    parts_forall_imp_shrink_iff X axes a hb h hv hlocal hf
      (fun o out s adv =>
        X.timing.predicate (fun t => s t ∪ {i | (o t i).1 = w.blackHole}) → Rd a o out s adv)
      (fun e => X.timing.predicate (bhSchedule e)) (fun e => X.read a w e)
      (fun e => X.timing.predicate (bhSchedule e)) (fun e => X.read a (shrink w) e)
      (fun e => imp_congr_right fun _ => hR a e) (fun e => imp_congr_right fun _ => hR' a e)
  have hG : X.graphTask axes a w (fun e => X.read a w e) ↔
      X.graphTask axes a (shrink w) (fun e => X.read a (shrink w) e) := by
    unfold Parts.graphTask
    constructor
    · rintro ⟨h, ⟨hs, hr⟩, h1, h2, H⟩
      exact ⟨h, ⟨hs, hreg.mp hr⟩, h1, h2, fun h' => (keyG h').mp (H h')⟩
    · rintro ⟨h, ⟨hs, hr⟩, h1, h2, H⟩
      exact ⟨h, ⟨hs, hreg.mpr hr⟩, h1, h2, fun h' => (keyG h').mpr (H h')⟩
  have hB : X.bhTask axes a w (fun e => X.read a w e) ↔
      X.bhTask axes a (shrink w) (fun e => X.read a (shrink w) e) := by
    unfold Parts.bhTask
    constructor
    · rintro ⟨h, ⟨hs, hr⟩, H⟩
      exact ⟨h, ⟨hs, hreg.mp hr⟩, fun h' => (keyB h').mp (H h')⟩
    · rintro ⟨h, ⟨hs, hr⟩, H⟩
      exact ⟨h, ⟨hs, hreg.mpr hr⟩, fun h' => (keyB h').mpr (H h')⟩
  show cond X.goal.live (X.bhTask axes a w (fun e => X.read a w e))
      (X.graphTask axes a w (fun e => X.read a w e)) ↔
    cond X.goal.live (X.bhTask axes a (shrink w) (fun e => X.read a (shrink w) e))
      (X.graphTask axes a (shrink w) (fun e => X.read a (shrink w) e))
  cases X.goal.live
  · exact hG
  · exact hB

/-- **The time agrees** (rounds, epochs or the live schedule). -/
theorem parts_time_shrink (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) {w : GraphAgentInstance} (a : GraphAgentAlgorithm) (hb : a.DegreeBlind)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i)
    (hlocal : X.communication.glob = false) (hf : FaultFree X axes)
    (hg : GoalObservational X w) :
    (X.readings axes goal epochs).time a w = (X.readings axes goal epochs).time a (shrink w) := by
  obtain ⟨Rd, Hd, -, -, hH, hH'⟩ := hg
  have hT : Compose.leastTime (X.TimeBound axes a w) =
      Compose.leastTime (X.TimeBound axes a (shrink w)) :=
    leastTime_eq_of_iff rfl _ _ fun h t =>
      parts_forall_imp_shrink_iff X axes a hb h hv hlocal hf
        (fun o out s adv => X.timing.predicate s → ∃ r ≤ schedDelay s + t, Hd a o out s adv r)
        (fun e => X.timing.predicate e.sched) (fun e => ∃ r ≤ execDelay e + t, X.holdsAt e r)
        (fun e => X.timing.predicate e.sched) (fun e => ∃ r ≤ execDelay e + t, X.holdsAt e r)
        (fun e => imp_congr_right fun _ => by
          rw [execDelay_eq_schedDelay]
          exact exists_congr fun r => and_congr_right fun _ => hH a e r)
        (fun e => imp_congr_right fun _ => by
          rw [execDelay_eq_schedDelay]
          exact exists_congr fun r => and_congr_right fun _ => hH' a e r)
  have hBH : Compose.leastTime (X.BHTimeBound axes a w) =
      Compose.leastTime (X.BHTimeBound axes a (shrink w)) :=
    leastTime_eq_of_iff rfl _ _ fun h t =>
      parts_forall_imp_shrink_iff X axes a hb h hv hlocal hf
        (fun o out s adv => X.timing.predicate (fun t => s t ∪ {i | (o t i).1 = w.blackHole}) →
          ∃ r ≤ schedDelay s + t, Hd a o out s adv r)
        (fun e => X.timing.predicate (bhSchedule e))
        (fun e => ∃ r ≤ execDelay e + t, X.holdsAt e r)
        (fun e => X.timing.predicate (bhSchedule e))
        (fun e => ∃ r ≤ execDelay e + t, X.holdsAt e r)
        (fun e => imp_congr_right fun _ => by
          rw [execDelay_eq_schedDelay]
          exact exists_congr fun r => and_congr_right fun _ => hH a e r)
        (fun e => imp_congr_right fun _ => by
          rw [execDelay_eq_schedDelay]
          exact exists_congr fun r => and_congr_right fun _ => hH' a e r)
  have hE : Compose.leastTime (X.EpochTimeBound axes a w) =
      Compose.leastTime (X.EpochTimeBound axes a (shrink w)) :=
    leastTime_eq_of_iff rfl _ _ fun h t =>
      parts_forall_imp_shrink_iff X axes a hb h hv hlocal hf
        (fun o out s adv => X.timing.predicate s →
          ∀ r, EpochsBy s t r → ∃ r' ≤ r, Hd a o out s adv r')
        (fun e => X.timing.predicate e.sched)
        (fun e => ∀ r, EpochsBy e.sched t r → ∃ r' ≤ r, X.holdsAt e r')
        (fun e => X.timing.predicate e.sched)
        (fun e => ∀ r, EpochsBy e.sched t r → ∃ r' ≤ r, X.holdsAt e r')
        (fun e => imp_congr_right fun _ => forall_congr' fun r => imp_congr_right fun _ =>
          exists_congr fun r' => and_congr_right fun _ => hH a e r')
        (fun e => imp_congr_right fun _ => forall_congr' fun r => imp_congr_right fun _ =>
          exists_congr fun r' => and_congr_right fun _ => hH' a e r')
  show cond X.goal.live (Compose.leastTime (X.BHTimeBound axes a w))
      (if epochs then Compose.leastTime (X.EpochTimeBound axes a w)
        else Compose.leastTime (X.TimeBound axes a w)) =
    cond X.goal.live (Compose.leastTime (X.BHTimeBound axes a (shrink w)))
      (if epochs then Compose.leastTime (X.EpochTimeBound axes a (shrink w))
        else Compose.leastTime (X.TimeBound axes a (shrink w)))
  rw [hT, hBH, hE]

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
