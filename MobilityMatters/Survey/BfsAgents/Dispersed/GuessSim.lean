module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessDefs

@[expose] public section

/-!
# bfs-agents / dispersed: exact simulation of the visit model (subtask of hub task 3038)

Proves `VSim` (GuessDefs.lean): one macro round of a visit-model program is two rounds of the
abstract run of `vStep` (go to the meeting node, come back through the arrival port).

| source | Lean name | status |
|---|---|---|
| records decode (`vEven`, `vOdd`, start records) | `vIsOdd_vEven`, `vState_vEven`, `vIsOdd_start`, `vState_start`, `vIsOdd_vOdd`, `vState_vOdd`, `vArrCode_vOdd`, `vHome_vOdd` | PROVED |
| a visited port is a real port of the home node | `vPort_lt` | PROVED |
| even round: go to the meeting node | `vSim_even_step` | PROVED |
| odd round: update and come back home | `vSim_odd_step` | PROVED |
| exact simulation | `vSim_holds` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- An even record `vEven s` is not an odd record. Together with `vState_vEven` it lets the simulation read back the record an agent holds at home after an odd round. -/
theorem vIsOdd_vEven (s : ℕ) : vIsOdd (vEven s) = false := by simp [vIsOdd, vEven]

/-- Decoding the macro state of the even record `vEven s` returns `s`: the state survives the round trip through the record. -/
theorem vState_vEven (s : ℕ) : vState (vEven s) = s := by simp [vState, vEven]

/-- A start record `r` whose first unpairing component is nonzero is not an odd record. It covers round 0, where the agent still holds its initial record instead of a `vEven` one. -/
theorem vIsOdd_start (r : ℕ) (h : r.unpair.1 ≠ 0) : vIsOdd r = false := by simp [vIsOdd, h]

/-- For such a start record `r` (first unpairing component nonzero) the macro state decoded from `r` is `r` itself, so the initial record is its own macro state at round 0. -/
theorem vState_start (r : ℕ) (h : r.unpair.1 ≠ 0) : vState r = r := by simp [vState, h]

theorem vIsOdd_vOdd (s a d : ℕ) : vIsOdd (vOdd s a d) = true := by simp [vIsOdd, vOdd]

theorem vState_vOdd (s a d : ℕ) : vState (vOdd s a d) = s := by simp [vState, vOdd]

theorem vArrCode_vOdd (s a d : ℕ) : vArrCode (vOdd s a d) = a := by simp [vArrCode, vOdd]

theorem vHome_vOdd (s a d : ℕ) : vHome (vOdd s a d) = d := by simp [vHome, vOdd]

/-- A visited port is a real port of the home node. -/
theorem vPort_lt {P : VProg} {w : GraphAgentInstance} {s : Fin w.team → ℕ} {i : Fin w.team}
    {p : Fin w.D} (h : vPort P w s i = some p) : p.val < w.G.degree (w.start i) := by
  unfold vPort at h
  split at h
  · split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      exact hp.2
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- Even round: an agent at home with a non-odd record holding the state `S i` goes to its
meeting node, keeping its state, the code of its arrival port and its home degree. -/
theorem vSim_even_step (P : VProg) (w : GraphAgentInstance) (S : Fin w.team → ℕ)
    (c : Fin w.team → Fin w.n × ℕ) (i : Fin w.team) (r : ℕ)
    (hc : c i = (w.start i, r)) (hodd : vIsOdd r = false) (hs : vState r = S i) :
    absNext (vStep P) w c i =
      (vLoc P w S i, vOdd (S i) (optCode (vArr P w S i)) (w.G.degree (w.start i))) := by
  unfold absNext
  simp only [hc, vStep, hodd, hs, Bool.false_eq_true, ↓reduceIte]
  unfold vLoc vArr vPort
  cases hact : P.act (w.G.degree (w.start i)) (w.labels i) (S i) with
  | none => simp [optCode]
  | some p =>
    by_cases hp : p < w.G.degree (w.start i)
    · have hD : p < w.D := lt_of_lt_of_le hp (w.G.degree_le _)
      simp [hp, hD, optCode]
    · simp [hp, optCode]

/-- Odd round: from the meeting configuration of the macro state `S`, every agent takes the
macro step and comes back home. -/
theorem vSim_odd_step (P : VProg) (w : GraphAgentInstance) (S : Fin w.team → ℕ)
    (c : Fin w.team → Fin w.n × ℕ)
    (hc : c = fun j => (vLoc P w S j,
      vOdd (S j) (optCode (vArr P w S j)) (w.G.degree (w.start j)))) (i : Fin w.team) :
    absNext (vStep P) w c i = (w.start i, vEven (vNext P w S i)) := by
  subst hc
  have hobs : (absObs w (fun j => (vLoc P w S j,
      vOdd (S j) (optCode (vArr P w S j)) (w.G.degree (w.start j)))) i).map
        (fun p => (p.1, vState p.2, optDec (vArrCode p.2))) = vObs P w S i := by
    simp only [absObs, vObs, Multiset.map_map, Function.comp_def, vState_vOdd, vArrCode_vOdd,
      optDec_optCode]
  unfold absNext
  simp only [vStep, vIsOdd_vOdd, ↓reduceIte, vState_vOdd, vArrCode_vOdd, vHome_vOdd,
    optDec_optCode, hobs]
  refine Prod.ext ?_ rfl
  cases hp : vPort P w S i with
  | none => simp [vLoc, vArr, hp]
  | some p =>
    have hlt := vPort_lt hp
    have hv := w.G.rev_valid _ p hlt
    simp only [vLoc, vArr, hp, Option.map_some]
    simpa [hv] using w.G.rev_spec _ p hlt

/-- The record of round `2k` holds the macro state `k` and is not an odd record. -/
theorem vSim_rec_props (P : VProg) (w : GraphAgentInstance) (s₀ : Fin w.team → ℕ)
    (hs₀ : ∀ i, (s₀ i).unpair.1 ≠ 0) (k : ℕ) (i : Fin w.team) :
    vIsOdd (if k = 0 then s₀ i else vEven (vRun P w s₀ k i)) = false ∧
    vState (if k = 0 then s₀ i else vEven (vRun P w s₀ k i)) = vRun P w s₀ k i := by
  rcases k with _ | k
  · simp only [↓reduceIte]
    exact ⟨vIsOdd_start _ (hs₀ i), vState_start _ (hs₀ i)⟩
  · simp only [Nat.add_one_ne_zero, ↓reduceIte]
    exact ⟨vIsOdd_vEven _, vState_vEven _⟩

/-- The visit model is simulated exactly by `vStep`. -/
theorem vSim_holds : VSim := by
  intro P w s₀ hs₀ k
  have odd_of_even : ∀ k, (∀ i, runFrom (vStep P) w (homeConf w s₀) (2 * k) i =
        (w.start i, if k = 0 then s₀ i else vEven (vRun P w s₀ k i))) →
      ∀ i, runFrom (vStep P) w (homeConf w s₀) (2 * k + 1) i =
        (vLoc P w (vRun P w s₀ k) i,
          vOdd (vRun P w s₀ k i) (optCode (vArr P w (vRun P w s₀ k) i))
            (w.G.degree (w.start i))) := by
    intro k hk i
    exact vSim_even_step P w (vRun P w s₀ k) _ i _ (hk i)
      (vSim_rec_props P w s₀ hs₀ k i).1 (vSim_rec_props P w s₀ hs₀ k i).2
  induction k with
  | zero =>
    have h0 : ∀ i, runFrom (vStep P) w (homeConf w s₀) (2 * 0) i =
        (w.start i, if 0 = 0 then s₀ i else vEven (vRun P w s₀ 0 i)) := by
      intro i
      simp only [↓reduceIte]
      rfl
    exact ⟨h0, odd_of_even 0 h0⟩
  | succ k ih =>
    have h1 : ∀ i, runFrom (vStep P) w (homeConf w s₀) (2 * (k + 1)) i =
        (w.start i, if k + 1 = 0 then s₀ i else vEven (vRun P w s₀ (k + 1) i)) := by
      intro i
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
      show absNext (vStep P) w (runFrom (vStep P) w (homeConf w s₀) (2 * k + 1)) i = _
      rw [vSim_odd_step P w (vRun P w s₀ k) _ (funext ih.2) i]
      rfl
    exact ⟨h1, odd_of_even (k + 1) h1⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
