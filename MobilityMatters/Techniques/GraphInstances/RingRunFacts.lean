module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Techniques.GraphInstances.RingInstance

@[expose] public section

/-!
# Runs on the ring instance: after `t` rounds every agent is within distance `t` of node `0`

The locality fact of the ring instance `ringInst` (all agents on node `0`, port `0` to the
successor, port `1` to the predecessor), for **every** parts record `X` of the composed engine:
after `t` synchronous rounds of the engine run from `X.initialConf`, every agent is at
`j mod n` with `|j| ≤ t` (`run_pos_near_parts`).

Moved on 18 Dec 2026 from `Survey/Dispersion/RingTimeLowerLemmas.lean` (hub task 4677, technique
layer, follow-up of 4674).  The old `RingTimeLower.run_pos_near` reads the parts
`partsOf axes familyGoal`; `partsOf` sits in `Assemble/GraphAgents/ComposeFacts.lean`, whose import
closure reaches every family's `Survey/<F>/Goal.lean` (through `goalOf`), so a technique module
cannot state it.  The proof never reads the parts (the initial positions are `w.start`), so it is
stated here for an arbitrary `X : Parts`, and `run_pos_near` (same name, same statement) stays in
`RingTimeLowerLemmas.lean` as its instance at `partsOf axes familyGoal`.

The locality of one round is the step of `Assemble.GraphAgentsFacts.round_pos`, unfolded inline
(that module imports `ComposeFacts`).

Source → Lean name → status: engine lemma, no survey row; `run_pos_near_parts` PROVED (standard
axioms).
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLower

open MobilityMatters.Common
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open Fin.CommRing

/-- After `t` synchronous rounds from node `0`, every agent is at `j mod n` with `|j| ≤ t`, for
every parts record `X` (the initial positions are the instance's start, whatever the parts). -/
theorem run_pos_near_parts (X : Parts) (p : GraphAgentProgram) (m k : ℕ)
    (hk : 1 ≤ k) (h : p.agents = (ringInst m k hk).team) (t : ℕ) (i : Fin p.agents) :
    ∃ j : ℤ, |j| ≤ t ∧
      (graphAgentRun (ringInst m k hk) p (X.initialConf (ringInst m k hk) p h) t i).1.1 =
        ((j : ℤ) : Fin (m + 3)) := by
  induction t generalizing i with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    change (0 : Fin (m + 3)) = ((0 : ℤ) : Fin (m + 3))
    simp
  | succ t ih =>
    obtain ⟨j, hj, hpos⟩ := ih i
    set c := graphAgentRun (ringInst m k hk) p (X.initialConf (ringInst m k hk) p h) t with hc
    have hrun : graphAgentRun (ringInst m k hk) p (X.initialConf (ringInst m k hk) p h)
        (t + 1) = graphAgentRound (ringInst m k hk) p c := rfl
    -- one round: the agent stays or moves through a port (`GraphAgentsFacts.round_pos`)
    have hloc : (graphAgentRound (ringInst m k hk) p c i).1.1 = (c i).1.1 ∨
        ∃ q, (graphAgentRound (ringInst m k hk) p c i).1.1 =
          (ringInst m k hk).G.nbr (c i).1.1 q := by
      unfold graphAgentRound Common.step
      simp only [Set.mem_univ, ite_true]
      generalize ((p.toAlgorithm (ringInst m k hk)).compute _ _).2.2 = act
      change AgentAct (Fin (ringInst m k hk).D) at act
      cases act with
      | stay => left; rfl
      | leave q =>
        by_cases hq : q.val < (ringInst m k hk).G.degree (c i).1.1
        · right; exact ⟨q, if_pos hq⟩
        · left; exact if_neg hq
      | terminate => left; rfl
    rw [hrun]
    rcases hloc with hs | ⟨q, hq⟩
    · refine ⟨j, by push_cast; linarith, ?_⟩
      rw [hs, hpos]
    · rw [hq, hpos]
      change ∃ j' : ℤ, |j'| ≤ ((t + 1 : ℕ) : ℤ) ∧ (if q.val = 0 then ((j : ℤ) : Fin (m + 3)) + 1
        else ((j : ℤ) : Fin (m + 3)) - 1) = ((j' : ℤ) : Fin (m + 3))
      split
      · refine ⟨j + 1, ?_, by push_cast; ring⟩
        have := abs_add_le j 1; push_cast; simp at this ⊢; linarith
      · refine ⟨j - 1, ?_, by push_cast; ring⟩
        have := abs_sub_le j 0 1; push_cast; simp at this ⊢; linarith

end MobilityMatters.Survey.Dispersion.RingTimeLower
