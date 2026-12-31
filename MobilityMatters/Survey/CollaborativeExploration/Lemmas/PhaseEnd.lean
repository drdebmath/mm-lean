module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseSched
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseInv

@[expose] public section

/-!
# Every phase ends within the move bound (hub task #3024, P4d-end)

Contract #1180, rulings (a), (b) (Cos25 v2 Lemma 5.2 p.10, App. B.2 p.18). Let `b` be a valid move
bound of the program on the tree instance (`moveBound`). Run the phase adversary with cut-off
`b + 1` (`PhaseSched.phaseRun`: fair, sequential, `initialConf`, `execOk`), and take the round `T`
of the bound: `TeamExploresBy` makes some robot visit the sentinel by round `T`, and `moves e T ≤ b`.
No robot is on the sentinel while the phases run (`PhaseInv.phase_inv`, `Good`), and every phase
round activates exactly one robot. So the phases end within `b` rounds: phase `len` starts by round
`b` (otherwise rounds `0, …, b` are phase rounds, the sentinel is unoccupied through round `b + 1`,
`T ≥ b + 2` and `moves e T ≥ b + 1`).

| Lean | content | status |
|---|---|---|
| `phases_end` | phase `len` is reached and starts by round `b` | PROVED |
| `pe_pick_nonempty`, `pe_moves_ge`, `pe_main` | helpers: a phase round activates a robot; counting moves; the argument for a given round `T` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PhaseEnd

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.CollaborativeExploration
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TreeEmbed
open MobilityMatters.Survey.CollaborativeExploration.PhaseSched

/-- If some robot is not on `L`, the phase adversary activates a robot. -/
theorem pe_pick_nonempty {L : Finset Node} {n : ℕ} {P : Fin n → Node} {i : Fin n}
    (hi : P i ∉ L) : ∃ x, x ∈ pick L P := by
  unfold pick
  split_ifs with hne
  · exact ⟨_, Set.mem_singleton _⟩
  · exact (hne ⟨i, by simp [hi]⟩).elim

/-- If each of the first `m` rounds activates a robot, at least `m` moves are charged by round
`T ≥ m`. -/
theorem pe_moves_ge {a : GraphAgentAlgorithm} {x : GraphAgentInstance}
    (e : GraphAgentExecution a x) (m T : ℕ) (hmT : m ≤ T)
    (hne : ∀ t < m, ∃ i, i ∈ e.sched t) : m ≤ moves e T := by
  unfold moves
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono hmT))
  refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ 1 fun t ht => ?_)
  · simp
  · obtain ⟨i, hi⟩ := hne t (Finset.mem_range.1 ht)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i))
    simp [hi]

/-- The argument for a given round `T` of the move bound. -/
theorem pe_main (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (b : ℕ) (h : al.program.agents = k) (T : ℕ)
    (hT : Specs.TeamExploresBy (agentPosition (phaseRun E k hk al (b + 1) h)) T)
    (hm : moves (phaseRun E k hk al (b + 1) h) T ≤ b) :
    Reached E k hk al (b + 1) h I.len ∧ startRound E k hk al (b + 1) h I.len ≤ b := by
  by_cases hex : ∃ r ≤ b, I.len ≤ phaseAt E k hk al (b + 1) h r
  · obtain ⟨r, hrb, hr⟩ := hex
    have hR : Reached E k hk al (b + 1) h I.len := ⟨r, by omega, hr⟩
    refine ⟨hR, ?_⟩
    have hs := startRound_spec E k hk al (b + 1) h hR
    by_contra hlt
    have := hs.2.2 r (by omega)
    omega
  · exfalso
    have hE' := hE
    obtain ⟨-, -, -, -, hsent, -⟩ := hE'
    have hno : ∀ r ≤ b, phaseAt E k hk al (b + 1) h r < I.len := by
      intro r hr
      by_contra hc
      exact hex ⟨r, hr, by omega⟩
    -- some robot visits the sentinel, but not in rounds `0, …, b + 1`
    obtain ⟨t, htT, i, hti⟩ := hT E.sentinel
    have htb : b + 1 < t := by
      by_contra hc
      obtain ⟨u, hu, hpos, -⟩ := PhaseInv.phase_inv al w k hk I E hE (b + 1) h t
        (fun r' hr' => ⟨by omega, hno r' (by omega)⟩) i
      exact hsent u hu (hpos.symm.trans hti)
    -- every round `r ≤ b` activates a robot
    have hne : ∀ r < b + 1, ∃ x, x ∈ (phaseRun E k hk al (b + 1) h).sched r := by
      intro r hr
      have hlt := hno r (by omega)
      have hno' : ¬ (b + 1 ≤ r ∨ I.len ≤ phaseAt E k hk al (b + 1) h r) := by omega
      have hS : (phaseRun E k hk al (b + 1) h).sched r =
          pick (I.layer (phaseAt E k hk al (b + 1) h r + 1))
            (posN E k hk (phaseSeq E k hk al (b + 1) h r).1) := by
        rw [phaseRun_sched]
        split_ifs
        rfl
      rw [hS]
      rcases (PhaseInv.advance_spec I (posN E k hk (phaseSeq E k hk al (b + 1) h r).1)
          (phaseSeq E k hk al (b + 1) h r).2).2 with h1 | ⟨j, hj⟩
      · exact absurd h1 (Nat.not_le.2 hlt)
      · exact pe_pick_nonempty hj
    have := pe_moves_ge (phaseRun E k hk al (b + 1) h) (b + 1) T (by omega) hne
    omega

/-- **The phases end within the move bound `b`.** -/
theorem phases_end (a : model_tree_async_global.Algo) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (b : ℕ)
    (hb : moveBound axes_tree_async_global (a.1.runAlgorithm k) (E.inst k hk)
      (Nat.max_eq_right hk) b) :
    Reached E k hk (a.1.runAlgorithm k) (b + 1) (Nat.max_eq_right hk) I.len ∧
      startRound E k hk (a.1.runAlgorithm k) (b + 1) (Nat.max_eq_right hk) I.len ≤ b := by
  obtain ⟨T, hT, hm⟩ := hb (phaseRun E k hk (a.1.runAlgorithm k) (b + 1) (Nat.max_eq_right hk))
    (phaseRun_fair E k hk _ (b + 1) _) (phaseRun_sequential E k hk _ (b + 1) _)
    (phaseRun_conf_zero E k hk _ (b + 1) _) (phaseRun_execOk E k hk _ (b + 1) _)
  exact pe_main _ w k hk I E hE b _ T hT hm

end MobilityMatters.Survey.CollaborativeExploration.PhaseEnd
