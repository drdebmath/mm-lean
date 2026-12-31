module

public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseSched
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PhaseInv

@[expose] public section

/-!
# The phases of the phase adversary are walks (hub task #3024, P4d-walk)

Contract #1180, rulings (a)-(c) (Cos25 v2 Lemma 5.2 p.10, App. B.2 p.18). At the start of phase `t`
(`PhaseSched.startRound`, reached within the cut-off) every robot is on a node of `L t`; between the
starts of phases `t` and `t + 1` every round activates one robot, which stays or crosses one edge of
the tree (a valid port leads to a tree neighbour by `TreeEmb.Good`, an invalid one back to the node;
never to the sentinel, `PhaseInv.phase_inv`), so phase `t` is a `Walk` of
`startRound (t + 1) - startRound t` steps.

| Lean | content | status |
|---|---|---|
| `phaseStart_mem` | the robots are on `L t` at the start of phase `t` | PROVED |
| `phase_walk` | phase `t` is a walk of `startRound (t+1) - startRound t` activations | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PhaseWalk

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.LayeredTree
open MobilityMatters.Survey.CollaborativeExploration.TraversalTrace
open MobilityMatters.Survey.CollaborativeExploration.TreeEmbed
open MobilityMatters.Survey.CollaborativeExploration.PhaseSched

open MobilityMatters.Survey.CollaborativeExploration.PhaseInv in
/-- **One phase round is one activation**: if the rounds `0, …, r` are phase rounds (before the
cut-off, phase `< len`), the robots' nodes of `I` at rounds `r` and `r + 1` differ by a `OneStep`. -/
theorem walk_step (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (m : ℕ) (h : al.program.agents = k) (r : ℕ)
    (hr : ∀ r' ≤ r, r' < m ∧ phaseAt E k hk al m h r' < I.len) :
    OneStep (fun i : Fin k => posN E k hk (phaseSeq E k hk al m h r).1 (Fin.cast h.symm i))
      (fun i : Fin k => posN E k hk (phaseSeq E k hk al m h (r + 1)).1 (Fin.cast h.symm i)) := by
  obtain ⟨-, -, -, hinj, hsent, -, hinv, ustar, -, hnbr⟩ := id hE
  have hsucc : (phaseSeq E k hk al m h (r + 1)).1 =
      gstep al (E.inst k hk) ((phaseRun E k hk al m h).sched r) (phaseSeq E k hk al m h r).1 := rfl
  have hpos : ∀ (c : Conf al (E.inst k hk)) j u, u ∈ I.nodes → (c j).1.1 = E.node u →
      posN E k hk c j = u := by
    intro c j u hu hj
    show back E (c j).1.1 = u
    rw [hj]
    exact back_node E hinj hu
  have inv0 := phase_inv al w k hk I E hE m h r (fun r' hr' => hr r' hr'.le)
  have inv1 := phase_inv al w k hk I E hE m h (r + 1) (fun r' hr' => hr r' (by omega))
  have hin : ∀ j, j ∉ (phaseRun E k hk al m h).sched r →
      posN E k hk (phaseSeq E k hk al m h (r + 1)).1 j = posN E k hk (phaseSeq E k hk al m h r).1 j := by
    intro j hj
    have h0 : gstep al (E.inst k hk) ((phaseRun E k hk al m h).sched r)
        (phaseSeq E k hk al m h r).1 j = (phaseSeq E k hk al m h r).1 j :=
      Common.step_inactive (graphAgentSystemG true (E.inst k hk) al.program)
        (al.program.toAlgorithmG (E.inst k hk) true) _ (env0 al (E.inst k hk)) _ hj
    show back E ((phaseSeq E k hk al m h (r + 1)).1 j).1.1 =
      back E ((phaseSeq E k hk al m h r).1 j).1.1
    rw [hsucc, h0]
  by_cases hex : ∃ i0, i0 ∈ (phaseRun E k hk al m h).sched r
  · obtain ⟨i0, hi0⟩ := hex
    obtain ⟨i, rfl⟩ : ∃ i : Fin k, Fin.cast h.symm i = i0 := ⟨Fin.cast h i0, Fin.ext rfl⟩
    refine ⟨i, fun j hj => ?_, ?_⟩
    · show posN E k hk (phaseSeq E k hk al m h (r + 1)).1 (Fin.cast h.symm j) =
        posN E k hk (phaseSeq E k hk al m h r).1 (Fin.cast h.symm j)
      apply hin
      intro hjS
      apply hj
      have h2 := congrArg Fin.val
        (phaseRun_sequential E k hk al m h r (Fin.cast h.symm j) (Fin.cast h.symm i) hjS hi0)
      exact Fin.ext h2
    · show posN E k hk (phaseSeq E k hk al m h (r + 1)).1 (Fin.cast h.symm i) =
          posN E k hk (phaseSeq E k hk al m h r).1 (Fin.cast h.symm i) ∨
        AdjNode (posN E k hk (phaseSeq E k hk al m h r).1 (Fin.cast h.symm i))
          (posN E k hk (phaseSeq E k hk al m h (r + 1)).1 (Fin.cast h.symm i))
      obtain ⟨u, hu, hcu, -⟩ := inv0 (Fin.cast h.symm i)
      obtain ⟨v, hv, hcv, -⟩ := inv1 (Fin.cast h.symm i)
      rw [hpos _ _ u hu hcu, hpos _ _ v hv hcv]
      rw [hsucc] at hcv
      rcases gstep_pos E k hk al _ _ _ hi0 with hst | ⟨p, hst⟩
      · left
        exact hinj v hv u hu (hcv.symm.trans (hst.trans hcu))
      · rw [hcu] at hst
        have hvn : E.node v = E.G.nbr (E.node u) p := hcv.symm.trans hst
        by_cases hdeg : E.G.degree (E.node u) ≤ p.val
        · left
          exact hinj v hv u hu (hvn.trans (hinv _ p hdeg))
        · rcases hnbr u hu p (Nat.lt_of_not_le hdeg) with ⟨hs, -⟩ | ⟨v', hv', hnv, hadj⟩
          · exact absurd (hvn.trans hs) (hsent v hv)
          · right
            rw [hinj v hv v' hv' (hvn.trans hnv)]
            exact hadj
  · simp only [not_exists] at hex
    refine ⟨⟨0, hk⟩, fun j _ => hin (Fin.cast h.symm j) (hex _), Or.inl (hin _ (hex _))⟩

/-- At the start of phase `t` every robot is on a node of `L t`. -/
theorem phaseStart_mem (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (m : ℕ) (h : al.program.agents = k) (t : ℕ)
    (ht : t ≤ I.len) (hr : Reached E k hk al m h t) (i : Fin k) :
    phaseStart E k hk al m h t i ∈ I.layer t := by
  have hinj := hE.2.2.2.1
  show posN E k hk (phaseSeq E k hk al m h (startRound E k hk al m h t)).1 (Fin.cast h.symm i) ∈
    I.layer t
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [startRound_zero]
    have h0 : ((phaseSeq E k hk al m h 0).1 (Fin.cast h.symm i)).1.1 = E.node [] := rfl
    show back E ((phaseSeq E k hk al m h 0).1 (Fin.cast h.symm i)).1.1 ∈ I.layer 0
    rw [h0, PhaseInv.back_node E hinj (root_mem I), I.layer_zero]
    exact Finset.mem_singleton_self _
  · obtain ⟨-, hge, hlt⟩ := startRound_spec E k hk al m h hr
    generalize startRound E k hk al m h t = r at hge hlt ⊢
    have hq : (phaseSeq E k hk al m h r).2 < t := by
      cases r with
      | zero => exact htpos
      | succ r' => exact hlt r' (Nat.lt_succ_self r')
    have hlt1 : t - 1 < advance I (posN E k hk (phaseSeq E k hk al m h r).1)
        (phaseSeq E k hk al m h r).2 := by
      have : t - 1 < phaseAt E k hk al m h r := by omega
      exact this
    have hmin := PhaseInv.advance_min I (posN E k hk (phaseSeq E k hk al m h r).1)
      (phaseSeq E k hk al m h r).2 hlt1
    by_contra hni
    exact hmin ⟨by omega, Or.inr ⟨Fin.cast h.symm i, by rwa [show t - 1 + 1 = t by omega]⟩⟩

/-- Phase `t` is a walk of `startRound (t + 1) - startRound t` activations. -/
theorem phase_walk (al : GraphAgentAlgorithm) (w k : ℕ) (hk : 1 ≤ k) (I : Instance)
    (E : TreeEmb w I) (hE : E.Good k hk) (m : ℕ) (h : al.program.agents = k) (t : ℕ)
    (ht : t < I.len) (hr : Reached E k hk al m h (t + 1)) :
    Walk (phaseStart E k hk al m h t) (phaseStart E k hk al m h (t + 1))
      (startRound E k hk al m h (t + 1) - startRound E k hk al m h t) := by
  have hab := startRound_mono E k hk al m h (Nat.le_succ t) hr
  obtain ⟨hbm, -, hlt⟩ := startRound_spec E k hk al m h hr
  refine ⟨fun s i => posN E k hk
      (phaseSeq E k hk al m h (startRound E k hk al m h t + s)).1 (Fin.cast h.symm i),
    rfl, ?_, ?_⟩
  · funext i
    show posN E k hk (phaseSeq E k hk al m h (startRound E k hk al m h t +
        (startRound E k hk al m h (t + 1) - startRound E k hk al m h t))).1 (Fin.cast h.symm i) =
      posN E k hk (phaseSeq E k hk al m h (startRound E k hk al m h (t + 1))).1 (Fin.cast h.symm i)
    rw [Nat.add_sub_cancel' hab]
  · intro s hs
    have hstep := walk_step al w k hk I E hE m h (startRound E k hk al m h t + s)
      (fun r' hr' => ⟨by omega, by have := hlt r' (by omega); omega⟩)
    rwa [show startRound E k hk al m h t + s + 1 = startRound E k hk al m h t + (s + 1) by omega]
      at hstep

end MobilityMatters.Survey.CollaborativeExploration.PhaseWalk
