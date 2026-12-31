module

public import MobilityMatters.Survey.Dispersion.RingTimeLower
public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Assemble.GraphAgents.GlobalSync

@[expose] public section

/-!
# Dispersion, `global`: the ring time lower bound `Ω(k)` over the global run

Subtask of hub task 1526 (follow-up F1 of #362).  `RingTimeLower.time_uniformTimeLower` needs
`(communicationOf axes.communication).glob = false`: it reads the co-located synchronous run.  Since
hub task 362 `model_global` admits only runs that follow the global view, so the same locality
argument (one edge per round, at most `2t + 1` occupied ring nodes after `t` rounds) is to be run
over the global synchronous run `GlobalSync.runG` (`GlobalSync.canonG_admitted`,
`GlobalSync.roundG_pos`).

The argument (Kshemkalyani–Ali, Theorem 2.1, read over the global view).  On the ring instance
`RingTimeLower.ringInst` (all `k` agents on node `0`) the global synchronous run `canonG` is an
admitted execution of `model_global` (`canonG_admitted`, `execDelay = 0`).  By locality
(`roundG_pos`; the move of an agent does not depend on the view) after `r` rounds of that run every
agent is at `j mod n` with `|j| ≤ r` (`runG_pos_near`), so the agents are dispersed in round `r`
only if `k ≤ 2r + 1` (`card_le_of_dispersedG`).  If the algorithm has a uniform time bound `t`
(the least one is the time measure), the bound applied to the admitted run `canonG` gives a round
`r ≤ t` in which the goal holds, so `k ≤ 2 t + 1`.  No determinism of the global model is needed:
one admitted run in which the goal is late suffices, since the time bound quantifies over every
admitted run.  The indistinguishability caveat of the global view does not arise: the argument
reads only positions, and positions change by at most one edge per round whatever the agents see.
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLowerGlobalRun

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Assemble.GraphAgents.GlobalSync MobilityMatters.Survey.Dispersion.RingTimeLower Fin.CommRing in
/-- After `t` rounds of the **global** synchronous run from node `0`, every agent is at `j mod n`
with `|j| ≤ t` (locality: `roundG_pos`). -/
theorem runG_pos_near (axes : GraphAgentAxes) (p : GraphAgentProgram) (m k : ℕ)
    (hk : 1 ≤ k) (h : p.agents = (ringInst m k hk).team) (t : ℕ) (i : Fin p.agents) :
    ∃ j : ℤ, |j| ≤ t ∧
      (runG (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) t i).1.1 =
        ((j : ℤ) : Fin (m + 3)) := by
  induction t generalizing i with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    change (0 : Fin (m + 3)) = ((0 : ℤ) : Fin (m + 3))
    simp
  | succ t ih =>
    obtain ⟨j, hj, hpos⟩ := ih i
    have hrun : runG (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h)
        (t + 1) = roundG (ringInst m k hk) p
          (runG (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) t) := rfl
    rw [hrun]
    rcases roundG_pos (ringInst m k hk) p
        (runG (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) t) i with
      hs | ⟨q, hq⟩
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

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Assemble.GraphAgents.GlobalSync MobilityMatters.Survey.Dispersion.RingTimeLower Fin.CommRing in
/-- Dispersed agents on the ring after `r` rounds of the global run: `k ≤ 2r + 1`. -/
theorem card_le_of_dispersedG (axes : GraphAgentAxes) (p : GraphAgentProgram) (m k : ℕ)
    (hk : 1 ≤ k) (h : p.agents = (ringInst m k hk).team) (r : ℕ)
    (hdist : ∀ a b : Fin p.agents, a ≠ b →
      (runG (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) r a).1.1 ≠
      (runG (ringInst m k hk) p ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) r b).1.1) :
    k ≤ 2 * r + 1 := by
  let pos : Fin p.agents → Fin (m + 3) := fun i => (runG (ringInst m k hk) p
    ((partsOf axes familyGoal).initialConf (ringInst m k hk) p h) r i).1.1
  let S : Finset (Fin (m + 3)) :=
    (Finset.Icc (-(r : ℤ)) r).image (fun j : ℤ => ((j : ℤ) : Fin (m + 3)))
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin p.agents)), pos i ∈ S := by
    intro i _
    obtain ⟨j, hj, hpos⟩ := runG_pos_near axes p m k hk h r i
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpos.symm⟩
    · have := neg_abs_le j; linarith
    · have := le_abs_self j; linarith
  have hinj : Set.InjOn pos (Finset.univ : Finset (Fin p.agents)) := by
    intro a _ b _ hab
    by_contra hne
    exact hdist a b hne hab
  have h1 := Finset.card_le_card_of_injOn pos hmaps hinj
  have h2 : S.card ≤ (Finset.Icc (-(r : ℤ)) r).card := Finset.card_image_le
  rw [Int.card_Icc] at h2
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hk' : p.agents = k := h
  have : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
  omega

open MobilityMatters.Common MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Assemble.GraphAgents.GlobalSync MobilityMatters.Survey.Dispersion.RingTimeLower Fin.CommRing in
/-- The bound over the global run (proof of `time_uniformTimeLower_global`). -/
theorem time_uniformTimeLower_global_aux :
    UniformTime.UniformTimeLower axes_global familyGoal (fun w => (fun k : ℕ => k) w.team) := by
  classical
  refine ⟨2, by norm_num, fun alg _hsol => ?_⟩
  set k := alg.1.program.agents with hkdef
  have hk : 1 ≤ k := alg.1.program.hagents
  let w := ringInst k k hk
  have hadm : (compose axes_global familyGoal false (partsOf axes_global familyGoal)).admits alg w :=
    ⟨rfl, ringInst_ok axes_global k k hk (by omega) rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl⟩
  refine ⟨w, hadm, ?_⟩
  by_cases hb : (compose axes_global familyGoal false (partsOf axes_global familyGoal)).timeBounded alg w
  · right
    change ∃ h : alg.1.program.agents = w.team, ∃ t,
      (partsOf axes_global familyGoal).TimeBound axes_global alg.1 w h t at hb
    obtain ⟨h, t, ht⟩ := hb
    have hex : ∃ t, (partsOf axes_global familyGoal).TimeBound axes_global alg.1 w h t := ⟨t, ht⟩
    change w.team ≤ 2 * leastTime ((partsOf axes_global familyGoal).TimeBound axes_global alg.1 w) + 2
    have hL : leastTime ((partsOf axes_global familyGoal).TimeBound axes_global alg.1 w) =
        Nat.find hex := by
      unfold leastTime
      rw [dite_eq_left h, dite_eq_left hex]
    rw [hL]
    have hspec := Nat.find_spec hex
    obtain ⟨hT, h0, hok, hd⟩ := canonG_admitted (partsOf axes_global familyGoal) axes_global
      rfl rfl rfl (by decide) w alg.1.program h
    obtain ⟨r, hr, hhold⟩ := hspec (canonG (partsOf axes_global familyGoal) w alg.1.program h)
      hT h0 hok
    rw [hd, zero_add] at hr
    have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeamOf (p := alg.1.program) (w := w) := by
      intro a
      simp [goodTeamOf, w, ringInst]
      exact a.isLt
    change (∀ a b, a ∈ goodTeamOf (p := alg.1.program) (w := w) →
          b ∈ goodTeamOf (p := alg.1.program) (w := w) → a ≠ b →
            agentPosition (canonG (partsOf axes_global familyGoal) w alg.1.program h) r a ≠
              agentPosition (canonG (partsOf axes_global familyGoal) w alg.1.program h) r b) ∧
          ∀ t' ≥ r, ∀ a ∈ goodTeamOf (p := alg.1.program) (w := w),
            agentPosition (canonG (partsOf axes_global familyGoal) w alg.1.program h) t' a =
              agentPosition (canonG (partsOf axes_global familyGoal) w alg.1.program h) r a at hhold
    have hcard := card_le_of_dispersedG axes_global alg.1.program k k hk h r
      (fun a b hab => hhold.1 a b (hgood a) (hgood b) hab)
    change k ≤ 2 * Nat.find hex + 2
    omega
  · left; exact hb

/-- The uniform `Ω(k)` time lower bound of dispersion for the axes of `global`, over the global
view. -/
theorem time_uniformTimeLower_global :
    UniformTime.UniformTimeLower axes_global familyGoal (fun w => (fun k : ℕ => k) w.team) :=
  time_uniformTimeLower_global_aux

end MobilityMatters.Survey.Dispersion.RingTimeLowerGlobalRun
