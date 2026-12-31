module

public import MobilityMatters.Survey.BroadcastAgents.Core
public import MobilityMatters.Survey.BroadcastAgents.Models.DynamicComplete
public import MobilityMatters.Survey.BroadcastAgents.Models.Static
public import MobilityMatters.Survey.BroadcastAgents.Models.Assumptions.DynamicComplete

@[expose] public section

/-! Transfer the fixed-team algorithms and lower bounds to the input-team models. -/
namespace MobilityMatters.Survey.BroadcastAgents.TeamShapes

open MobilityMatters.Formalization
open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.Models
open MobilityMatters.Survey.BroadcastAgents.Core

/-- Run a fixed-team algorithm on its team; other teams stay in place. -/
noncomputable def uniformOf (alg : BAlgorithm) : BUniformProgram where
  step := fun n k G obs hist i => by
    classical
    by_cases h : k = alg.agents
    · subst k
      exact alg.step n G obs hist i
    · exact obs.pos i

theorem uniformOf_run (alg : BAlgorithm) :
    (uniformOf alg).runAlgorithm alg.agents = alg := by
  cases alg with
  | mk k hk step =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ k =>
        simp [BUniformProgram.runAlgorithm, uniformOf]
        exact heq_of_eq rfl

theorem liftedClaim (ax : BroadcastAxes) (alg : BAlgorithm)
    (hin : ∃ w, (assemble ax broadcastGoal).admits alg w)
    (hsol : ∀ w, (assemble ax broadcastGoal).admits alg w →
      (assemble ax broadcastGoal).Solves alg w) :
    ClaimT (assembleT ax broadcastGoal) (.exact alg.agents) .finite .finite .finite := by
  obtain ⟨w₀, hw₀⟩ := hin
  refine ⟨uniformOf alg, 0, ⟨w₀, ?_, ?_⟩, trivial, trivial, trivial, ?_⟩
  · change (assemble ax broadcastGoal).admits ((uniformOf alg).runAlgorithm w₀.team) w₀
    rw [hw₀.1, uniformOf_run]
    exact hw₀
  · exact hw₀.1
  · intro w hw
    have ht : w.team = alg.agents := hw.2
    have hi : InstanceOk ax w := (assembleT_admits ax broadcastGoal _ w).1 hw.1
    change (assemble ax broadcastGoal).Solves ((uniformOf alg).runAlgorithm w.team) w
    rw [ht, uniformOf_run]
    exact hsol w ⟨ht, hi⟩

/-- Static broadcast for the exact two-agent class. -/
theorem static_two : ClaimT model_static (.exact 2) .finite .finite .finite := by
  apply liftedClaim axes_static meetAlg
  · exact k3_admitted axes_static (by trivial)
  · exact fun w hw => meet_solves_static axes_static rfl w hw

/-- **Static broadcast for the exact two-agent class, in time `O(D)`** (6 Nov 2026): the
generated row of `static` restored its time bound once `D` became a measure of the model
(`Model.diameter`); `meetAlg` broadcasts within the diameter on every covered instance
(`Core.meet_time_le_diameter`). -/
theorem static_two_time :
    ClaimT model_static (.exact 2) .finite .finite (.bigO fun w => model_static.diameter w) := by
  refine ⟨uniformOf meetAlg, 0, ⟨⟨k3Instance, ?_, rfl⟩, trivial, trivial, ⟨⟨1, ?_⟩, ?_⟩, ?_⟩⟩
  · apply (assembleT_admits _ _ _ _).2
    exact ⟨SimpleGraph.connected_top (V := Fin 3), trivial, le_rfl, k3Instance_injective⟩
  · intro w hw
    have ht : w.team = meetAlg.agents := hw.2
    have hi : InstanceOk axes_static w := (assembleT_admits _ _ _ w).1 hw.1
    have h := (meet_time_le_diameter axes_static rfl w ⟨ht, hi⟩).2
    change (assemble axes_static broadcastGoal).time ((uniformOf meetAlg).runAlgorithm w.team) w ≤
      1 * (assemble axes_static broadcastGoal).diameter w + 1
    rw [ht, uniformOf_run]
    omega
  · intro w hw
    have ht : w.team = meetAlg.agents := hw.2
    have hi : InstanceOk axes_static w := (assembleT_admits _ _ _ w).1 hw.1
    change (assemble axes_static broadcastGoal).timeBounded
      ((uniformOf meetAlg).runAlgorithm w.team) w
    rw [ht, uniformOf_run]
    exact (meet_time_le_diameter axes_static rfl w ⟨ht, hi⟩).1
  · intro w hw
    have ht : w.team = meetAlg.agents := hw.2
    have hi : InstanceOk axes_static w := (assembleT_admits _ _ _ w).1 hw.1
    change (assemble axes_static broadcastGoal).Solves ((uniformOf meetAlg).runAlgorithm w.team) w
    rw [ht, uniformOf_run]
    exact meet_solves_static axes_static rfl w ⟨ht, hi⟩

/-- Teams smaller than two are excluded by the family model. -/
theorem below_two (ax : BroadcastAxes) :
    NeedsAgents (assembleT ax broadcastGoal) 2 .finite .finite .finite := by
  intro j hj
  apply QuestionOnT.of_not_inhabited
  rintro ⟨u, C, w, hw, -⟩
  have hok := (assembleT_admits ax broadcastGoal u w).1 hw.1
  have ht : w.team = j := hw.2
  have := hok.2.2.1
  omega

/-- Three agents broadcast on all rings. -/
theorem ring_three : ClaimT model_dynamic_ring (.exact 3) .finite .finite .finite := by
  exact liftedClaim axes_dynamic_ring ringThreeAlg ringThree_admitted ringThree_solves

/-- No program with two agents solves all rings: the five-ring is a counterexample.
The smaller teams are outside the domain. -/
theorem ring_below_three : NeedsAgents model_dynamic_ring 3 .finite .finite .finite := by
  intro j hj
  by_cases h : j < 2
  · exact below_two axes_dynamic_ring j h
  · have hj2 : j = 2 := by omega
    subst j
    apply QuestionOnT.of_forall
    intro u C _
    let w : BInstance := ⟨5, ring5, 2, fun i => ⟨i.val, by omega⟩⟩
    have hw : InstanceOk axes_dynamic_ring w := by
      refine ⟨ring5_connected, ring5_isRing, le_rfl, ?_⟩
      intro i j h
      exact Fin.ext (congrArg (fun x : Fin 5 => x.val) h)
    refine ⟨w, ⟨(assembleT_admits _ _ _ _).2 hw, rfl⟩, trivial, ?_⟩
    change ¬ BSolves axes_dynamic_ring (u.runAlgorithm 2) w
    exact ring_two_agents_fail axes_dynamic_ring rfl rfl (u.runAlgorithm 2) rfl w le_rfl

/-- **The row with its class** (11 Nov 2026, defect queue item 14): no program with fewer than
three agents solves every admitted ring of at least five nodes ([Das2026Broadcast] Theorem 4.1);
teams `0` and `1` are outside the family. -/
theorem ring_below_three_ge_five :
    NeedsAgents model_dynamic_ring 3 .finite .finite .finite
      (fun w => 5 ≤ model_dynamic_ring.size w) := by
  intro j hj
  by_cases h : j < 2
  · apply QuestionOnT.of_not_inhabited
    rintro ⟨u, C, w, hw, -⟩
    have hok := (assembleT_admits axes_dynamic_ring broadcastGoal u w).1 hw.1
    have ht : w.team = j := hw.2
    have := hok.2.2.1
    omega
  · have hj2 : j = 2 := by omega
    subst j
    apply QuestionOnT.of_forall
    intro u C _
    let w : BInstance := ⟨5, ring5, 2, fun i => ⟨i.val, by omega⟩⟩
    have hw : InstanceOk axes_dynamic_ring w := by
      refine ⟨ring5_connected, ring5_isRing, le_rfl, ?_⟩
      intro i j h
      exact Fin.ext (congrArg (fun x : Fin 5 => x.val) h)
    refine ⟨w, ⟨(assembleT_admits _ _ _ _).2 hw, rfl⟩, le_rfl, ?_⟩
    change ¬ BSolves axes_dynamic_ring (u.runAlgorithm 2) w
    exact ring_two_agents_fail axes_dynamic_ring rfl rfl (u.runAlgorithm 2) rfl w le_rfl

/-- The source's stronger per-instance ring result, on rings of size at least five. -/
theorem ring_lower_n_ge_five :
    ∀ u w, model_dynamic_ring.admits u w → 5 ≤ w.n → w.team < 3 →
      ¬ model_dynamic_ring.Solves u w := by
  intro u w hw hn ht
  have hok := (assembleT_admits _ _ _ _).1 hw
  have htwo : w.team = 2 := by have := hok.2.2.1; omega
  change ¬ BSolves axes_dynamic_ring (u.runAlgorithm w.team) w
  rw [htwo]
  exact ring_two_agents_fail axes_dynamic_ring rfl rfl (u.runAlgorithm 2) rfl w hn

/-- The complete-graph lower bound lifts for each admitted input team. -/
theorem complete_lower :
    Claims.broadcast_agents.obligation_lb_Das2026Broadcast_dynamic_complete_0
      model_dynamic_complete model_dynamic_complete_assumptions := by
  intro u w hlt
  change ¬ BSolves axes_dynamic_complete (u.runAlgorithm w.team) w
  intro hs
  have htwo : 2 ≤ w.team := hs.1.2.2.1
  have hlt' : max 2 w.team < w.n - 1 := by
    change w.team < w.n - 1 at hlt
    simpa [Nat.max_eq_right htwo] using hlt
  exact obligation_lb_Das2026Broadcast_dynamic_complete_0_assembled
    axes_dynamic_complete rfl rfl rfl (u.runAlgorithm w.team) w hlt' hs

end MobilityMatters.Survey.BroadcastAgents.TeamShapes
