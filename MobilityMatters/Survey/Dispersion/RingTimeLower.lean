module

public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Assemble.GraphAgents.RunFollowsFacts
public import MobilityMatters.Survey.Dispersion.UniformTime
public import MobilityMatters.Survey.Dispersion.Models.Base
public import MobilityMatters.Survey.Dispersion.Models.Common
public import MobilityMatters.Survey.Dispersion.Models.Ring
public import MobilityMatters.Survey.Dispersion.Models.Rooted
public import MobilityMatters.Survey.Dispersion.RingTimeLowerLemmas
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Rooted
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Ring
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base

@[expose] public section

/-!
# Dispersion needs `Ω(k)` rounds, in the generated models

Kshemkalyani–Ali 2019, Theorem 2.1 (the time lower bound of dispersion), proved over the
**generated** models of the variants `base`, `rooted` and `ring` of the family
`dispersion` (`Survey/Dispersion/Models.lean`), with the repaired `Ω`-shape
(`NeedsOmega`, 1 November 2026).

The hard instances are rings `C_n` (`n = N + k + 3`, any `N`) whose `k` agents all start
on node `0`; the ports `0` and `1` of a node lead to its successor and its predecessor.
By the locality of the engine (`round_pos`), after `t` synchronous rounds every agent is
at a node `j mod n` with `|j| ≤ t`, so at most `2t + 1` nodes are occupied, and the
agents can be dispersed only in a round `r` with `k ≤ 2r + 1`.  The variants are `sync`,
fault-free and without node memory, so the synchronous run is the only execution the
axes admit (`sync_exec_eq_run`) and the time measure is the first round of the goal in it
(`instanceTime_ge_of_sync`).  Hence `k ≤ 2 · time + 2`.

The witness instances are **admitted** (well formed for the axes, with the algorithm's
team), as the repaired shape requires.

The lemmas `execOk_good_followsG`, `execOk_good_follows` and `execOk_good_follows_silent` (used by
`compose_dispersion_one_agent_solver` below) do not depend on the family, but they read `partsOf` and
`faultsOf` (`Assemble/GraphAgents/ComposeFacts.lean`, whose import closure reaches every family's goal),
so they cannot move to `Techniques/` (hub task 4677); they live in the engine layer, in
`Assemble/GraphAgents/RunFollowsFacts.lean`, under this namespace (hub task 4720, 18 Dec 2026).
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open Fin.CommRing

/-! ## The ring instance -/

/-! ## Locality on the ring -/

/-! ## The bound in the generated models -/

/-- The time lower bound with **one constant for every algorithm** (`c = 2`, whatever the
team): the content of the bound.  The generated shape `NeedsOmega` lets the constant depend
on the algorithm, and the team of an algorithm is fixed (`assemble.admits`), so a bound in
the team alone is met by every measure (`FixedTeamShape.needsOmega_of_fixed_team`); this
form is the one that says the time grows with the team. -/
theorem time_lower_uniform (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∃ c : ℕ, 0 < c ∧ ∀ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      (∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w → (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w) →
      ∀ N : ℕ, ∃ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w ∧ (compose axes familyGoal false (partsOf axes familyGoal)).size w ≥ N ∧
        (compose axes familyGoal false (partsOf axes familyGoal)).team w ≤
          c * (compose axes familyGoal false (partsOf axes familyGoal)).time alg w + c := by
  classical
  refine ⟨2, by norm_num, fun alg hsol N => ?_⟩
  set k := alg.1.program.agents with hkdef
  have hk : 1 ≤ k := alg.1.program.hagents
  let m := N + k
  let w := ringInst m k hk
  have hadm : (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w :=
    ⟨rfl, ringInst_ok axes m k hk (by omega) hc hi hf hin ht hteam hnode⟩
  refine ⟨w, hadm, ?_, ?_⟩
  · change m + 3 ≥ N; omega
  · have h : alg.1.program.agents = w.team := rfl
    have hS := hsol w hadm
    change (partsOf axes familyGoal).graphTask axes alg.1 w
      (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
    set E := (graphAgentExecution w alg.1.program ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
    have hadmE := syncExecution_admitted axes familyGoal (a := alg.1) h hsync hf (by decide) hglob
    have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
    change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
    obtain ⟨T, hdT, hstay⟩ := hread
    have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
      intro a
      simp [goodTeam, goodTeamOf, w, ringInst]
      exact a.isLt
    -- the goal, read in a round
    have hholds_iff : ∀ (e : GraphAgentExecution alg.1 w) r,
        (partsOf axes familyGoal).holdsAt e r ↔
          ((∀ a b, a ≠ b → agentPosition e r a ≠ agentPosition e r b) ∧
            ∀ t' ≥ r, ∀ a, agentPosition e t' a = agentPosition e r a) := by
      intro e r
      change ((∀ a b, a ∈ goodTeamOf (p := alg.1.program) (w := w) →
          b ∈ goodTeamOf (p := alg.1.program) (w := w) → a ≠ b →
            agentPosition e r a ≠ agentPosition e r b) ∧
          ∀ t' ≥ r, ∀ a ∈ goodTeamOf (p := alg.1.program) (w := w),
            agentPosition e t' a = agentPosition e r a) ↔ _
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun a b hab => h1 a b (hgood a) (hgood b) hab,
          fun t' ht' a => h2 t' ht' a (hgood a)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun a b _ _ hab => h1 a b hab, fun t' ht' a _ => h2 t' ht' a⟩
    have hcongr : ∀ (e e' : GraphAgentExecution alg.1 w) r,
        (∀ t, e.conf t = e'.conf t) → (partsOf axes familyGoal).holdsAt e r →
          (partsOf axes familyGoal).holdsAt e' r := by
      intro e e' r hc he
      rw [hholds_iff] at he ⊢
      simpa only [agentPosition, hc] using he
    have hreach : (partsOf axes familyGoal).holdsAt E T := by
      rw [hholds_iff]
      exact ⟨fun a b hab => hdT a b (hgood a) (hgood b) hab,
        fun t' ht' a => hstay t' ht' a (hgood a)⟩
    have hlate : ∀ r < k / 2, ¬ (partsOf axes familyGoal).holdsAt E r := by
      intro r hr hhold
      rw [hholds_iff] at hhold
      have := card_le_of_dispersed axes alg.1.program m k hk h r hhold.1
      omega
    have hge := instanceTime_ge_of_sync axes familyGoal alg.1 w h hsync hf hmem (by decide)
      hcongr T hreach (k / 2) hlate hglob
    change w.team ≤ 2 * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + 2
    change k ≤ _
    omega

/-- The dispersion lower bound for one model `compose axes familyGoal false (partsOf axes familyGoal)`, for the axes of
`base`, `rooted` and `ring`. -/
theorem time_lower (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    NeedsOmega (compose axes familyGoal false (partsOf axes familyGoal)) (fun alg w => (compose axes familyGoal false (partsOf axes familyGoal)).time alg w)
      (fun w => (compose axes familyGoal false (partsOf axes familyGoal)).team w) := by
  obtain ⟨c₀, hc₀, h⟩ := time_lower_uniform axes hc hi hf hin ht hteam hsync hmem hnode hglob
  exact fun alg hsol => ⟨c₀, hc₀, h alg hsol⟩

/-- The bound of `time_lower_uniform` in the shape of `UniformTime` (one constant for every
algorithm of the fixed-team assembler). -/
theorem time_uniformTimeLower (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hf : axes.faults = .none)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    UniformTime.UniformTimeLower axes familyGoal (fun w => (fun k : ℕ => k) w.team) :=
  UniformTime.UniformTimeLower.of_sized
    (time_lower_uniform axes hc hi hf hin ht hteam hsync hmem hnode hglob)

/-- **Kshemkalyani–Ali 2019, Theorem 2.1, variant `base`, generated model** (one program for
every team, `NeedsOmegaTimeT` with the growth clause; 6 Nov 2026). -/
theorem obligation_lb_Kshemkalyani2019Efficient_base_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_base_0 model_base
      model_base_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_base_eq (fun k => k) UniformTime.grow_id
    (time_uniformTimeLower axes_base rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl rfl rfl)

/-- **Kshemkalyani–Ali 2019, Theorem 2.1, variant `rooted`, generated model.** -/
theorem obligation_lb_Kshemkalyani2019Efficient_rooted_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_rooted_0 model_rooted
      model_rooted_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_rooted_eq (fun k => k) UniformTime.grow_id
    (time_uniformTimeLower axes_rooted rfl rfl rfl (Or.inr rfl) (Or.inl rfl) rfl rfl rfl)

/-- **Kshemkalyani–Ali 2019, Theorem 2.1, variant `ring`, generated model.** -/
theorem obligation_lb_Kshemkalyani2019Efficient_ring_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2019Efficient_ring_0 model_ring
      model_ring_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_ring_eq (fun k => k) UniformTime.grow_id
    (time_uniformTimeLower axes_ring rfl rfl rfl (Or.inl rfl) (Or.inr rfl) rfl rfl rfl)

/-- **One agent disperses, in every variant of the family `dispersion`**, over the parts (the
legacy `Assemble.GraphAgents.assemble_dispersion_one_agent_solver`, restated at
`compose axes familyGoal false (partsOf axes familyGoal)`; same proof): the idle algorithm of a
team of one agent meets the goal in every instance it admits. -/
theorem compose_dispersion_one_agent_solver (axes : GraphAgentAxes) :
    ∃ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      (compose axes familyGoal false (partsOf axes familyGoal)).agents alg = 1 ∧
      ∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w →
        (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w := by
  refine ⟨⟨idleAlgorithm 1 le_rfl, fun _ => idleProgram_silent 1 le_rfl⟩, rfl, ?_⟩
  rintro w ⟨hteam, -⟩
  refine ⟨hteam.symm, ⟨fun _ => idleProgram_silent 1 le_rfl,
    Parts.regBoundedOn_of_not_usesReg _ axes w _ rfl⟩,
    fun h => absurd (show GraphAgentFamily.dispersion = .exploration from h) (by decide),
    fun h => absurd (show GraphAgentFamily.dispersion = .rendezvous from h) (by decide), ?_⟩
  intro _ e _ _ hok
  refine ⟨0, ?_, ?_⟩
  · intro a b _ _ hab
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    exact absurd (Fin.ext (by omega)) hab
  · intro t _ a ha
    exact idle_position_const e a (execOk_good_follows_silent (idleProgram_silent 1 le_rfl) hok a ha) t

/-- **Non-vacuity of the fixed-team assembler** (not of the generated models).  The fixed-team
assembler `compose axes familyGoal false (partsOf axes familyGoal)` has an algorithm that meets the goal in every instance it
admits (the one-agent algorithm, `compose_dispersion_one_agent_solver`).  Since 6 Nov 2026 the
generated models are the uniform ones (`UniformTime`), whose non-vacuity needs one program that
disperses every team: none is formalised, so the non-vacuity of the generated rows is pending. -/
theorem nonvacuous (axes : GraphAgentAxes) :
    ∃ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      ∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w → (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w := by
  obtain ⟨alg, -, h⟩ := compose_dispersion_one_agent_solver axes
  exact ⟨alg, h⟩

end MobilityMatters.Survey.Dispersion.RingTimeLower
