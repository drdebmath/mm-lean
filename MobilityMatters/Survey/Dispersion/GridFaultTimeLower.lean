module

public import MobilityMatters.Survey.Dispersion.GridTimeLower
public import MobilityMatters.Survey.Dispersion.Shared.GridinstOk
public import MobilityMatters.Survey.Dispersion.AsyncTimeLower
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.CrashGridOriented
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.CrashGrid

@[expose] public section

/-!
# Dispersion on grids with crash faults: time `Ω(√k)` (6 Nov 2026)

The rows `obligation_lb_Kshemkalyani2020Grids_crash_grid_0` and
`obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0` of the variants `crash-grid` and
`crash-grid-oriented` (crash faults, budget 1): `NeedsOmegaTime M (√team)`.

The argument is the locality bound of `GridTimeLower.time_lower_uniform` [Kshemkalyani2020Grids],
with the full-run step of `AsyncTimeLower.time_lower_any` in place of the synchronous one: the
fault-free synchronous run is admitted under every timing and fault model
(`AsyncTimeLower.fullExecution_admitted`), so every uniform time bound covers it, and in that run
`k` agents starting on a corner of a square grid occupy at most `(r + 1)^2` nodes after `r`
rounds (`GridTimeLower.card_le_of_dispersed`).  Hence `√k ≤ 2 · time + 2`.

The constant `c = 2` is fixed before the algorithm (`crash_grid_time_uniform_fixed`,
`crash_grid_oriented_time_uniform_fixed`): the old `NeedsOmegaTime` in the team alone was met
degenerately under the fixed team (`FixedTeamShape`, `verify/survey/dispersion-shape-2026-11-05.md`),
and the uniform form is the one that carries the content, as for the booked siblings `grid_0`,
`grid_oriented_0` and `crash_0`.

Non-vacuity of the fixed-team assembler: `GridTimeLower.nonvacuous` (the one-agent algorithm
solves every admitted instance) at `axes_crash_grid` and `axes_crash_grid_oriented`.

Since 6 Nov 2026 the generated models have the team in the instance (`UniformTime`): the
obligations are `NeedsOmegaTimeT`, lifted from the uniform constant `c = 2`; their non-vacuity
(one program that disperses every team) is pending.
-/

namespace MobilityMatters.Survey.Dispersion.GridFaultTimeLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.GridTimeLower
open MobilityMatters.Survey.Dispersion.AsyncTimeLower


/-- `gridInst_ok` without its unused fault hypothesis. -/
theorem gridInst_ok' (axes : GraphAgentAxes) (s k : ℕ) (hs : 0 < s) (hk : 1 ≤ k)
    (hks : k ≤ s * s) (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary)
    (ht : axes.topology = .grid) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl) :
    (partsOf axes familyGoal).instanceOk axes (gridInst s k hs hk) := by
  have hconnGrid : (gridGraph s s).Connected :=
    @MobilityMatters.Graphs.gridGraph_connected s s ⟨by omega⟩ ⟨by omega⟩
  have hconn : (gridHF s).Connected := (gridHIso s).connected_iff.mpr hconnGrid
  exact MobilityMatters.Survey.Dispersion.Shared.instanceOk_of_grid axes (gridInst s k hs hk) k
    hk hks rfl (fun _ => rfl) rfl rfl rfl hconn (gridInst_topology_ok axes s k hs hk ht)
    hc hi hin hteam hnode

/-- The grid time lower bound under every timing and fault model (the fault-free full run is
admitted), with one constant `c = 2` for every algorithm. -/
theorem grid_time_lower_any_uniform (axes : GraphAgentAxes)
    (hc : axes.count = .kLeN) (hi : axes.ids = .unique) (hin : axes.initial = .arbitrary)
    (ht : axes.topology = .grid) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∀ alg : (compose axes familyGoal false (partsOf axes familyGoal)).Algo,
      (∀ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w → (compose axes familyGoal false (partsOf axes familyGoal)).Solves alg w) →
      ∀ N : ℕ, ∃ w, (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w ∧ (compose axes familyGoal false (partsOf axes familyGoal)).size w ≥ N ∧
        (¬ (compose axes familyGoal false (partsOf axes familyGoal)).timeBounded alg w ∨
          Nat.sqrt ((compose axes familyGoal false (partsOf axes familyGoal)).team w) ≤
            2 * (compose axes familyGoal false (partsOf axes familyGoal)).time alg w + 2) := by
  classical
  intro alg hsol N
  set k := alg.1.program.agents with hkdef
  have hk : 1 ≤ k := alg.1.program.hagents
  let s := N + k
  have hs : 0 < s := by omega
  have hks : k ≤ s * s := by
    have hkS : k ≤ s := by dsimp [s]; omega
    nlinarith
  let w := gridInst s k hs hk
  have hadm : (compose axes familyGoal false (partsOf axes familyGoal)).admits alg w :=
    ⟨rfl, gridInst_ok' axes s k hs hk hks hc hi hin ht hteam hnode⟩
  refine ⟨w, hadm, ?_, ?_⟩
  · show N ≤ s * s
    have hNs : N ≤ s := by dsimp [s]; omega
    nlinarith
  · by_cases hbd : (compose axes familyGoal false (partsOf axes familyGoal)).timeBounded alg w
    swap
    · exact Or.inl hbd
    refine Or.inr ?_
    have h : alg.1.program.agents = w.team := rfl
    have hS := hsol w hadm
    change (partsOf axes familyGoal).graphTask axes alg.1 w
      (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
    set E := (graphAgentExecution w alg.1.program ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
    have hadmE := fullExecution_admitted axes familyGoal (a := alg.1) h (by decide) hglob
    have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
    change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
    obtain ⟨T, hdT, hstay⟩ := hread
    have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
      intro a
      simp [goodTeam, goodTeamOf, w, gridInst]
      exact a.isLt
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
    have hlate : ∀ r < Nat.sqrt k / 2, ¬ (partsOf axes familyGoal).holdsAt E r := by
      intro r hr hhold
      rw [hholds_iff] at hhold
      have hcard := card_le_of_dispersed axes alg.1.program s k hs hk h r hhold.1
      have hsqrt : Nat.sqrt k ≤ r + 1 := by
        have hle := Nat.sqrt_le_sqrt hcard
        rwa [Nat.sqrt_eq'] at hle
      have h2 : 2 * (r + 1) ≤ Nat.sqrt k := by
        have h1 : r + 1 ≤ Nat.sqrt k / 2 := by omega
        have h3 := Nat.mul_div_le (Nat.sqrt k) 2
        omega
      omega
    have hex : ∃ t, (partsOf axes familyGoal).TimeBound axes alg.1 w h t := by
      obtain ⟨h', t, ht⟩ := hbd
      exact ⟨t, ht⟩
    have hge := instanceTime_ge_of_full axes familyGoal alg.1 w h hex hadmE (Nat.sqrt k / 2) hlate
    change Nat.sqrt k ≤ 2 * leastTime ((partsOf axes familyGoal).TimeBound axes alg.1 w) + 2
    have hfin : Nat.sqrt k ≤ 2 * (Nat.sqrt k / 2) + 2 := by
      have h3 := Nat.mul_div_le (Nat.sqrt k) 2
      omega
    omega

/-- **Kshemkalyani–Ali 2019, the grid time lower bound, variant `crash-grid`, generated model**
(one program for every team, `NeedsOmegaTimeT` with the growth clause; 6 Nov 2026). -/
theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_0 model_crash_grid
      model_crash_grid_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_crash_grid_eq Nat.sqrt
    UniformTime.grow_sqrt (UniformTime.UniformTimeLower.of_sized_any 2 (by norm_num)
      (grid_time_lower_any_uniform axes_crash_grid rfl rfl rfl rfl rfl))

/-- **The same for `crash-grid-oriented`.** -/
theorem obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_generated :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0
      model_crash_grid_oriented model_crash_grid_oriented_assumptions :=
  UniformTime.needsOmegaTimeT_team_counted UniformTime.model_crash_grid_oriented_eq Nat.sqrt
    UniformTime.grow_sqrt (UniformTime.UniformTimeLower.of_sized_any 2 (by norm_num)
      (grid_time_lower_any_uniform axes_crash_grid_oriented rfl rfl rfl rfl rfl))

/-- **The uniform form** for `crash-grid`, over the fixed-team assembler: one constant `c = 2`
for every algorithm. -/
theorem crash_grid_time_uniform_fixed :
    UniformTime.UniformTimeLower axes_crash_grid familyGoal (fun w => Nat.sqrt w.team) :=
  UniformTime.UniformTimeLower.of_sized_any 2 (by norm_num)
    (grid_time_lower_any_uniform axes_crash_grid rfl rfl rfl rfl rfl)

/-- **The uniform form** for `crash-grid-oriented`, over the fixed-team assembler. -/
theorem crash_grid_oriented_time_uniform_fixed :
    UniformTime.UniformTimeLower axes_crash_grid_oriented familyGoal
      (fun w => Nat.sqrt w.team) :=
  UniformTime.UniformTimeLower.of_sized_any 2 (by norm_num)
    (grid_time_lower_any_uniform axes_crash_grid_oriented rfl rfl rfl rfl rfl)

/-- **Non-vacuity of the fixed-team assembler** for `crash-grid` (not of the generated model,
which is the uniform one since 6 Nov 2026; its non-vacuity is pending, `UniformTime`). -/
theorem crash_grid_nonvacuous_fixed :
    ∃ alg : (compose axes_crash_grid familyGoal false (partsOf axes_crash_grid familyGoal)).Algo,
      ∀ w, (compose axes_crash_grid familyGoal false (partsOf axes_crash_grid familyGoal)).admits alg w →
        (compose axes_crash_grid familyGoal false (partsOf axes_crash_grid familyGoal)).Solves alg w :=
  GridTimeLower.nonvacuous axes_crash_grid

/-- **Non-vacuity of the fixed-team assembler** for `crash-grid-oriented`. -/
theorem crash_grid_oriented_nonvacuous_fixed :
    ∃ alg : (compose axes_crash_grid_oriented familyGoal false (partsOf axes_crash_grid_oriented familyGoal)).Algo,
      ∀ w, (compose axes_crash_grid_oriented familyGoal false (partsOf axes_crash_grid_oriented familyGoal)).admits alg w →
        (compose axes_crash_grid_oriented familyGoal false (partsOf axes_crash_grid_oriented familyGoal)).Solves alg w :=
  GridTimeLower.nonvacuous axes_crash_grid_oriented

#print axioms obligation_lb_Kshemkalyani2020Grids_crash_grid_0_generated
#print axioms obligation_lb_Kshemkalyani2020Grids_crash_grid_oriented_0_generated
#print axioms crash_grid_time_uniform_fixed
#print axioms crash_grid_oriented_time_uniform_fixed
#print axioms crash_grid_nonvacuous_fixed
#print axioms crash_grid_oriented_nonvacuous_fixed

end MobilityMatters.Survey.Dispersion.GridFaultTimeLower
