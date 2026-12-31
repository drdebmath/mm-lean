module

public import MobilityMatters.Survey.Dispersion.AsyncTimeLower
public import MobilityMatters.Survey.Dispersion.UniformRotorSolver
public import MobilityMatters.Survey.Dispersion.CrashRotorSolver
public import MobilityMatters.Survey.Dispersion.TourWalkRows
public import MobilityMatters.Survey.Dispersion.Shared.Helpers17

@[expose] public section

/-!
# `Ω(log k)` bits in the generated models with counted identifiers (11 Nov 2026)

Item 1 of `proof/defect-queue-2026-11-11.md`.  The rows `lb_Augustine2018Tradeoffs_*_1` were
proved only in paper models (`SUB-FAMILY`): until 11 Nov 2026 the generated models did not count
the identifier.  They do now (`assembleTCounted`: a program that reads labels pays `⌈log₂ k⌉` bits,
`labelCharge`).  **A label-blind program cannot disperse two agents that start on one node**: in
the fully synchronous run (admitted under every timing and fault model, `fullExecution_admitted`)
two co-located agents with the same state and the same light up to the label see the same view up
to the labels (`eview_eq`), so they compute the same state, light and action and stay together
(`sym_run`).  So every solver reads labels and is charged `⌈log₂ k⌉ ≥ log₂ k` bits.

Migration status (task 90, round 2, 16 Nov 2026): MIGRATED. The statements read the composed
counted engine at the parts of the axes, `composeTCounted axes familyGoal false
(Compose.partsOf axes familyGoal)` (the legacy `assembleTCounted axes familyGoal`); the import
closure contains no legacy graph-agent engine. The legacy statements are derived in
`Assemble/GraphAgents/RestateCheck.lean` (`*_old`).
-/

namespace MobilityMatters.Survey.Dispersion.CountedMemoryLower

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.RingTimeLower

/-! The label symmetry (`others_swap`, `eview_eq`, `round_parts`, `sym_round`, `sym_run`) and
`clog_ge_log2` live once in `Dispersion/Shared/Helpers17.lean` (task 4637). `sym_run` and
`clog_ge_log2` are re-exported here for `CountedMemoryTree`, which opens this namespace. -/
open MobilityMatters.Survey.Dispersion.LabelSymmetry
export MobilityMatters.Survey.Dispersion.LabelSymmetry (sym_run clog_ge_log2)

/-! ## Every solver reads labels -/

section rows

variable (axes : GraphAgentAxes)

/-- **No label-blind program solves a model with the two-agent ring among its instances.** -/
theorem not_labelBlind (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (hsol : ∀ w, (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w →
      (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Solves u w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ¬ u.1.LabelBlind := by
  classical
  intro hb
  let w := ringInst 0 2 (by norm_num)
  have hadm : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w :=
    (composeU_admits _ _ _ _ u w).2 (AsyncTimeLower.ringInst_ok' axes 0 2 (by norm_num)
      (by norm_num) hc hi hin ht hteam hnode)
  have hS := hsol w hadm
  set alg := (partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal)
    (epochs := false) u () w.team
  have h : alg.1.program.agents = w.team := rfl
  change (partsOf axes familyGoal).graphTask axes alg.1 w
    (fun e => (partsOf axes familyGoal).read alg.1 w e) at hS
  set E := (graphAgentExecution w alg.1.program
    ((partsOf axes familyGoal).initialConf w alg.1.program h)).toRelaxed
  have hadmE := AsyncTimeLower.fullExecution_admitted axes familyGoal (a := alg.1) h (by decide) hglob
  have hread := hS.2.2.2.2 h E hadmE.1 hadmE.2.1 hadmE.2.2
  change GoodDisperses (goodTeam (a := alg.1) (w := w)) (trajectory E) at hread
  obtain ⟨T, hdT, -⟩ := hread
  have h2 : alg.1.program.agents = 2 := rfl
  have hgood : ∀ a : Fin alg.1.program.agents, a ∈ goodTeam (a := alg.1) (w := w) := by
    intro a
    simp [goodTeam, goodTeamOf, w, ringInst]
    have := a.isLt
    omega
  let i0 : Fin alg.1.program.agents := ⟨0, by omega⟩
  let i1 : Fin alg.1.program.agents := ⟨1, by omega⟩
  have hsym := sym_run (w := w) (k := w.team) hb
    ((partsOf axes familyGoal).initialConf w alg.1.program h)
    (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1
  have hne : i0 ≠ i1 := fun h' => by have := congrArg Fin.val h'; simp [i0, i1] at this
  exact hdT i0 i1 (hgood _) (hgood _) hne hsym

/-- **`Ω(log k)` bits** in the counted model: every solver pays the identifier. -/
theorem needsOmega_log (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .arbitrary ∨ axes.topology = .ring) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    NeedsOmegaT (composeTCounted axes familyGoal false (partsOf axes familyGoal))
      (fun alg w => (composeTCounted axes familyGoal false (partsOf axes familyGoal)).bits alg w)
      (fun w => Nat.log2 ((composeTCounted axes familyGoal false (partsOf axes familyGoal)).team w)) := by
  intro u hsol
  have hnb := not_labelBlind axes hc hi hin ht hteam hnode u (fun w hw => hsol w hw trivial) hglob
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  refine ⟨ringInst (2 ^ N) (2 ^ N) hk, (composeU_admits _ _ _ _ u _).2
    (AsyncTimeLower.ringInst_ok' axes _ _ hk (by omega) hc hi hin ht hteam hnode), trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have hcharge : labelCharge u.1 (ringInst (2 ^ N) (2 ^ N) hk) =
        Nat.clog 2 (ringInst (2 ^ N) (2 ^ N) hk).team := by
      unfold labelCharge
      exact ite_eq_right hnb
    have := clog_ge_log2 (ringInst (2 ^ N) (2 ^ N) hk).team
    change Nat.log2 (ringInst (2 ^ N) (2 ^ N) hk).team ≤
      1 * ((composeU axes familyGoal false (partsOf axes familyGoal)).bits u
          (ringInst (2 ^ N) (2 ^ N) hk) +
        labelCharge u.1 (ringInst (2 ^ N) (2 ^ N) hk)) + 1
    omega


/-! ## The rows -/

/-- **Row `lb_Augustine2018Tradeoffs_base_1`** (`Ω(log k)` bits, the identifier counted), exactly as
generated over `model_base`, with its non-vacuity witness in the same model. -/
theorem obligation_lb_Augustine2018Tradeoffs_base_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_base_1 model_base model_base_assumptions ∧
      ∃ u : model_base.Algo, ∀ w, model_base.admits u w → model_base.Solves u w :=
  ⟨needsOmega_log axes_base rfl rfl (Or.inl rfl) (Or.inl rfl) rfl, UniformRotorSolver.solver_base⟩

/-- **Row `lb_Augustine2018Tradeoffs_rooted_1`** (`Ω(log k)` bits, the identifier counted), exactly as
generated over `model_rooted`, with its non-vacuity witness in the same model. -/
theorem obligation_lb_Augustine2018Tradeoffs_rooted_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_rooted_1 model_rooted model_rooted_assumptions ∧
      ∃ u : model_rooted.Algo, ∀ w, model_rooted.admits u w → model_rooted.Solves u w :=
  ⟨needsOmega_log axes_rooted rfl rfl (Or.inr rfl) (Or.inl rfl) rfl, UniformRotorSolver.solver_rooted⟩

/-- **Row `lb_Augustine2018Tradeoffs_async_1`** (`Ω(log k)` bits, the identifier counted), exactly as
generated over `model_async`, with its non-vacuity witness in the same model. -/
theorem obligation_lb_Augustine2018Tradeoffs_async_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_async_1 model_async model_async_assumptions ∧
      ∃ u : model_async.Algo, ∀ w, model_async.admits u w → model_async.Solves u w :=
  ⟨needsOmega_log axes_async rfl rfl (Or.inl rfl) (Or.inl rfl) rfl, UniformRotorSolver.solver_async⟩

/-- **Row `lb_Augustine2018Tradeoffs_ring_1`** (`Ω(log k)` bits, the identifier counted), exactly as
generated over `model_ring`, with its non-vacuity witness in the same model. -/
theorem obligation_lb_Augustine2018Tradeoffs_ring_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_ring_1 model_ring model_ring_assumptions ∧
      ∃ u : model_ring.Algo, ∀ w, model_ring.admits u w → model_ring.Solves u w :=
  ⟨needsOmega_log axes_ring rfl rfl (Or.inl rfl) (Or.inr rfl) rfl, UniformRotorSolver.solver_ring⟩

/-- **Row `lb_Augustine2018Tradeoffs_crash_1`** (`Ω(log k)` bits, the identifier counted), exactly as
generated over `model_crash`, with its non-vacuity witness in the same model. -/
theorem obligation_lb_Augustine2018Tradeoffs_crash_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_crash_1 model_crash model_crash_assumptions ∧
      ∃ u : model_crash.Algo, ∀ w, model_crash.admits u w → model_crash.Solves u w :=
  ⟨needsOmega_log axes_crash rfl rfl (Or.inl rfl) (Or.inl rfl) rfl, CrashRotorSolver.solver_crash⟩

/-- **Row `optimal_memory_ring`** (`Θ(log k)` bits), exactly as generated: the tour walker
(`Kshemkalyani2025Almost_ring_1`) and the lower bound. -/
theorem obligation_optimal_memory_ring :
    Claims.dispersion.obligation_optimal_memory_ring model_ring model_ring_assumptions :=
  ⟨TourWalkRows.obligation_Kshemkalyani2025Almost_ring_1_walk,
    needsOmega_log axes_ring rfl rfl (Or.inl rfl) (Or.inr rfl) rfl⟩

#print axioms obligation_lb_Augustine2018Tradeoffs_base_1_nonvacuous
#print axioms obligation_lb_Augustine2018Tradeoffs_rooted_1_nonvacuous
#print axioms obligation_lb_Augustine2018Tradeoffs_async_1_nonvacuous
#print axioms obligation_lb_Augustine2018Tradeoffs_ring_1_nonvacuous
#print axioms obligation_lb_Augustine2018Tradeoffs_crash_1_nonvacuous
#print axioms obligation_optimal_memory_ring
end rows

end MobilityMatters.Survey.Dispersion.CountedMemoryLower
