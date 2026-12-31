module

public import MobilityMatters.Survey.Dispersion.CountedMemoryLower
public import MobilityMatters.Survey.Dispersion.PathInstance

@[expose] public section

/-!
# `Ω(log k)` bits on trees, in the generated models (11 Nov 2026)

The rest of item 1 of `proof/defect-queue-2026-11-11.md`: the argument of `CountedMemoryLower` on
the path instances (`PathInstance`): a label-blind program keeps the two agents of the two-node path
together, so every solver of a tree variant reads labels and pays `⌈log₂ k⌉` bits; paths of `2^N`
agents give the growth.

Migration status (task 90, round 2, 16 Nov 2026): MIGRATED. The statements read the composed
counted engine at the parts of the axes, `composeTCounted axes familyGoal false
(Compose.partsOf axes familyGoal)` (the legacy `assembleTCounted axes familyGoal`); the import
closure contains no legacy graph-agent engine. The legacy statements are derived in
`Assemble/GraphAgents/RestateCheck.lean` (`*_old`).
-/

namespace MobilityMatters.Survey.Dispersion.CountedMemoryTree

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.PathInstance MobilityMatters.Survey.Dispersion.CountedMemoryLower

variable (axes : GraphAgentAxes)

/-- No dispersion solver of the tree variants (`kLeN` count, unique ids, arbitrary or rooted start,
anonymous nodes, no global communication) is label-blind. On the two-node path instance
`pathInst 0 2` the two agents of a label-blind program stay symmetric (`sym_run`), so they never
disperse. Used by `needsOmega_log_tree`. -/
theorem not_labelBlind_path (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .tree) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous)
    (u : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Algo)
    (hsol : ∀ w, (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w →
      (composeTCounted axes familyGoal false (partsOf axes familyGoal)).Solves u w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ¬ u.1.LabelBlind := by
  classical
  intro hb
  let w := pathInst 0 2 (by norm_num)
  have hadm : (composeTCounted axes familyGoal false (partsOf axes familyGoal)).admits u w :=
    (composeU_admits _ _ _ _ u w).2
      (pathInst_ok axes 0 2 (by norm_num) le_rfl hc hi hin ht hteam hnode)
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
    simp [goodTeam, goodTeamOf, w, pathInst]
    have := a.isLt
    omega
  let i0 : Fin alg.1.program.agents := ⟨0, by omega⟩
  let i1 : Fin alg.1.program.agents := ⟨1, by omega⟩
  have hsym := sym_run (w := w) (k := w.team) hb
    ((partsOf axes familyGoal).initialConf w alg.1.program h)
    (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1
  have hne : i0 ≠ i1 := fun h' => by have := congrArg Fin.val h'; simp [i0, i1] at this
  exact hdT i0 i1 (hgood _) (hgood _) hne hsym

/-- `Ω(log k)` bits on trees: every solver of the composed counted engine in the tree variants needs
`Nat.log2 k` bits up to constants, on the path instances `pathInst (2 ^ N) (2 ^ N)`. By
`not_labelBlind_path` the solver reads labels and is charged `⌈log₂ k⌉` (`labelCharge`). Used by
the two `obligation_lb_Augustine2018Tradeoffs_tree*_nonvacuous` theorems below. -/
theorem needsOmega_log_tree (hc : axes.count = .kLeN) (hi : axes.ids = .unique)
    (hin : axes.initial = .arbitrary ∨ axes.initial = .rooted)
    (ht : axes.topology = .tree) (hteam : axes.team = .any)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    NeedsOmegaT (composeTCounted axes familyGoal false (partsOf axes familyGoal))
      (fun alg w => (composeTCounted axes familyGoal false (partsOf axes familyGoal)).bits alg w)
      (fun w => Nat.log2 ((composeTCounted axes familyGoal false (partsOf axes familyGoal)).team w)) := by
  intro u hsol
  have hnb := not_labelBlind_path axes hc hi hin ht hteam hnode u (fun w hw => hsol w hw trivial) hglob
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  refine ⟨pathInst (2 ^ N) (2 ^ N) hk, (composeU_admits _ _ _ _ u _).2
    (pathInst_ok axes _ _ hk (by omega) hc hi hin ht hteam hnode), trivial, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N)
    rw [Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
  · have hcharge : labelCharge u.1 (pathInst (2 ^ N) (2 ^ N) hk) =
        Nat.clog 2 (pathInst (2 ^ N) (2 ^ N) hk).team := by
      unfold labelCharge
      exact ite_eq_right hnb
    have := clog_ge_log2 (pathInst (2 ^ N) (2 ^ N) hk).team
    change Nat.log2 (pathInst (2 ^ N) (2 ^ N) hk).team ≤
      1 * ((composeU axes familyGoal false (partsOf axes familyGoal)).bits u
          (pathInst (2 ^ N) (2 ^ N) hk) +
        labelCharge u.1 (pathInst (2 ^ N) (2 ^ N) hk)) + 1
    omega

/-- **Row `lb_Augustine2018Tradeoffs_tree_1`**, exactly as generated, with its solver. -/
theorem obligation_lb_Augustine2018Tradeoffs_tree_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_tree_1 model_tree model_tree_assumptions ∧
      ∃ u : model_tree.Algo, ∀ w, model_tree.admits u w → model_tree.Solves u w :=
  ⟨needsOmega_log_tree axes_tree rfl rfl (Or.inl rfl) rfl rfl, UniformRotorSolver.solver_tree⟩

/-- **Row `lb_Augustine2018Tradeoffs_tree_rooted_1`**, exactly as generated, with its solver. -/
theorem obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_nonvacuous :
    Claims.dispersion.obligation_lb_Augustine2018Tradeoffs_tree_rooted_1 model_tree_rooted
        model_tree_rooted_assumptions ∧
      ∃ u : model_tree_rooted.Algo, ∀ w, model_tree_rooted.admits u w →
        model_tree_rooted.Solves u w :=
  ⟨needsOmega_log_tree axes_tree_rooted rfl rfl (Or.inr rfl) rfl rfl,
    UniformRotorSolver.solver_tree_rooted⟩

#print axioms obligation_lb_Augustine2018Tradeoffs_tree_1_nonvacuous
#print axioms obligation_lb_Augustine2018Tradeoffs_tree_rooted_1_nonvacuous

end MobilityMatters.Survey.Dispersion.CountedMemoryTree
