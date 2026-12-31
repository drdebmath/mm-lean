module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.TreeRooted
public import MobilityMatters.Formalization.Claims.Dispersion.TreeRooted
public import MobilityMatters.Survey.Dispersion.GlobalLabelSymmetry
public import MobilityMatters.Survey.Dispersion.PathInstance
public import MobilityMatters.Survey.Dispersion.TreeRootedLogNUpper
public import MobilityMatters.Survey.Dispersion.TreeRootedDepthLower

@[expose] public section

/-!
# Rooted trees: the three audited rows over `model_tree_rooted` (hub task 425)

The variant `tree_rooted` of the family `dispersion` (audit: hub task 217, accepted at
`e53da8ad`).  The rows are stated **exactly as generated**, over the generated model
`model_tree_rooted` (`composeTCounted axes_tree_rooted familyGoal false parts_tree_rooted`).
Two results were split off as subtasks of hub task 425 (20 Nov 2026) and are now proved
(subtask 514: `TreeRootedLogNUpper` with `TreeRootedLogN/*`; subtask 515: `TreeRootedDepthLower`).

| source | Lean name | status |
|---|---|---|
| [Augustine2018Tradeoffs] Thm 6 p. 12 (Rooted-Tree-LogN, Alg. 5-7 pp. 11-13): `k = n`, `O(log n)` bits, `O(D²)` rounds | `obligation_Augustine2018Tradeoffs_tree_rooted_0` | PROVED (`TreeRootedLogNUpper.treeRooted_logN_upper`, subtask 514) |
| [Disser2020General] Thm 2.5 p. 5 (proof p. 10), transferred by [Augustine2018Tradeoffs] §3.1 p. 5: `Ω(D²)` rounds | `obligation_lb_Disser2020General_tree_rooted_0` | PROVED (`TreeRootedDepthLower.treeRooted_depthSquaredLower`, subtask 515, on the class `k = n`, lifted by `needsOmegaTimeT_of_class`) |
| survey optimality, memory `Θ(log n)` at `k = n` ([Augustine2018Tradeoffs] Thm 6 p. 12 and Thm 2 p. 6) | `obligation_optimal_memory_tree_rooted` | PROVED: claim half = the upper row (the row's convention carries the time `O(D²)` of the best row, audit #217 O1); `Ω(log k)` half here (`needsOmega_log_teamEqSize`) |

**The upper row (subtask 514).** The program is a declared variant of Rooted-Tree-LogN, not
Algorithms 5-7 verbatim: a `need` counter, unassigned robots waiting at the root, capped
registers (correctness comes from the engine run equalling an abstract run that disperses, so the
caps hide no failure).  Memory `O(log n)` includes the identifier charge `⌈log₂ k⌉` of
`composeTCounted`; the time is `d² + 3d + 1 ≤ 5D² + 5` with `d` the height, `d ≤ D`.

**How the `Ω(log k)` half is proved.** By the **identifier charge** (graph-agent finding
"identifier charge"), not by [Augustine2018Tradeoffs]'s counting argument (Thm 2 p. 6): a program
that disperses the two agents of the rooted two-node path is not label-blind (a label-blind
program keeps co-located agents together, `LabelSymmetry.sym_run`), so `composeTCounted`
charges it `⌈log₂ k⌉ ≥ log₂ k` bits; the paths `pathInst (2^N) (2^N + 2)` (`k = n = 2^N + 2`,
rooted at one end) give the growth.  The argument is that of
`CountedMemoryTree.not_labelBlind_path` / `needsOmega_log_tree`, restated for the class `k = n`
(the solver is only assumed to solve the `k = n` instances, the two-node path among them).

**The lower row (subtask 515).** A Lean bridge from the collaborative-exploration revealer
`TreeNAgentsRevealAdversary.reveal_adversary` (hub task 471 and its subtasks; it inherits that
file's declared paper fixes): the program with the node label erased runs on anonymous nodes
exactly as on labelled ones; with `k = n` a dispersed configuration occupies every node, so the
node unreached before round `m(m-1)/2` bounds the time; height `m ≤ D ≤ 2m`, `D² ≤ 12·time`.
The bound is existential in `D` (witnesses of height `m`, `n = 4(m²)^m`, so `D ~ √(log n)`, the
existential reading of p. 5 in audit #216/#217); it is not claimed for every diameter.  It is
stated on the instances with `k = n` (the source's precondition, claim comment "k = n: every node
must be reached"); the row's class is `True`, and `needsOmegaTimeT_of_class` derives it (a solver
of every admitted instance solves the `k = n` ones, and the witnesses are admitted instances).

**Deviations the lower row inherits from `TreeNAgents/RevealAdversary.lean`** (hub task 476,
[Disser2020General] Lemma 4.1 pp. 6-9), by name:
* *PAPER FIX `i ℓ(v) + 1` leaves*: below each least-loaded node the revealer attaches
  `i ℓ(v) + 1` new leaves instead of the paper's `L (i + 1) a(v)` (none when `a(v) = 0`); the
  extra leaf is needed for Claim 2 and for the height.
* *Padding to exactly `n` nodes*: the last stage's leaves pad the tree to exactly `n` nodes (the
  paper's tree has at most `n`).
* *`L = 1`, `r = m²`, team `k = n`*: only the case of Thm 2.5 is formalised, with the parameters
  `m ≥ 3`, `n ≥ 4 (m²)^m`, and the unvisited node is certified before round `m(m-1)/2 = t_{m-1}`.
Hence the lower bound is **existential in `D`**: it is proved on witnesses of height `m` with
`n = 4 (m²)^m`, i.e. `D ~ √(log n)`, not for every diameter.

**Declared readings of the audit (#217) the proofs rely on.** Time is the stabilisation time
(dispersed and frozen), not the source's termination; the diameter stands for the source's height
`d` (upper row: height ≤ diameter, implied; lower row: height ≤ diameter ≤ 2·height, existential
in `D`); the degree bound `D ≥ Δ` is given to the program (unused by the upper row's program);
labels `[0, k)` (narrower than the sources' `[1, n^c]`, upper rows easier); the `Ω(D²)` transfer
from collaborative exploration (labelled nodes, global communication in the source; engine agents
see less) is Lean-checked by subtask 515 for the engine's anonymous, local model.

**Import closure.** `scripts/check_closure.py` counts 77 files (budget 60): the two subtask
proofs are needed (514's closure 58, 515's 61, through `RevealAdversary`), as is the label
symmetry `GlobalLabelSymmetry` with `PathInstance`; an allowlist entry is requested, as ruled for
`Rows/Tree.lean` (#424).

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.RowsTreeRooted

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.PathInstance MobilityMatters.Survey.Dispersion.GlobalLabelSymmetry
open MobilityMatters.Survey.Dispersion.LabelSymmetry

/-- A time `Ω(f)` on a class `P` gives the time `Ω(f)` on all instances. -/
theorem needsOmegaTimeT_of_class {M : Model} {f : M.World → ℕ} {P : M.World → Prop}
    (h : NeedsOmegaTimeT M f P) : NeedsOmegaTimeT M f := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg (fun w hw _ => hsol w hw trivial)
  refine ⟨c, hc, fun N => ?_⟩
  obtain ⟨w, hw, -, h1, h2⟩ := hN N
  exact ⟨w, hw, trivial, h1, h2⟩

/-- The full synchronous execution satisfies the execution guards of `tree_rooted` (as
`GlobalLabelSymmetry.full_admitted` for `global`). -/
theorem full_admitted_tree_rooted {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (h : a.program.agents = w.team) :
    let e := (graphAgentExecution w a.program
      (parts_tree_rooted.initialConf w a.program h)).toRelaxed
    parts_tree_rooted.timing.predicate e.sched ∧
      e.conf 0 = parts_tree_rooted.initialConf w a.program h ∧
      parts_tree_rooted.execOk axes_tree_rooted w h e := by
  intro e
  refine ⟨?_, rfl, ?_⟩
  · intro t; rfl
  · refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
    · intro _ t v; rfl
    · intro _; rfl
    · intro hb; cases hb

/-- Adapted from `CountedMemoryTree.not_labelBlind_path`: a program that disperses the two agents
of the rooted two-node path reads labels. -/
theorem not_labelBlind_of_path (u : model_tree_rooted.Algo)
    (hS : model_tree_rooted.Solves u (pathInst 0 2 (by norm_num))) : ¬ u.1.LabelBlind := by
  classical
  intro hb
  let w := pathInst 0 2 (by norm_num)
  set alg := (partsOf axes_tree_rooted familyGoal).uniformRun (axes := axes_tree_rooted)
    (goal := familyGoal) (epochs := false) u () w.team
  have h : alg.1.program.agents = w.team := rfl
  change (partsOf axes_tree_rooted familyGoal).graphTask axes_tree_rooted alg.1 w
    (fun e => (partsOf axes_tree_rooted familyGoal).read alg.1 w e) at hS
  set E := (graphAgentExecution w alg.1.program
    ((partsOf axes_tree_rooted familyGoal).initialConf w alg.1.program h)).toRelaxed
  have hadmE := full_admitted_tree_rooted (a := alg.1) h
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
    ((partsOf axes_tree_rooted familyGoal).initialConf w alg.1.program h)
    (fun i j => ⟨rfl, rfl, rfl⟩) T i0 i1
  have hne : i0 ≠ i1 := fun h' => by have := congrArg Fin.val h'; simp [i0, i1] at this
  exact hdT i0 i1 (hgood _) (hgood _) hne hsym

/-- `Ω(log k)` bits on the class `k = n`, by the identifier charge. -/
theorem needsOmega_log_teamEqSize :
    NeedsOmegaT model_tree_rooted (fun alg w => model_tree_rooted.bits alg w)
      (fun w => Nat.log2 (model_tree_rooted.team w))
      (fun w => model_tree_rooted.team w = model_tree_rooted.size w) := by
  intro u hsol
  have hk2 : (1 : ℕ) ≤ 2 := by norm_num
  have hnb := not_labelBlind_of_path u (hsol _ ((composeU_admits _ _ _ _ u _).2
    (pathInst_ok (goal := familyGoal) axes_tree_rooted 0 2 hk2 le_rfl rfl rfl (Or.inr rfl) rfl rfl)) rfl)
  refine ⟨1, by norm_num, fun N => ?_⟩
  have hk : 1 ≤ 2 ^ N + 2 := le_add_left (by norm_num : 1 ≤ 2)
  refine ⟨pathInst (2 ^ N) (2 ^ N + 2) hk, (composeU_admits _ _ _ _ u _).2
    (pathInst_ok (goal := familyGoal) axes_tree_rooted _ _ hk le_rfl rfl rfl (Or.inr rfl) rfl rfl), rfl, ?_, ?_⟩
  · change N ≤ Nat.log2 (2 ^ N + 2)
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_add_right _ _)
  · have hcharge : labelCharge u.1 (pathInst (2 ^ N) (2 ^ N + 2) hk) =
        Nat.clog 2 (pathInst (2 ^ N) (2 ^ N + 2) hk).team := by
      unfold labelCharge
      exact ite_eq_right hnb
    have := clog_ge_log2 (pathInst (2 ^ N) (2 ^ N + 2) hk).team
    change Nat.log2 (pathInst (2 ^ N) (2 ^ N + 2) hk).team ≤
      1 * ((composeU axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).bits u
          (pathInst (2 ^ N) (2 ^ N + 2) hk) +
        labelCharge u.1 (pathInst (2 ^ N) (2 ^ N + 2) hk)) + 1
    omega

/-- Row [Augustine2018Tradeoffs] Thm 6 over `model_tree_rooted`: the generated claim (`k = n`, `O(log n)` bits, `O(D²)` rounds) is exactly `TreeRootedLogNUpper.treeRooted_logN_upper`. -/
theorem obligation_Augustine2018Tradeoffs_tree_rooted_0 :
    Claims.dispersion.obligation_Augustine2018Tradeoffs_tree_rooted_0 model_tree_rooted
      model_tree_rooted_assumptions :=
  TreeRootedLogNUpper.treeRooted_logN_upper

/-- Row [Disser2020General] Thm 2.5 over `model_tree_rooted`: the `Ω(D²)` time bound `TreeRootedDepthLower.treeRooted_depthSquaredLower`, proved on the class `k = n`, lifted to all admitted instances by `needsOmegaTimeT_of_class`. -/
theorem obligation_lb_Disser2020General_tree_rooted_0 :
    Claims.dispersion.obligation_lb_Disser2020General_tree_rooted_0 model_tree_rooted
      model_tree_rooted_assumptions :=
  needsOmegaTimeT_of_class TreeRootedDepthLower.treeRooted_depthSquaredLower

/-- Survey optimality of memory `Θ(log n)` at `k = n`: the pair of the upper row `TreeRootedLogNUpper.treeRooted_logN_upper` and the lower half `needsOmega_log_teamEqSize` (`Ω(log k)` bits by the identifier charge). -/
theorem obligation_optimal_memory_tree_rooted :
    Claims.dispersion.obligation_optimal_memory_tree_rooted model_tree_rooted
      model_tree_rooted_assumptions :=
  ⟨TreeRootedLogNUpper.treeRooted_logN_upper, needsOmega_log_teamEqSize⟩

end MobilityMatters.Survey.Dispersion.RowsTreeRooted
