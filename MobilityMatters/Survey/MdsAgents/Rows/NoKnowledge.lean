module

public import MobilityMatters.Formalization.Claims.MdsAgents.NoKnowledge
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.MdsAgents.RootedBridge

@[expose] public section

/-!
# Rooted minimal dominating set (hub task 446)

The rooted row uses the generated `model_no_knowledge` and its instance class
`fun w => Graphs.Rooted w.start`. The audits are hub tasks #127 and #280
(accepting commit `59fda102` for #280).

| Source | Lean name | Status |
|---|---|---|
| [Chand2023Cover] Theorem 1, p. 11 (rooted start, `k = n`, `O(m)` rounds, `O(log n)` bits) | `obligation_Chand2023Cover_no_knowledge_0` | PROVED |
| [Chand2026MDS] Theorem 4.7, p. 11 (arbitrary start, `k = n`, `O(n)` rounds, `O(log n)` bits) | `Claims.mds_agents.obligation_Chand2026MDS_no_knowledge_1` (generated claim) | NOT FORMALISED |

The rooted row takes the uniform program, the `K m + K` time bound and the
`K log₂ n + K` memory bound before identifier charges from `RootedBridge.mds_rooted_bridge`, the engine bridge developed for #638.
The admitted one-node instance `oneInst` makes the rooted class nonempty.
When `k = n`, `labelCharge_le` bounds the identifier charge by `2 log₂ n + 3`, so
the row can use `K + 3` for the memory constant.

The audited model supplies a degree bound `D` and measures stabilisation time.
Its view exposes co-located lights and allows one exchange per round (#127 E4 and E3).
The source bounds termination time, and the model's termination axis is inert for this goal.
The label-space setting `.powTeam 2` admits identifiers in `[0, k + k²)` (audit #127 F5).
The goal requires an agent on every node as in [Chand2023Cover] Definition 1(i), and
the marked nodes must form a minimal dominating set.

The coordinator removed the arbitrary-start proof from #446 on 21 Nov 2026.
The linear-time arbitrary-start dispersion phase of [Chand2026MDS] §4.1.1 remains
unformalised (hub tasks #589 and #639).
-/

namespace MobilityMatters.Survey.MdsAgents.RowsNoKnowledge

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MdsAgents.Models

/-! ## The one-node instance -/

/-- The port-labelled graph with one node and no port. -/
def onePG : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => p.elim0
  rev := fun _ p => p
  rev_valid := fun _ p => p.elim0
  rev_spec := fun _ p => p.elim0

/-- The instance with one node and one agent, labelled `0`. -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePG
  H := ⊥
  hAdj := inferInstance
  compat := by
    intro v w
    simp only [SimpleGraph.bot_adj, false_iff, not_exists]
    exact fun p => p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The one-node instance is admitted. -/
theorem oneInst_ok : parts_no_knowledge.instanceOk axes_no_knowledge oneInst := by
  have hconn : (oneInst.H).Connected := by
    -- needed: the instance argument `Nonempty` of `SimpleGraph.Connected.mk`
    have : Nonempty (Fin oneInst.n) := ⟨(0 : Fin 1)⟩
    exact ⟨fun u v => by rw [Subsingleton.elim (α := Fin 1) u v]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [parts_no_knowledge, Assumptions.Model.Count.KLeN.meaning, oneInst, Graphs.AtMostNodes]
  · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show (0 : ℕ) < 1 + _; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · trivial
  · exact hconn
  · exact fun _ => hconn
  · exact fun _ u v h => h.symm
  · show 1 ≤ 1; exact le_rfl
  · exact ComposeFacts.countable_ok oneInst
  · rfl
  · exact LabelSpaceOk.of_zero _ _ rfl

/-- `⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3`. -/
theorem clog_add_sq_le (n : ℕ) : Nat.clog 2 (n + n ^ 2) ≤ 2 * Nat.log2 n + 3 := by
  apply Nat.clog_le_of_le_pow
  have h1 : n < 2 ^ (Nat.log2 n + 1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n ^ 2 < 2 ^ (2 * Nat.log2 n + 2) := by
    calc n ^ 2 < (2 ^ (Nat.log2 n + 1)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ (2 * Nat.log2 n + 2) := by rw [← pow_mul]; ring_nf
  have h3 : n ≤ n ^ 2 := by nlinarith
  calc n + n ^ 2 ≤ 2 * 2 ^ (2 * Nat.log2 n + 2) := by omega
    _ = 2 ^ (2 * Nat.log2 n + 3) := by ring


/-- On the instances with `k = n`, the identifier charge of `.powTeam 2` is `O(log n)`. -/
theorem labelCharge_le (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) (hkn : w.team = w.n) :
    labelCharge' axes_no_knowledge.labelSpace w ≤ 2 * Nat.log2 w.n + 3 := by
  -- the last condition of `instanceOk`: the label space `.powTeam 2`, `labelBound ≤ team ^ 2`
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hls⟩ := hw
  have hls : w.labelBound ≤ w.team ^ 2 := hls
  show Nat.clog 2 (w.team + w.labelBound) ≤ _
  calc Nat.clog 2 (w.team + w.labelBound) ≤ Nat.clog 2 (w.n + w.n ^ 2) :=
        Nat.clog_mono_right 2 (by rw [← hkn]; omega)
    _ ≤ _ := clog_add_sq_le w.n

/-- The one-node instance is covered by every program with the finite team bound. -/
theorem oneInst_covers (alg : parts_no_knowledge.UniformAlgo) (C : ℕ) :
    Covers model_no_knowledge .finite C alg oneInst :=
  (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 oneInst_ok)

/-- A covered instance is well formed. -/
theorem admits_ok {alg : model_no_knowledge.Algo} {C : ℕ} {w : model_no_knowledge.World}
    (hw : Covers model_no_knowledge .finite C alg w) :
    parts_no_knowledge.instanceOk axes_no_knowledge w :=
  (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)

/-- **Row `Chand2023Cover_no_knowledge_0`** ([Chand2023Cover] Theorem 1, PDF p. 11), exactly as
generated, with the rooted start class. The assumptions equality is discharged by `decide`,
as in the generated assumptions module. -/
theorem obligation_Chand2023Cover_no_knowledge_0 :
    Claims.mds_agents.obligation_Chand2023Cover_no_knowledge_0 model_no_knowledge
      (by decide) (fun w => MobilityMatters.Graphs.Rooted w.start) := by
  let alg := RootedBridge.mdsAlg
  obtain ⟨K, halg⟩ := RootedBridge.mds_rooted_bridge
  unfold Claims.mds_agents.obligation_Chand2023Cover_no_knowledge_0
  refine ⟨alg, 0, ⟨oneInst, oneInst_covers alg 0, rfl, fun _ _ => rfl⟩, trivial,
    ⟨K + 3, fun w hw => ?_⟩, ⟨⟨K, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have h := (halg w (admits_ok hw.1) hw.2.2 hw.2.1).2.2.2
    have h2 := labelCharge_le w (admits_ok hw.1) hw.2.1
    show (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits alg w +
      labelCharge' axes_no_knowledge.labelSpace w ≤ (K + 3) * Nat.log2 (instanceSize w) + (K + 3)
    show _ ≤ (K + 3) * Nat.log2 w.n + (K + 3)
    nlinarith
  · exact (halg w (admits_ok hw.1) hw.2.2 hw.2.1).2.1
  · exact (halg w (admits_ok hw.1) hw.2.2 hw.2.1).2.2.1
  · exact (halg w (admits_ok hw.1) hw.2.2 hw.2.1).1

end MobilityMatters.Survey.MdsAgents.RowsNoKnowledge
