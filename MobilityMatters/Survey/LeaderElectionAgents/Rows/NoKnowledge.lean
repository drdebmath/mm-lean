module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.Linear.Bridge
public import MobilityMatters.Survey.LeaderElectionAgents.Rows.NoKnowledgeRemaining

@[expose] public section

/-!
# Leader election in `O(n)` rounds with `O(log n)` bits: two rows (hub task 445)

The rows `obligation_Chand2026MDS_no_knowledge_2` ([Chand2026MDS] Remark 4.5 p. 10: `k = n` agents from
any start elect a leader in `O(n)` rounds with `O(log n)` bits, no graph parameter known) and
`obligation_Kshemkalyani2025NearLinear_no_knowledge_1` ([Kshemkalyani2025NearLinear] Theorem 1.1:
`O(n log² n)` rounds, `O(log n)` bits) are proved at the variant's own model `model_no_knowledge` with
its assumptions theorem, exactly as generated.

**The program is our own, not a transcription of the algorithm of either source**
(`Program/Linear/Defs.lean`): one round of eight runs the dispersion `SyncLinearDesign.slRule` (our
completion of [Kshemkalyani2025Almost] §8.1), the others an election by port polling.  It proves, in
the model, the *results*.

Declared deviations (audits #129 and #271), shared by all rows of the variant:

* time is stabilisation (from this round on exactly one agent, always the same, has the leader flag),
  not termination, so the rows are weaker than the sources there;
* the engine tells the programs the degree bound `D` of the instance; `linProgram` uses it only to turn
  port numbers into ports of the engine, and its bounds do not depend on `D`;
* labels are in `[0, n + n²)`: of the label range `[1, n^c]` only `c = 2` is formalised.

Route: `Linear.Bridge.linear_bridge` gives `Solves`, time `≤ K n + K`, time-boundedness and
`≤ K log₂ n + K` bits before the identifier charge, which is `≤ 2 log₂ n + 3`.  The second row follows
from `n ≤ n (log₂ n)² + 1`.

| source | Lean name | status |
|---|---|---|
| `n ≤ n (log₂ n)² + 1` | `size_le_mul_log_sq` | PROVED |
| the program meets its bounds, identifier charge included | `linear_meets` | PROVED |
| [Chand2026MDS] Remark 4.5 p. 10 (`O(n)` rounds, `O(log n)` bits), under the deviations above | `obligation_Chand2026MDS_no_knowledge_2` | PROVED |
| [Kshemkalyani2025NearLinear] Theorem 1.1 (`O(n log² n)` rounds, `O(log n)` bits), under the deviations above | `obligation_Kshemkalyani2025NearLinear_no_knowledge_1` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.RowsNoKnowledge

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.LeaderElectionAgents.Models
open MobilityMatters.Survey.LeaderElectionAgents.RowsNoKnowledgeRemaining
open MobilityMatters.Survey.LeaderElectionAgents.Linear.Bridge

/-- `n ≤ n (log₂ n)² + 1`. -/
theorem size_le_mul_log_sq (n : ℕ) : n ≤ n * Nat.log2 n ^ 2 + 1 := by
  by_cases h : Nat.log2 n = 0
  · have : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    rw [h] at this
    omega
  · have := Nat.le_mul_of_pos_right n (Nat.pow_pos (n := 2) (Nat.pos_of_ne_zero h))
    omega

/-- **The program meets its bounds** on every admitted instance with `k = n`. -/
theorem linear_meets : ∃ K : ℕ, ∀ w : GraphAgentInstance,
    parts_no_knowledge.instanceOk axes_no_knowledge w → w.team = w.n →
      model_no_knowledge.Solves linAlg w ∧
      model_no_knowledge.time linAlg w ≤ K * w.n + K ∧
      model_no_knowledge.timeBounded linAlg w ∧
      model_no_knowledge.bits linAlg w ≤ K * Nat.log2 w.n + K := by
  obtain ⟨K, hK⟩ := linear_bridge
  refine ⟨K + 3, fun w hw hkn => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hK w hw hkn
  have h5 := labelCharge_le w hw hkn
  refine ⟨h1, h2.trans ?_, h3, ?_⟩
  · have := Nat.mul_le_mul_right w.n (show K ≤ K + 3 by omega)
    omega
  · show (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits linAlg w +
      labelCharge' axes_no_knowledge.labelSpace w ≤ _
    have : (K + 3) * Nat.log2 w.n = K * Nat.log2 w.n + 3 * Nat.log2 w.n := by ring
    omega

/-- **Row `Chand2026MDS_no_knowledge_2`** ([Chand2026MDS] Remark 4.5 p. 10): `O(n)` rounds and
`O(log n)` bits, by our own program. -/
theorem obligation_Chand2026MDS_no_knowledge_2 :
    Claims.leader_election_agents.obligation_Chand2026MDS_no_knowledge_2 model_no_knowledge
      model_no_knowledge_assumptions := by
  unfold Claims.leader_election_agents.obligation_Chand2026MDS_no_knowledge_2
  obtain ⟨K, hK⟩ := linear_meets
  exact ⟨linAlg, 0, ⟨oneInst, oneInst_covers linAlg 0, rfl⟩, trivial,
    ⟨K, fun w hw => (hK w (admits_ok hw.1) hw.2).2.2.2⟩,
    ⟨⟨K, fun w hw => (hK w (admits_ok hw.1) hw.2).2.1⟩,
      fun w hw => (hK w (admits_ok hw.1) hw.2).2.2.1⟩,
    fun w hw => (hK w (admits_ok hw.1) hw.2).1⟩

/-- **Row `Kshemkalyani2025NearLinear_no_knowledge_1`** ([Kshemkalyani2025NearLinear] Theorem 1.1):
`O(n log² n)` rounds and `O(log n)` bits, by the same program. -/
theorem obligation_Kshemkalyani2025NearLinear_no_knowledge_1 :
    Claims.leader_election_agents.obligation_Kshemkalyani2025NearLinear_no_knowledge_1
      model_no_knowledge model_no_knowledge_assumptions := by
  unfold Claims.leader_election_agents.obligation_Kshemkalyani2025NearLinear_no_knowledge_1
  obtain ⟨K, hK⟩ := linear_meets
  refine ⟨linAlg, 0, ⟨oneInst, oneInst_covers linAlg 0, rfl⟩, trivial,
    ⟨K, fun w hw => (hK w (admits_ok hw.1) hw.2).2.2.2⟩,
    ⟨⟨2 * K, fun w hw => ?_⟩, fun w hw => (hK w (admits_ok hw.1) hw.2).2.2.1⟩,
    fun w hw => (hK w (admits_ok hw.1) hw.2).1⟩
  refine (hK w (admits_ok hw.1) hw.2).2.1.trans ?_
  show K * w.n + K ≤ 2 * K * (w.n * Nat.log2 w.n ^ 2) + 2 * K
  have h1 := Nat.mul_le_mul_left K (size_le_mul_log_sq w.n)
  have h2 : 2 * K * (w.n * Nat.log2 w.n ^ 2) = 2 * (K * (w.n * Nat.log2 w.n ^ 2)) := by ring
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

end MobilityMatters.Survey.LeaderElectionAgents.RowsNoKnowledge
