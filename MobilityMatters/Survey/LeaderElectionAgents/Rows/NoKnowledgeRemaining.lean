module

public import MobilityMatters.Survey.LeaderElectionAgents.Models.Assumptions.NoKnowledge
public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24
public import MobilityMatters.Common.ClogBounds

@[expose] public section

/-!
# The no-knowledge leader election row of [Kshemkalyani2024AgentLE] (hub task 896)

The row `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` ([Kshemkalyani2024AgentLE] Theorem 2,
pp. 4-5: leader election by `n` agents from any start, no graph parameter known, `O(m)` rounds,
`O(n log n)` bits per agent) is proved at the variant's own model with its assumptions theorem, as
`Claims.leader_election_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0
(M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)`: the credited statement
`Claims.leader_election_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0_at_model`,
unfolded so as not to import `Formalization/Bound/LeaderElectionAgents/NoKnowledge.lean`.

Quantifiers of the row (generated, `Formalization/Claims/LeaderElectionAgents/NoKnowledge.lean`):
there is one uniform algorithm and `C` such that on every instance it covers (admitted by
`parts_no_knowledge`: a connected undirected port graph, unique labels, arbitrary start) with
`k = n`, it solves the goal (exactly one agent, always the same, carries the leader flag from some
round on), with memory `O(n log₂ n)` bits (identifier charge of `.powTeam 2` included) and time
`O(m)`, and the class is inhabited.

**The program is an own program, not a transcription of the source's algorithm**: `K24.k24Alg`
(hub task 2006); its changes against the paper are recorded in `Program/K24/Defs.lean`.  It proves,
in the model, the *result* of Theorem 2 for an arbitrary start.

Route: `K24.k24_meets` gives, on every admitted instance with `k = n`, `Solves`, time `≤ K m + K`,
time-boundedness and `≤ K n (log₂ n + 1) + K` bits before the identifier charge.  Here
`n ≤ n log₂ n + 1` and the charge `⌈log₂(n + n²)⌉ ≤ 2 log₂ n + 3` give
`≤ (2K + 5)(n log₂ n) + (2K + 5)` bits.

Model conventions (audits #129, #271): the program receives the degree bound `D` of the instance
(declared deviation; the bounds read only `n` and `m`); time is stabilisation, weaker than the
source's termination; only `c = 2` of the label range `[1, n^c]` is formalised.

| source | Lean name | status |
|---|---|---|
| the program meets its bounds (hub task 2006) | `K24.k24_meets` | PROVED (imported) |
| [Kshemkalyani2024AgentLE] Theorem 2, pp. 4-5, arbitrary start (`k = n`, `O(n log n)` bits, `O(m)` rounds), under the model conventions above | `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` (the statement `..._no_knowledge_0_at_model`, unfolded) | PROVED |
| [Kshemkalyani2024AgentLE] Theorem 2, dispersed start (`O(log² n)` bits) | (none) | NOT STATED (not part of this row) |
| [Kshemkalyani2025NearLinear] Theorem 1.1 (`O(log n)` bits, `O(n log² n)` rounds) | `Claims.leader_election_agents.obligation_Kshemkalyani2025NearLinear_no_knowledge_1` | PROVED in `Rows/NoKnowledge.lean` (hub task 445), not here |
| [Chand2026MDS] (`O(log n)` bits, `O(n)` rounds) | `Claims.leader_election_agents.obligation_Chand2026MDS_no_knowledge_2` | PROVED in `Rows/NoKnowledge.lean` (hub task 445), not here |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.RowsNoKnowledgeRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.LeaderElectionAgents.Models
open MobilityMatters.Survey.LeaderElectionAgents.K24

/-- `n ≤ n log₂ n + 1`. -/
theorem size_le_mul_log (n : ℕ) : n ≤ n * Nat.log2 n + 1 := by
  by_cases hn : 2 ≤ n
  · have hl : 1 ≤ Nat.log2 n := by
      rw [Nat.log2_eq_log_two]
      exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have := Nat.mul_le_mul_left n hl
    omega
  · omega

/-- `log₂ n ≤ n log₂ n`. -/
theorem log_le_mul_log (n : ℕ) : Nat.log2 n ≤ n * Nat.log2 n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Nat.log2_zero]
  · exact Nat.le_mul_of_pos_left _ h

/-- On the instances with `k = n`, the identifier charge of `.powTeam 2` is `O(log n)`. -/
theorem labelCharge_le (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) (hkn : w.team = w.n) :
    labelCharge' axes_no_knowledge.labelSpace w ≤ 2 * Nat.log2 w.n + 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hls⟩ := hw
  have hls : w.labelBound ≤ w.team ^ 2 := hls
  show Nat.clog 2 (w.team + w.labelBound) ≤ _
  calc Nat.clog 2 (w.team + w.labelBound) ≤ Nat.clog 2 (w.n + w.n ^ 2) :=
        Nat.clog_mono_right 2 (by rw [← hkn]; omega)
    _ ≤ _ := MobilityMatters.Common.clog_add_sq_le w.n

/-- The port-labelled graph with one node and no port. -/
def onePG : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin 1) 0 where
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

/-- The one-node instance is admitted by `parts_no_knowledge`. -/
theorem oneInst_ok : parts_no_knowledge.instanceOk axes_no_knowledge oneInst := by
  have hconn : (oneInst.H).Connected := by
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

/-- The one-node instance is covered by every program with the finite team bound. -/
theorem oneInst_covers (alg : parts_no_knowledge.UniformAlgo) (C : ℕ) :
    Covers model_no_knowledge .finite C alg oneInst :=
  (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2 oneInst_ok)

/-- A covered instance is admitted. -/
theorem admits_ok {alg : model_no_knowledge.Algo} {C : ℕ} {w : model_no_knowledge.World}
    (hw : Covers model_no_knowledge .finite C alg w) :
    parts_no_knowledge.instanceOk axes_no_knowledge w :=
  (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)

/-- **Row `Kshemkalyani2024AgentLE_no_knowledge_0`** ([Kshemkalyani2024AgentLE] Theorem 2,
pp. 4-5, arbitrary start): the credited statement at the variant's own model `model_no_knowledge`,
with its assumptions theorem.  Memory `≤ (2K + 5) n log₂ n + (2K + 5)` bits (identifier charge
included), time `≤ K m + K`. -/
theorem obligation_Kshemkalyani2024AgentLE_no_knowledge_0 :
    Claims.leader_election_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0
      (M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions) := by
  unfold Claims.leader_election_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0
  obtain ⟨K, hK⟩ := k24_meets
  refine ⟨k24Alg, 0, ⟨oneInst, oneInst_covers k24Alg 0, rfl⟩, trivial,
    ⟨2 * K + 5, fun w hw => ?_⟩, ⟨⟨K, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have h := (hK w (admits_ok hw.1) hw.2).2.2.2
    have h2 := labelCharge_le w (admits_ok hw.1) hw.2
    have h3 := size_le_mul_log w.n
    have h4 := log_le_mul_log w.n
    show (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits k24Alg w +
      labelCharge' axes_no_knowledge.labelSpace w ≤
        (2 * K + 5) * (w.n * Nat.log2 w.n) + (2 * K + 5)
    have h5 : K * (w.n * (Nat.log2 w.n + 1)) ≤ K * (2 * (w.n * Nat.log2 w.n) + 1) :=
      Nat.mul_le_mul_left K (by rw [Nat.mul_add, Nat.mul_one]; omega)
    have h6 : (2 * K + 5) * (w.n * Nat.log2 w.n) =
        2 * K * (w.n * Nat.log2 w.n) + 5 * (w.n * Nat.log2 w.n) := by ring
    have h7 : K * (2 * (w.n * Nat.log2 w.n) + 1) = 2 * K * (w.n * Nat.log2 w.n) + K := by ring
    omega
  · exact (hK w (admits_ok hw.1) hw.2).2.1
  · exact (hK w (admits_ok hw.1) hw.2).2.2.1
  · exact (hK w (admits_ok hw.1) hw.2).1

end MobilityMatters.Survey.LeaderElectionAgents.RowsNoKnowledgeRemaining
