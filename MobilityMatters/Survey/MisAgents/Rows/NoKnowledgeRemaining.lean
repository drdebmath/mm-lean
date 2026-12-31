module

public import MobilityMatters.Survey.MisAgents.Models.Assumptions.NoKnowledge
public import MobilityMatters.Survey.MisAgents.Program.Bridge
public import MobilityMatters.Survey.MisAgents.Shared.ClogAddSqLe

@[expose] public section

/-!
# The no-knowledge MIS row of [Kshemkalyani2024AgentLE] in `model_no_knowledge` (hub task 897)

The row `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` ([Kshemkalyani2024AgentLE]
Theorem 20, §5, PDF p. 22: MIS by `n` agents from any start, no graph parameter known,
`O(n Δ)` rounds, `O(n log n)` bits) is proved at the variant's own model with its assumptions
theorem, as `Claims.mis_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0
(M := model_no_knowledge) (hassumptions := model_no_knowledge_assumptions)`, which is the
credited statement `Claims.mis_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0_at_model`
by definition (`..._at_model_iff`, `Iff.rfl`); the file states it unfolded so as not to import
`Formalization/Bound/MisAgents/NoKnowledge.lean`.

Quantifiers of the row (generated, `Formalization/Claims/MisAgents/NoKnowledge.lean`): there is
one uniform algorithm and `C` such that on every instance it covers (admitted by
`parts_no_knowledge`: a connected undirected port graph, unique labels in `[0, k + k²)`,
arbitrary start) with `k = n`, it solves the goal (`misAgentsHoldsAt`: a maximal independent
set of `w.H`, every node of which carries an agent, every agent's flag saying whether its node
is in the set, agents still, from a round on), with memory `O(n log₂ n)` bits (identifier
charge of `.powTeam 2` included) and time `O(n · D)`, and the class is inhabited.

**The program is an own program, not a transcription of the source's algorithm.**
`Program.Bridge.misAlg` runs `disperseMIS` (hub task 2007): the ID-DFS dispersion from any
start, then every settled agent learns its ports and decides greedily by label.  It proves, in
the model, the *result* of [Kshemkalyani2024AgentLE] Theorem 20.

Route: `Program.Bridge.mis_bridge` gives, on every admitted instance with `k = n`, `Solves`,
time `≤ K n (Δ + 1) + K` in the true largest port count `Δ`, time-boundedness and
`≤ K n (log₂ n + 1) + K` bits before the identifier charge.  Here: `Δ ≤ D`, and `n ≤ n D + 1`
(on a connected graph with at least two nodes every node has a port, so `D ≥ 1`), so time
`≤ 2K (n D) + 2K`; `n ≤ n log₂ n + 1` and the identifier charge `⌈log₂(n + n²)⌉ ≤ 2 log₂ n + 3`
give bits `≤ (2K + 5)(n log₂ n) + (2K + 5)`.

Model conventions (audits #125, #281): the program receives the degree bound `D` of the
instance (D4, NOT FAITHFUL in the model docstring; the time bound is through the true `Δ`, only
this row's measure `size * degree` reads `D`); time is stabilisation, weaker than the source's
termination; only `c = 2` of the label range `[1, n^c]` is formalised; writing into a
co-located agent (§1.2 of the source) is not used by the own program.

| source | Lean name | status |
|---|---|---|
| engine bridge of `disperseMIS` (hub task 2007) | `Program.Bridge.mis_bridge` | PROVED (imported) |
| [Kshemkalyani2024AgentLE] Theorem 20, §5, PDF p. 22 (any start, `k = n`, `O(n log n)` bits, `O(n Δ)` rounds), under the model conventions above | `obligation_Kshemkalyani2024AgentLE_no_knowledge_0` (the statement `..._no_knowledge_0_at_model`, unfolded) | PROVED |
| [Kaur2026MIS] Theorem 1, p. 28 (`O(log n)` bits, `O(max(n log² n, m))` rounds) | `obligation_Kaur2026MIS_no_knowledge_1` | NOT FORMALISED (out of scope by the coordinator ruling of 11 Dec 2026 on hub task 2007: `disperseMIS` uses `O(n log n)` bits and `O(n Δ)` rounds; no near-linear dispersion program exists) |
-/

namespace MobilityMatters.Survey.MisAgents.RowsNoKnowledgeRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.MisAgents.Models
open MobilityMatters.Survey.MisAgents.Program.Bridge

/-- The graph of an admitted instance is connected. -/
theorem instance_connected (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) : w.H.Connected :=
  hw.2.2.2.2.2.2.1 True.intro

/-- On a connected graph with at least two nodes, every node has a port. -/
theorem degree_pos (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n)
    (v : Fin w.n) : 1 ≤ w.G.degree v := by
  obtain ⟨u, hu⟩ : ∃ u : Fin w.n, u ≠ v := by
    by_cases h : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h' => by rw [← h'] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun h' => h (by rw [← h'])⟩
  obtain ⟨p⟩ := hc.preconnected v u
  cases p with
  | nil => exact absurd rfl hu
  | cons ha _ =>
    obtain ⟨q, hq, _⟩ := (w.compat _ _).mp ha
    omega

/-- The largest port count is at most the degree bound of the instance. -/
theorem max_degree_le (w : GraphAgentInstance) :
    Finset.univ.sup (fun v => w.G.degree v) ≤ w.D :=
  Finset.sup_le (fun v _ => w.G.degree_le v)

/-- On a connected graph, `n (Δ + 1) ≤ 2 n D + 1`. -/
theorem time_arith (w : GraphAgentInstance) (hc : w.H.Connected) :
    w.n * (Finset.univ.sup (fun v => w.G.degree v) + 1) ≤ 2 * (w.n * w.D) + 1 := by
  have hΔ := max_degree_le w
  have h1 : w.n * Finset.univ.sup (fun v => w.G.degree v) ≤ w.n * w.D :=
    Nat.mul_le_mul_left _ hΔ
  have h2 : w.n ≤ w.n * w.D + 1 := by
    by_cases hn : 2 ≤ w.n
    · have hd : 1 ≤ w.D := (degree_pos w hc hn ⟨0, by omega⟩).trans (w.G.degree_le _)
      have := Nat.mul_le_mul_left w.n hd
      omega
    · omega
  rw [Nat.mul_add, Nat.mul_one]
  omega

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

/-- `⌈log₂ (n + n²)⌉ ≤ 2 log₂ n + 3`. -/
theorem clog_add_sq_le (n : ℕ) : Nat.clog 2 (n + n ^ 2) ≤ 2 * Nat.log2 n + 3 :=
  MobilityMatters.Survey.MisAgents.Shared.clog_add_sq_le n

/-- On the instances with `k = n`, the identifier charge of `.powTeam 2` is `O(log n)`. -/
theorem labelCharge_le (w : GraphAgentInstance)
    (hw : parts_no_knowledge.instanceOk axes_no_knowledge w) (hkn : w.team = w.n) :
    labelCharge' axes_no_knowledge.labelSpace w ≤ 2 * Nat.log2 w.n + 3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hls⟩ := hw
  have hls : w.labelBound ≤ w.team ^ 2 := hls
  show Nat.clog 2 (w.team + w.labelBound) ≤ _
  calc Nat.clog 2 (w.team + w.labelBound) ≤ Nat.clog 2 (w.n + w.n ^ 2) :=
        Nat.clog_mono_right 2 (by rw [← hkn]; omega)
    _ ≤ _ := clog_add_sq_le w.n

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

/-- **Row `Kshemkalyani2024AgentLE_no_knowledge_0`** ([Kshemkalyani2024AgentLE] Theorem 20, §5,
PDF p. 22): the credited statement at the variant's own model `model_no_knowledge`, with its
assumptions theorem.  Memory `≤ (2K + 5) n log₂ n + (2K + 5)` bits (identifier charge included),
time `≤ 2K n D + 2K`, through `K n (Δ + 1) + K` in the true largest port count `Δ ≤ D`. -/
theorem obligation_Kshemkalyani2024AgentLE_no_knowledge_0 :
    Claims.mis_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0 (M := model_no_knowledge)
      (hassumptions := model_no_knowledge_assumptions) := by
  unfold Claims.mis_agents.obligation_Kshemkalyani2024AgentLE_no_knowledge_0
  obtain ⟨K, hK⟩ := mis_bridge
  refine ⟨misAlg, 0, ⟨oneInst, oneInst_covers misAlg 0, rfl⟩, trivial,
    ⟨2 * K + 5, fun w hw => ?_⟩, ⟨⟨2 * K, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have h := (hK w (admits_ok hw.1) hw.2).2.2.2
    have h2 := labelCharge_le w (admits_ok hw.1) hw.2
    have h3 := size_le_mul_log w.n
    have h4 := log_le_mul_log w.n
    show (composeU axes_no_knowledge familyGoal false parts_no_knowledge).bits misAlg w +
      labelCharge' axes_no_knowledge.labelSpace w ≤
        (2 * K + 5) * (instanceSize w * Nat.log2 (instanceSize w)) + (2 * K + 5)
    show _ ≤ (2 * K + 5) * (w.n * Nat.log2 w.n) + (2 * K + 5)
    have h5 : K * (w.n * (Nat.log2 w.n + 1)) ≤ K * (2 * (w.n * Nat.log2 w.n) + 1) :=
      Nat.mul_le_mul_left K (by rw [Nat.mul_add, Nat.mul_one]; omega)
    have h6 : (2 * K + 5) * (w.n * Nat.log2 w.n) =
        2 * K * (w.n * Nat.log2 w.n) + 5 * (w.n * Nat.log2 w.n) := by ring
    have h7 : K * (2 * (w.n * Nat.log2 w.n) + 1) = 2 * K * (w.n * Nat.log2 w.n) + K := by ring
    omega
  · have h1 := (hK w (admits_ok hw.1) hw.2).2.1
    have h2 := time_arith w (instance_connected w (admits_ok hw.1))
    have h3 : K * (w.n * (Finset.univ.sup (fun v => w.G.degree v) + 1)) ≤
        K * (2 * (w.n * w.D) + 1) := Nat.mul_le_mul_left K h2
    have h4 : K * (2 * (w.n * w.D) + 1) = 2 * K * (w.n * w.D) + K := by ring
    show (composeU axes_no_knowledge familyGoal false parts_no_knowledge).time misAlg w ≤
      2 * K * (w.n * w.D) + 2 * K
    omega
  · exact (hK w (admits_ok hw.1) hw.2).2.2.1
  · exact (hK w (admits_ok hw.1) hw.2).1

end MobilityMatters.Survey.MisAgents.RowsNoKnowledgeRemaining
