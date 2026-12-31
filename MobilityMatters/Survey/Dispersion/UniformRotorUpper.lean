module

public import MobilityMatters.Assemble.GraphAgents.MemoryFacts
public import MobilityMatters.Survey.Dispersion.UniformRotorSolver
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Dispersion.GraphFacts
public import MobilityMatters.Survey.Dispersion.Shared.Helpers16

@[expose] public section

/-!
# Upper bounds of dispersion met by the uniform rotor-router (6 Nov 2026)

The uniform program `UniformRotor.rotorProgram` (one internal state, five values of carried data
and the port register) meets the goal of the family on every admitted instance of every team of
the generated models with unique labels, `k ≤ n`, a connected topology, readable co-located
agents, no faults and any fair timing (`UniformRotorSolver.rotor_meets`).  This file reads off
its **memory**, in the measure of the generated models (`instanceBits`: the bits of the memory
contents the agents actually take on the instance, `usedMemory`; the label is not counted):

* `rotor_bits_le_degree`: at most `⌈log₂ (5 (D + 1))⌉` bits, `D` the port bound of the instance
  (`Model.degree`); hence `O(log (k + Δ))` (`rotor_bits_bigO_team_degree`);
* `rotor_bits_le_size`: at most `⌈log₂ (5 (n + 1))⌉` bits, `n` the number of nodes, since the
  port register of an agent always holds a port below `n` (`RotorRun.rot_lt_n`: a rotor is a port
  of its node, a node has at most `n` ports, a ticket is a rotor, a fresh walker holds `0`);
  hence `O(log n)`.

The **time** of the program is not bounded here: the rows booked below are the generated
obligations whose time slot is `Bound.finite` (the generator could not read the source's time
bound off, or the source gives none), so they are `PROVED (WEAKENED)` in
`verify/survey/dispersion.md`.  The two [Sudo2024NearLinear] rows are no longer of that kind:
since 6 Nov 2026 the generator reads their time bounds (`\log\min(k,\Delta)`), so their
generated obligations carry the time and the theorems below are kept as `…_weakened`, with the
old statement written out (the rows are STATED ONLY).  So is the [Augustine2018Tradeoffs] row of
`tree-rooted`: since 6 Nov 2026 the diameter `D` is a measure of the model (`Model.diameter`),
and its generated obligation carries the time `O(D²)`.  Each needs an admitted instance (the inhabitation guard of
`ClaimT`/`MeetsOn`): the one-node instance with one agent, `oneDispInst`.
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorUpper

open Classical
open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.UniformRotor
open MobilityMatters.Survey.Dispersion.UniformRotorSolver

open MobilityMatters.Survey.Dispersion.GraphFacts (knowledgeOf_control_of_ne_boundN clog_five_le
  oneDispInst oneDispInst_connected oneDispInst_tree oneDispInst_ok)

/-! ## The memory, in the port bound `D` -/

/-- The uniform algorithm of the rotor-router, for axes whose communication is not `none`. -/
noncomputable def rotorAlg (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none) :
    (partsOf axes familyGoal).UniformAlgo :=
  ⟨rotorProgram, rotorProgram_uniformAdmissible axes familyGoal hcomm⟩

/-- The memory of the rotor program is at most `⌈log₂ (5 (D + 1))⌉` bits: one state, five data
values and the port register. -/
theorem rotor_bits_le_degree (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hknow : axes.knowledge ≠ .boundN) (w : GraphAgentInstance) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (rotorAlg axes hcomm) w ≤ Nat.clog 2 (5 * (w.D + 1)) := by
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes familyGoal).registerBits_of_not_usesReg axes w (P w.team) rfl, Nat.add_zero]
  change (knowledgeOf axes.knowledge).control _ _ ≤ _
  rw [knowledgeOf_control_of_ne_boundN _ hknow]
  · apply Nat.clog_mono_right
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_option, Fintype.card_fin]
    show 1 * (5 * (w.D + 1)) ≤ 5 * (w.D + 1)
    omega

/-- **`O(log (k + Δ))` bits.** -/
theorem rotor_bits_bigO_team_degree (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hknow : axes.knowledge ≠ .boundN) (w : GraphAgentInstance) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (rotorAlg axes hcomm) w ≤
      4 * Nat.log2 (w.team + w.D) + 4 := by
  refine (rotor_bits_le_degree axes hcomm hknow w).trans ((clog_five_le w.D).trans ?_)
  have : Nat.log2 w.D ≤ Nat.log2 (w.team + w.D) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  omega

/-! ## The one-node instance

`oneDispInst`, `oneDispInst_ok`, `clog_five_le` are the `GraphFacts` lemmas (dedup batch 16,
hub task 4636); only the variant with visible node labels is defined here. -/

/-- The one-node instance with the node labels shown exactly when the axes record labelled
nodes (12 Nov 2026, `NodeIdsOk`). -/
def oneDispInstAt (axes : GraphAgentAxes) : GraphAgentInstance :=
  { oneDispInst with labelsVisible := decide (axes.nodeIds = .labelled) }

/-- The one-node instance with node labels shown as the axes record them (`oneDispInstAt`) is well
formed for every axes with unique labels and an arbitrary or tree topology, whatever the node
identifiers; unlike `oneDispInst_ok`, it needs no `nodeIds = anonymous` hypothesis. -/
theorem oneDispInstAt_ok (axes : GraphAgentAxes) (hids : axes.ids = .unique)
    (htop : axes.topology = .arbitrary ∨ axes.topology = .tree) :
    (partsOf axes familyGoal).instanceOk axes (oneDispInstAt axes) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (countOf axes.count).ok _ _
    cases axes.count <;>
      simp [countOf, Assumptions.Model.Count.Any.meaning, Assumptions.Model.Count.KLeN.meaning,
        oneDispInstAt, oneDispInst, Graphs.AtMostNodes, Graphs.AnyCount]
  · show (idsOf axes.ids).admits _
    rw [hids]; intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · intro i; show 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun _ => rfl⟩
  · show (initialOf axes.initial).ok _
    cases axes.initial
    · trivial
    · intro a b; rfl
    · intro a b _; exact Subsingleton.elim (α := Fin 1) a b
  · show (topologyOfAxes axes.topology familyGoal.family axes.orientation).ok _
    rcases htop with h | h <;> rw [h]
    · exact oneDispInst_connected
    · exact oneDispInst_tree
  · intro _; exact oneDispInst_connected
  · intro _ u v huv; exact huv.symm
  · show (teamOf axes.team).ok _ _
    cases axes.team <;>
      simp [teamOf, Assumptions.Family.Team.Any.meaning, Assumptions.Family.Team.KEqN.meaning,
        Assumptions.Family.Team.Large.meaning, oneDispInstAt, oneDispInst]
  · refine ⟨partsOf_graphSize_ok _ _ _, ?_, LabelSpaceOk.of_zero _ _ rfl⟩
    show (nodeIdsOf axes.nodeIds).ok _
    cases h : axes.nodeIds <;>
      simp [nodeIdsOf, Assumptions.Model.NodeIds.Anonymous.meaning,
        Assumptions.Model.NodeIds.Labelled.meaning, oneDispInstAt, h]

/-! ## The program solves every admitted instance -/

/-- `UniformRotorSolver.rotor_meets`, for the named program. -/
theorem rotor_solves (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : (topologyOf axes.topology).connected) (w : GraphAgentInstance)
    (hw' : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).Solves (rotorAlg axes hcomm) w := by
  have hconn : w.H.Connected := hw'.2.2.2.2.2.2.1 htop
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  change (partsOf axes familyGoal).graphTask axes
    ((partsOf axes familyGoal).uniformRun (axes := axes) (goal := familyGoal) (epochs := false)
      (rotorAlg axes hcomm) () w.team).1 w _
  refine ⟨hag, ⟨runProgram_silent rotorProgram (rotorAlg axes hcomm).2 w.team,
    (partsOf axes familyGoal).regBoundedOn_of_not_usesReg axes w _ rfl⟩,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .exploration) h).elim,
    fun h => ((by decide : GraphAgentFamily.dispersion ≠ .rendezvous) h).elim, ?_⟩
  intro h e htime h0 hok
  have hnf : NoFaults e := execOk_noFaults hf hok hglob
  let R := toRotorRun axes w hids hcount hconn hw' h e (fair_of_timing _ _ htime) h0 hnf
  obtain ⟨T, hdist, hstay⟩ := R.disperses
  exact ⟨T, fun a b _ _ hab => hdist a b hab, fun t ht a _ => hstay t ht a⟩

/-! ## The claim, in the port bound -/

/-- **The rotor program meets the goal with `O(log (k + Δ))` bits** on every admitted instance,
in the generated model of a variant with unique labels, `k ≤ n`, an arbitrary or tree topology,
readable co-located agents, no faults, any timing, and knowledge other than `bound-n`; the
colours and the time are left unconstrained (`Bound.finite`). -/
theorem rotor_claimT_log (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : axes.topology = .arbitrary ∨ axes.topology = .tree)
    (hknow : axes.knowledge ≠ .boundN)
    (hnode : axes.nodeIds = .anonymous := by rfl)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ClaimT (composeTCounted axes familyGoal false (partsOf axes familyGoal)) Bound.finite
      Bound.finite
      (Bound.bigO (fun w => Nat.log2
        ((composeTCounted axes familyGoal false (partsOf axes familyGoal)).team w +
          (composeTCounted axes familyGoal false (partsOf axes familyGoal)).degree w)))
      Bound.finite := by
  have hconn : (topologyOf axes.topology).connected := by
    rcases htop with h | h <;> rw [h] <;> trivial
  refine ⟨rotorAlg axes hcomm, 0, ⟨oneDispInst, ?_⟩, trivial, ?_, trivial, ?_⟩
  · exact (Covers_finite _ _ _ _).2
      ((composeU_admits _ _ _ _ _ _).2 (oneDispInst_ok axes hids htop hnode))
  · -- since 12 Nov 2026 the identifier is counted: `⌈log₂ k⌉ ≤ log₂ (k + Δ) + 1` more bits
    refine ⟨5, fun w _ => ?_⟩
    have h1 := composeTCounted_bits_le axes familyGoal false (partsOf axes familyGoal)
      (rotorAlg axes hcomm) w
    have h2 := rotor_bits_bigO_team_degree axes hcomm hknow w
    have h3 := clog_le_log2_add w.team w.D
    show (composeTCounted axes familyGoal false (partsOf axes familyGoal)).bits
      (rotorAlg axes hcomm) w ≤
      5 * Nat.log2 (w.team + w.D) + 5
    omega
  · intro w hw
    have hw' : (partsOf axes familyGoal).instanceOk axes w :=
      (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
    exact rotor_solves axes hcomm hf hids hcount hconn w hw' hglob

/-- A claim with a memory bound is a claim without one. -/
theorem claimT_drop_bits {M : Model} {a c b t : Bound M.World} (h : ClaimT M a c b t) :
    ClaimT M a c Bound.finite t := by
  obtain ⟨alg, C, hw, hc, -, ht, hs⟩ := h
  exact ⟨alg, C, hw, hc, trivial, ht, hs⟩

/-! ## The rows over the port bound -/

/-- Row `base_3` ([Shintaku2020Knowledge]), **weakened**: `O(log (k + Δ))` bits, time slot
`Bound.finite`.  Since 12 Nov 2026 the generator reads the source's time
`O(min(m, kΔ, k²) log k)` (`VALUE_REWRITE`: `log ℓ ≤ log k`), which the rotor program is not shown
to meet: this is the statement the row had before, written out, and it is not the generated
obligation. -/
theorem obligation_Shintaku2020Knowledge_base_3_rotor_weakened :
    ClaimT model_base Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 ((model_base.team w + model_base.degree w)))) Bound.finite :=
  rotor_claimT_log axes_base (by decide) rfl rfl rfl (Or.inl rfl) (by decide)

/-- Row `base_5` ([Sudo2024NearLinear]), **weakened**: `O(log (k + Δ))` bits, time slot
`Bound.finite`.  Since 6 Nov 2026 the generator reads the source's time
`O(k log k · log min(k, Δ))` (`proof/generator-dropped-bounds-2026-11-06.md`), so the generated
obligation `Claims.dispersion.obligation_Sudo2024NearLinear_base_5` carries it, and the rotor
program's time is not bounded: this is the statement the row had before, written out, and it is
not the generated obligation. -/
theorem obligation_Sudo2024NearLinear_base_5_rotor_weakened :
    ClaimT model_base Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 ((model_base.team w + model_base.degree w)))) Bound.finite :=
  rotor_claimT_log axes_base (by decide) rfl rfl rfl (Or.inl rfl) (by decide)

/-- Row `rooted_1` ([Sudo2024NearLinear]), **weakened**: `O(log (k + Δ))` bits, time slot
`Bound.finite`.  Since 6 Nov 2026 the generated obligation
`Claims.dispersion.obligation_Sudo2024NearLinear_rooted_1` carries the source's time
`O(k log min(k, Δ))`, which the rotor program is not shown to meet: this is the statement the
row had before, written out. -/
theorem obligation_Sudo2024NearLinear_rooted_1_rotor_weakened :
    ClaimT model_rooted Bound.finite Bound.finite
      (Bound.bigO (fun w => Nat.log2 ((model_rooted.team w + model_rooted.degree w))))
      Bound.finite :=
  rotor_claimT_log axes_rooted (by decide) rfl rfl rfl (Or.inl rfl) (by decide)

/- `obligation_Saxena2025PathConnected_dynamic_global_1_rotor_static_engine` (the rotor on the static engine at the axes of `dynamic-global`; superseded since 11 Nov 2026, not the generated obligation) was withdrawn on 26 Nov 2026 (hub task 362): at those axes the static engine now reads the global view, which the rotor proof does not cover. -/
/-! ## The memory, in the number of nodes -/

/-- The port register built by `mkMem D r x l` reads at most `x`: it is `x` when `x < D` and `0`
(no port) otherwise.  Used by `rot_lt_n` to bound the register after each step. -/
theorem rot_mkMem_le (D : ℕ) (r : Role) (x : ℕ) (l : Option ℕ) : rot (mkMem D r x l) ≤ x := by
  unfold rot mkMem toPort
  by_cases h : x < D <;> simp [h]

/-- The rotor reported by `settledInfo O` is the port register of some memory in `O` (the settled
agent it was chosen from).  Used by `rot_lt_n`: a register set from that rotor is bounded by the
register of a co-located agent, already below `n`. -/
theorem settledInfo_rot {D : ℕ} {O : Multiset (Mem D)} {r : ℕ} {b : Bool}
    (h : settledInfo O = some (r, b)) : ∃ m ∈ O, rot m = r := by
  unfold settledInfo at h
  split_ifs at h with hex
  obtain ⟨h1, -⟩ := Classical.choose_spec hex
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨_, h1, h.1⟩

/-- In a connected port graph with two nodes or more, every node has a port. -/
theorem degree_pos {n D k : ℕ} (R : RotorRun n D k) (h2 : 2 ≤ n) (v : Fin n) :
    0 < R.G.degree v := by
  obtain ⟨u, hu⟩ : ∃ u : Fin n, u ≠ v := by
    by_cases hv : v.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hv; simp at hv⟩
    · exact ⟨⟨0, by omega⟩, fun h => by rw [← h] at hv; simp at hv⟩
  rcases (R.hconn v u).cases_head with h | ⟨c, ⟨q, hq, _⟩, _⟩
  · exact absurd h.symm hu
  · exact lt_of_le_of_lt (Nat.zero_le _) hq

/-- **The port register of an agent always holds a value below `n`**: a rotor is a port of its
node (at most `n` ports), a ticket is a rotor, a fresh walker holds `0`. -/
theorem rot_lt_n {n D k : ℕ} (R : RotorRun n D k) (h0 : ∀ i, rot (R.lt 0 i) = 0) :
    ∀ t i, rot (R.lt t i) < n := by
  intro t
  induction t with
  | zero => intro i; rw [h0]; have := R.hkn; have := i.isLt; omega
  | succ t ih =>
    intro i
    have hn : 0 < n := by have := R.hkn; have := i.isLt; omega
    rcases R.step_cases t i with ⟨-, h⟩ | ⟨-, -, b, -, ⟨a, hai, -, -, -⟩, h⟩ |
        ⟨-, -, -, r, b, hs, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ | ⟨-, b, r, b', q, -, -, -, -, -, h⟩
    · rw [h]; exact ih i
    · have hk2 : 2 ≤ k := by
        rcases a with ⟨a, ha⟩; rcases i with ⟨i, hi⟩
        simp only [ne_eq, Fin.mk.injEq] at hai; omega
      have hdeg := degree_pos R (by have := R.hkn; omega) (R.pos t i)
      rw [h]
      have hlt := Nat.mod_lt (rot (R.lt t i) + 1) hdeg
      exact lt_of_le_of_lt (rot_mkMem_le _ _ _ _) (lt_of_lt_of_le hlt (Shared.portGraph_degree_le_n _ _))
    · rw [h]
      obtain ⟨m, hm, hmr⟩ := settledInfo_rot hs
      obtain ⟨a, -, -, rfl⟩ := (R.hO t i m).1 hm
      exact lt_of_le_of_lt (rot_mkMem_le _ _ _ _) (hmr ▸ ih a)
    · rw [h]; exact lt_of_le_of_lt (rot_mkMem_le _ _ _ _) hn
    · rw [h]; exact lt_of_le_of_lt (rot_mkMem_le _ _ _ _) hn

/-- The port registers below `n`, with `none`, are at most `n + 1`. -/
theorem card_small_entries (n D : ℕ) :
    (Finset.univ.filter (fun o : Option (Fin D) => ∀ q, o = some q → q.val < n)).card ≤ n + 1 := by
  have := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter (fun o : Option (Fin D) => ∀ q, o = some q → q.val < n))
    (t := Finset.range (n + 1))
    (fun o : Option (Fin D) => match o with | none => 0 | some q => q.val + 1)
    (by
      intro o ho
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ho
      simp only [Finset.coe_range, Set.mem_Iio]
      cases o with
      | none => show 0 < n + 1; omega
      | some q => have := ho q (by rfl); show q.val + 1 < n + 1; omega)
    (by
      intro o _ o' _ h
      cases o <;> cases o' <;> simp_all [Fin.ext_iff])
  simpa using this

/-- **The memory of the rotor program is at most `⌈log₂ (5 (n + 1))⌉` bits** on every admitted
instance. -/
theorem rotor_bits_le_size (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : (topologyOf axes.topology).connected) (hknow : axes.knowledge ≠ .boundN)
    (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (rotorAlg axes hcomm) w ≤
      Nat.clog 2 (5 * (w.n + 1)) := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 htop
  change (partsOf axes familyGoal).instanceBits axes w (P w.team) ≤ _
  unfold Parts.instanceBits
  rw [(partsOf axes familyGoal).registerBits_of_not_usesReg axes w (P w.team) rfl, Nat.add_zero]
  change (knowledgeOf axes.knowledge).control _ _ ≤ _
  rw [knowledgeOf_control_of_ne_boundN _ hknow]
  · apply Nat.clog_mono_right
    let S := Finset.univ.filter (fun o : Option (Fin w.D) => ∀ q, o = some q → q.val < w.n)
    have hsub : (partsOf axes familyGoal).usedMemory axes w (P w.team) ⊆
        (Finset.univ : Finset (Fin (P w.team).states)) ×ˢ
          ((Finset.univ : Finset (Fin (P w.team).dataStates)) ×ˢ S) := by
      intro x hx
      simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h, e, t, i, htime, h0, hok, -, hx⟩ := hx
      have hnf : NoFaults e := execOk_noFaults hf hok hglob
      let R := toRotorRun axes w hids hcount hconn hw h e (fair_of_timing _ _ htime) h0 hnf
      have h0r : ∀ i, rot (R.lt 0 i) = 0 := by
        intro i
        show rot (eLt e 0 i) = 0
        unfold eLt; rw [h0]; rfl
      have hb := rot_lt_n R h0r t i
      simp only [Finset.mem_product, Finset.mem_univ, true_and, S, Finset.mem_filter]
      rw [← hx]
      intro q hq
      have hq' : (e.conf t i).1.2.mem.entry = some q := hq
      have : rot (eLt e t i) = q.val := by
        unfold rot eLt; rw [hq']
      change rot (eLt e t i) < w.n at hb
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    have : S.card ≤ w.n + 1 := card_small_entries w.n w.D
    show 1 * (5 * S.card) ≤ 5 * (w.n + 1)
    omega

/-- **`O(log n)` bits.** -/
theorem rotor_bits_bigO_size (axes : GraphAgentAxes) (hcomm : axes.communication ≠ .none)
    (hf : axes.faults = .none) (hids : axes.ids = .unique) (hcount : axes.count = .kLeN)
    (htop : (topologyOf axes.topology).connected) (hknow : axes.knowledge ≠ .boundN)
    (w : GraphAgentInstance) (hw : (partsOf axes familyGoal).instanceOk axes w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (composeU axes familyGoal false (partsOf axes familyGoal)).bits (rotorAlg axes hcomm) w ≤ 1 * Nat.log2 w.n + 4 := by
  have := (rotor_bits_le_size axes hcomm hf hids hcount htop hknow w hw hglob).trans (clog_five_le w.n)
  omega

/-- Row `tree_rooted_0` ([Augustine2018Tradeoffs]), **weakened**: with the precondition `k = n`
as the instance predicate, `O(log n)` bits, time slot `Bound.finite`.  Since 6 Nov 2026 the
generated obligation `Claims.dispersion.obligation_Augustine2018Tradeoffs_tree_rooted_0` carries
the source's time `O(D²)` (the diameter is `Model.diameter`), which the rotor program is not
shown to meet: this is the statement the row had before, written out. -/
theorem obligation_Augustine2018Tradeoffs_tree_rooted_0_rotor_weakened :
    ∃ alg : model_tree_rooted.Algo, ∃ C : ℕ, MeetsOn model_tree_rooted
      (fun w => Covers model_tree_rooted Bound.finite C alg w ∧
        model_tree_rooted.team w = model_tree_rooted.size w)
      (Bound.finite) (Bound.bigO (fun w => Nat.log2 (model_tree_rooted.size w))) (Bound.finite)
      alg := by
  have hknow : axes_tree_rooted.knowledge ≠ .boundN := by decide
  have hcomm : axes_tree_rooted.communication ≠ .none := by decide
  rw [show model_tree_rooted = composeTCounted axes_tree_rooted familyGoal false
    (partsOf axes_tree_rooted familyGoal) from rfl]
  refine ⟨rotorAlg axes_tree_rooted hcomm, 0, ⟨oneDispInst, ?_, rfl⟩, trivial, ?_, trivial, ?_⟩
  · exact (Covers_finite _ _ _ _).2
      ((composeU_admits _ _ _ _ _ _).2 (oneDispInst_ok axes_tree_rooted rfl (Or.inr rfl)))
  · refine ⟨5, fun w hw => ?_⟩
    have hw' : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w :=
      (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw.1)
    have := rotor_bits_bigO_size axes_tree_rooted hcomm rfl rfl rfl trivial hknow w hw'
    -- since 12 Nov 2026 the identifier is counted; here `k = n`
    have h1 := composeTCounted_bits_le axes_tree_rooted familyGoal false
      (partsOf axes_tree_rooted familyGoal) (rotorAlg axes_tree_rooted hcomm) w
    have hkn : w.team = w.n := hw.2
    have h3 := clog_le_log2_succ w.n
    have hd : Nat.clog 2 w.team = Nat.clog 2 w.n := by rw [hkn]
    show (composeTCounted axes_tree_rooted familyGoal false (partsOf axes_tree_rooted familyGoal)).bits
      (rotorAlg axes_tree_rooted hcomm) w ≤
      5 * Nat.log2 w.n + 5
    omega
  · intro w hw
    have hw' : (partsOf axes_tree_rooted familyGoal).instanceOk axes_tree_rooted w :=
      (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw.1)
    exact rotor_solves axes_tree_rooted hcomm rfl rfl rfl trivial w hw'

#print axioms obligation_Shintaku2020Knowledge_base_3_rotor_weakened
#print axioms obligation_Sudo2024NearLinear_base_5_rotor_weakened
#print axioms obligation_Sudo2024NearLinear_rooted_1_rotor_weakened
#print axioms obligation_Augustine2018Tradeoffs_tree_rooted_0_rotor_weakened

end MobilityMatters.Survey.Dispersion.UniformRotorUpper
