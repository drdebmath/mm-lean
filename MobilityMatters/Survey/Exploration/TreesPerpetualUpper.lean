module

public import MobilityMatters.Survey.Exploration.ChooseNext
public import MobilityMatters.Survey.Exploration.TreesPerpetualLower

@[expose] public section

/-!
# CHOOSE-NEXT uses `O(log Δ)` bits: the upper bound and the tightness of `trees-perpetual`

Diks, Fraigniaud, Kranakis, Pelc, *Tree exploration with little memory*, J. Algorithms 51
(2004), Proposition 2.2 (`papers/Diks2004Tree.pdf`, p. 591): CHOOSE-NEXT explores every tree
perpetually with `O(log Δ)` bits of memory.  Together with Proposition 2.1 (the lower bound,
`TreesPerpetualLower`), the memory of perpetual tree exploration is `Θ(log Δ)`.

**What is proved here, over the generated model `model_trees_perpetual`.**

* `chooseNext_entry_valid`: in every execution the model admits, the arrival port that
  CHOOSE-NEXT stores is a valid port of the node the agent stands on (an invariant of the
  one-agent update `cnStep`: the reverse of a valid port is valid, `PortGraph.rev_valid`).
* `chooseNext_usedMemory_card_le`: hence the memory contents CHOOSE-NEXT takes on an admitted
  tree (`usedMemory`: the triples (state, data, arrival port) of measure D2) number at most
  `Δ + 1`, where `Δ = maxDeg w` is the **true** maximum degree of the tree -- not only the
  bound `w.D` on the port numbers that the instance carries.
* `chooseNext_bits_le_maxDeg`: so CHOOSE-NEXT uses at most `⌊log₂ Δ⌋ + 1` bits, with `Δ` the
  true maximum degree; and `chooseNext_bits_le`: at most `⌊log₂ (degree w)⌋ + 1` with the
  model's measure `degree w = w.D ≥ Δ`.
* `obligation_Diks2004Tree_trees_perpetual_0_generated`: the survey's claim (row 14 of
  `verify/survey/exploration.md`), `Claim` with memory `O(log Δ)`.
* `obligation_optimal_memory_trees_perpetual_generated`: the tightness (row 16), the claim
  together with the lower bound of `TreesPerpetualLower`.

**Not vacuous.**  `Claim` has no inhabitation guard, so the witness must admit instances:
`chooseNext_admits_star` exhibits admitted stars of every size, and `chooseNext_solves_all`
(`ChooseNext.lean`) is the operational correctness proof on every admitted tree, under every
fair asynchronous schedule.  The lower bound half is the non-vacuous one of
`TreesPerpetualLower` (its witness of solvability is this same CHOOSE-NEXT).
-/

namespace MobilityMatters.Survey.Exploration.TreesPerpetualUpper

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.ChooseNext
open MobilityMatters.Schedule

/-- CHOOSE-NEXT, as an algorithm of the generated model. -/
def cnAlg : model_trees_perpetual.Algo := ⟨chooseNextAlgorithm, chooseNext_admissible axes_trees_perpetual⟩

/-- The **true maximum degree** of an instance: the largest number of valid ports of a node. -/
def maxDeg (w : GraphAgentInstance) : ℕ := Finset.univ.sup fun v => w.G.degree v

/-- The degree of every node `v` of the instance `w` is at most `maxDeg w`.  Used in
`chooseNext_usedMemory_card_le` to bound the arrival-port codes by the true maximum degree. -/
theorem degree_le_maxDeg (w : GraphAgentInstance) (v : Fin w.n) : w.G.degree v ≤ maxDeg w :=
  Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ v)

/-- The true maximum degree is at most the port bound of the instance. -/
theorem maxDeg_le_D (w : GraphAgentInstance) : maxDeg w ≤ w.D :=
  Finset.sup_le fun v _ => w.G.degree_le v

/-- The stored arrival port is a valid port of the current node. -/
def EntryOk {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V × Option (Fin D)) : Prop :=
  ∀ q : Fin D, x.2 = some q → q.val < G.degree x.1

/-- One CHOOSE-NEXT step `cnStep` preserves `EntryOk`: if the stored arrival port is valid at the
current node, it is valid at the next one (the new entry is the reverse port, valid by
`PortGraph.rev_valid`; otherwise the state is unchanged).  Used in the inductive step of
`chooseNext_entry_valid`. -/
theorem entryOk_cnStep {V : Type*} {D : ℕ} (G : PortGraph V D) (x : V × Option (Fin D))
    (hx : EntryOk G x) : EntryOk G (cnStep G x) := by
  unfold cnStep
  split
  · rename_i h
    intro q hq
    simp only [Option.some.injEq] at hq
    subst hq
    exact G.rev_valid _ _ h.1
  · exact hx

/-- **The invariant**: in every execution in which the agent follows CHOOSE-NEXT from an
empty memory, the stored arrival port is a valid port of the node it stands on. -/
theorem chooseNext_entry_valid (w : GraphAgentInstance)
    (e : Common.RelaxedExecution (graphAgentSystem w chooseNextProgram)
      (chooseNextProgram.toAlgorithm w))
    (i : Fin chooseNextProgram.agents) (hfol : ∀ t, e.FollowsStep t i)
    (h0 : (e.conf 0 i).1.2.mem.entry = none) :
    ∀ t, EntryOk w.G (pe (e.conf t) i) := by
  intro t
  induction t with
  | zero =>
    intro q hq
    change (e.conf 0 i).1.2.mem.entry = some q at hq
    rw [h0] at hq
    exact absurd hq (by simp)
  | succ t ih =>
    by_cases hin : i ∈ e.sched t
    · have : pe (e.conf (t + 1)) i = cnStep w.G (pe (e.conf t) i) := by
        have hf := hfol t
        unfold RelaxedExecution.FollowsStep at hf
        unfold pe; rw [hf]
        exact step_active_pe w (e.sched t) (e.adv t) (e.conf t) i hin
      rw [this]
      exact entryOk_cnStep _ _ ih
    · have hc : e.conf (t + 1) i = e.conf t i := RelaxedExecution.inactive_unchanged (hfol t) hin
      unfold pe at ih ⊢
      rw [hc]
      exact ih

/-- **The memory contents of CHOOSE-NEXT on an instance**: at most `Δ + 1` of them, with `Δ`
the true maximum degree (one state, one data value, and the arrival port `none` or a valid
port of the node). -/
theorem chooseNext_usedMemory_card_le (w : GraphAgentInstance) :
    ((partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual w chooseNextProgram).card ≤ maxDeg w + 1 := by
  classical
  let code : Fin chooseNextProgram.states × Fin chooseNextProgram.dataStates ×
      Option (Fin w.D) → ℕ := fun x =>
    match x.2.2 with
    | none => 0
    | some q => q.val + 1
  have hmaps : ∀ x ∈ (partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual w chooseNextProgram,
      code x ∈ Finset.range (maxDeg w + 1) := by
    intro x hx
    simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨h, e, t, i, -, h0, hexec, -, hx⟩ := hx
    obtain ⟨F, hF, hfol, -⟩ := hexec.1
    have hiF : i ∉ F := by
      intro hin
      have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i, hin⟩
      have h2 : F.ncard ≤ 0 := hF.2
      omega
    have hinit : (e.conf 0 i).1.2.mem.entry = none := by rw [h0]; rfl
    have hok := chooseNext_entry_valid w e i (fun t => hfol t i hiF) hinit t
    rw [Finset.mem_range]
    subst hx
    simp only [code]
    split
    · omega
    · rename_i q hq
      have h1 : q.val < w.G.degree (e.conf t i).1.1 := hok q hq
      have h2 := degree_le_maxDeg w (e.conf t i).1.1
      change q.val + 1 < maxDeg w + 1
      omega
  have hinj : Set.InjOn code
      ((partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual w chooseNextProgram : Set _) := by
    rintro ⟨a1, b1, c1⟩ - ⟨a2, b2, c2⟩ - hc
    have ha : a1 = a2 := Subsingleton.elim (α := Fin 1) _ _
    have hb : b1 = b2 := Subsingleton.elim (α := Fin 1) _ _
    subst ha hb
    simp only [code] at hc
    congr 1; congr 1
    cases c1 <;> cases c2
    · rfl
    · simp at hc
    · simp at hc
    · rename_i q1 q2
      simp only [Nat.add_right_cancel_iff] at hc
      rw [Fin.ext hc]
  have := Finset.card_le_card_of_injOn code hmaps hinj
  simpa using this

/-- `⌈log₂ (Δ + 1)⌉ ≤ ⌊log₂ Δ⌋ + 1`. -/
theorem clog_succ_le_log2_succ (Δ : ℕ) : Nat.clog 2 (Δ + 1) ≤ Nat.log2 Δ + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by decide) Δ

/-- **CHOOSE-NEXT uses at most `⌊log₂ Δ⌋ + 1` bits**, with `Δ` the true maximum degree of
the instance (the memory measure of the generated model). -/
theorem chooseNext_bits_le_maxDeg (w : GraphAgentInstance) :
    model_trees_perpetual.bits cnAlg w ≤ Nat.log2 (maxDeg w) + 1 := by
  change Nat.clog 2 ((partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual w chooseNextProgram).card +
    (partsOf axes_trees_perpetual familyGoal).registerBits axes_trees_perpetual w chooseNextProgram ≤ _
  rw [(partsOf axes_trees_perpetual familyGoal).registerBits_eq_zero axes_trees_perpetual w chooseNextProgram
      (chooseNextProgram.regBits_of_not_usesReg rfl),
    Nat.add_zero]
  exact (Nat.clog_mono_right 2 (chooseNext_usedMemory_card_le w)).trans
    (clog_succ_le_log2_succ _)

/-- The same bound with the model's degree measure `degree w = w.D` (a bound on the port
numbers, at least the true maximum degree). -/
theorem chooseNext_bits_le (w : GraphAgentInstance) :
    model_trees_perpetual.bits cnAlg w ≤ 1 * Nat.log2 (model_trees_perpetual.degree w) + 1 := by
  have h1 := chooseNext_bits_le_maxDeg w
  have h2 : Nat.log2 (maxDeg w) ≤ Nat.log2 w.D := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (maxDeg_le_D w)
  change _ ≤ 1 * Nat.log2 w.D + 1
  omega

/-- **The witness admits instances**: the star with `Δ` leaves, for every `Δ ≥ 1`. -/
theorem chooseNext_admits_star (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    model_trees_perpetual.admits cnAlg (TreesPerpetualLower.starInst Δ hΔ) :=
  ⟨rfl, TreesPerpetualLower.starInst_ok Δ hΔ⟩

/-- **Diks et al. 2004, Proposition 2.2, with its memory, in the generated model**: the
survey's row `obligation_Diks2004Tree_trees_perpetual_0` (memory `O(log Δ)`). -/
theorem obligation_Diks2004Tree_trees_perpetual_0_generated :
    Claims.exploration.obligation_Diks2004Tree_trees_perpetual_0 model_trees_perpetual
      model_trees_perpetual_assumptions :=
  MobilityMatters.Formalization.Claim.claimT_of_admitted (fun _ _ h => by first | rfl | exact h.1)
    (fun _ _ _ => rfl)
    ⟨cnAlg, trivial, trivial, ⟨1, chooseNext_bits_le⟩, trivial,
    ⟨_, chooseNext_admits_star 1 le_rfl⟩, chooseNext_solves_all⟩

/-- **The tightness** (`obligation_optimal_memory_trees_perpetual`): memory `Θ(log Δ)` --
the upper bound above and the lower bound of `TreesPerpetualLower` (Diks et al. 2004,
Proposition 2.1), in its growth form (6 Nov 2026: `⌊log₂ Δ⌋ ≤ bits` on admitted stars with
`⌊log₂ Δ⌋` as large as one likes, `TreesPerpetualLower.trees_perpetual_bits_growth`). -/
theorem obligation_optimal_memory_trees_perpetual_generated :
    Claims.exploration.obligation_optimal_memory_trees_perpetual model_trees_perpetual
      model_trees_perpetual_assumptions :=
  ⟨obligation_Diks2004Tree_trees_perpetual_0_generated,
    TreesPerpetualLower.trees_perpetual_bits_growth⟩

/-- **Non-vacuity of both rows**: the witness of the claim admits instances of every size
and solves every instance it admits. -/
theorem trees_perpetual_upper_nonvacuous :
    (∀ N : ℕ, ∃ w, model_trees_perpetual.admits cnAlg w ∧ N ≤ model_trees_perpetual.size w) ∧
      ∀ w, model_trees_perpetual.admits cnAlg w → model_trees_perpetual.Solves cnAlg w := by
  refine ⟨fun N => ⟨TreesPerpetualLower.starInst (N + 1) (by omega),
    chooseNext_admits_star _ (by omega), ?_⟩, chooseNext_solves_all⟩
  change N ≤ N + 1 + 1
  omega

end MobilityMatters.Survey.Exploration.TreesPerpetualUpper

#print axioms MobilityMatters.Survey.Exploration.TreesPerpetualUpper.obligation_optimal_memory_trees_perpetual_generated
#print axioms MobilityMatters.Survey.Exploration.TreesPerpetualUpper.trees_perpetual_upper_nonvacuous
