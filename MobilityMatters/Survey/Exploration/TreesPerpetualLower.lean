module

public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Survey.Exploration.Models.Common
public import MobilityMatters.Survey.Exploration.Models.TreesPerpetual
public import MobilityMatters.Survey.Exploration.Models.Assumptions.TreesPerpetual
public import MobilityMatters.Techniques.MemoryLowerBounds.StarWitness

@[expose] public section

/-!
# Perpetual exploration of trees needs `log Δ` bits (Diks et al. 2004, Proposition 2.1)

Over the **generated** model `model_trees_perpetual`, with the memory measure of D2
(the bits of the (state, data, arrival port) values the agent actually takes on the
instance; `instanceBits`, `usedMemory`).

**The argument.**  On the star with `Δ` leaves, the agent starting at the centre must
visit every leaf.  The first time it reaches leaf `q` it comes from the centre (a leaf
leads only to the centre).  The agent is alone, so the configuration of a round is its
position, its memory, its label (constant) and its state.  If it left the centre towards
two different leaves from two rounds with the same (state, data, arrival port), the two
configurations would be equal and so would the next positions.  So the `Δ` departures
use `Δ` distinct memory values, and the agent uses at least `⌈log₂ Δ⌉ ≥ ⌊log₂ Δ⌋` bits.

The bound is proved for **every** star (`star_bits_ge`); the generated obligation asks for it
for every maximum degree `Δ` the model admits (6 Nov 2026; before, it was read on one instance
and the star with two leaves met it), and it is the star with `Δ` leaves
(`trees_perpetual_bits_each_degree`).  The growth form is `trees_perpetual_bits_growth`.  With the memory of D2 the bound is not vacuous: Diks's *CHOOSE-NEXT*
explores every tree perpetually.

**Shared lemmas** (hub task 461).  The star (`starPG`, `starInst`), `light_ext`, `run_label` and
the model-free core of the star bound (`star_card_ge`, `log2_le_clog_add_of_le_mul_pow`) live in
`Survey/Lemmas/GraphAgentStar.lean`; the names `starPG`, `starInst`, `light_ext`, `run_label`
stay here as one-line aliases, and `star_usedMemory_ge` / `star_bits_ge` are wrappers over
`model_trees_perpetual`.

| Source | Lean name | Status |
|---|---|---|
| [Diks2004Tree] Prop. 2.1, on every star | `star_bits_ge` | PROVED |
| [Diks2004Tree] Prop. 2.1, per maximum degree | `trees_perpetual_bits_each_degree`, `obligation_lb_Diks2004Tree_trees_perpetual_0_generated` | PROVED |
| growth form | `trees_perpetual_bits_growth` | PROVED |
-/

namespace MobilityMatters.Survey.Exploration.TreesPerpetualLower

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Schedule
open MobilityMatters.Problems

/-! ## The star (shared: `Survey/Lemmas/GraphAgentStar.lean`) -/

/-- Alias of `GraphAgentStar.starPG`: the star with `Δ` leaves. -/
abbrev starPG (Δ : ℕ) (hΔ : 1 ≤ Δ) : PortGraph (Fin (Δ + 1)) Δ := Lemmas.GraphAgentStar.starPG Δ hΔ

/-- Alias of `GraphAgentStar.starInst`: the star instance, one agent at the centre. -/
abbrev starInst (Δ : ℕ) (hΔ : 1 ≤ Δ) : GraphAgentInstance := Lemmas.GraphAgentStar.starInst Δ hΔ

/-- The star instance is well formed for `trees-perpetual`. -/
theorem starInst_ok (Δ : ℕ) (hΔ : 1 ≤ Δ) : (partsOf axes_trees_perpetual familyGoal).instanceOk axes_trees_perpetual (starInst Δ hΔ) := by
  have htree : (SimpleGraph.starGraph (0 : Fin (Δ + 1))).IsTree := SimpleGraph.isTree_starGraph 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : 1 ≤ 1)
  · trivial
  · intro i; change 0 < 1; omega
  · exact ⟨le_rfl, le_rfl, fun h => by cases h⟩
  · trivial
  · exact htree
  · intro _; exact htree.connected
  · intro _ u v huv; exact huv.symm
  · exact (le_rfl : 1 ≤ 1)

/-! ## The run on the star -/

/-- Alias of `GraphAgentStar.light_ext`. -/
theorem light_ext {d D : ℕ} {R : Type} (x y : GraphAgentMem d D R)
    (h1 : x.mem.entry = y.mem.entry) (h2 : x.mem.data = y.mem.data) (h3 : x.label = y.label)
    (h4 : x.reg = y.reg) : x = y := Lemmas.GraphAgentStar.light_ext x y h1 h2 h3 h4

/-- Alias of `GraphAgentStar.run_label`. -/
theorem run_label (w : GraphAgentInstance) (p : GraphAgentProgram) (c₀ : GraphAgentConf w p)
    (t : ℕ) (i : Fin p.agents) : (graphAgentRun w p c₀ t i).1.2.label = (c₀ i).1.2.label :=
  Lemmas.GraphAgentStar.run_label w p c₀ t i

/-- **The bound on every star.**  An algorithm of one agent that solves the instance
`starInst Δ` uses at least `Δ` memory values -- pairs of a value of its control (state, data,
arrival port) and of its register -- hence at least `Δ` such pairs with a register of at most
`registerBits` bits (6 Nov 2026: the register counted).  Wrapper over
`GraphAgentStar.star_card_ge`. -/
theorem star_usedMemory_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) (alg : model_trees_perpetual.Algo)
    (hk : alg.1.program.agents = 1)
    (hsol : model_trees_perpetual.Solves alg (starInst Δ hΔ)) :
    Δ ≤ ((partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual (starInst Δ hΔ) alg.1.program).card *
      2 ^ (partsOf axes_trees_perpetual familyGoal).registerBits axes_trees_perpetual (starInst Δ hΔ) alg.1.program := by
  classical
  set w := starInst Δ hΔ
  set p := alg.1.program
  have h : p.agents = w.team := hk
  set c₀ := (partsOf axes_trees_perpetual familyGoal).initialConf w p h
  set E := (graphAgentExecution w p c₀).toRelaxed
  have : Nonempty (Fin p.agents) := ⟨⟨0, by omega⟩⟩
  -- the synchronous run is admitted (its schedule is fair)
  have hT : (timingOf axes_trees_perpetual.timing).predicate E.sched :=
    (IsFSync.isSSync (fun _ => rfl)).2
  have hok : (partsOf axes_trees_perpetual familyGoal).execOk axes_trees_perpetual w h E := by
    refine ⟨⟨∅, AtMostFaulty.empty _, fun t i _ => Execution.noFaults _ t i,
      fun i hi => absurd hi (Set.notMem_empty i), fun _ i hi => absurd hi (Set.notMem_empty i)⟩,
      fun _ t v => rfl,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  have hread := hsol.2.2.2.2 h E hT rfl hok
  let i0 : Fin p.agents := ⟨0, by omega⟩
  have hsub : ∀ a b : Fin p.agents, a = b := fun a b => Fin.ext (by omega)
  let pos : ℕ → Fin (Δ + 1) := fun t => (graphAgentRun w p c₀ t i0).1.1
  have hvisit : ∀ v, ∃ t, pos t = v := by
    have := hread
    change ExplorePerpetual (fun s => (E.conf s ⟨0, _⟩).1.1) at this
    intro v
    obtain ⟨t, ht⟩ := this v
    exact ⟨t, ht⟩
  set B := (partsOf axes_trees_perpetual familyGoal).registerBits axes_trees_perpetual w p
  have hc := Lemmas.GraphAgentStar.star_card_ge Δ hΔ p c₀ i0 hsub rfl hvisit B
    ((partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual w p ×ˢ
      Finset.univ) (by
    rintro t ⟨v, hv⟩
    have hpre : ∀ u < t, ¬ Problems.CoversBy pos u := by
      intro u hu hcover
      obtain ⟨t', ht', hvis⟩ := hcover v
      exact hv t' (by omega) hvis
    -- the register of the agent is bounded on the instance, by `registerBits`
    have hreg : p.regBits (graphAgentRun w p c₀ t i0).1.2.reg ≤ B := by
      refine le_csSup (show (partsOf axes_trees_perpetual familyGoal).RegBoundedOn
        axes_trees_perpetual w p from hsol.2.1.2)
        ⟨_, ⟨h, E, t, i0, ?_, rfl, hok, fun t _ => Execution.noFaults _ t i0, ?_, rfl⟩, rfl⟩
      · exact hT
      · intro _ u hu
        exact hpre u hu
    refine ⟨Nat.size_le.mp hreg, Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩⟩
    unfold Parts.usedMemory
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h, E, t, i0, hT, rfl, hok, ?_, rfl⟩
    intro _ u hu
    exact hpre u hu)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
  exact hc

/-- **Diks et al. 2004, Proposition 2.1, on every star.**  Every algorithm of the generated
model that solves the star with `Δ` leaves uses at least `⌊log₂ Δ⌋` bits there. -/
theorem star_bits_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) (alg : model_trees_perpetual.Algo)
    (hk : alg.1.program.agents = 1)
    (hsol : model_trees_perpetual.Solves alg (starInst Δ hΔ)) :
    Nat.log2 Δ ≤ model_trees_perpetual.bits alg (starInst Δ hΔ) := by
  change Nat.log2 Δ ≤ Nat.clog 2
    ((partsOf axes_trees_perpetual familyGoal).usedMemory axes_trees_perpetual (starInst Δ hΔ) alg.1.program).card +
      (partsOf axes_trees_perpetual familyGoal).registerBits axes_trees_perpetual (starInst Δ hΔ) alg.1.program
  exact Lemmas.GraphAgentStar.log2_le_clog_add_of_le_mul_pow (star_usedMemory_ge Δ hΔ alg hk hsol)

/-- The Ω-form: on admitted stars of every size, `⌊log₂ Δ⌋ ≤ bits`. -/
theorem trees_perpetual_bits_unbounded (alg : model_trees_perpetual.Algo)
    (hadm : ∃ w, model_trees_perpetual.admits alg w)
    (hsol : ∀ w, model_trees_perpetual.admits alg w → model_trees_perpetual.Solves alg w)
    (N : ℕ) :
    ∃ w, model_trees_perpetual.admits alg w ∧ N ≤ model_trees_perpetual.degree w ∧
      Nat.log2 (model_trees_perpetual.degree w) ≤ model_trees_perpetual.bits alg w := by
  obtain ⟨w₀, hw₀⟩ := hadm
  have hk : alg.1.program.agents = 1 := by
    have := (hsol w₀ hw₀).2.2.1 rfl
    rw [← this]; exact hw₀.1.symm
  have hadm' : model_trees_perpetual.admits alg (starInst (N + 1) (by omega)) :=
    ⟨by change 1 = _; rw [hk], starInst_ok _ _⟩
  refine ⟨starInst (N + 1) (by omega), hadm', by change N ≤ N + 1; omega, ?_⟩
  exact star_bits_ge (N + 1) (by omega) alg hk (hsol _ hadm')

/-- **The bound for every maximum degree** (6 Nov 2026): an agent that solves every admitted
tree uses `⌊log₂ Δ⌋` bits on an admitted tree of maximum degree `Δ`, for every `Δ` the model
admits -- the star with `Δ` leaves (`star_bits_ge`); for `Δ ≤ 1` the bound is `0`. -/
theorem trees_perpetual_bits_each_degree (alg : model_trees_perpetual.Algo)
    (hadm : ∃ w, model_trees_perpetual.admits alg w)
    (hsol : ∀ w, model_trees_perpetual.admits alg w → model_trees_perpetual.Solves alg w)
    (w₀ : model_trees_perpetual.World) (hw₀ : model_trees_perpetual.admits alg w₀) :
    ∃ w₁, model_trees_perpetual.admits alg w₁ ∧
      model_trees_perpetual.degree w₁ = model_trees_perpetual.degree w₀ ∧
      Nat.log2 (model_trees_perpetual.degree w₁) ≤ model_trees_perpetual.bits alg w₁ := by
  obtain ⟨w, hw⟩ := hadm
  have hk : alg.1.program.agents = 1 := by
    have := (hsol w hw).2.2.1 rfl
    rw [← this]; exact hw.1.symm
  by_cases hd : 1 ≤ model_trees_perpetual.degree w₀
  · have hadm' : model_trees_perpetual.admits alg
        (starInst (model_trees_perpetual.degree w₀) hd) :=
      ⟨by change 1 = _; rw [hk], starInst_ok _ _⟩
    exact ⟨_, hadm', rfl, star_bits_ge _ hd alg hk (hsol _ hadm')⟩
  · refine ⟨w₀, hw₀, rfl, ?_⟩
    have h0 : model_trees_perpetual.degree w₀ = 0 := by omega
    rw [h0]
    exact Nat.zero_le _

/-- **The survey's row** (`obligation_lb_Diks2004Tree_trees_perpetual_0`), generated model, per
maximum degree (6 Nov 2026: the row was read on one instance before, which the star with two
leaves met). -/
theorem obligation_lb_Diks2004Tree_trees_perpetual_0_generated :
    Claims.exploration.obligation_lb_Diks2004Tree_trees_perpetual_0 model_trees_perpetual
      model_trees_perpetual_assumptions :=
  fun alg hadm hsol w₀ hw₀ => trees_perpetual_bits_each_degree alg hadm hsol w₀ hw₀

/-- **The growth form** (6 Nov 2026): `⌊log₂ Δ⌋ ≤ bits` on admitted stars with `⌊log₂ Δ⌋`
as large as one likes (the lower half of `obligation_optimal_memory_trees_perpetual`, `c = 1`). -/
theorem trees_perpetual_bits_growth (alg : model_trees_perpetual.Algo)
    (hadm : ∃ w, model_trees_perpetual.admits alg w)
    (hsol : ∀ w, model_trees_perpetual.admits alg w → model_trees_perpetual.Solves alg w) :
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w₁, model_trees_perpetual.admits alg w₁ ∧
      N ≤ Nat.log2 (model_trees_perpetual.degree w₁) ∧
      Nat.log2 (model_trees_perpetual.degree w₁) ≤ c * model_trees_perpetual.bits alg w₁ + c := by
  refine ⟨1, one_pos, fun N => ?_⟩
  obtain ⟨w, hw, hN, hb⟩ := trees_perpetual_bits_unbounded alg hadm hsol (2 ^ N)
  refine ⟨w, hw, ?_, by omega⟩
  rw [Nat.log2_eq_log_two]
  calc N = Nat.log 2 (2 ^ N) := (Nat.log_pow (by norm_num) N).symm
    _ ≤ Nat.log 2 (model_trees_perpetual.degree w) := Nat.log_mono_right hN

end MobilityMatters.Survey.Exploration.TreesPerpetualLower
