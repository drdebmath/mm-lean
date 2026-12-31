module

public import MobilityMatters.Survey.Rendezvous.CoverageModels
public import MobilityMatters.Formalization.Framework.Omega
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Memory as the log of the automaton size over a class of trees (hub task #103)

New, additive module (contract of hub task #103, notes (1/2), (2/2) of 8 Dec 2026; coordinator
ruling of 8 Dec 2026: APPROVED, Q1 class by `size ≤`, `leaves ≤`; Q2 `NeedsOmegaE` in this file;
Q3 conjunct (b) approved).  NOT GENERATED.  No existing model or reading changes: the engine's
per-instance `bits` (`Assemble/GraphAgents/Compose.lean`, `Parts.instanceBits`) stays as it is;
this file adds a **second memory reading** on `model_anonymous_trees_simultaneous_feasible`
(`Survey/Rendezvous/CoverageModels.lean`).

**Why** (defect of the brief, audit #880 D2): the engine's `bits` count the (state, data, entry)
triples and the register reached on *one* instance, so a program padded with unreached states has
the same bits, and a 2-state program meets on one off-centre line start (#880 W3).
[Fraigniaud2013Delays] §2.1 (printed p.4; the PDF page is one more) measures the memory as `Θ(log K)` for the
whole `K`-state automaton, and Thms 4.2 (p.17) and 4.3 (p.21) choose the bad tree from the
automaton.  Theorem 4.1 (p.7) bounds the memory "for any `n` and `ℓ`, `O(log ℓ + log log n)` bits in
trees with at most `n` nodes and at most `ℓ` leaves": a **class** reading.

## The reading

* D1 `FullMem`: the agent's whole memory in a round, index-free: (state, data, entry port,
  register), the `Fin` values cast to `ℕ`, so that instances of different degree bounds share one
  type.
* D2 `reachedOn X axes w p`: the full memories of the agents in any round of any run of `p` on `w`
  admitted by the parts `X` (the run predicate of `Parts.usedMemory`: timing, initial
  configuration, `execOk`, memory horizon).  The variant has no faults (`goodCount = team` by
  `instanceOk`), so every agent is a good agent.
* D3 `classOf adm w`: the instances admitted by `adm` with at most as many nodes and at most as many
  leaves as `w` (ruling Q1, Thm 4.1 "at most").
* D4 `classBitsOf adm p w : ℕ∞`: `⌈log₂ K⌉` for `K` the number of full memories reached over the
  class, `⊤` when infinitely many are (unbounded memory).  This is `log K` of the paper's automaton
  restricted to the class `(n, ℓ)`: the states Theorem 4.1 counts.  `classBits` (on
  `model_anonymous_trees_simultaneous_feasible`) and `classBits3` (on `model_deg3`) instantiate it.
* D5 `NeedsOmegaE`: `NeedsOmega` (`Formalization/Framework/Omega.lean`) for a measure in `ℕ∞`; an
  unbounded memory (`⊤`) meets the bound, as `NeedsOmegaTime` treats an unbounded time.  On a
  finite measure it is `NeedsOmega` (`needsOmegaE_coe_iff`).
* `model_deg3`: `model_anonymous_trees_simultaneous_feasible` on the instances of degree bound at
  most 3 (APPROVAL #48 (2/3)(iii), [Fraigniaud2013Delays] footnote 5 p.21: the trees of Thms 4.2,
  4.3 have maximum degree 3), by `Model.excluding`, whose predicate is the one *kept* (as in
  `CoverageModels.lean`): a restriction, not a model change.

## Transfer from the paper (proof obligation of the statements, not proved here)

Restrict an algorithm `alg` to the set `S` of full memories it reaches over the class of `w`: this
is an `|S|`-state automaton that behaves as `alg` on every tree of the class, so it solves the
paper's class.  Theorem 4.2 gives `log |S| ≥ c log log n` on the `n`-node lines (they lie in the
class of any `w` of size `n`, degree 2).  For Theorem 4.3, the reached sets grow with the class; if
they are bounded, the stable set is one automaton solving the whole `ℓ`-leaf family, so
`log |S| ≥ c log ℓ`; if they are unbounded, `classBits = ⊤`.  The class measure is monotone in
(size, leaves) (`classBitsOf_mono`), so (a) and (b) of `lb0_memory` follow.

## Table

| source | Lean | status |
|---|---|---|
| D1–D4, the class memory reading ([Fraigniaud2013Delays] §2.1 p.4, Thm 4.1 p.7) | `FullMem`, `reachedOn`, `classOf`, `classBitsOf`, `classBits`, `classBits3` | DEFINED |
| D5, the `Ω` shape for an `ℕ∞` measure | `NeedsOmegaE` | DEFINED |
| D5 agrees with `NeedsOmega` on finite measures | `needsOmegaE_coe_iff` | PROVED |
| trees of maximum degree 3 ([Fraigniaud2013Delays] fn 5 p.21) | `model_deg3` | DEFINED |
| sanity: the class measure is monotone in (size, leaves) | `classBitsOf_mono`, `classBits_mono`, `classBits3_mono` | PROVED |
| sanity: the engine's control bits are at most the class bits (D4 relation, control part) | `control_le_classBitsOf`, `bits_control_le_classBits` | PROVED |
| Thms 4.2 + 4.3 (p.17, p.21): `Ω(log ν + log log n)`, class degree ≤ 3, and "for infinitely many ℓ" | `lb0_memory` | STATED ONLY |
| Thm 4.1 (p.7): one pair of agents covering every feasible tree, `O(log ν + log log n)` bits over the class (coverage conjunct added 8 Dec 2026, ruling) | `CoversVariant`, `upper_memory` | STATED ONLY |
| sanity: the model `model_deg3` is inhabited (3-node path, leaf + centre, degree 2; #880 W2) | `MemoryDeg3Inhabited.model_deg3_inhabited` (hub subtask #3106) | PROVED |
| sanity: the 2-state program of #880 W3 does not solve `model_deg3` (it fails other starts of the same line) | `MemoryW3Fails.w3_not_solves_all` (hub subtask #3107) | PROVED |
| survey optimality of the memory (APPROVAL #48 (2/3)(iv)) | `optimal_memory` | STATED ONLY |

**Correction to the contract's D4 relation** (8 Dec 2026): the approved sanity lemma
`instanceBits ≤ 2 · classBits + 2` holds for the control part only.  The register part
`registerBits` is `Nat.size` of the register's *value* (`Core.lean`, `regSize`), not a count of
values: a program that reaches a single full memory whose register is `2^100` has `classBits = 0`
and `registerBits = 101`.  This matches the paper (a register value is the name of a state; one
state is `log 1 = 0` bits), so the class reading is the faithful one and the register part is not
bounded by it.  Proved: `control_le_classBitsOf`.  The register part is NOT STATED.

The statements are previews: the generated claims file
`Formalization/Claims/Rendezvous/AnonymousTreesSimultaneous.lean` is not hand-edited (ruling of
8 Dec 2026); the generator patch is posted for the coordinator's step 2b.
-/

namespace MobilityMatters.Assemble.GraphAgents.RendezvousMemory

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models

noncomputable section

/-! ## D1, D2: the full memory and the memories reached on one instance -/

/-- **D1, the full memory of an agent**: (state, data, entry port, register), index-free. -/
abbrev FullMem : Type := ℕ × ℕ × Option ℕ × Option ℕ

/-- The register as a number, `none` for a program without a register. -/
def regNat (p : GraphAgentProgram) (r : p.Reg) : Option ℕ :=
  cond p.usesReg (some (regCode p.usesReg r)) none

/-- **D2, the full memories reached on an instance**: the memory of any agent in any round of any
run of `p` on `w` admitted by the parts (the run predicate of `Parts.usedMemory`). -/
def reachedOn (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Set FullMem :=
  {m | ∃ (h : p.agents = w.team)
      (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      X.timing.predicate e.sched ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧ X.memoryHorizon e t ∧
        m = (Fin.val ((e.conf t i).2 : Fin p.states), ((e.conf t i).1.2.mem.data : ℕ),
          (e.conf t i).1.2.mem.entry.map Fin.val, regNat p (e.conf t i).1.2.reg)}

/-! ## D3, D4: the class of an instance and the class memory -/

/-- **D3, the class of `w`**: the admitted instances with at most as many nodes and at most as many
leaves as `w` ([Fraigniaud2013Delays] Thm 4.1, p.7, "at most `n` nodes and at most `ℓ` leaves"). -/
def classOf (adm : GraphAgentInstance → Prop) (w : GraphAgentInstance) : Set GraphAgentInstance :=
  {w' | adm w' ∧ instanceSize w' ≤ instanceSize w ∧ leaves w' ≤ leaves w}

/-- The full memories reached over the class of `w`, on the variant's parts. -/
def classReached (adm : GraphAgentInstance → Prop) (p : GraphAgentProgram)
    (w : GraphAgentInstance) : Set FullMem :=
  ⋃ w' ∈ classOf adm w,
    reachedOn parts_anonymous_trees_simultaneous axes_anonymous_trees_simultaneous w' p

/-- **D4, the class memory in bits**: `⌈log₂ K⌉` for the number `K` of full memories reached over
the class, `⊤` when infinitely many are. -/
def classBitsOf (adm : GraphAgentInstance → Prop) (p : GraphAgentProgram)
    (w : GraphAgentInstance) : ℕ∞ := by
  classical
  exact if (classReached adm p w).Finite then
    ((Nat.clog 2 (classReached adm p w).ncard : ℕ) : ℕ∞) else ⊤

/-- The program of an algorithm of the feasible model. -/
def algProgram (alg : model_anonymous_trees_simultaneous_feasible.Algo) : GraphAgentProgram :=
  alg.1.program

/-- **D4 on `model_anonymous_trees_simultaneous_feasible`**. -/
def classBits (alg : model_anonymous_trees_simultaneous_feasible.Algo)
    (w : GraphAgentInstance) : ℕ∞ :=
  classBitsOf (model_anonymous_trees_simultaneous_feasible.admits alg) (algProgram alg) w

/-! ## D5: the `Ω` shape for a measure in `ℕ∞` -/

/-- **D5, `NeedsOmega` for an `ℕ∞` measure**: an unbounded measure (`⊤`) meets the bound. -/
def NeedsOmegaE (M : Model) (μ : M.Algo → M.World → ℕ∞) (f : M.World → ℕ) : Prop :=
  ∀ alg : M.Algo, (∀ w : M.World, M.admits alg w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w : M.World, M.admits alg w ∧ M.size w ≥ N ∧
      (f w : ℕ∞) ≤ (c : ℕ∞) * μ alg w + c

/-- On a finite measure, `NeedsOmegaE` is `NeedsOmega`. -/
theorem needsOmegaE_coe_iff (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ) :
    NeedsOmegaE M (fun alg w => (μ alg w : ℕ∞)) f ↔ NeedsOmega M μ f := by
  have key : ∀ c m x : ℕ, ((x : ℕ∞) ≤ (c : ℕ∞) * (m : ℕ∞) + c ↔ x ≤ c * m + c) := by
    intro c m x
    norm_cast
  simp only [NeedsOmegaE, NeedsOmega, key]

/-! ## The trees of maximum degree 3 -/

/-- **`model_anonymous_trees_simultaneous_feasible` on the trees of degree bound at most 3**
([Fraigniaud2013Delays] footnote 5, p.21; APPROVAL #48 (2/3)(iii)).  `Model.excluding` keeps the
instances its predicate holds on. -/
def model_deg3 : Model :=
  model_anonymous_trees_simultaneous_feasible.excluding fun _ w => GraphAgentInstance.D w ≤ 3

/-- `model_deg3` has exactly the assumptions of `model_anonymous_trees_simultaneous_feasible`: restricting to degree at most 3 changes only the admitted instances, not the model assumptions (by `rfl`). -/
theorem model_deg3_assumptions :
    model_deg3.assumptions = model_anonymous_trees_simultaneous_feasible.assumptions := rfl

/-- An algorithm is admitted on a world of `model_deg3` iff the feasible model admits it there and the world has degree bound `D ≤ 3`; this unfolds `Model.excluding` (by `rfl`) and transfers facts between the two models. -/
theorem model_deg3_admits (alg : model_deg3.Algo) (w : model_deg3.World) :
    model_deg3.admits alg w ↔
      model_anonymous_trees_simultaneous_feasible.admits alg w ∧ GraphAgentInstance.D w ≤ 3 :=
  Iff.rfl

/-- **D4 on `model_deg3`**. -/
def classBits3 (alg : model_deg3.Algo) (w : GraphAgentInstance) : ℕ∞ :=
  classBitsOf (model_deg3.admits alg) (algProgram alg) w

/-! ## The statements (previews, STATED ONLY) -/

/-- The bound `log ν + log log n + 1` (floors of `log₂`, shifted to stay positive). -/
def lbQuantity (w : GraphAgentInstance) : ℕ :=
  Nat.log 2 (leaves w + 1) + Nat.log 2 (Nat.log 2 (instanceSize w) + 1) + 1

/-- **Lower bound `Ω(log ν + log log n)`** ([Fraigniaud2013Delays] Thms 4.2, p.17, and 4.3, p.21)
on the trees of maximum degree 3, in the class memory: (a) the worst-case `Ω` shape in the size;
(b) "for infinitely many `ℓ`" of Thm 4.3: the bound `log ν` on instances with arbitrarily many
leaves.  STATED ONLY. -/
def lb0_memory : Prop :=
  NeedsOmegaE model_deg3 (fun alg w => classBits3 alg w) (fun w => lbQuantity w) ∧
    ∀ alg : model_deg3.Algo, (∀ w : model_deg3.World, model_deg3.admits alg w →
        model_deg3.Solves alg w) →
      ∃ c : ℕ, 0 < c ∧ ∀ L : ℕ, ∃ w : model_deg3.World, model_deg3.admits alg w ∧
        leaves w ≥ L ∧ ((Nat.log 2 (leaves w) : ℕ) : ℕ∞) ≤ (c : ℕ∞) * classBits3 alg w + c

/-- **Coverage of the variant by one algorithm** (coordinator ruling of 8 Dec 2026): `alg` uses the
source's pair of agents and admits every world of the variant that some pair-of-agents algorithm
admits (`admits` depends on the algorithm through `w.team = agents`, so without this an algorithm
admitting no tree would satisfy `upper_memory` vacuously), and admits at least one world (the
framework inhabitation guard of `Formalization/Framework/Core.lean`, `Claim`). -/
def CoversVariant (alg : model_anonymous_trees_simultaneous_feasible.Algo) : Prop :=
  (algProgram alg).agents = 2 ∧
    (∃ w : model_anonymous_trees_simultaneous_feasible.World,
        model_anonymous_trees_simultaneous_feasible.admits alg w) ∧
    ∀ w : model_anonymous_trees_simultaneous_feasible.World,
      (∃ alg' : model_anonymous_trees_simultaneous_feasible.Algo,
          (algProgram alg').agents = 2 ∧
            model_anonymous_trees_simultaneous_feasible.admits alg' w) →
        model_anonymous_trees_simultaneous_feasible.admits alg w

/-- **Upper bound** ([Fraigniaud2013Delays] Thm 4.1, p.7): one algorithm, with the source's pair of
agents, that covers the variant (`CoversVariant`) and meets in every admitted feasible tree, with
class memory `O(log ν + log log n)`.  STATED ONLY. -/
def upper_memory : Prop :=
  ∃ C : ℕ, ∃ alg : model_anonymous_trees_simultaneous_feasible.Algo,
    CoversVariant alg ∧
    ∀ w : model_anonymous_trees_simultaneous_feasible.World,
      model_anonymous_trees_simultaneous_feasible.admits alg w →
        model_anonymous_trees_simultaneous_feasible.Solves alg w ∧
          classBits alg w ≤ ((C * lbQuantity w : ℕ) : ℕ∞)

/-- **The memory is tight** (APPROVAL #48 (2/3)(iv)): the upper bound and the lower bound.
STATED ONLY. -/
def optimal_memory : Prop :=
  upper_memory ∧ lb0_memory

/-! ## Sanity facts -/

/-- The class of `w` grows with size and leaves: if `w` has at most as many nodes and leaves as the larger instance, then `classOf adm w` is included in the larger class. Base of the monotonicity of the class memory. -/
theorem classOf_mono {adm : GraphAgentInstance → Prop} {w w' : GraphAgentInstance}
    (hs : instanceSize w ≤ instanceSize w') (hl : leaves w ≤ leaves w') :
    classOf adm w ⊆ classOf adm w' :=
  fun _ hv => ⟨hv.1, hv.2.1.trans hs, hv.2.2.trans hl⟩

/-- The full memories reached over the class grow with (size, leaves): the reached set of the smaller instance is included in that of the larger one. Follows from `classOf_mono`. -/
theorem classReached_mono {adm : GraphAgentInstance → Prop} {p : GraphAgentProgram}
    {w w' : GraphAgentInstance}
    (hs : instanceSize w ≤ instanceSize w') (hl : leaves w ≤ leaves w') :
    classReached adm p w ⊆ classReached adm p w' :=
  Set.biUnion_subset_biUnion_left (classOf_mono hs hl)

/-- **The class memory is monotone in (size, leaves)**. -/
theorem classBitsOf_mono {adm : GraphAgentInstance → Prop} {p : GraphAgentProgram}
    {w w' : GraphAgentInstance}
    (hs : instanceSize w ≤ instanceSize w') (hl : leaves w ≤ leaves w') :
    classBitsOf adm p w ≤ classBitsOf adm p w' := by
  have hsub := classReached_mono (adm := adm) (p := p) hs hl
  unfold classBitsOf
  by_cases h' : (classReached adm p w').Finite
  · have h : (classReached adm p w).Finite := h'.subset hsub
    simp only [h, h', ite_true]
    exact_mod_cast Nat.clog_mono_right 2 (Set.ncard_le_ncard hsub h')
  · simp only [h', ite_false]
    exact le_top

/-- `classBitsOf_mono` for `classBits`: the class memory of an algorithm of the feasible model is monotone in (size, leaves). -/
theorem classBits_mono (alg : model_anonymous_trees_simultaneous_feasible.Algo)
    {w w' : GraphAgentInstance}
    (hs : instanceSize w ≤ instanceSize w') (hl : leaves w ≤ leaves w') :
    classBits alg w ≤ classBits alg w' :=
  classBitsOf_mono hs hl

/-- `classBitsOf_mono` for `classBits3`: the class memory of an algorithm of `model_deg3` is monotone in (size, leaves). -/
theorem classBits3_mono (alg : model_deg3.Algo) {w w' : GraphAgentInstance}
    (hs : instanceSize w ≤ instanceSize w') (hl : leaves w ≤ leaves w') :
    classBits3 alg w ≤ classBits3 alg w' :=
  classBitsOf_mono hs hl

/-- The engine's per-instance bits of the variant: the control bits and the register bits. -/
theorem instanceBits_eq (w : GraphAgentInstance) (p : GraphAgentProgram) :
    parts_anonymous_trees_simultaneous.instanceBits axes_anonymous_trees_simultaneous w p =
      Nat.clog 2 (parts_anonymous_trees_simultaneous.usedMemory
          axes_anonymous_trees_simultaneous w p).card +
        parts_anonymous_trees_simultaneous.registerBits axes_anonymous_trees_simultaneous w p :=
  rfl

/-- The triples the engine counts on `w` are at most the full memories reached over the class. -/
theorem usedMemory_card_le (adm : GraphAgentInstance → Prop) (p : GraphAgentProgram)
    (w : GraphAgentInstance) (hw : adm w) (hfin : (classReached adm p w).Finite) :
    (parts_anonymous_trees_simultaneous.usedMemory axes_anonymous_trees_simultaneous w p).card ≤
      (classReached adm p w).ncard := by
  classical
  let φ : Fin p.states × Fin p.dataStates × Option (Fin w.D) → ℕ × ℕ × Option ℕ :=
    fun x => ((x.1 : ℕ), (x.2.1 : ℕ), x.2.2.map Fin.val)
  let π : FullMem → ℕ × ℕ × Option ℕ := fun m => (m.1, m.2.1, m.2.2.1)
  have hφ : Function.Injective φ := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [Fin.ext h1, Fin.ext h2, Option.map_injective Fin.val_injective h3]
  have hsub : (↑((parts_anonymous_trees_simultaneous.usedMemory
      axes_anonymous_trees_simultaneous w p).image φ) : Set (ℕ × ℕ × Option ℕ)) ⊆
      π '' classReached adm p w := by
    intro y hy
    rw [Finset.coe_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    unfold Parts.usedMemory at hx
    obtain ⟨h, e, t, i, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    refine ⟨(Fin.val ((e.conf t i).2 : Fin p.states), ((e.conf t i).1.2.mem.data : ℕ),
      (e.conf t i).1.2.mem.entry.map Fin.val, regNat p (e.conf t i).1.2.reg), ?_, ?_⟩
    · exact Set.mem_biUnion (show w ∈ classOf adm w from ⟨hw, le_rfl, le_rfl⟩)
        ⟨h, e, t, i, h1, h2, h3, h4, rfl⟩
    · subst h5
      rfl
  calc (parts_anonymous_trees_simultaneous.usedMemory axes_anonymous_trees_simultaneous w p).card
      = ((parts_anonymous_trees_simultaneous.usedMemory
          axes_anonymous_trees_simultaneous w p).image φ).card :=
        (Finset.card_image_of_injective _ hφ).symm
    _ = (↑((parts_anonymous_trees_simultaneous.usedMemory
          axes_anonymous_trees_simultaneous w p).image φ) : Set (ℕ × ℕ × Option ℕ)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ (π '' classReached adm p w).ncard := Set.ncard_le_ncard hsub (hfin.image π)
    _ ≤ (classReached adm p w).ncard := Set.ncard_image_le hfin

/-- **D4 relation, control part**: the engine's control bits on an instance of the class are at
most the class bits. -/
theorem control_le_classBitsOf (adm : GraphAgentInstance → Prop) (p : GraphAgentProgram)
    (w : GraphAgentInstance) (hw : adm w) :
    ((Nat.clog 2 (parts_anonymous_trees_simultaneous.usedMemory
        axes_anonymous_trees_simultaneous w p).card : ℕ) : ℕ∞) ≤ classBitsOf adm p w := by
  unfold classBitsOf
  split_ifs with hfin
  · exact_mod_cast Nat.clog_mono_right 2 (usedMemory_card_le adm p w hw hfin)
  · exact le_top

/-- **D4 relation on the feasible model**: on an admitted instance, the control part of the
model's `bits` is at most the class bits. -/
theorem bits_control_le_classBits (alg : model_anonymous_trees_simultaneous_feasible.Algo)
    (w : GraphAgentInstance) (hw : model_anonymous_trees_simultaneous_feasible.admits alg w) :
    ((Nat.clog 2 (parts_anonymous_trees_simultaneous.usedMemory
        axes_anonymous_trees_simultaneous w (algProgram alg)).card : ℕ) : ℕ∞) ≤
      classBits alg w :=
  control_le_classBitsOf _ _ w hw

end

end MobilityMatters.Assemble.GraphAgents.RendezvousMemory
