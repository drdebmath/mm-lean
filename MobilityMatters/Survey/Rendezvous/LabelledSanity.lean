module

public import MobilityMatters.Survey.Rendezvous.DelayRowsWalk
public import MobilityMatters.Survey.Rendezvous.Models.Labelled
public import MobilityMatters.Survey.Rendezvous.Models.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.InternalRegular
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# Sanity of the models `model_labelled` and `model_labelled_infinite_trees` (hub task 310, Step 2)

Two sanity facts per model (the audit's Step 1 brief, approved 28 Nov 2026): some algorithm meets
the goal on some admitted instance, and not every algorithm does; and the class `InternalRegular`
of the restated [Bhagat2024Deterministic] rows has an admitted member (the witness of their
`_at_model_inhabited` declarations once the coordinator's step 2b lands).

Witnesses (hub task 1855). Both models admit the two-node path with the agents on
different nodes, labelled `1` and `2` (`twoPathApart`). The two-node path is a tree.

* The delayed rendezvous program from `DelayRowsWalk` solves the instance in each model.
* The delay-zero synchronous idle run never brings the agents to the same node.
* The path is internally regular, since neither node has two neighbours.
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledSanity

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-! ## Helpers: the instances, their admission, the idle algorithm, the delay-0 schedule -/

/-- The two-node path with the agents labelled `1` and `2`, agent `i` on node `s i`. -/
def twoPathAt (s : Fin 2 → Fin 2) : GraphAgentInstance :=
  { ComposeFacts.twoPathInstance with start := s, labels := fun i => i.val + 1 }

/-- Agent `i` on node `i`. -/
def twoPathApart : GraphAgentInstance := twoPathAt fun i => i

/-- The two-node path is a tree. -/
theorem twoPathAt_tree (s : Fin 2 → Fin 2) : (twoPathAt s).H.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ComposeFacts.twoPath_connected, ?_⟩
  simp [twoPathAt, ComposeFacts.twoPathInstance, Nat.card_eq_fintype_card]
  decide

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path with labels `1, 2` is well formed for `model_labelled` (any start). -/
theorem labelled_ok (s : Fin 2 → Fin 2) :
    parts_labelled.arbitraryInstanceOk axes_labelled (twoPathAt s) := by
  refine ⟨(by decide : 1 ≤ 2), ?_, fun i => Nat.succ_pos _,
    ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, ComposeFacts.twoPath_connected, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  intro a b hab
  exact Fin.ext (Nat.succ_injective hab)

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path with labels `1, 2` is well formed for `model_labelled_infinite_trees` (any
start): it is a tree. -/
theorem trees_ok (s : Fin 2 → Fin 2) :
    parts_labelled_infinite_trees.arbitraryInstanceOk axes_labelled_infinite_trees (twoPathAt s) := by
  refine ⟨(by decide : 1 ≤ 2), ?_, fun i => Nat.succ_pos _,
    ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, twoPathAt_tree s, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.locallyFinite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  intro a b hab
  exact Fin.ext (Nat.succ_injective hab)

/-- The fully synchronous schedule is a delayed FSYNC schedule (every wake-up round `0`). -/
theorem univ_delayed {A : Type} : MobilityMatters.Assemble.GraphAgentsDelay.IsDelayedFSync (fun _ => (Set.univ : Set A)) :=
  ⟨fun _ => 0, fun _ _ => iff_of_true (Set.mem_univ _) (Nat.zero_le _)⟩

/-- The idle algorithm of a team of two, for `model_labelled_infinite_trees`. -/
def idleT : model_labelled_infinite_trees.Algo :=
  ⟨idleAlgorithm 2 (by decide), fun _ => idleProgram_silent _ _⟩

/-! ## The five facts -/

/-- (a) `model_labelled`: some algorithm meets the goal on some admitted instance. -/
theorem labelled_some_solves :
    ∃ (a : model_labelled.Algo) (w : model_labelled.World),
      model_labelled.admits a w ∧ model_labelled.Solves a w := by
  refine ⟨DelayRows.dAlgoOf axes_labelled, twoPathApart, ⟨rfl, labelled_ok _⟩, ?_⟩
  exact DelayRows.d_solves axes_labelled rfl rfl twoPathApart rfl
    (fun _ _ h => Fin.ext (Nat.succ_injective h)) ComposeFacts.twoPath_connected

/-- (b) `model_labelled`: not every algorithm meets the goal on the instances it admits. -/
theorem labelled_not_all_solve :
    ∃ (a : model_labelled.Algo) (w : model_labelled.World),
      model_labelled.admits a w ∧ ¬ model_labelled.Solves a w := by
  refine ⟨⟨idleAlgorithm twoPathApart.team twoPathApart.hteam, fun _ => idleProgram_silent _ _⟩,
    twoPathApart, ⟨rfl, labelled_ok _⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl (parts_labelled.idleExecution twoPathApart).toRelaxed
    univ_delayed rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact hij (Fin.ext (congrArg Fin.val hpos))

/-- (a) `model_labelled_infinite_trees`: some algorithm meets the goal on some admitted
instance. -/
theorem labelled_infinite_trees_some_solves :
    ∃ (a : model_labelled_infinite_trees.Algo) (w : model_labelled_infinite_trees.World),
      model_labelled_infinite_trees.admits a w ∧ model_labelled_infinite_trees.Solves a w := by
  refine ⟨DelayRows.dAlgoOf axes_labelled_infinite_trees, twoPathApart, ⟨rfl, trees_ok _⟩, ?_⟩
  exact DelayRows.d_solves axes_labelled_infinite_trees rfl rfl twoPathApart rfl
    (fun _ _ h => Fin.ext (Nat.succ_injective h)) ComposeFacts.twoPath_connected

/-- (b) `model_labelled_infinite_trees`: not every algorithm meets the goal on the instances it
admits. -/
theorem labelled_infinite_trees_not_all_solve :
    ∃ (a : model_labelled_infinite_trees.Algo) (w : model_labelled_infinite_trees.World),
      model_labelled_infinite_trees.admits a w ∧ ¬ model_labelled_infinite_trees.Solves a w := by
  refine ⟨⟨idleAlgorithm twoPathApart.team twoPathApart.hteam, fun _ => idleProgram_silent _ _⟩,
    twoPathApart, ⟨rfl, trees_ok _⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl
    (parts_labelled_infinite_trees.idleExecution twoPathApart).toRelaxed
    univ_delayed rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact hij (Fin.ext (congrArg Fin.val hpos))

/-- The class `InternalRegular` of the restated [Bhagat2024Deterministic] rows has a member that
`model_labelled_infinite_trees` admits for some program. -/
theorem labelled_infinite_trees_internalRegular_inhabited :
    ∃ (a : model_labelled_infinite_trees.Algo) (w : model_labelled_infinite_trees.World),
      model_labelled_infinite_trees.admits a w ∧ InternalRegular w :=
  ⟨idleT, twoPathApart, ⟨rfl, trees_ok _⟩, le_rfl, 0, by decide⟩

end MobilityMatters.Survey.Rendezvous.LabelledSanity
