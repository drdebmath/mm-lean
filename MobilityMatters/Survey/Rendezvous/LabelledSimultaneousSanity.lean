module

public import MobilityMatters.Survey.Rendezvous.LabelledSanity
public import MobilityMatters.Survey.Rendezvous.RingUpper
public import MobilityMatters.Survey.Rendezvous.TreeUpper
public import MobilityMatters.Survey.Rendezvous.LabelledArbitrary

@[expose] public section

/-!
# Sanity facts of three labelled rendezvous models (hub task 311)

The source-contract audit of hub task 311 (contract approved by the coordinator on 2 Dec 2026)
checks, for each of the models `model_labelled_trees`, `model_labelled_rings_simultaneous` and
`model_labelled_infinite_trees_simultaneous`, that the model is neither empty nor trivial:

* some algorithm solves rendezvous on some admitted instance (`*_some_solves`);
* not every algorithm does (`*_not_all_solve`): the idle algorithm, whose agents never move,
  fails on an admitted instance whose two agents start on different nodes.

Witnesses: `twoPathApart` (the two-node path, labels 1 and 2) for the two tree models; the
4-ring `LabelBits.relabel LabelledRingsTrees.ring4Labelled` (agents on nodes 0 and 2) for the
ring model. The positive facts for the simultaneous variants come from the proved rows
`RingUpper.upper` and `LabelBits.itrees_sim_finite_solvability`;
for `labelled-trees` from the delayed program `DelayRows.dAlgoOf`.
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledSimultaneousSanity

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous
open MobilityMatters.Survey.Rendezvous.LabelledSanity

/-! ## `labelled-trees` (`composeDelay`, finite trees) -/
open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path with labels `1, 2` is well formed for `model_labelled_trees`, for any start
`s`: the path is a finite tree, connected, with distinct positive labels. Used with `s = id`
(`twoPathApart`) to admit the witness instance in `labelled_trees_some_solves` and
`labelled_trees_not_all_solve`. -/
theorem ltrees_ok (s : Fin 2 → Fin 2) :
    parts_labelled_trees.arbitraryInstanceOk axes_labelled_trees (twoPathAt s) := by
  refine ⟨(by decide : 1 ≤ 2), ?_, fun i => Nat.succ_pos _,
    ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, twoPathAt_tree s, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  intro a b hab
  exact Fin.ext (Nat.succ_injective hab)

/-- (a) `model_labelled_trees`: some algorithm meets the goal on some admitted instance. The
delayed program `DelayRows.dAlgoOf axes_labelled_trees` solves `twoPathApart` (agents labelled
`1` and `2` on the two nodes of the two-node path). -/
theorem labelled_trees_some_solves :
    ∃ (a : model_labelled_trees.Algo) (w : model_labelled_trees.World),
      model_labelled_trees.admits a w ∧ model_labelled_trees.Solves a w := by
  refine ⟨DelayRows.dAlgoOf axes_labelled_trees, twoPathApart, ⟨rfl, ltrees_ok _⟩, ?_⟩
  exact DelayRows.d_solves axes_labelled_trees rfl rfl twoPathApart rfl
    (fun _ _ h => Fin.ext (Nat.succ_injective h)) ComposeFacts.twoPath_connected

/-- (b) `model_labelled_trees`: not every algorithm meets the goal on the instances it admits.
The idle algorithm is admitted on `twoPathApart`, and its delay-zero synchronous run
(`univ_delayed`) never brings the two agents, which start on different nodes, to the same node. -/
theorem labelled_trees_not_all_solve :
    ∃ (a : model_labelled_trees.Algo) (w : model_labelled_trees.World),
      model_labelled_trees.admits a w ∧ ¬ model_labelled_trees.Solves a w := by
  refine ⟨⟨idleAlgorithm twoPathApart.team twoPathApart.hteam, fun _ => idleProgram_silent _ _⟩,
    twoPathApart, ⟨rfl, ltrees_ok _⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl (parts_labelled_trees.idleExecution twoPathApart).toRelaxed
    univ_delayed rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact hij (Fin.ext (congrArg Fin.val hpos))

/-! ## (a) for the simultaneous variants, from the proved rows -/
/-- (a) `model_labelled_rings_simultaneous`: some algorithm meets the goal on some admitted
instance. Read off the proved row `RingUpper.upper`: its algorithm, on the admitted instance its
claim provides, solves rendezvous. -/
theorem rings_some_solves :
    ∃ (a : model_labelled_rings_simultaneous.Algo) (w : model_labelled_rings_simultaneous.World),
      model_labelled_rings_simultaneous.admits a w ∧ model_labelled_rings_simultaneous.Solves a w := by
  obtain ⟨alg, C, ⟨w, hw⟩, -, -, -, hs⟩ := RingUpper.upper
  exact ⟨alg, w, hw.1, hs w hw⟩

/-- (a) `model_labelled_infinite_trees_simultaneous`: some algorithm meets the goal on some
admitted instance. Read off `LabelBits.itrees_sim_finite_solvability`: its algorithm, on the
admitted instance its claim provides, solves rendezvous. -/
theorem itrees_sim_some_solves :
    ∃ (a : model_labelled_infinite_trees_simultaneous.Algo)
      (w : model_labelled_infinite_trees_simultaneous.World),
      model_labelled_infinite_trees_simultaneous.admits a w ∧
        model_labelled_infinite_trees_simultaneous.Solves a w := by
  obtain ⟨alg, -, -, -, -, ⟨w, hw⟩, hs⟩ :=
    LabelBits.itrees_sim_finite_solvability
  exact ⟨alg, w, hw, hs w hw⟩

/-! ## (b) for the simultaneous variants: the idle algorithm -/
open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The two-node path with labels `1, 2` is well formed for
`model_labelled_infinite_trees_simultaneous`, for any start `s`: the path is a tree, locally
finite and connected, with distinct positive labels (a finite instance; the engine has only
finite instances). Used with `s = id` (`twoPathApart`) in `itrees_sim_not_all_solve`. -/
theorem itrees_sim_ok (s : Fin 2 → Fin 2) :
    parts_labelled_infinite_trees_simultaneous.arbitraryInstanceOk
      axes_labelled_infinite_trees_simultaneous (twoPathAt s) := by
  refine ⟨(by decide : 1 ≤ 2), ?_, fun i => Nat.succ_pos _,
    ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, twoPathAt_tree s, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.locallyFinite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩
  intro a b hab
  exact Fin.ext (Nat.succ_injective hab)

/-- (b) `model_labelled_infinite_trees_simultaneous`: not every algorithm meets the goal on the
instances it admits. The idle algorithm is admitted on `twoPathApart`, and its synchronous run
(all agents active in every round) never brings the two agents, which start on different nodes,
to the same node. -/
theorem itrees_sim_not_all_solve :
    ∃ (a : model_labelled_infinite_trees_simultaneous.Algo)
      (w : model_labelled_infinite_trees_simultaneous.World),
      model_labelled_infinite_trees_simultaneous.admits a w ∧
        ¬ model_labelled_infinite_trees_simultaneous.Solves a w := by
  refine ⟨⟨idleAlgorithm twoPathApart.team twoPathApart.hteam, fun _ => idleProgram_silent _ _⟩,
    twoPathApart, ⟨rfl, itrees_sim_ok _⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl
    (parts_labelled_infinite_trees_simultaneous.idleExecution twoPathApart).toRelaxed
    (fun _ => rfl) rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl,
      fun _ => rfl,
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact hij (Fin.ext (congrArg Fin.val hpos))

/-- (b) `model_labelled_rings_simultaneous`: not every algorithm meets the goal on the instances
it admits. The idle algorithm is admitted on the 4-ring
`LabelBits.relabel LabelledRingsTrees.ring4Labelled` (the instance condition comes from
`RingUpper.r_admits_ring4`), and in its synchronous run the two agents stay on nodes `0` and `2`. -/
theorem rings_not_all_solve :
    ∃ (a : model_labelled_rings_simultaneous.Algo) (w : model_labelled_rings_simultaneous.World),
      model_labelled_rings_simultaneous.admits a w ∧ ¬ model_labelled_rings_simultaneous.Solves a w := by
  let w0 := LabelBits.relabel LabelledRingsTrees.ring4Labelled
  have hadm := RingUpper.r_admits_ring4
  refine ⟨⟨idleAlgorithm w0.team w0.hteam, fun _ => idleProgram_silent _ _⟩, w0, ⟨rfl, hadm.2⟩, ?_⟩
  intro hs
  obtain ⟨-, -, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  obtain ⟨t, i, j, hij, hpos⟩ := hread rfl
    (parts_labelled_rings_simultaneous.idleExecution w0).toRelaxed
    (fun _ => rfl) rfl
    ⟨Compose.Parts.idleExecution_noFaults _ _, fun _ _ _ => rfl, fun _ => rfl,
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  have hv := congrArg Fin.val hpos
  change 2 * i.val = 2 * j.val at hv
  exact hij (Fin.ext (by omega))

end MobilityMatters.Survey.Rendezvous.LabelledSimultaneousSanity
