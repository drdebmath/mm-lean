module

public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualPhi2
public import MobilityMatters.Formalization.Claims.ExplorationLuminous.TorusFsyncPerpetualChiralityPhi2
public import MobilityMatters.Theorems.TorusTwoColours
public import MobilityMatters.Theorems.TorusFourObliviousPhi2

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: TorusLibrary

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the torus rows of the variants `torus-fsync-perpetual-phi2` and `torus-fsync-perpetual-chirality-phi2`, in the model of the library (no generated model, no engine).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Formalization

/-! ### §5.2 The torus: four oblivious robots with `φ = 2` -/

/-- **A singleton Boolean-check model**, with the assumptions label for tori, FSYNC,
no chirality and visibility `φ = 2`. Its assigned measures are four robots, one colour,
zero memory and zero time; its goal and solver predicate are both the Boolean-derived
`FourObliviousExplore 9 9`, not a quantified execution-level exploration predicate.

The generic `pteCheck` behind that Boolean intersects successor masks. At a branching
state this can accept an avoiding self-loop if another successor visits the node, so the
Boolean does not by itself establish perpetual exploration against every scheduler.
This does not show that the proposed Q4 algorithm fails on `9 × 9`. The generated model
has a different instance and algorithm space; neither an execution-level correspondence
nor a source-model bridge is established by this singleton model. -/
def torusLibraryModel : Model where
  assumptions := Claims.exploration_luminous.assumptions_torus_fsync_perpetual_phi2
  World := Unit
  Algo := Unit
  goal _ _ := MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore 9 9
  Solves _ _ := MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore 9 9
  team _ := 4
  size _ := 81
  edges _ := 162
  degree _ := 4
  agents _ := 4
  colours _ := 1
  bits _ _ := 0
  time _ _ := 0

/-- **The assumptions of the model `torusLibraryModel`**: the survey's, for the variant
"Tori, FSYNC, perpetual, no chirality, φ = 2". -/
theorem torusLibraryModel_assumptions :
    torusLibraryModel.assumptions =
      Claims.exploration_luminous.assumptions_torus_fsync_perpetual_phi2 := rfl

/-- The `Question` proposition is negated **in the singleton Boolean-check model**.
`explore_9_9` proves the check's Boolean equality, not an execution-level universal
perpetual-exploration theorem: its generic fixed-point checker uses intersection where
adversarial avoidance requires an existential successor. This scoped proposition is not a
refutation of the semantic survey question, whose generated-model row remains `STATED ONLY`.
The checker defect does not itself provide a counterexecution of Q4. -/
theorem open_torus_fsync_perpetual_phi2_exploration_luminous_0_refuted :
    ¬ Claims.exploration_luminous.open_torus_fsync_perpetual_phi2_exploration_luminous_0
      torusLibraryModel rfl := by
  intro h
  have hex : MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore 9 9 := by
    unfold MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore
    rw [MobilityMatters.Theorems.TorusFourObliviousPhi2.explore_9_9]
  refine h ⟨(), ?_, ?_, trivial, trivial, ⟨(), trivial⟩, ?_⟩
  · intro w
    simp [torusLibraryModel]
  · intro w
    simp [torusLibraryModel]
  · intro w _
    exact hex

/-- The Darwich-shaped claim holds **only in `torusLibraryModel`**, whose goal is the
`9 × 9` Boolean check rather than semantic perpetual exploration. The check's successor
intersection is not a sound general test for all adversarial executions, and no source or
Q4-to-survey-algorithm bridge is proved here. This wrapper is not a source-result discharge. -/
theorem obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_phi2_1
      torusLibraryModel rfl := by
  have hex : MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore 9 9 := by
    unfold MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore
    rw [MobilityMatters.Theorems.TorusFourObliviousPhi2.explore_9_9]
  refine ⟨(), ?_, ?_, trivial, trivial, ⟨(), trivial⟩, ?_⟩
  · intro w
    simp [torusLibraryModel]
  · intro w
    simp [torusLibraryModel]
  · intro w _
    exact hex

/-- **The model of the library for the variant "Tori, FSYNC, perpetual, chirality, φ = 2"**
(24 Oct 2026): the model `torusLibraryModel`, with the assumptions of the variant.  The
robots of the variant agree on the chirality, so the adversary of the variant is a
restriction of the adversary of the library (no chirality); **the transfer is by inclusion of
the adversary's choices and is not formalised** (the goal of the library is the machine check
`explore_9_9` on one torus). -/
def torusLibraryModelChirality : Model :=
  { torusLibraryModel with
    assumptions := Claims.exploration_luminous.assumptions_torus_fsync_perpetual_chirality_phi2 }

/-- The chirality-labelled Darwich-shaped claim holds only in the singleton
Boolean-check model. Its assumption label is changed, but no execution-level chirality
transfer or source-algorithm correspondence is formalised; the check is not a sound
general test for all adversarial executions. This is not a source-result discharge. -/
theorem obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1
      torusLibraryModelChirality rfl := by
  have hex : MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore 9 9 := by
    unfold MobilityMatters.Theorems.TorusFourObliviousPhi2.FourObliviousExplore
    rw [MobilityMatters.Theorems.TorusFourObliviousPhi2.explore_9_9]
  refine ⟨(), ?_, ?_, trivial, trivial, ⟨(), trivial⟩, ?_⟩
  · intro w
    simp [torusLibraryModelChirality, torusLibraryModel]
  · intro w
    simp [torusLibraryModelChirality, torusLibraryModel]
  · intro w _
    exact hex

/-- **The content of the library for the torus: Statement S.**  Three robots with two
colours do not explore a torus perpetually when the rows are a multiple of three, *provided
that their execution follows the standard travelling pattern*.

This is the "only if" direction of the conjecture of the report
`proof/torus-two-colours.md` -- *two colours suffice to explore a torus perpetually if and
only if `3` does not divide both sides* -- the direction that is formalised, and it is
conditional on the travelling pattern.  The obligation of the survey that it bears on is the
open question of the variant "Tori, FSYNC, perpetual, no chirality, φ = 1"
(`open_torus_fsync_perpetual_exploration_luminous_0`); the generated model does not host it,
since the model asks for an algorithm that explores *every* torus, and the theorem is about
the executions that follow a given pattern. -/
theorem torus_two_colours_statement_S {C R : ℕ} [NeZero C] [NeZero R]
    (hm : 2 ≤ C) (hn : 3 ≤ R) (hR : 3 ∣ R) (T : MobilityMatters.Theorems.TorusTwoColours.RuleTable)
    (σ₀ : MobilityMatters.Theorems.TorusTwoColours.Config C R)
    (x₀ : Fin C) (y₀ : Fin R) (e : MobilityMatters.Theorems.TorusTwoColours.Execution T σ₀)
    (h : ∀ t i, (e.conf t i).pos = MobilityMatters.Theorems.TorusTwoColours.stp3Trace x₀ y₀ t i) :
    ¬ MobilityMatters.Theorems.TorusTwoColours.ExploresPerpetually e :=
  MobilityMatters.Theorems.TorusTwoColours.statementS_of_standard_pattern hm hn hR T σ₀ x₀ y₀ e h

end MobilityMatters.Survey.ExplorationLuminous.Proofs
