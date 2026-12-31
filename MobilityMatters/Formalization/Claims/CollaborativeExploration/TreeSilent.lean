module

public import MobilityMatters.Formalization.CollaborativeBounds

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tree_silent` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section tree_silent
-- Variant "Trees, no communication".

/-- The variant's assumptions, as the survey records them: connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree. -/
def assumptions_tree_silent : Assumptions :=
  [("connectivity", "free"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("timing", "sync"), ("topology", "tree")]

/-- **Survey result [Fraigniaud2006Collective]** (role "best"), on the variant "Trees, no communication", under the assumptions connectivity = free, direction = undirected, dynamics = static, node-ids = labelled, timing = sync, topology = tree: - agents, memory -, time O(k)\\cdot\\text{optimal}.  The baseline that the lower bound matches: one agent explores the whole tree by depth-first search, in $2(n-1)$ moves, while the others wait; this is within a factor $O(k)$ of the optimum $\\Theta(n/k+D)$ [Fraigniaud2006Collective]. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
def obligation_Fraigniaud2006Collective_tree_silent_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_silent) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) : Prop :=
  CompetitiveUpper M measures

/-- **Survey lower bound [Fraigniaud2006Collective]** on the measure `time`: at least \\Omega(k)\\cdot\\text{optimal}.  Bottleneck: no information sharing.   -/
-- The precondition: each agent knows only what it explored itself.
-- The precondition: some trees.
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: `TreeSilentPrecondition.countBlindClass` (`CountBlind`: the program reads neither the co-located memories nor their number); non-vacuous by row 7's solver (`TreeSilentPrecondition.countBlindClass_met`).
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Fraigniaud2006Collective_tree_silent_0 (M : Model) (hassumptions : M.assumptions = assumptions_tree_silent) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) (programs : M.Algo → Prop) : Prop :=
  CompetitiveLower (M.onPrograms programs) (measures.onPrograms programs)

-- **Survey optimality**: the measure `memory` of the variant "Trees, no communication" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Survey optimality**: the measure `time` of the variant "Trees, no communication" is tight.  Tight: a single depth-first search is $O(k)$-competitive, and without communication no algorithm is better by more than a constant [Fraigniaud2006Collective]. -/
-- Family-specific source bound; measures are supplied by the graph-agent assembler.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the lower half of the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: `TreeSilentPrecondition.countBlindClass`, as for the lower bound of the variant.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_optimal_time_tree_silent (M : Model) (hassumptions : M.assumptions = assumptions_tree_silent) (measures : MobilityMatters.Formalization.CollaborativeBounds.Measures M) (programs : M.Algo → Prop) : Prop :=
  CompetitiveUpper M measures ∧ CompetitiveLower (M.onPrograms programs) (measures.onPrograms programs)

end tree_silent

end collaborative_exploration

end Claims
