module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `single` of the family `map-construction`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/MapConstruction.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace map_construction
-- The survey's problem `map-construction`: Map construction
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section single
-- Variant "One agent, no marking".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = bound-n. -/
def assumptions_single : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "bound-n")]

/-- **Survey result [Chalopin2010Map]** (role "best"), on the variant "One agent, no marking", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n: - agents, memory O(N^6\\Delta^2\\log N), time O(N^6\\Delta^2\\log N).  Conditions the survey records for this result: upper bounds on $n$ and on $\\Delta$ known.  Introductory and current best (Proposition 6): follow a universal exploration sequence $U(2N^2,\\Delta)$ of length $O(N^6\\Delta^2\\log N)$ from Aleliunas et al., record the signature, and compute the smallest graph with that signature; memory of the same order. The paper writes $n$ and $d$ for the known bounds. Using the routines of Czyzowicz, Kosowski and Pelc [Czyzowicz2012Forget] gives $O(n^{10}\\Delta^5\\log^2 n)$ time with $O(n^9\\Delta^4\\log^2 n)$ memory (as computed in [Chalopin2010Map]). -/
-- The bound(s) memory O(N^6\Delta^2\log N), time O(N^6\Delta^2\log N) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Chalopin2010Map_single_0 (M : Model) (hassumptions : M.assumptions = assumptions_single) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Chalopin2010Map]** (role "other"), on the variant "One agent, no marking", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n: - agents, memory O(N^3\\Delta^2\\log N\\log\\Delta), time O(N^6\\Delta^3\\log N).  Conditions the survey records for this result: upper bounds on $n$ and on $\\Delta$ known.  Proposition 7 (class refinement, as in automaton minimisation): slightly more time for much less memory. -/
-- The bound(s) memory O(N^3\Delta^2\log N\log\Delta), time O(N^6\Delta^3\log N) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Chalopin2010Map_single_1 (M : Model) (hassumptions : M.assumptions = assumptions_single) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

/-- **Survey result [Chalopin2010Map]** (role "other"), on the variant "One agent, no marking", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n: - agents, memory O(n\\Delta\\log n), time O(n^3\\Delta).  Conditions the survey records for this result: the starting node is marked (recognisable); no bound on $n$ needed.  Proposition 9: breadth-first construction that recognises a node by walking its path back to the marked home base; the output is an exact copy of $G$. With a marked start and no knowledge, Proposition 8 also computes a polynomial bound $N\\ge n$ with $\\Theta(\\log n)$ bits, so map construction is possible in polynomial time with optimal memory. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Chalopin2010Map_single_2 (M : Model) (hassumptions : M.assumptions = assumptions_single) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => ((M.size w * M.degree w) * Nat.log2 (M.size w)))) (Bound.bigO (fun w => ((M.size w ^ 3) * M.degree w)))

-- **Survey optimality**: the measure `time` of the variant "One agent, no marking" is unknown.  No lower bound is proved in [Chalopin2010Map].
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end single

end map_construction

end Claims
