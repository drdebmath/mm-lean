module

public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `hypercube` of the family `decontamination`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Decontamination.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace decontamination
-- The survey's problem `decontamination`: Network decontamination
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section hypercube
-- Variant "Hypercubes".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = known, topology = hypercube. -/
def assumptions_hypercube : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "known"), ("topology", "hypercube")]

/-- **Survey result [Flocchini2008Hypercubes]** (role "best"), on the variant "Hypercubes", under the assumptions direction = undirected, dynamics = static, knowledge = known, topology = hypercube: O(n/\\sqrt{\\log n}) agents, memory -, time O(n\\log n).  Introductory and current best (with a coordinator); with visibility, $n/2$ agents in $O(\\log n)$ time. -/
-- The source's O(g) agents read as a team class: every team of at least A·g + A.
def obligation_Flocchini2008Hypercubes_hypercube_0 (M : Model) (hassumptions : M.assumptions = assumptions_hypercube) : Prop :=
  ∃ A : ℕ, ClaimT M (Bound.atLeast (fun w => A * (M.size w / Nat.sqrt (Nat.log2 (M.size w))) + A)) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (M.size w * Nat.log2 (M.size w))))

/-- **Survey lower bound [Flocchini2008Hypercubes]** on the measure `agents`: at least \\Omega(n/\\sqrt{\\log n}).  Bottleneck: pathwidth.   -/
-- The precondition: connected monotone strategies.
-- Audit of 24 Oct (`PER_INSTANCE_OK` of `scripts/formalize.py`): the statement
-- is per instance -- every algorithm within the bound fails in every admitted
-- instance of the class -- and that is the survey's claim here: the bound is the connected monotone search number of the hypercube, a property of each hypercube: every connected monotone strategy for it, even one written for it, needs that many agents ([Flocchini2008Hypercubes]).
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`):
-- the obligation is stated over `M.onPrograms programs`, the programs of the class only.
-- The class: the monotone strategies (every run `Monotone`, `Survey/Decontamination/Goal.lean`; not a class of the model's programs: the engine does not compute the contamination, which the goal `decontaminationRead` quantifies existentially); connectivity is already in the goal (`HypercubeGoal`, `CleanConnected`).
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Flocchini2008Hypercubes_hypercube_0 (M : Model) (hassumptions : M.assumptions = assumptions_hypercube) (programs : M.Algo → Prop) : Prop :=
  NeedsOmegaEach (M.onPrograms programs) (fun alg w => (M.onPrograms programs).teamAt alg w) (fun w => (M.size w / Nat.sqrt (Nat.log2 (M.size w))))

-- **Survey optimality**: the measure `agents` of the variant "Hypercubes" is tight.  $\\Theta(n/\\sqrt{\\log n})$.
-- The survey does not record an exact value for this measure, so no
-- proposition is stated for it; the survey's own words are in the text
-- above.

-- **Survey optimality**: the measure `time` of the variant "Hypercubes" is unknown.  —
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end hypercube

end decontamination

end Claims
