module

public import MobilityMatters.Formalization.Framework.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `ssync_quiescent` of the family `uniform-deployment-myopic`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/UniformDeploymentMyopic.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace uniform_deployment_myopic
-- The survey's problem `uniform-deployment-myopic`: Uniform deployment of myopic luminous robots
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section ssync_quiescent
-- Variant "Common sense of direction, SSYNC, quiescent".

/-- The variant's assumptions, as the survey records them: chirality = common, direction = undirected, dynamics = static, faults = none, scheduler = ssync, termination = quiescent, topology = ring. -/
def assumptions_ssync_quiescent : Assumptions :=
  [("chirality", "common"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("scheduler", "ssync"), ("termination", "quiescent"), ("topology", "ring")]

/-- **Survey result [Shibata2026Myopic]** (role "best"), on the variant "Common sense of direction, SSYNC, quiescent", under the assumptions chirality = common, direction = undirected, dynamics = static, faults = none, scheduler = ssync, termination = quiescent, topology = ring: - agents, 20 colours, memory -, time -.  Conditions the survey records for this result: robots know $\\varphi$; opaque robots: each sees only its two adjacent robots; $k$ and $n$ unknown; every start with the robots on distinct nodes, all lights showing the same colour.  Introductory and current best (Theorem 4). Three phases: base electing (Lemma 1: at least one base unless the start is evenly spread), interval adjusting, in which each group closes up to gaps of 2 and widens them one edge at a time (Lemma 2), and merging, in which two groups adopt the smaller of their gaps (Lemma 3: all lights end in colour Q with gaps $\\lfloor n/k\\rfloor$ or $\\lceil n/k\\rceil$). Time and moves are not analysed. -/
def obligation_Shibata2026Myopic_ssync_quiescent_0 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_quiescent) : Prop :=
  Claim M (Bound.finite) (Bound.atMost (fun _ => 20)) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Shibata2026Myopic]** on the measure `visibility`: at least \\lfloor n/k\\rfloor.  Bottleneck: locality.  
-- The precondition: Theorem 2: no algorithm exists when $\\varphi < \\lfloor n/k\\rfloor$; the proof is omitted, and the paper says it follows the proof of Elor and Bruckstein for myopic oblivious robots.
-- The precondition: a start that is not evenly spread from which some robot never sees an adjacent robot, whether it moves or stays (the paper's outline).
-- The precondition: proved under FSYNC, so it holds under SSYNC.
-- The precondition: holds even with a common sense of direction and any number of colours.
-- The measure `visibility` is not one of the model's measures, so no proposition
-- is stated for it; the survey's own bound is in the text above.

-- **Survey optimality**: the measure `colours` of the variant "Common sense of direction, SSYNC, quiescent" is unknown.  No lower bound on $c$ is proved for this setting. The paper reports that Elor and Bruckstein showed quiescent uniform deployment impossible for myopic oblivious robots ($c = 1$); that result is not in this atlas and its conditions were not checked. If it covers this setting, the answer lies between 2 and 20 colours.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `visibility` of the variant "Common sense of direction, SSYNC, quiescent" is tight.  $\\varphi = \\lfloor n/k\\rfloor$ is necessary (Theorem 2, even under FSYNC) and sufficient (Theorem 4); the paper calls the algorithm visibility-optimal.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: Can myopic luminous robots reach quiescent uniform deployment under ASYNC, with $\\varphi \\ge \\lfloor n/k\\rfloor$ and a constant number of colours? Posed in [Shibata2026Myopic].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

/-- **Open question of the survey**: How many colours are needed? The algorithm of [Shibata2026Myopic] uses 20; the authors ask how few colours suffice from specific initial configurations. -/
def open_ssync_quiescent_uniform_deployment_myopic_1 (M : Model) (hassumptions : M.assumptions = assumptions_ssync_quiescent) : Prop :=
  ∃ c, ColourComplexityIs M c

-- **Open question of the survey**: How many rounds and moves does quiescent uniform deployment take? [Shibata2026Myopic] does not analyse either.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end ssync_quiescent

end uniform_deployment_myopic

end Claims
