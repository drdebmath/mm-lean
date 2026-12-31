module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Survey.PatternSequences.LightsAsyncModel

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `lights_async` of the family `pattern-sequences`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternSequences.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel

namespace pattern_sequences
-- The survey's problem `pattern-sequences`: Pattern sequences
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section lights_async
-- Variant "Luminous robots, ASYNC, non-rigid, chirality".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, visibility = unlimited. -/
def assumptions_lights_async : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "lights"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Das2020Luminous]** (role "best"), on the variant "Luminous robots, ASYNC, non-rigid, chirality", under the assumptions body = point, faults = none, frames = chirality, memory = lights, opacity = transparent, visibility = unlimited: - agents, \\alpha(S)+\\mu(S)+O(1) colours, memory -, time \\text{finite}.  Conditions the survey records for this result: weak chromatic multiplicity detection.  Introductory and current best: a universal protocol for every formable sequence (Theorem 17). The number of colours is \"bounded but not by a constant\". -/
-- The bound(s) colours \alpha(S)+\mu(S)+O(1) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Das2020Luminous_lights_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.finite)

-- **Survey lower bound [Das2020Luminous]** on the measure `colours`: at least \\max\\{\\alpha(S)/\\min_i\\alpha(S_i),\\ \\mu(S)^{1/\\alpha(S)}\\}.  Bottleneck: memory.  
-- The precondition: Theorem 18.
-- The precondition: holds even in FSYNC with rigid moves.
-- The bound \\max\\{\\alpha(S)/\\min_i\\alpha(S_i),\\ \\mu(S)^{1/\\alpha(S)}\\} mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.
-- Not stated (reviewed lower bound, hub task 64): the family has no variant model.
-- [Das2020Luminous] Theorem 18 with eqs (2)-(4), p. 90596: a set of luminous robots
-- starting from Gamma cannot perform a choreography S^inf = <S_0, ..., S_{m-1}>^inf with
-- less than max{alpha(S)/min_i alpha(S_i), mu(S)^(1/alpha(S))} colours, even fully
-- synchronous and rigid.  alpha(V) is the number of symmetricity classes of V (sect. II-B,
-- pp. 90580-81), alpha(S) = max_i alpha(S_i), mu(S) = max_i #{j : S_j = S_i up to direct
-- similarity}: parameters of the instance's *sequence*.  The plane engine's instance carries
-- one pattern (no sequence), the set (contraction) reading of the goal is PENDING in
-- Specs, and pattern-sequences has no assembled variant model, so alpha(S) and mu(S)
-- could only be free fields of the model, which would trivialise the bound.  Needs the
-- follow-up model task (sequence instance, symmetricity, mu, the variant models); its
-- statement is per instance: alpha(S) <= c * min_i alpha(S_i) and mu(S) <= c ^ alpha(S).

/-- **Survey lower bound [Das2020Luminous]** on the measure `time`: at least \\text{impossible}.
Bottleneck: symmetry breaking.  Precondition: Theorem 2 (p. 90581), sequences that violate the
paper's symmetry conditions: from a start `Γ` of `n` robots on distinct points no program performs
`S`, whatever its palette, even in FSYNC with rigid moves, if (1) `size(S_i) > n` for some `i`, or
(2) `q(S_j⁻)` is not a multiple of `q(Γ)` for some `j`, or (3) `S` has central and non-central
patterns, `q(Γ) > 1` and `size(S_i) = n` for some `i`.  Case (3) is read by size, as in the proof
of the source; the printed condition is `α(Γ) = α(S)`, which is NOT STATED here.  For a one-point
pattern case (2) says nothing.  The statement is in the round model FSYNC, rigid, with chirality and
weak multiplicity detection, on sequences whose consecutive patterns are not similar; the transfer
to the asynchronous event engine is not proved. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 6844, contract ruled 24 Dec 2026): a closed proposition over the instances of the
-- hand-written model; it does not read `M`.  The generated question was the negation of
-- row 0.  This file only states it; the proof is `Lights.lb_row1`
-- (`Survey/PatternSequences/Lights/ImpossibilityRow.lean`, hub task 6864).
def obligation_lb_Das2020Luminous_lights_async_1 (M : Model) (hassumptions : M.assumptions = assumptions_lights_async) : Prop :=
  Theorem2

-- **Survey optimality**: the measure `colours` of the variant "Luminous robots, ASYNC, non-rigid, chirality" is gap.  $\\alpha(S)+\\mu(S)+O(1)$ against the Theorem 18 bound; closing it is called an important open question.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Luminous robots, ASYNC, non-rigid, chirality" is unknown.  Only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap between the colours used and the lower bound of Theorem 18 [Das2020Luminous].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Pattern sequences with lights without chirality, with faults, or self-stabilising [Das2020Luminous].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end lights_async

end pattern_sequences

end Claims
