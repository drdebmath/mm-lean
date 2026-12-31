module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited` of the family `pattern-formation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/PatternFormation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace pattern_formation
-- The survey's problem `pattern-formation`: Pattern formation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section limited
-- Variant "Limited visibility".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = oblivious, movement = rigid, opacity = transparent, scheduler = fsync, visibility = limited. -/
def assumptions_limited : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "oblivious"), ("movement", "rigid"), ("opacity", "transparent"), ("scheduler", "fsync"), ("visibility", "limited")]

/-- **Survey result [Hahn2024Large]** (role "best"), on the variant "Limited visibility", under the assumptions body = point, faults = none, frames = chirality, memory = oblivious, movement = rigid, opacity = transparent, scheduler = fsync, visibility = limited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: initial diameter at most 1 (the visibility range).  Introductory and current best for oblivious robots. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Hahn2024Large] Thm 1.1 (arXiv v2 p.2: "A connected pattern P can be formed by |P| oblivious OBLOT robots with limited viewing range in the Fsync model from a near-gathering I if and only if sym(I) | sym(P)"), `fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ Survey.PatternFormation.UnitDiscConnected w.1.2.pattern`: a near-gathering start (diameter at most 1, §2 p.4), ρ(I) | ρ(P) (Def. 2.1), and P connected in the unit-disc graph (§2 p.4); sufficiency half only, the necessity is Thm 2.2 (hub task 306).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Hahn2024Large_limited_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility" is tight.  No colours. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Hahn2024Large] Thm 1.1 (arXiv v2 p.2: "A connected pattern P can be formed by |P| oblivious OBLOT robots with limited viewing range in the Fsync model from a near-gathering I if and only if sym(I) | sym(P)"), `fun w => (∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1) ∧ Survey.PatternFormation.SymmetricityDivides w.1.2.start w.1.2.pattern ∧ Survey.PatternFormation.UnitDiscConnected w.1.2.pattern`: a near-gathering start (diameter at most 1, §2 p.4), ρ(I) | ρ(P) (Def. 2.1), and P connected in the unit-disc graph (§2 p.4); sufficiency half only, the necessity is Thm 2.2, as for the best result of the variant; at 0 colours the lower half of `ColourComplexityIsT` is vacuous (hub task 306).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_colours_limited (M : Model) (hassumptions : M.assumptions = assumptions_limited) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Limited visibility" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Arbitrary pattern formation by oblivious robots with limited visibility from a general (connected) initial configuration [Hahn2024Large].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end limited

end pattern_formation

end Claims
