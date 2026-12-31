module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `chirality` of the family `pattern-formation`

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

section chirality
-- Variant "ASYNC with common chirality".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited. -/
def assumptions_chirality : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("opacity", "transparent"), ("visibility", "unlimited")]

/-- **Survey result [Cicerone2021Solving]** (role "best"), on the variant "ASYNC with common chirality", under the assumptions body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: global strong multiplicity detection; patterns may contain multiplicities, with $|F| = |R|$; ASYNC, oblivious robots.  Current best, a characterisation (Theorem 6.12): an algorithm forms $F$ from $R$ if and only if $\\rho(R)$ divides $\\rho(F)$; necessity is the FSYNC bound of Suzuki and Yamashita (Theorem 3.3). The algorithm is split into eleven tasks, each with its precondition, and the proof checks the transitions between tasks, following the methodology of [Cicerone2020Methodology]. So ASYNC robots with chirality form exactly the patterns that FSYNC robots form. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Cicerone2021Solving] Thm 6.12 (§VI p.88202) and [Cicerone2020Methodology] Thm 3, `fun w => Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern`: n >= 3 (§IV p.88182) and rho(R) divides rho(F) (hub task 305).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2021Solving_chirality_0 (M : Model) (hassumptions : M.assumptions = assumptions_chirality) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey result [Cicerone2020Methodology]** (role "other"), on the variant "ASYNC with common chirality", under the assumptions body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: global strong multiplicity detection; patterns may contain multiplicities, with $|F| = |R|$; ASYNC, oblivious robots; the local coordinate system of a robot may change between cycles.  Theorem 3 (arXiv version): an algorithm forms $F$ from $R$ if and only if $\\rho(R)$ divides $\\rho(F)$, where the symmetricity $\\rho$ is the largest $m$ such that the configuration splits into regular $m$-gons centred at the centre of its smallest enclosing circle; necessity is Suzuki and Yamashita's FSYNC bound. A new algorithm for the problem of [Fujinaga2015Pattern], whose authors, by personal communication, gave up fixing theirs. The case study of the authors' design methodology; the algorithm appeared in a journal as [Cicerone2021Solving]. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Cicerone2021Solving] Thm 6.12 (§VI p.88202) and [Cicerone2020Methodology] Thm 3, `fun w => Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern`: n >= 3 (§IV p.88182) and rho(R) divides rho(F) (hub task 305).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2020Methodology_chirality_1 (M : Model) (hassumptions : M.assumptions = assumptions_chirality) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey result [Dieudonne2010Leader]** (role "other"), on the variant "ASYNC with common chirality", under the assumptions body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $n \\ge 4$.  The equivalence of pattern formation and leader election with chirality, for $n \\ge 4$. -/
-- The source's team restriction is part of the covered team class.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Dieudonne2010Leader] Thm 2 (§3 p.4), `fun w => Survey.PatternFormation.DieudonneClass w.1.2.start w.1.2.pattern`: n >= 4, a set pattern (Def. 2), and rho(R) = 1, on which leader election with chirality is solvable ([Fujinaga2015Pattern] Thm 2, p.744); read with stronger robots than the source (strong multiplicity, reflections allowed; hub task 305).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Dieudonne2010Leader_chirality_2 (M : Model) (hassumptions : M.assumptions = assumptions_chirality) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances (Bound.atLeast (fun _ => 4)) (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

-- **Survey result [Fujinaga2015Pattern]** (role "disputed"), on the variant "ASYNC with common chirality", under the assumptions body = point, faults = none, frames = chirality, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Patterns formable by oblivious ASYNC robots are exactly those formable by non-oblivious FSYNC robots, except a point of multiplicity 2. Its proof is reported as not correct by [Cicerone2019Asynchronous].
-- Not stated (hub task 305, coordinator ruling of 23 Nov 2026).  [Fujinaga2015Pattern] Thm 3
-- (§1.3 p.744): from a start without multiplicities, F is formable by oblivious ASYNC robots
-- iff F is not a point of multiplicity 2 and rho(I) divides rho(F).  The source's local frames
-- are fixed (§2.1: "the direction of the positive x-axis and the magnitude of the unit
-- distance never change"), weaker than the model's per-cycle frames, and its similarity has
-- no reflection; [Cicerone2019Asynchronous] §1.1 pp.2-3 reports the proof invalid.  The
-- content is subsumed by `obligation_Cicerone2021Solving_chirality_0` (the same class, n >= 3).

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC with common chirality" is tight.  No colours. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the class of [Cicerone2021Solving] Thm 6.12 (§VI p.88202) and [Cicerone2020Methodology] Thm 3, `fun w => Survey.PatternFormation.ChiralityFormable w.1.2.start w.1.2.pattern`: n >= 3 (§IV p.88182) and rho(R) divides rho(F), as for the best result of the variant; at 0 colours the lower half of `ColourComplexityIsT` is vacuous (hub task 305).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_colours_chirality (M : Model) (hassumptions : M.assumptions = assumptions_chirality) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "ASYNC with common chirality" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

end chirality

end pattern_formation

end Claims
