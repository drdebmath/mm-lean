module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_disoriented` of the family `pattern-formation`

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

section async_disoriented
-- Variant "ASYNC, no agreement on coordinates".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, visibility = unlimited. -/
def assumptions_async_disoriented : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("visibility", "unlimited")]

-- **Survey result [Flocchini2008Arbitrary]** (role "introductory"), on the variant "ASYNC, no agreement on coordinates", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Introduces arbitrary pattern formation for asynchronous oblivious robots and shows that without agreement on both axes an arbitrary pattern cannot be formed in general (Theorem 7.1); also that forming arbitrary patterns implies leader election for $n \\ge 3$ (Theorem 2.1).
-- Not stated (hub task 305, coordinator ruling of 23 Nov 2026): no positive result in this
-- variant.  [Flocchini2008Arbitrary] Thm 7.1 (§7 p.440): "Without a total agreement on the
-- coordinate system, a set of autonomous, anonymous, oblivious, mobile robots cannot form an
-- arbitrary given pattern"; Thm 2.1 (p.416): pattern formation for n >= 3 implies leader
-- election.  Its positive results (Thm 4.1, Result 2, pp.421, 433) need total or one-axis
-- agreement (variants compass and one-axis).  The content of the record is the variant's
-- lower bound `obligation_lb_Flocchini2008Arbitrary_async_disoriented_0` (QuestionT).

/-- **Survey result [Cicerone2019Asynchronous]** (role "best"), on the variant "ASYNC, no agreement on coordinates", under the assumptions body = point, faults = none, opacity = transparent, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Characterisation: arbitrary pattern formation is solvable exactly when leader election is, in ASYNC without chirality. The paper also states that earlier proofs ([Fujinaga2015Pattern], [Bramas2016Probabilistic], the arXiv version of [Dieudonne2010Leader]) are not correct. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the leader configurations, `fun w => Survey.PatternFormation.IsLeaderConfig w.1.2.start` ([Cicerone2019Asynchronous] Thm 1, §1.2 p.4: "APF is solvable from R if and only if Leader Election is solvable in R"; Def. 6, §3.1: a robot fixed by every isometry of R) (hub task 305).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2019Asynchronous_async_disoriented_1 (M : Model) (hassumptions : M.assumptions = assumptions_async_disoriented) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Flocchini2008Arbitrary]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry.   -/
-- The precondition: for some initial configurations: symmetric configurations cannot be broken by oblivious deterministic robots.
-- The precondition: Theorem 7.1: from a regular $n$-gon whose local coordinate systems are rotated by $360^\\circ/n$ from one robot to the next, all robots keep the same view.
-- The precondition: holds in every scheduler.
-- [Flocchini2008Arbitrary] Thm 7.1 (§7 p.440): "Without a total agreement on the coordinate
-- system, a set of autonomous, anonymous, oblivious, mobile robots cannot form an arbitrary
-- given pattern".  "For some initial configurations" is the failure of one algorithm on every
-- admitted instance: `QuestionT` (= ¬ClaimT).  The proof's run (a regular n-gon start, frames
-- rotated by 360°/n, an FSYNC schedule, a set pattern that is neither a regular n-gon nor a
-- point) is admitted by the model (ASYNC event runs, `frames = none`); strong multiplicity and
-- the terminating goal do not break it (every configuration of the run is an n-gon or a
-- point).  Hub task 305, coordinator ruling of 23 Nov 2026.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 305).
def obligation_lb_Flocchini2008Arbitrary_async_disoriented_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_disoriented) : Prop :=
  QuestionT M Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "ASYNC, no agreement on coordinates" is tight.  Oblivious robots: no colours. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the leader configurations, `fun w => Survey.PatternFormation.IsLeaderConfig w.1.2.start` ([Cicerone2019Asynchronous] Thm 1, §1.2 p.4: "APF is solvable from R if and only if Leader Election is solvable in R"; Def. 6, §3.1: a robot fixed by every isometry of R), as for the best result of the variant; at 0 colours the lower half of `ColourComplexityIsT` is vacuous (hub task 305).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_colours_async_disoriented (M : Model) (hassumptions : M.assumptions = assumptions_async_disoriented) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "ASYNC, no agreement on coordinates" is unknown.  Time is not analysed in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Bound the number of epochs needed by an arbitrary pattern formation algorithm in ASYNC; no time analysis is recorded.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end async_disoriented

end pattern_formation

end Claims
