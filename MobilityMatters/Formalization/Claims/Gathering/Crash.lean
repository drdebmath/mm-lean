module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash` of the family `gathering`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Gathering.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering
-- The survey's problem `gathering`: Gathering
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section crash
-- Variant "Crash faults, SSYNC".

/-- The variant's assumptions, as the survey records them: body = point, faults = crash, multiplicity = weak, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited. -/
def assumptions_crash : Assumptions :=
  [("body", "point"), ("faults", "crash"), ("multiplicity", "weak"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("visibility", "unlimited")]

-- **Survey result [Agmon2006Fault]** (role "introductory"), on the variant "Crash faults, SSYNC", under the assumptions body = point, faults = crash, multiplicity = weak, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: one crash; common chirality; $n \\ge 3$; a Look returns a multiset (multiplicities are seen); initial configuration with at most one point with a multiplicity.  Theorem 3.8, SSYNC, non-rigid moves of at least a fixed distance $S$; checked against the full text.
-- Not stated (hub task 255, ruling of 22 Nov 2026): the variant's model is not the source's.
-- [Agmon2006Fault] Theorem 3.8 (PDF p.15): "Algorithm Gathercrash solves the gathering problem in
-- an (N, 1)-crash system under the SSYNC model for any N >= 3": one crash, while the model admits
-- k-1 (`crashAllButOne`), and from a legal start only (Sec. 3.3, PDF p.11: "A legal configuration
-- ... has at most one multiplicity point"; proof of Thm 3.8: "Since the initial configuration
-- is legal"), while the row covers every start, on which Theorem 1 of [Pattanayak2019Crash]
-- refutes it.  Restricted to the legal starts the row would be
-- obligation_Pattanayak2019Crash_crash_3 (f <= n-1 on the legal starts), which subsumes its f = 1
-- case.  The survey's "common chirality" is not the source's (Sec. 3.3, PDF p.14-15: "the
-- absence of common orientation"); the model's `frames = none` reads the source.

-- **Survey result [Bouzid2013Crash]** (role "other"), on the variant "Crash faults, SSYNC", under the assumptions body = point, faults = crash, multiplicity = weak, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: strong multiplicity detection; chirality; any $f < n$; initial configuration not bivalent.  Wait-free; every initial configuration except the bivalent one (two points holding $n/2$ robots each), from which gathering is impossible.
-- Not stated (hub task 255, ruling of 22 Nov 2026): the variant's model has neither strong
-- multiplicity detection nor chirality.  [Bouzid2013Crash] abstract (PDF p.1): "assuming strong
-- multiplicity detection and chirality ... starting from any configuration (except the bivalent
-- configuration"; model (PDF p.4): "a robot can determine exactly how many robots are located
-- at the same point"; the bivalent class B (PDF p.10).  With weak detection the non-legal
-- non-bivalent starts cannot be gathered ([Pattanayak2019Crash] Theorem 1, stated as
-- obligation_lb_Pattanayak2019Crash_crash_0), so the row is false in this model.  It belongs to a
-- variant with strong multiplicity detection (survey-batch work).

-- **Survey result [Bramas2015WaitFree]** (role "other"), on the variant "Crash faults, SSYNC", under the assumptions body = point, faults = crash, multiplicity = weak, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: strong multiplicity detection; no chirality; $f \\le n-1$; initial configuration not bivalent.  Wait-free without chirality, in SSYNC with non-rigid moves (minimum distance $\\delta$), from every configuration that is not bivalent. Checked against the full text.
-- Not stated (hub task 255, ruling of 22 Nov 2026): the variant's model has no strong
-- multiplicity detection.  [Bramas2015WaitFree] Theorem 1 (LNCS p.326, PDF p.14): "Algorithm 1
-- achieves gathering of all correct robots starting from any non-bivalent initial configuration,
-- even if 0 <= f < n robots crashes.  The algorithm assumes strong multiplicity detection".  With
-- weak detection the non-legal non-bivalent starts cannot be gathered ([Pattanayak2019Crash]
-- Theorem 1, obligation_lb_Pattanayak2019Crash_crash_0), so the row is false in this model.  It
-- belongs to a variant with strong multiplicity detection (survey-batch work).

/-- **Survey result [Pattanayak2019Crash]** (role "best"), on the variant "Crash faults, SSYNC", under the assumptions body = point, faults = crash, multiplicity = weak, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $f \\le n-1$; initial configurations with at most one multiplicity, which Theorem 1 shows necessary with weak detection.  Wait-free (Theorem 2), weak multiplicity detection, no agreement on coordinates. The ASYNC algorithm of the same paper is in the setting with a restricted start. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the legal starts, `fun w => FaultContracts.legalCrashStart w.1.2.start`: at most one start point holding at least two robots ([Pattanayak2019Crash] Sec. 2 p. 2: "A configuration is a legal configuration if it has at most one multiplicity point"; Problem 1 p. 3: "in a legal initial configuration"; Theorem 2 p. 5: "For a legal initial configuration, Algorithm 3 gathers the non-faulty robots in finite time for n ≥ 3"); the complement of the non-legal class of `obligation_lb_Pattanayak2019Crash_crash_0`.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Pattanayak2019Crash_crash_3 (M : Model) (hassumptions : M.assumptions = assumptions_crash) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Pattanayak2019Crash]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable multiplicities.   -/
-- The precondition: from a configuration with more than one multiplicity, no wait-free deterministic algorithm gathers with weak multiplicity detection (Theorem 1).
-- The precondition: the paper shows its model is minimal: relaxing the capabilities further makes gathering impossible.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the non-legal starts, `CrashMultiplicityImpossible.nonLegalStart`: at least two start points holding at least two robots each ([Pattanayak2019Crash] Sec. 2 p. 2: "A configuration is a legal configuration if it has at most one multiplicity point"; Theorem 1 p. 3: "For a non-legal configuration, it is impossible to design a wait-free deterministic algorithm which gathers all the robots"; the proof holds for every deterministic algorithm, so the wait-free restriction is not needed).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Pattanayak2019Crash_crash_0 (M : Model) (hassumptions : M.assumptions = assumptions_crash) (instances : M.World → Prop) : Prop :=
  QuestionOnT M instances Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Survey optimality**: the measure `colours` of the variant "Crash faults, SSYNC" is tight.  No colours. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the legal starts, `fun w => FaultContracts.legalCrashStart w.1.2.start`, as for `obligation_Pattanayak2019Crash_crash_3` (the survey's best result of the variant); at 0 colours the lower half of `ColourComplexityIsT` is vacuous, so the restricted row is the claim with at most 0 colours on the class.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_optimal_colours_crash (M : Model) (hassumptions : M.assumptions = assumptions_crash) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.atMost (fun _ => 0)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Crash faults, SSYNC" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: \"The maximum number of faults under which a solution is still feasible, for gathering and other tasks, has yet to be established\" [Agmon2006Fault], in particular in ASYNC.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end crash

end gathering

end Claims
