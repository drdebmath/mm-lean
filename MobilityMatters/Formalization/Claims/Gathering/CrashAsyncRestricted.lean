module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `crash_async_restricted` of the family `gathering`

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

section crash_async_restricted
-- Variant "Crash faults, ASYNC, restricted start".

/-- The variant's assumptions, as the survey records them: body = point, faults = crash, multiplicity = weak, opacity = transparent, start = restricted, team = three-plus, visibility = unlimited. -/
def assumptions_crash_async_restricted : Assumptions :=
  [("body", "point"), ("faults", "crash"), ("multiplicity", "weak"), ("opacity", "transparent"), ("start", "restricted"), ("team", "three-plus"), ("visibility", "unlimited")]

-- **Survey result [Pattanayak2019Crash]** (role "best"), on the variant "Crash faults, ASYNC, restricted start", under the assumptions body = point, faults = crash, multiplicity = weak, opacity = transparent, start = restricted, team = three-plus, visibility = unlimited: - agents, 0 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: ASYNC with instantaneous computation (Look and Compute happen at one instant); $f \\le \\lfloor n/2\\rfloor - 2$ crashes and $n \\ge 7$; initial configurations with at most one multiplicity, excluding the symmetric families $C(0)$, $C(1/k)$, $C(1/2)$ and $C(1/2+1/k)$ of the paper (Table 1).  Introductory and current best (Theorem 3), without agreement on coordinates. Cicerone, Di Stefano and Navarra state that the discussion after this theorem does not consider configurations with more than one axis of symmetry, and that it lets configurations with a robot at the centre of the smallest enclosing circle elect a leader only when $n$ is even [Cicerone2020Methodology] (arXiv version).
-- Not stated (hub task 255, ruling of 22 Nov 2026): the variant has no generated model, and the
-- plane engine cannot state the source's setting.  [Pattanayak2019Crash] Problem 2 (PDF p.6): "in
-- legal initial configuration ... in ASYNCIC model ... (n, floor(n/2) - 2) crash fault system for
-- n >= 7"; Theorem 3 (PDF p.8): "Algorithm 5 gathers all non-faulty robots in finite time for
-- n >= 7"; Sec. 6 (PDF p.7) excludes the symmetric C(0), C(1/k), C(1/2), C(1/2 + 1/k).  Missing:
-- (i) the ASYNC_IC scheduler (Look and Compute at one instant; `PlaneScheduler` has async, ssync,
-- sequential, fsync); (ii) the budget floor(k/2) - 2 (the crash budget is fixed or k - 1);
-- (iii) teams n >= 7 (the variant records three-plus); (iv) the start class (legal starts minus
-- the four symmetric families).  [Cicerone2020Methodology] disputes the proof (several symmetry
-- axes; a centre robot for even n only).  Engine follow-up: an ASYNC_IC scheduler and a budget
-- function.

-- **Survey optimality**: the measure `colours` of the variant "Crash faults, ASYNC, restricted start" is tight.  No colours.
-- Not stated (hub task 255, ruling of 22 Nov 2026): the variant has no generated model, for the
-- reasons of its result row ([Pattanayak2019Crash] Theorem 3, PDF p.8: ASYNC_IC, at most
-- floor(n/2) - 2 crashes, n >= 7, legal starts without the symmetric families C(0), C(1/k),
-- C(1/2), C(1/2 + 1/k)).  Oblivious robots use no colours; 0 colours is trivially optimal once
-- the result row is stated.

-- **Survey optimality**: the measure `time` of the variant "Crash faults, ASYNC, restricted start" is unknown.  Time not analysed.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gather despite crashes in ASYNC from every solvable initial configuration, symmetric ones included, with weak multiplicity detection.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end crash_async_restricted

end gathering

end Claims
