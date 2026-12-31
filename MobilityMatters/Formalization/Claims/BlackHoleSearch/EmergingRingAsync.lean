module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `emerging_ring_async` of the family `black-hole-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search
-- The survey's problem `black-hole-search`: Black hole search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section emerging_ring_async
-- Variant "Eventually emerging black hole, asynchronous agents, oriented ring".
-- NO MODEL: `scripts/generate_models.py` refuses an `eventual` appearance with `async`
-- timing ("the assembler has no asynchronous semantics for an `eventual` black hole"), so
-- no `Models/EmergingRingAsync.lean` is written.  The rows below are stated over an
-- arbitrary `M` and no instance inhabits one of them (STATED ONLY, no model).
-- A faithful model needs the face-to-face view of the co-located agents, the appearance
-- after one asynchronous round, the implicit-termination goal ([Bonnet2026Searching]
-- Theorem 6, p. 18:13, proves explicit termination impossible), the cost in asynchronous
-- rounds, and a team that grows with the ring (E9 of hub task 172).

/-- The variant's assumptions, as the survey records them: appearance = eventual, direction = undirected, dynamics = static, faults = none, knowledge = sod, timing = async, topology = ring. -/
def assumptions_emerging_ring_async : Assumptions :=
  [("appearance", "eventual"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("knowledge", "sod"), ("timing", "async"), ("topology", "ring")]

/-- **Survey result [Bonnet2026Searching]** (role "best"), on the variant "Eventually emerging black hole, asynchronous agents, oriented ring", under the assumptions appearance = eventual, direction = undirected, dynamics = static, faults = none, knowledge = sod, timing = async, topology = ring: n agents, memory -, time O(n).  Conditions the survey records for this result: implicit termination; time in epochs, not moves.  Introductory and current best without pebbles (Algorithm A5, Theorem 7): agent $i$ tours the ring back and forth avoiding node $u_i$ and always suspects $u_i$; once the black hole appears, every agent except the one assigned to it is eventually destroyed. At most $2n$ epochs, without communication. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
-- The source's team **grows with the instance**: Algorithm A5 of [Bonnet2026Searching] uses `n` agents, one assigned to each node (Theorem 7, p. 18:14, footnote 3), while an algorithm's team in the engine is one number (`teamOf`, `Assemble/BlackHole.lean:329`; E9 of hub task 172).  The row is
-- therefore stated **per size class** (hub task 172, 18 Nov 2026; the form of the
-- `tokens` rows, `Claims/BlackHoleSearch/Tokens.lean:52`): for every `n` with an
-- instance there is an algorithm of at most `n` agents that meets the goal in every
-- admitted instance of size `n`, with one time constant `C` for every size.  The
-- class is asked for only when it has an instance, and the algorithm must admit an
-- instance of it (the inhabitation guard of `Framework.Claim`).
def obligation_Bonnet2026Searching_emerging_ring_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_ring_async) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, (∃ w : M.World, M.size w = n) → ∃ alg : M.Algo, M.agents alg ≤ n ∧ (∃ w : M.World, M.admits alg w ∧ M.size w = n) ∧ ∀ w : M.World, M.admits alg w → M.size w = n → M.Solves alg w ∧ M.timeBounded alg w ∧ M.time alg w ≤ C * n + C

/-- **Survey lower bound [Bonnet2026Searching]** on the measure `agents`: at least 3.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: synchronous bound (Theorem 1), which holds with implicit termination and therefore for asynchronous agents.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.agents alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the synchronous bound of the variant `emerging-ring-sync`, read uniformly for the same reason: Theorem 1 of [Bonnet2026Searching] is an adversary's choice of the appearance on a large enough ring.
-- The survey's record: bound "3"; preconditions "synchronous bound (Theorem 1), which holds with implicit termination and therefore for asynchronous agents".
-- Attribution: derived from Theorem 1 (hub task 172, ruling of 18 Nov 2026): the asynchronous
-- adversary may run the lockstep schedule, an appearance at the home base being one
-- asynchronous round, and Theorem 1 holds even with a safe home base and implicit termination.
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Bonnet2026Searching_emerging_ring_async_0 (M : Model) (hassumptions : M.assumptions = assumptions_emerging_ring_async) : Prop :=
  QuestionOn M (fun _ => True) (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite Bound.finite

-- **Survey optimality**: the measure `agents` of the variant "Eventually emerging black hole, asynchronous agents, oriented ring" is gap.  $n$ against 3; with two pebbles four agents suffice.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Eventually emerging black hole, asynchronous agents, oriented ring" is unknown.  $2n$ epochs; [Bonnet2026Searching] call $O(n)$ asymptotically optimal without stating a lower bound.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: How many asynchronous agents without pebbles are needed with implicit termination: between 3 and $n$? With two pebbles four suffice [Bonnet2026Searching].
-- Not stated (hub task 172, ruling of 18 Nov 2026): no model.
-- `scripts/generate_models.py` refuses an `eventual` appearance with `async` timing ("the
-- assembler has no asynchronous semantics for an `eventual` black hole"), so the variant
-- has no instance and no proposition over a model can state the question.  The question
-- itself is the survey's reading of Table 1 (p. 18:3), Theorem 1 and Theorem 7/8, not a
-- sentence of [Bonnet2026Searching].

end emerging_ring_async

end black_hole_search

end Claims
