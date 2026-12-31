module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `fsta_ssync` of the family `gathering`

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

section fsta_ssync
-- Variant "Gathering, internal light (FSTA), SSYNC, non-rigid".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, frames = chirality, memory = fsta, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited. -/
def assumptions_fsta_ssync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("frames", "chirality"), ("memory", "fsta"), ("opacity", "transparent"), ("scheduler", "ssync"), ("team", "three-plus"), ("visibility", "unlimited")]

/-- **Survey result [Terai2023Gathering]** (role "introductory"), on the variant "Gathering, internal light (FSTA), SSYNC, non-rigid", under the assumptions body = point, faults = none, frames = chirality, memory = fsta, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $\\delta$ known and common; restricted initial configurations.  Theorem 8, from starts in which robots are at most $2\\delta$ apart. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the D-distant starts, one class per `D`, index `{D : ℝ // 0 < D ∧ D ≤ 2}` (δ = 1, unit known): `fun D w => ∀ i j, w.1.2.start i ≠ w.1.2.start j → D.1 ≤ dist (w.1.2.start i) (w.1.2.start j)` ([Terai2023Gathering] p.23: "if ri and rj do not occupy the same location, dis(pi, pj) ≥ D ... This condition is said to be D-distant"; Theorem 8 p.33: "Let D ≤ 2δ. Gathering is solvable in internal-light, non-rigid with δ, and SSYNC, if robots have 2 lights, set-view and agreement of chirality, and the initial configuration is D-distant"; Algorithm 4 input "D-distant configuration (D ≤ 2δ)"; all robots start with the preset light).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The class is a **family** `instances i`, one per `D` (`indexed`, hub task 258): for every
-- `0 < D ≤ 2δ` some algorithm (which may use `D`) gathers from every D-distant start.  With
-- `D = 0` every start would be admitted and the row would contradict the lower bound of the
-- variant (Otaka Thm 1), so `0 < D` is part of the index.
def obligation_Terai2023Gathering_fsta_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fsta_ssync) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, ClaimTOn M (instances i) Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey result [Otaka2026TwoState]** (role "best"), on the variant "Gathering, internal light (FSTA), SSYNC, non-rigid", under the assumptions body = point, faults = none, frames = chirality, memory = fsta, opacity = transparent, scheduler = ssync, team = three-plus, visibility = unlimited: - agents, 2 colours, memory -, time \\text{finite}.  Conditions the survey records for this result: $\\delta$ known and common; some two-point starts excluded.  Theorem 3: far fewer excluded starts; the remaining exclusions cannot all be removed (Theorem 2(3)). -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the starts that are not one of the two prohibited configurations, one class per agreed `(d, ε)`, index `{p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧ 4 * p.1 < 1}` (d = p.1, ε = p.2, δ = 1, unit known): `fun p w => ¬ (∃ a b, a ≠ b ∧ Set.range w.1.2.start = {a, b} ∧ p.1.1 - 2 * p.1.2 ≤ dist a b ∧ dist a b < p.1.1) ∧ ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range w.1.2.start = {a, b, c} ∧ 2 * p.1.1 - p.1.2 ≤ dist a c ∧ dist a c < 2 * p.1.1 ∧ dist a b = dist b c)` ([Otaka2026TwoState] Theorem 3 p.14: "Let d < 4δ and ϵ < d be agreed upon by the robots. Gathering is solvable in FSTA, Non-Rigid(+δ=), and Ssynch if robots have 2 colors, set view and agreement on chirality, and the following initial configuration excepted. 1. 2-point configuration C = {a, b} such that d − 2ϵ ≤ |ab| < d 2. 3-point configuration C = {a, b, c} such that 2d − ϵ ≤ |ac| < 2d and |ab| = |bc|"; Algorithm 1 p.10: "all robots have color A").
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The class is a **family** `instances i`, one per agreed `(d, ε)` (`indexed`, hub task 258):
-- for every agreed `0 < ε < d` with `4d < δ` some algorithm (which may use `d`, `ε`) gathers from every
-- start that is not one of the two excluded whole configurations (Theorem 3 p.14; a start
-- that merely contains such a pair is admitted).  `0 < ε` reads the source's tolerance;
-- Theorem 2(3) p.8: the exclusions cannot all be removed.
-- Declared deviation: the source prints `d < 4δ` (p.14, §4 p.9), read here as a typo for
-- `4d < δ` (user decision, 14 Dec 2026, hub task 1697): its proof moves robots outward "by
-- 4d < δ" (p.10) and treats every movement of Algorithm 4 as rigid (p.13), which fails under
-- `d < 4δ`: with d = 3, ε = 1/2, δ = 1 and two points at distance 5.8, both robots stop short.
def obligation_Otaka2026TwoState_fsta_ssync_1 (M : Model) (hassumptions : M.assumptions = assumptions_fsta_ssync) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, ClaimTOn M (instances i) Bound.finite (Bound.atMost (fun _ => 2)) (Bound.finite) (Bound.finite)

/-- **Survey lower bound [Otaka2026TwoState]** on the measure `colours`: at least 3.  Bottleneck: memory.   -/
-- The precondition: Theorem 1: 2 colours are impossible without restrictions on the start.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `Needs M (fun alg _ => M.colours alg) 3` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: the per-instance reading is false: robots that start at one point are gathered at once; the survey's bound is that no algorithm with fewer colours gathers from every start of the variant ("without restrictions on the start").
-- The survey's record: bound "3"; preconditions "Theorem 1: 2 colours are impossible without restrictions on the start".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Otaka2026TwoState_fsta_ssync_0 (M : Model) (hassumptions : M.assumptions = assumptions_fsta_ssync) : Prop :=
  QuestionOnT M (fun _ => True) Bound.finite (Bound.atMost (fun _ => 2)) Bound.finite Bound.finite

-- **Survey optimality**: the measure `colours` of the variant "Gathering, internal light (FSTA), SSYNC, non-rigid" is unknown.  Unconditional gathering with more colours is open.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Gathering, internal light (FSTA), SSYNC, non-rigid" is unknown.  Time is not analysed; only solvability.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Gathering with internal lights in SSYNC from every start, with more than 2 colours, and in ASYNC [Otaka2026TwoState].
-- The question names a measure, but asks for a bound and not for the
-- existence of an algorithm, so it is recorded as text only.

end fsta_ssync

end gathering

end Claims
