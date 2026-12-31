module

public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `tokens` of the family `black-hole-search`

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

section tokens
-- Variant "Tokens, no map".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = none, marking = tokens. -/
def assumptions_tokens : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("marking", "tokens")]

/-- **Survey result [Dobrev2013Tokens]** (role "introductory"), on the variant "Tokens, no map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, marking = tokens: \\Delta+1 agents, memory -, time -.  Conditions the survey records for this result: enhanced tokens.  First token-based exploration of an unknown dangerous graph; polynomial cost. -/
-- The agent bound is in the maximum degree `Δ`, so the claim is stated **per
-- degree class** (`degree_class` of `scripts/formalize.py`): for every `d`, an
-- algorithm of at most `(d + 1)` agents meets the goal in every admitted instance
-- of maximum degree at most `d`.
-- The class is asked for only when it has an instance, and the algorithm must
-- admit an instance of it (the inhabitation guard of `Framework.Claim`).
-- Read on every instance, `agents ≤ Δ(w) + c` would cap the team at the least
-- degree of the family plus `c`, which is not the survey's claim
-- (`Survey/BlackHoleSearch/GeneratedShape.lean`).
def obligation_Dobrev2013Tokens_tokens_0 (M : Model) (hassumptions : M.assumptions = assumptions_tokens) : Prop :=
  ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → ∃ alg : M.Algo, M.agents alg ≤ (d + 1) ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w

/-- **Survey result [Balamohan2016Tokens]** (role "best"), on the variant "Tokens, no map", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, marking = tokens: \\Delta+2 agents, memory -, time O(mn).  Conditions the survey records for this result: 3 tokens; the number of agents is known (5 tokens otherwise). -/
-- The agent bound is in the maximum degree `Δ`, so the claim is stated **per
-- degree class** (`degree_class` of `scripts/formalize.py`): for every `d`, an
-- algorithm of at most `(d + 2)` agents meets the goal in every admitted instance
-- of maximum degree at most `d`, with one time constant `C` for every class.
-- The class is asked for only when it has an instance, and the algorithm must
-- admit an instance of it (the inhabitation guard of `Framework.Claim`).
-- Read on every instance, `agents ≤ Δ(w) + c` would cap the team at the least
-- degree of the family plus `c`, which is not the survey's claim
-- (`Survey/BlackHoleSearch/GeneratedShape.lean`).
def obligation_Balamohan2016Tokens_tokens_1 (M : Model) (hassumptions : M.assumptions = assumptions_tokens) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → ∃ alg : M.Algo, M.agents alg ≤ (d + 2) ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w ∧ M.timeBounded alg w ∧ M.time alg w ≤ C * (M.edges w * M.size w) + C

/-- **Survey lower bound [Balamohan2016Tokens]** on the measure `agents`: at least \\Delta+2.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: $O(1)$ tokens.
-- The precondition: $\\Delta+1$ agents are not enough; 2 tokens never suffice.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, M.agents alg < ((M.degree w + 2)) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: Theorem 1 of [Balamohan2016Tokens] lets the adversary choose one of three graphs, for every large enough `Δ` ("for large enough Δ the adversary can force also these last two agents to enter the black hole"); per graph the reading is false, since a protocol written for one graph locates the black hole with two agents.
-- The survey's record: bound "\\Delta+2"; preconditions "$O(1)$ tokens"; "$\\Delta+1$ agents are not enough; 2 tokens never suffice".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Balamohan2016Tokens_tokens_0 (M : Model) (hassumptions : M.assumptions = assumptions_tokens) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → QuestionOn M (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d + 1)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Balamohan2016Tokens]** on the measure `time`: at least \\Omega(n^2/\\Delta).  Bottleneck: asynchrony.   -/
-- The precondition: teams of $(2-\\varepsilon)\\Delta$ agents.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`), **per degree class**:
-- the obligation is stated for every degree class `d ≥ d₀` over `M.onPrograms (fun alg => q * M.agents alg ≤ p * d)`,
-- the programs being asked to solve only the admitted instances of maximum
-- degree at most `d`, which are also the hard instances.  The class: per degree class (11 Nov 2026): teams of at most `(p/q) d` agents, `p < 2q` (`(2 − ε) Δ`, [Balamohan2016Tokens] Theorem 3), on the class `d ≥ d₀`; no token solver of fewer than `2Δ` agents is formalised, so no binding yet.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Balamohan2016Tokens_tokens_1 (M : Model) (hassumptions : M.assumptions = assumptions_tokens) : Prop :=
  ∃ p q : ℕ, p < 2 * q ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → NeedsOmegaTimeT (M.onPrograms (fun alg => q * M.agents alg ≤ p * d)) (fun w => ((M.size w ^ 2) / d)) (fun w => M.degree w ≤ d)

-- **Survey optimality**: the measure `agents` of the variant "Tokens, no map" is tight.  $\\Delta+2$ with $O(1)$ tokens.
-- Not stated (withdrawn by hub task 86, review of 15 Nov 2026).  Lower half
-- [Balamohan2016Tokens] Thm 1 (p.5) holds only for a constant token load t = O(1) (sect. 1.2,
-- p.170: "if t = O(1), then Delta+1 agents are not sufficient").  [Dobrev2013Tokens] solves
-- the variant with Delta+1 agents and O(Delta^2) tokens (obligation_Dobrev2013Tokens_tokens_0).
-- The model has no token-load measure on M.Algo, so a per-degree-class lower half without a
-- token budget contradicts that row.  Needs the token model (tasks 16-18, 25).

-- **Survey optimality**: the measure `time` of the variant "Tokens, no map" is gap.  $O(mn)$ versus $\\Omega(n^2/\\Delta)$; move-optimal in sparse graphs.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end tokens

end black_hole_search

end Claims
