module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `locations` of the family `symmetric-rendezvous-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/SymmetricRendezvousSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace symmetric_rendezvous_search
-- The survey's problem `symmetric-rendezvous-search`: Symmetric rendezvous search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section locations
-- Variant "$n$ locations".

/-- The variant's assumptions, as the survey records them: domain = locations, memory = full. -/
def assumptions_locations : Assumptions :=
  [("domain", "locations"), ("memory", "full")]

/-- **Survey result [Anderson1990Rendezvous]** (role "introductory"), on the variant "$n$ locations", under the assumptions domain = locations, memory = full: - agents, memory -, time 0.8289\\,n + o(n).  The wait-or-tour strategy with the best waiting probability; the coefficient $\\bigl(e^{-1}+\\sqrt{(1-e^{-1})(3-e^{-1})}\\bigr)/2 \\approx 0.82888$ is Anderson and Weber's claim, proved by [Cembrano2026Asymptotics] (Lemma 2). Optimal for $n = 2$ [Anderson1990Rendezvous] and for $n = 3$, where the value is $5/2$ [Weber2012Three]. Not read; as reported. -/
-- Restated by review (hub task 7287, ruling of 26 Dec 2026): one common strategy, for every number of
-- locations `n`, whose expected meeting time is at most `0.8289 n + C`, with one constant `C`; the
-- source's `o(n)` is a constant here.  The coefficient of the strategy is
-- `(e⁻¹ + √((1 - e⁻¹)(3 - e⁻¹))) / 2 = 0.82888…` ([Cembrano2026Asymptotics] Lemma 2, p. 7).  The real
-- measure (`Model.cost`) is the expected meeting time; `M.size w` is `n`.  NOT STATED: the optimality for
-- `n = 2` and `n = 3`.
def obligation_Anderson1990Rendezvous_locations_0 (M : Model) (hassumptions : M.assumptions = assumptions_locations) : Prop :=
  ∃ C : ℝ, RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
      (fun _ => True) (fun w => 0.8289 * M.size w + C)

/-- **Survey result [Du2026Anderson]** (role "best"), on the variant "$n$ locations", under the assumptions domain = locations, memory = full: - agents, memory -, time 0.8285\\,n + o(n).  Current best (Theorem 1.1): $\\limsup_n M_n/n \\le 0.828459808205238$, by a rational strategy with 32 private groups and three waiting locations. A simpler mixture of nine schedules built from tours of half the locations already gives $0.82877$ (Theorem 3.2). A preprint; computer-checked. -/
-- Restated by review (coordinator, 27 Dec 2026): [Du2026Anderson] Theorem 1.1 (p. 3), upper end: one common
-- strategy, for every number of locations `n`, with expected meeting time at most
-- `0.828459808205238 n + C`, with one constant `C`; the source's `o(n)` is a constant here.  The real measure
-- (`Model.cost`) is the expected meeting time; `M.size w` is `n`.  The row asks for some strategy, not for that
-- of the source.  NOT STATED: the lower end of Theorem 1.1.
def obligation_Du2026Anderson_locations_1 (M : Model) (hassumptions : M.assumptions = assumptions_locations) : Prop :=
  ∃ C : ℝ, RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
      (fun _ => True) (fun w => 0.828459808205238 * M.size w + C)

/-- **Survey result [Cembrano2026Asymptotics]** (role "other"), on the variant "$n$ locations", under the assumptions domain = locations, memory = full: - agents, memory -, time < 0.8289\\,n.  Found independently of [Du2026Anderson]: a two-block opening that does not always tour all locations has a smaller coefficient than Anderson and Weber's strategy (Theorem 1); no numerical value is given. A preprint. -/
-- Restated by review (hub task 7287, ruling of 26 Dec 2026): [Cembrano2026Asymptotics] Theorem 1 (p. 3):
-- one common strategy with expected meeting time at most `c n + C` for every `n`, where `c` is smaller
-- than the coefficient of the strategy of Anderson and Weber,
-- `(e⁻¹ + √((1 - e⁻¹)(3 - e⁻¹))) / 2 = 0.82888…` (Lemma 2, p. 7).  The source gives no numerical value.
def obligation_Cembrano2026Asymptotics_locations_2 (M : Model) (hassumptions : M.assumptions = assumptions_locations) : Prop :=
  ∃ c C : ℝ, c < (Real.exp (-1) + Real.sqrt ((1 - Real.exp (-1)) * (3 - Real.exp (-1)))) / 2 ∧
      RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
        (fun _ => True) (fun w => c * M.size w + C)

/-- **Survey result [Cembrano2026Faster]** (role "other"), on the variant "$n$ locations", under the assumptions domain = locations, memory = full: - agents, memory -, time T_{AW} - \\Omega(n^{-8}).  For every finite $n \\ge 4$, a strategy that correlates consecutive tours beats Anderson and Weber's strategy with the same waiting probability $\\theta$, by an exact amount for $n = 4$ and by at least $483(1-\\theta)^6/(n-1)^8$ for $n \\ge 5$ (Theorem 1); $T_{AW}$ is the expected meeting time of Anderson and Weber's strategy. A preprint. -/
-- Restated by review (hub task 7287, ruling of 26 Dec 2026): [Cembrano2026Faster] Theorem 1: for every
-- `n ≥ 4`, one common strategy that is faster than the strategy of Anderson and Weber by at least
-- `c / n^8`, with one constant `c > 0`.  `anderson` is that strategy, with its best waiting probability
-- `θ`; it is free here and pinned at `model_locations` (`ROW_BINDINGS`).  The source's explicit gain,
-- exact for `n = 4` and `483 (1 - θ)^6 / (n - 1)^8` for `n ≥ 5`, is `cembrano2026Faster_theorem1_four` and
-- `cembrano2026Faster_theorem1` (`Survey/SymmetricRendezvousSearch/LocationsFaster.lean`).
def obligation_Cembrano2026Faster_locations_3 (M : Model) (hassumptions : M.assumptions = assumptions_locations) (anderson : M.Algo) : Prop :=
  ∃ c : ℝ, 0 < c ∧ RClaimAt M (Bound.finite) (Bound.finite) (Bound.finite)
      (fun w => 4 ≤ M.size w) (fun w => M.cost anderson w - c / (M.size w : ℝ) ^ 8)

-- **Survey lower bound [Du2026Anderson]** on the measure `time`: at least 0.8115\\,n - o(n).  Bottleneck: common strategy.  
-- The precondition: every common strategy, with unbounded private memory.
-- The precondition: asymptotic: $\\liminf_n M_n/n \\ge 0.811543515639636$ (Theorem 1.1).
-- The precondition: rests on a computer-checked finite certificate (Section 5), not re-run here.
-- The precondition: a preprint.
-- The bound 0.8115\\,n - o(n) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey lower bound [Dani2016Codes]** on the measure `time`: at least 0.6389\\,n - o(n).  Bottleneck: common strategy.  
-- The precondition: every common strategy.
-- The precondition: follows from their bound on the probability of meeting within a fixed number of steps.
-- The bound 0.6389\\,n - o(n) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `time` of the variant "$n$ locations" is gap.  Constant gap: $0.8115\\,n$ against $0.8285\\,n$ for large $n$, both from a preprint with computer-checked certificates. Exact values are known for $n = 2$ and $n = 3$ ($5/2$ [Weber2012Three]); for four locations $3.5200 \\le M_4 < 3.5622$ [Du2026Anderson].
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: The exact asymptotic coefficient, and whether $M_n/n$ converges at all [Du2026Anderson].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: The exact value for four locations [Du2026Anderson].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Does the least expected meeting time increase with $n$? Anderson and Weber conjectured so (as reported by [Cembrano2026Faster]); [Du2026Anderson] prove $M_{kn} - M_n \\ge 1/n - 1/(kn)$ for integers $n, k \\ge 2$ (Theorem 7.1) and leave consecutive sizes open.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end locations

end symmetric_rendezvous_search

end Claims
