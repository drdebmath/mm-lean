module

public import MobilityMatters.Formalization.Framework.Real

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `disk_byzantine_f2f` of the family `evacuation`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Evacuation.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace evacuation
-- The survey's problem `evacuation`: Evacuation
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section disk_byzantine_f2f
-- Variant "Disk, $k$ face-to-face robots, $f$ Byzantine".

/-- The variant's assumptions, as the survey records them: communication = f2f, domain = disk, faults = byzantine, speeds = equal. -/
def assumptions_disk_byzantine_f2f : Assumptions :=
  [("communication", "f2f"), ("domain", "disk"), ("faults", "byzantine"), ("speeds", "equal")]

/-- **Survey result [Leonardos2023Symmetric]** (role "introductory"), on the variant "Disk, $k$ face-to-face robots, $f$ Byzantine", under the assumptions communication = f2f, domain = disk, faults = byzantine, speeds = equal: - agents, memory -, time 3+4\\pi/k+2\\sin(\\pi/k)\\ (f=1).  Theorem 6; $3+6\\pi/k+2\\sin(2\\pi/k)$ for $f=2$ (Theorem 7). -/
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): .
-- The team `k` is the algorithm's prescribed team, quantified before the algorithm
-- over the source's range (2 ≤ k), as in the reviewed rows of
-- `SECTOR_TEAM_UPPER_TABLE`.
-- On every admitted instance of the domain, the algorithm meets the goal and its
-- real measure is at most the bound; outside the domain the survey's bound is
-- `+∞` or not stated, and nothing is asked.
def obligation_Leonardos2023Symmetric_disk_byzantine_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_byzantine_f2f) : Prop :=
  ∀ k : ℕ, 2 ≤ k → RClaimAt M (Bound.exact k) (Bound.finite) (Bound.finite) (fun _ => True) (fun w => (3 : ℝ) + (((4 : ℝ) * Real.pi) / (k : ℝ)) + ((2 : ℝ) * Real.sin ((Real.pi / (k : ℝ)))))

-- **Survey result [Behrouz2025Byzantine]** (role "best"), on the variant "Disk, $k$ face-to-face robots, $f$ Byzantine", under the assumptions communication = f2f, domain = disk, faults = byzantine, speeds = equal: - agents, memory -, time 3+2\\pi(f+1)/k+\\max_{2\\le j\\le k} 2(j-1)\\sin\\bigl(\\tfrac{f-j+2}{j-1}\\cdot\\tfrac{\\pi}{k}\\bigr).  Theorem 2, for every $f$ (their $k$ is $j$ here, the number of conflicting reports); equals the bounds of [Leonardos2023Symmetric] for $f = 1, 2$. Against the trivial algorithm (every robot walks the whole boundary, time $1+2\\pi$): the trivial one is better when $f \\ge 0.3842\\,k$ (Lemma 6), Theorem 2 is better when $f \\le \\beta k$ with $\\beta < (\\pi-1)/(2\\pi) \\approx 0.34$ and $k$ large enough (Lemma 7).
-- Not stated (reviewed result, hub task 219, coordinator ruling of 19 Nov 2026): a bound
-- for every f.  [Behrouz2025Byzantine] Thm 2 (pp. 10-11, face-to-face, Alg. 2 p. 10):
-- E(n, f) <= 3 + (f+1)2π/n + max_{2<=j<=n} 2(j-1) sin((f-j+2)/(j-1) · π/n), every f.  At the
-- model's f = 1 the maximum is attained at j = 2 (j = 3 gives 0, j >= 4 a negative term), so
-- the bound is 3 + 4π/n + 2 sin(π/n), [Leonardos2023Symmetric] Thm 6 (p. 12), stated as
-- `obligation_Leonardos2023Symmetric_disk_byzantine_f2f_0`; restating it at f = 1 would
-- duplicate that row.
-- The search engine's fault budget is a per-variant constant (engine finding SE-budget:
-- `faultsBudget := 1` in the variant's axes, `WellFormed` asks `w.faulty.card ≤ P.budget`,
-- `Assemble/Search/Compose.lean` l. 85-87), not a parameter of the instance, so a bound for
-- every f can be stated only at f = 1.  The generated `Claim M .finite .finite .finite .finite`
-- dropped the bound and was met by the trivial tour (`T = 1 + 2π`): no weaker proposition is
-- stated in its place.  Restate when f is an instance parameter of the search engine (engine
-- follow-up of hub task 219).

/-- **Survey lower bound [Georgiou2023OptimalCircle]** on the measure `time`: at least 1+2\\pi(f+1)/k.  Bottleneck: faulty reports.   -/
-- The precondition: Theorem 1: search bound with $f$ crash-faulty robots, hence with Byzantine ones.
-- The precondition: every point of the boundary must be visited by $f+1$ robots.
-- The precondition: wireless search bound; it holds face-to-face and for evacuation.
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Georgiou2023OptimalCircle_disk_byzantine_f2f_0 (M : Model) (hassumptions : M.assumptions = assumptions_disk_byzantine_f2f) : Prop :=
  RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun w => ((M.team w : ℕ) : ℝ) ≥ (2 : ℝ)) (fun w => (1 : ℝ) + ((((2 : ℝ) * Real.pi) * ((1 : ℝ) + (1 : ℝ))) / ((M.team w : ℕ) : ℝ)))

/-- **Survey lower bound [Czyzowicz2014Evacuating]** on the measure `time`: at least 3+2\\pi/k-O(k^{-2}).  Bottleneck: unknown exit.   -/
-- The precondition: fault-free bound of $k$ face-to-face robots (setting with many face-to-face robots in the disk).
-- The bound is written in the **real parameters** of the instance (reviewed table
-- `REAL_PARAM_VARIANTS`): the team `k` (`M.team w`).
-- For every value of these parameters, every algorithm that meets the goal has
-- instances with those values whose real measure comes arbitrarily close to
-- the bound (a supremum, as `RNeeds`).
def obligation_lb_Czyzowicz2014Evacuating_disk_byzantine_f2f_1 (M : Model) (hassumptions : M.assumptions = assumptions_disk_byzantine_f2f) : Prop :=
  ∃ C : ℝ, RNeedsAt M (fun w => ((M.team w : ℕ) : ℝ)) (fun _ => True) (fun w => (3 : ℝ) + (((2 : ℝ) * Real.pi) / ((M.team w : ℕ) : ℝ)) - C * (((M.team w : ℕ) : ℝ) ^ ((-(2 : ℝ)) : ℝ)))

-- **Survey optimality**: the measure `time` of the variant "Disk, $k$ face-to-face robots, $f$ Byzantine" is gap.  Constant gap.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Lower bounds for face-to-face evacuation of the disk with Byzantine robots [Behrouz2025Byzantine].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end disk_byzantine_f2f

end evacuation

end Claims
