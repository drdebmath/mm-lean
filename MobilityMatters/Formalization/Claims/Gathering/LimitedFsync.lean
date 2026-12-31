module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `limited_fsync` of the family `gathering`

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

section limited_fsync
-- Variant "Limited visibility, FSYNC, disoriented".

/-- The variant's assumptions, as the survey records them: body = point, faults = none, opacity = transparent, scheduler = fsync. -/
def assumptions_limited_fsync : Assumptions :=
  [("body", "point"), ("faults", "none"), ("opacity", "transparent"), ("scheduler", "fsync")]

/-- **Survey result [Degener2011Tight]** (role "introductory"), on the variant "Limited visibility, FSYNC, disoriented", under the assumptions body = point, faults = none, opacity = transparent, scheduler = fsync: - agents, 0 colours, memory -, time O(n^2).  The algorithm of Ando, Oasa, Suzuki and Yamashita (move towards the centre of the smallest enclosing circle of the visible robots, as far as all of them stay visible), called Go-To-The-Center in [Castenow2022Unifying]: $\\Theta(n^2)$ rounds for that algorithm (Theorems 5.1 and 6.14). -/
def obligation_Degener2011Tight_limited_fsync_0 (M : Model) (hassumptions : M.assumptions = assumptions_limited_fsync) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => (M.size w ^ 2)))

/-- **Survey result [Castenow2022Unifying]** (role "best"), on the variant "Limited visibility, FSYNC, disoriented", under the assumptions body = point, faults = none, opacity = transparent, scheduler = fsync: - agents, 0 colours, memory -, time O(\\Delta_0^2).  Every $\\lambda$-contracting protocol, including Go-To-The-Center; works in two and three dimensions. -/
-- Restated by review (coordinator, 27 Dec 2026): the time is `O(Δ₀²)` FSYNC rounds ([Castenow2022Unifying],
-- Theorem 5, p. 23:9).  `delta0` is the diameter of the start in units of the viewing range `1`, rounded up,
-- pinned at the model (`ROW_BINDINGS`).  The row asks for one protocol; the source proves the bound for
-- every λ-contracting one, which is NOT STATED here.
def obligation_Castenow2022Unifying_limited_fsync_1 (M : Model) (hassumptions : M.assumptions = assumptions_limited_fsync) (delta0 : M.World → ℕ) : Prop :=
  ClaimT M Bound.finite (Bound.atMost (fun _ => 0)) (Bound.finite) (Bound.bigO (fun w => delta0 w ^ 2))

-- **Survey lower bound [Castenow2022Unifying]** on the measure `time`: at least \\Omega(\\Delta_0^2).  Bottleneck: locality.  
-- The precondition: only for protocols that move inside the local convex hull of the neighbourhood.
-- The precondition: $\\Delta_0$ = largest initial distance between two robots.
-- The bound \\Omega(\\Delta_0^2) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey optimality**: the measure `colours` of the variant "Limited visibility, FSYNC, disoriented" is tight.  No colours. -/
def obligation_optimal_colours_limited_fsync (M : Model) (hassumptions : M.assumptions = assumptions_limited_fsync) : Prop :=
  ColourComplexityIsT M 0 Bound.finite

-- **Survey optimality**: the measure `time` of the variant "Limited visibility, FSYNC, disoriented" is tight.  Tight within the class of local convex-hull protocols; for arbitrary protocols only the trivial bound is known.
-- The survey does not record a value for this measure that the model can
-- state, so no proposition is stated for it; the survey's own words are in
-- the text above.

-- **Open question of the survey**: Is $\\Omega(\\Delta_0^2)$ necessary for every protocol, not only local convex-hull ones?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end limited_fsync

end gathering

end Claims
