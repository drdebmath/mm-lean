module

public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Assemble.Matter.Energy

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `unfair` of the family `energy-distribution-amoebots`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/EnergyDistributionAmoebots.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace energy_distribution_amoebots
-- The survey's problem `energy-distribution-amoebots`: Energy distribution
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section unfair
-- Variant "Unfair adversary".

/-- The variant's assumptions, as the survey records them: memory = constant, scheduler = sequential. -/
def assumptions_unfair : Assumptions :=
  [("memory", "constant"), ("scheduler", "sequential")]

/-- **Survey result [Daymude2021Energy]** (role "best"), on the variant "Unfair adversary", under the assumptions memory = constant, scheduler = sequential: - agents, memory -, time O(n).  Introductory and current best (Theorem 8); a self-stabilising spanning forest tolerates crash failures. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: for each capacity `κ` and transfer rate `α` with `0 < α ≤ κ`, the instances with these two values: [Daymude2021Energy] p. 4 makes `κ` a part of the instance `(P, κ, δ)`, and the constant of the `O(n)` of Theorem 8 (p. 12) contains `κ/α`; the row itself lets the algorithm depend on `(κ, α)`, the proof uses one algorithm for all.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Daymude2021Energy_unfair_0 (M : Model) (hassumptions : M.assumptions = assumptions_unfair) {ι : Type} (instances : ι → M.World → Prop) : Prop :=
  ∀ i : ι, ClaimTOn M (instances i) Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w))

/-- **Survey result [Weber2023Energy]** (role "other"), on the variant "Unfair adversary", under the assumptions memory = constant, scheduler = sequential: - agents, memory -, time O(n^2\\,T_A(n)).  Conditions the survey records for this result: unfair adversary.  Theorem 4: $T_A(n)$ is the running time of the energy-agnostic algorithm. Composes with the concurrency control framework. -/
-- The bound(s) time O(n^2\,T_A(n)) could not be read off automatically, so this
-- obligation leaves that measure unconstrained; the survey's own bound is
-- in the text above.
def obligation_Weber2023Energy_unfair_1 (M : Model) (hassumptions : M.assumptions = assumptions_unfair) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.finite) (Bound.finite)

open MobilityMatters.Matter.Energy in
/-- **Survey lower bound [Daymude2021Energy]** on the measure `time`: at least \\Omega(n/s).  Bottleneck: distance.

Daymude2021Energy, Theorem 9 (PDF p. 12). **STATED ONLY.**
`SolvesIn` reads the stress clause on PDF p. 5. A single constant works for every
`1 ≤ s ≤ n`. The instance and fair sequential order are fixed before the run.
The paper's energy count bounds the time until every battery is full at once.
The distance argument uses a line with sources `0, …, s - 1`, empty batteries,
and the order `n - 1, …, 0` each round. It gives `C = 1/2` for the stress clause. -/
def obligation_lb_Daymude2021Energy_unfair_0 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (P : EnergyParams) (n s : ℕ), 1 ≤ s → s ≤ n →
    ∃ I : EnergyInstance n, I.params = P ∧ I.sources.card = s ∧
    ∃ σ : ℕ → Fin n, Fair (fun t => idle (σ t)) ∧
    ∀ (r : ℕ → Activation n) (next : ℕ → Fin n → ℕ) (T : ℕ),
      (∀ t, (r t).active = σ t) → LegalRun I (fun _ => 0) r →
      SolvesIn I (fun _ => 0) r next T → C * (n : ℝ) ≤ (s : ℝ) * ((T : ℝ) + 1)

-- **Survey optimality**: the measure `time` of the variant "Unfair adversary" is gap.  $O(n)$ against $\\Omega(n/s)$: a factor $s$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

end unfair

end energy_distribution_amoebots

end Claims
