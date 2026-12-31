module

public import MobilityMatters.Formalization.Bound.EnergyDelivery.General

@[expose] public section

/-!
# Energy delivery, arbitrary graphs: the outstanding row of [Bartschi2020Collaborative]

Hub task 902, built on the approved source contract of hub task 843 (coordinator ruling,
11 Dec 2026: "do NOT restate or withhold `obligation_Bartschi2020Collaborative_general_1` …
Keep it with tracker 'REFUTED OVER MODEL (time not modelled; scope wider than Cor 1 p.13)'").

Source: [Bartschi2020Collaborative] (arXiv:1608.08500v1), Section 6, p. 13, Theorem 7: for a
*given* order of the `k` agents, an order-compatible schedule within the original budgets
(handovers at nodes or inside edges, returning and non-returning versions) is decided and built
in `O(k(n+m)(n log n + m))` time; Corollary 1 (p. 13): for every *constant* `k`, by trying every
order, in time polynomial in `n, m` (the degree may depend on `k`).

The generated row states `∃ p, ClaimT model_general finite finite finite
(bigO ((size + edges + 1) ^ p))` over every admitted instance, with no bound on `k` and no fixed
order. The assembled model (`Assemble/EnergyDelivery.lean`) sets `timeBounded _ _ := False`, and
the `ClaimT` guard supplies a covered world, so the row is false at the model by construction:
this records the model artefact (time is not modelled), not a refutation of the paper. Its
scope is also wider than Corollary 1 (unbounded `k`, where the problem is strongly NP-hard,
[Chalopin2013Data] Theorem 1, p. 4).

The faithful companion `∀ K, PolyPlannerOn (fun w => classGeneralQ w ∧ w.k ≤ K) 1` on the
computation leaf of hub task 50 is a generator item (`scripts/formalize.py` patch posted on
#843); it is NOT STATED here (not emitted at HEAD, and the ruling says not to restate the row).

| Source | Lean name | Status |
|---|---|---|
| [Bartschi2020Collaborative] Thm 7 + Cor 1, p. 13, row `obligation_Bartschi2020Collaborative_general_1` | `not_obligation_Bartschi2020Collaborative_general_1_at_model` | REFUTED OVER MODEL (time not modelled; scope wider than Cor 1 p. 13); the negation is the witness |
| The model has no time measure: `timeBounded` never holds | `general_model_no_time` | PROVED (a fact about the model) |
| Companion row with `k ≤ K` (ruling on #843) | none | NOT STATED (generator item, #843 patch) |

Import closure: the single import `Formalization.Bound.EnergyDelivery.General`.
-/

namespace MobilityMatters.Survey.EnergyDelivery.Rows.GeneralRemaining

open MobilityMatters.Formalization
open MobilityMatters.Survey.EnergyDelivery.Models

/-- In the assembled model of the variant, no planner is time-bounded on any world
(`timeBounded _ _ := False`): the model does not measure running time. -/
theorem general_model_no_time (alg : model_general.Algo) (w : model_general.World) :
    ¬ model_general.timeBounded alg w := fun h => h

/-- [Bartschi2020Collaborative] Theorem 7 and Corollary 1 (p. 13), as generated over the whole
variant: false at the model, since `ClaimT` provides a covered world on which the time bound
would require `timeBounded`, which never holds. REFUTED OVER MODEL (time not modelled). -/
theorem not_obligation_Bartschi2020Collaborative_general_1_at_model :
    ¬ Claims.energy_delivery.obligation_Bartschi2020Collaborative_general_1_at_model := by
  rintro ⟨p, alg, C, ⟨w, hw⟩, -, -, ⟨-, htime⟩, -⟩
  exact general_model_no_time alg w (htime w hw)

end MobilityMatters.Survey.EnergyDelivery.Rows.GeneralRemaining
