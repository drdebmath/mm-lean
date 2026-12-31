module

public import MobilityMatters.Survey.EvacuationPairLower
public import MobilityMatters.Survey.EvacuationRaysUpper

@[expose] public section

/-!
# Junction-start rays evacuation: exact real competitive bound three

These endpoints concern the hand-written intrinsic star pseudo-metric model,
with exactly m robots on m rays and m >= 2. The generic pair lower-bound
component also supports other positive team sizes; the source lower row here
is instantiated only at the variant's k=m specialization. No generated-model
correspondence, absorbing exit, randomized expectation or zero-radius goal
is asserted.

Hub task 228 (ruling of 20 Nov 2026, option (A)): the generated rays rows are restated
(EV-rays-deadline: deadline `raysBound(m)·d`; upper on the slice `m = k`, lower on `k ≤ m`).
The theorems below were the row proofs on this per-`m` model; they are kept as remarks
(`*_perM`) and claim no generated row.  The proof of the restated rows on the generated model
is a follow-up proof task.
-/
namespace MobilityMatters.Survey.EvacuationLine.RaysBridge

open MobilityMatters.Formalization

/-- Brandt Observation 1: exactly one robot per ray, initially at the junction. -/
theorem brandt_upper_perM (m : ℕ) (hm : 2 ≤ m) :
    RClaim (model_rays_junction m) Bound.finite Bound.finite Bound.finite (RBound.atMost 3) :=
  RaysUpper.Brandt2020Rays_rays_junction_0_perM m hm

/-- Brandt Observation 2, specialized to the variant's k=m>=2. The shared
pointwise pair theorem covers the broader source range as well. -/
theorem brandt_lower_perM (m : ℕ) (hm : 2 ≤ m) :
    RNeeds (model_rays_junction m) 3 := PairLower.brandt_lower_perM hm

/-- Exactness is derived from independently proved feasibility and obstruction,
not from setting the witness's declared cost to three. -/
theorem rays_optimal_perM (m : ℕ) (hm : 2 ≤ m) :
    RClaim (model_rays_junction m) Bound.finite Bound.finite Bound.finite (RBound.exact 3) ∧
      RNeeds (model_rays_junction m) 3 :=
  ⟨RaysUpper.upper3_real_exact m hm, PairLower.rays_real_lower hm⟩

/-- One strategy solves every legal exit; positive-radius worlds are inhabited,
and physical algorithms claiming a smaller real cost remain available. -/
theorem rays_nonvacuous (m : ℕ) (hm : 2 ≤ m) :
    (∃ alg : (model_rays_junction m).Algo,
      ∀ w : (model_rays_junction m).World,
        (model_rays_junction m).admits alg w ∧ (model_rays_junction m).Solves alg w) ∧
    (∃ alg : (model_rays_junction m).Algo,
      ∃ w : (model_rays_junction m).World,
        (model_rays_junction m).admits alg w ∧ (model_rays_junction m).cost alg w < 3) := by
  refine ⟨?_, PairLower.rays_smaller_cost_admitted hm⟩
  refine ⟨RaysUpper.upper3 m, ?_⟩
  intro w
  exact ⟨trivial, RaysUpper.rays_goal w.val w.property.2⟩

#print axioms PairLower.pair_ratio_ge_three
#print axioms PairLower.rays_pair_ratio_ge_three
#print axioms RaysUpper.rays_speed
#print axioms RaysUpper.rays_all_at_three
#print axioms brandt_upper_perM
#print axioms brandt_lower_perM
#print axioms rays_optimal_perM
#print axioms rays_nonvacuous
end MobilityMatters.Survey.EvacuationLine.RaysBridge
