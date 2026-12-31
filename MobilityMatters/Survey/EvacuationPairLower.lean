module

public import MobilityMatters.Survey.EvacuationTwoRunLower

@[expose] public section

/-!
# A shared opposite-exit evacuation lower bound

The infimum argument now lives once in `EvacuationTwoRunLower.lean`, using only
two actual runs. This module preserves the exit-indexed pseudo-metric API and
separate starting points for each robot as thin specializations. Starts need
not be equal, even when they are at distance zero. The only geometry used is
that both exits are at distance `d > 0` from every start and at distance `2*d`
from each other.

`H` consists of actual nonnegative exit-hit times in the two actual instances.
Its infimum is at least `d`; no attainment, continuity, or auxiliary exit-free
execution is assumed. The triangle inequality through a common pre-discovery
position replaces the line-specific absolute-value calculation.

The line and rays results below specialize this single argument. The public
`WirelessLower.pair_ratio_ge_three` now delegates here, so its original
adversary proof is not duplicated. The source-model lower bound and smaller-cost
witnesses do not assert an upper bound: `EvacuationRaysBridge` supplies a
separately proved uniform solver to establish full nonvacuity.
-/

namespace MobilityMatters.Survey.EvacuationLine.PairLower

open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Formalization

/-- Evacuating two exits separated by twice their common positive distance
from every robot's start requires competitive ratio at least three. Equality
of starts (or separation of distinct points by the pseudo-metric) is not needed. -/
theorem pair_ratio_ge_three {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} (hk : 0 < k)
    {γ : X → Fin k → ℝ → X} {o : Fin k → X}
    {ep em : X} {T d : ℝ} (hd : 0 < d)
    (hstart : ∀ e i, γ e i 0 = o i)
    (hspeed : ∀ e i, SpeedBounded 1 (γ e i))
    (hcausal : Causal γ)
    (hdplus : ∀ i, dist (o i) ep = d)
    (hdminus : ∀ i, dist (o i) em = d)
    (hdist : dist ep em = 2 * d)
    (hplus : GoalAll γ T d ep) (hminus : GoalAll γ T d em) :
    3 ≤ T := by
  exact TwoRunLower.ratio_ge_three hk hd (hstart ep) (hstart em)
    (hspeed ep) (hspeed em)
    (fun t hp hm i => hcausal ep em t hp hm i t le_rfl)
    hdplus hdminus hdist hplus hminus

/-- The same pair bound with an absolute deadline `B`, rather than a ratio. -/
theorem pair_budget_ge_three {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} (hk : 0 < k)
    {γ : X → Fin k → ℝ → X} {o : Fin k → X}
    {ep em : X} {B d : ℝ} (hd : 0 < d)
    (hstart : ∀ e i, γ e i 0 = o i)
    (hspeed : ∀ e i, SpeedBounded 1 (γ e i))
    (hcausal : Causal γ)
    (hdplus : ∀ i, dist (o i) ep = d)
    (hdminus : ∀ i, dist (o i) em = d)
    (hdist : dist ep em = 2 * d)
    (hplus : GoalAll γ 1 B ep) (hminus : GoalAll γ 1 B em) :
    3 * d ≤ B := by
  have hbudget : (B / d) * d = B := by
    field_simp [ne_of_gt hd]
  have hp : GoalAll γ (B / d) d ep := by
    simpa only [GoalAll, hbudget, one_mul] using hplus
  have hm : GoalAll γ (B / d) d em := by
    simpa only [GoalAll, hbudget, one_mul] using hminus
  have hratio : 3 ≤ B / d :=
    pair_ratio_ge_three hk hd hstart hspeed hcausal hdplus hdminus hdist hp hm
  have h := mul_le_mul_of_nonneg_right hratio (le_of_lt hd)
  rw [hbudget] at h
  exact h

/-- The existing wireless line pair theorem's signature, now a thin
specialization of the pseudo-metric argument. No line proof is repeated. -/
theorem line_pair_ratio_ge_three {k : ℕ} (hk : 0 < k)
    {γ : ℝ → Fin k → ℝ → ℝ} {T d : ℝ} (hd : 0 < d)
    (hphys : EqualSpeedPhysical γ 0)
    (hplus : GoalAll γ T d d) (hminus : GoalAll γ T d (-d)) :
    3 ≤ T := by
  apply pair_ratio_ge_three (o := fun _ => 0) hk hd hphys.1
    (fun e i => hphys.2.1 e i) hphys.2.2
    (ep := d) (em := -d) ?_ ?_ ?_ hplus hminus
  · intro i
    simp [Real.dist_eq, abs_of_pos hd]
  · intro i
    simp [Real.dist_eq, abs_of_pos hd]
  · rw [Real.dist_eq, show d - -d = 2 * d by ring,
      abs_of_pos (by linarith : 0 < 2 * d)]

/-! ## Rays, retaining the source model's distinct junction representatives -/

/-- Every junction representative has the stated distance to every ray point. -/
theorem junction_dist_ray_point {m : ℕ} (i j : Fin m) (d : NNReal) :
    dist (junctionOn i) (j, d) = (d : ℝ) := by
  change starDist (junctionOn i) (j, d) = (d : ℝ)
  by_cases h : i = j <;>
    simp [starDist, junctionOn, h, abs_of_nonneg (NNReal.coe_nonneg d)]

/-- Any positive finite team starting at junction representatives obeys the
pair bound on two different rays. This does not require `k = m`. -/
theorem rays_pair_ratio_ge_three {m k : ℕ} (hk : 0 < k)
    {γ : StarPoint m → Fin k → ℝ → StarPoint m}
    {j : Fin k → Fin m} {p q : Fin m} (hpq : p ≠ q)
    {T : ℝ} {d : NNReal} (hd : 0 < (d : ℝ))
    (hstart : ∀ e i, γ e i 0 = junctionOn (j i))
    (hspeed : ∀ e i, SpeedBounded 1 (γ e i))
    (hcausal : Causal γ)
    (hplus : GoalAll γ T (d : ℝ) (p, d))
    (hminus : GoalAll γ T (d : ℝ) (q, d)) :
    3 ≤ T := by
  apply pair_ratio_ge_three (o := fun i => junctionOn (j i)) hk hd
    hstart hspeed hcausal
    (ep := (p, d)) (em := (q, d)) ?_ ?_ ?_ hplus hminus
  · intro i
    exact junction_dist_ray_point (j i) p d
  · intro i
    exact junction_dist_ray_point (j i) q d
  · change starDist (p, d) (q, d) = 2 * (d : ℝ)
    simp [starDist, hpq, two_mul]

/-- A uniform solver of the source rays problem has real ratio at least three,
for every `m ≥ 2`, with the starts specified by `RaysPhysical`. -/
theorem rays_ratio_ge_three {m : ℕ} (hm : 2 ≤ m)
    {γ : StarPoint m → Fin m → ℝ → StarPoint m} {T : ℝ}
    (hphys : RaysPhysical γ)
    (hsol : ∀ w : RaysInstance m, GoalAll γ T (w.val.2 : ℝ) w.val) :
    3 ≤ T := by
  let p : Fin m := ⟨0, by omega⟩
  let q : Fin m := ⟨1, by omega⟩
  have hpq : p ≠ q := by
    intro h
    have hvals := congrArg Fin.val h
    change (0 : ℕ) = 1 at hvals
    omega
  have hp : GoalAll γ T 1 (p, (1 : NNReal)) := by
    simpa using hsol ⟨(p, 1), hm, by norm_num⟩
  have hq : GoalAll γ T 1 (q, (1 : NNReal)) := by
    simpa using hsol ⟨(q, 1), hm, by norm_num⟩
  exact rays_pair_ratio_ge_three (m := m) (k := m) (γ := γ)
    (j := fun i => i) (d := 1) (by omega) hpq
    (by norm_num) hphys.1 (fun e i => hphys.2.1 e i) hphys.2.2 hp hq

/-- Real lower-bound endpoint over the source model, not the generated model.
This proves the lower bound only, not existence of a successful strategy. -/
theorem rays_real_lower {m : ℕ} (hm : 2 ≤ m) :
    RNeeds (model_rays_junction m) 3 := by
  apply RNeeds.of_attained
  intro alg hsol
  have hT : 3 ≤ alg.T :=
    rays_ratio_ge_three hm alg.physical (fun w => hsol w trivial)
  refine ⟨⟨((⟨0, by omega⟩ : Fin m), 1), hm, by norm_num⟩, ?_⟩
  exact hT

/-- Brandt's lower bound (Observation 2) on the hand-written per-`m` model, `k = m ≥ 2`.
The general pair theorem above also allows teams of other positive sizes.  Retired as a row proof (hub task 228, ruling of 20 Nov 2026, option (A)): the generated rays rows
are restated (deadline `raysBound(m)·d`, upper on the slice `m = k`, lower on `k ≤ m`), and this
per-`m` hand-written model leaves `realParam` at `0` and fixes the team at `m`, so it cannot carry
them.  Kept as a remark on the hand-written model; it claims no generated row. -/
theorem brandt_lower_perM {m : ℕ} (hm : 2 ≤ m) :
    RNeeds (model_rays_junction m) 3 :=
  rays_real_lower hm

/-! ## Availability of algorithms and smaller costs (not an upper bound) -/

/-- A stationary, causal, unit-speed-bounded algorithm with claimed ratio zero.
It witnesses availability of smaller claimed costs; it is not a solver. -/
def stationaryRaysStrategy (m : ℕ) : RaysWirelessStrategy m where
  γ := fun _ i _ => junctionOn i
  T := 0
  physical := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro e i s t hs hst
      change dist (junctionOn i) (junctionOn i) ≤ 1 * (t - s)
      rw [dist_self, one_mul]
      exact sub_nonneg.mpr hst
    · intro e e' t he he' i s hst
      rfl
  comm := by
    intro e e' t he he' i s hst
    rfl

/-- Explicit inhabitedness of the source algorithm type, without an instance
that would hide which algorithm supplies the witness. -/
@[instance_reducible] def raysStrategyInhabited (m : ℕ) : Inhabited (RaysWirelessStrategy m) :=
  ⟨stationaryRaysStrategy m⟩

/-- A concrete legal world and admitted algorithm of cost below three. -/
theorem rays_smaller_cost_admitted {m : ℕ} (hm : 2 ≤ m) :
    ∃ alg : (model_rays_junction m).Algo,
      ∃ w : (model_rays_junction m).World,
        (model_rays_junction m).admits alg w ∧
        (model_rays_junction m).cost alg w < 3 := by
  refine ⟨stationaryRaysStrategy m,
    ⟨((⟨0, by omega⟩ : Fin m), 1), hm, by norm_num⟩, trivial, ?_⟩
  change (0 : ℝ) < 3
  norm_num

/-- Full nonvacuity is conditional on an independently supplied uniform
solver. No rays upper bound is assumed in any preceding theorem. -/
theorem rays_nonvacuous_of_uniform_solver {m : ℕ} (hm : 2 ≤ m)
    (hupper : ∃ alg : (model_rays_junction m).Algo,
      ∀ w : (model_rays_junction m).World,
        (model_rays_junction m).admits alg w ∧
        (model_rays_junction m).Solves alg w) :
    (∃ alg : (model_rays_junction m).Algo,
      ∀ w : (model_rays_junction m).World,
        (model_rays_junction m).admits alg w ∧
        (model_rays_junction m).Solves alg w) ∧
    (∃ alg : (model_rays_junction m).Algo,
      ∃ w : (model_rays_junction m).World,
        (model_rays_junction m).admits alg w ∧
        (model_rays_junction m).cost alg w < 3) :=
  ⟨hupper, rays_smaller_cost_admitted hm⟩

end MobilityMatters.Survey.EvacuationLine.PairLower
