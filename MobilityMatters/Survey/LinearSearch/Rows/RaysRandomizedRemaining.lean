module

public import MobilityMatters.Survey.LinearSearch.RaysCyclicReduction
public import MobilityMatters.Survey.LinearSearch.RaysCyclicValue
public import MobilityMatters.Survey.LinearSearch.RaysHitSweeps
public import MobilityMatters.Survey.LinearSearch.RaysModelHits
public import MobilityMatters.Survey.LinearSearch.SmartCowRays

@[expose] public section

/-!
# One randomized robot on `m` rays: the lower bound and the tight ratio (hub task #952)

The two remaining rows of `linear-search/rays-randomized`, over `Models.model_rays_randomized`.
For every number `m ≥ 2` of rays, every randomized strategy of the model that solves all its
instances has expected competitive ratio at least
`R m = inf_{g > 1} 1 + (2 / m) (g ^ m - 1) / ((g - 1) ln g)`, and `R m + ε` is reached for every `ε > 0`.

## The proof of the lower bound

Fix `b < R m` and draw the target on a uniform ray with density `ε x ^ (-(1 + ε))`, `x ≥ 1`.
1. Yao's averaging (`RaysModelHits.row_of_hit_bound`): it suffices that `b` is at most the mean ratio
   of every family of hit times of one walk, for one `ε > 0` that depends on `m` and `b` only.
2. Hit times give a sweep strategy with mean ratio at least `1 + (2 ε / (m (1 + ε))) K`, `K` its cost
   (`RaysHitSweeps.hits_to_sweeps`).
3. A cyclic sweep strategy costs no more (`RaysCyclicReduction.cyclic_reduction`).
4. For `c` below `C_m = inf_{g > 1} (g ^ m - 1) / ((g - 1) ln g)` and all small `ε`, `ε K ≥ c` for
   every cyclic strategy (`RaysCyclicValue.eventually_le_cyclicSweeps`).
5. `hit_bound` takes `c` with `(m / 2) (b - 1) < c < C_m` and `ε` so small that
   `b - 1 ≤ 2 c / (m (1 + ε))`.

## Status

| Source | Lean name | Status |
|---|---|---|
| (glue) steps 2 to 5: hypothesis `H` of `row_of_hit_bound` | `hit_bound` | PROVED; hypotheses `2 ≤ m`, `b < R m`; for `h`: `D ≤ h i D` and the rule for two rays |
| [Ma2026Cyclic] Section 6, Theorem, p. 9 (cyclic strategies suffice), with the value of cyclic strategies of [Kao1998Hybrid] Theorem 3.4, p. 10: row `obligation_lb_Ma2026Cyclic_rays_randomized_0` | `obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model` | PROVED |
| the same with the upper bound of [Kao1996Randomized] (`SmartCowRays`): row `obligation_optimal_time_rays_randomized` | `obligation_optimal_time_rays_randomized_at_model` | PROVED |

**Scope.** [Ma2026Cyclic] states that a cyclic strategy is optimal, not the value; the value is
[Kao1998Hybrid]. The case `m ≥ 2` is that of [Ma2026Cyclic] (p. 2: "Throughout, w ≥ 2") and of the model.
The coins of the model have finite support, the adversary is oblivious, and targets are at distance at
least `1`. The upper half is an approximation, `R m + ε` for every `ε > 0`; that one strategy of
finite support attains `R m` itself is not claimed.

`SmartCowRays` is imported for the upper half of the optimality row only, which contains that row.
-/

namespace MobilityMatters.Survey.LinearSearch.RaysRandomizedRemaining

open Filter Topology MeasureTheory

/-- **The mean ratio of hit times.**  For `m ≥ 2` rays and `b` below the value of the row, some `ε > 0`
makes `b` a lower bound of the mean of `h i D / D` over a uniform ray `i` and the density
`ε D ^ (-(1 + ε))` on `D > 1`, for all hit times `h` of a walk of unit speed. -/
theorem hit_bound {m : ℕ} (hm : 2 ≤ m) {b : ℝ}
    (hb : b < ⨅ g : Set.Ioi (1 : ℝ), (1 : ℝ) + 2 / (m : ℝ) *
      (((g : ℝ) ^ (m : ℝ) - 1) / ((g : ℝ) - 1) / Real.log (g : ℝ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h : Fin m → ℝ → ℝ,
      (∀ i D, 1 < D → D ≤ h i D) →
      (∀ i j D D', i ≠ j → 1 < D → 1 < D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) →
      ENNReal.ofReal b ≤ ENNReal.ofReal (1 / (m : ℝ)) * ∑ i, ∫⁻ D in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (h i D / D * (ε * D ^ (-(1 + ε)))) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [RaysCyclicValue.row_iInf_eq hm] at hb
  set C : ℝ := ⨅ g : Set.Ioi (1 : ℝ), (((g : ℝ) ^ (m : ℝ) - 1) / ((g : ℝ) - 1)) / Real.log (g : ℝ)
    with hC
  have hbC : (m : ℝ) / 2 * (b - 1) < C := by
    have h1 : b - 1 < 2 / (m : ℝ) * C := by linarith
    calc (m : ℝ) / 2 * (b - 1) < m / 2 * (2 / (m : ℝ) * C) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = C := by field_simp
  obtain ⟨c, hbc, hcC⟩ := exists_between hbC
  -- `2 c / (m (1 + ε))` tends to `2 c / m > b - 1`
  have hlim : Tendsto (fun ε : ℝ => 2 / (m * (1 + ε)) * c) (𝓝[>] 0) (𝓝 (2 / (m * (1 + 0)) * c)) := by
    have hcont : ContinuousAt (fun ε : ℝ => 2 / (m * (1 + ε)) * c) 0 := by
      refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_) continuousAt_const
      simpa using hm0.ne'
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlt : b - 1 < 2 / ((m : ℝ) * (1 + 0)) * c := by
    have h1 : 2 / (m : ℝ) * (m / 2 * (b - 1)) < 2 / (m : ℝ) * c :=
      mul_lt_mul_of_pos_left hbc (by positivity)
    have h2 : 2 / (m : ℝ) * (m / 2 * (b - 1)) = b - 1 := by field_simp
    rw [add_zero, mul_one]
    linarith
  obtain ⟨ε, ⟨hεb, hεK⟩, hε⟩ := (((hlim.eventually (lt_mem_nhds hlt)).and
    (RaysCyclicValue.eventually_le_cyclicSweeps hm hcC)).and self_mem_nhdsWithin).exists
  have hε0 : (0 : ℝ) < ε := hε
  refine ⟨ε, hε0, fun h hge hopp => ?_⟩
  obtain ⟨P, l, F, hF0, hF, hadm, -, hcost⟩ := RaysHitSweeps.hits_to_sweeps hm hε0 hge hopp
  obtain ⟨l', F', hF0', hF', hadm', hunb', hle⟩ :=
    RaysCyclicReduction.cyclic_reduction hm hε0 (funext hF0) hF hadm
  have hK := hεK (fun t => ⟨t % m, Nat.mod_lt _ (by omega)⟩) l' F' (fun _ => rfl)
    (fun i => congrFun hF0' i) hF' hadm' hunb'
  refine le_trans ?_ hcost
  have hA : (0 : ℝ) ≤ 2 / (m * (1 + ε)) := by positivity
  calc ENNReal.ofReal b ≤ ENNReal.ofReal (1 + 2 / (m * (1 + ε)) * c) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ 1 + ENNReal.ofReal (2 / (m * (1 + ε))) * ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_add_le
    _ ≤ 1 + ENNReal.ofReal (2 / (m * (1 + ε))) * (ENNReal.ofReal ε *
          ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε)))) := by
        gcongr
        exact hK.trans (mul_le_mul_right hle _)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hA]
        congr 3
        ring

/-- **The lower bound** (row `obligation_lb_Ma2026Cyclic_rays_randomized_0`): on `m ≥ 2` rays every
randomized strategy that solves all instances of the model has expected competitive ratio at least
`inf_{g > 1} 1 + (2 / m) (g ^ m - 1) / ((g - 1) ln g)`. [Ma2026Cyclic], Section 6, Theorem, p. 9, with
[Kao1998Hybrid], Theorem 3.4, p. 10. -/
theorem obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model :
    Claims.linear_search.obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model := by
  refine RaysModelHits.row_of_hit_bound fun m hm b hb => ?_
  obtain ⟨ε, hε, H⟩ := hit_bound hm hb
  refine ⟨ε, hε, fun h hge _ hopp => ?_⟩
  simpa only [mul_assoc] using H h (fun i D hD => hge i D hD.le)
    fun i j D D' hij hD hD' => hopp i j D D' hij hD.le hD'.le

/-- **The tight ratio** (row `obligation_optimal_time_rays_randomized`): the strategy of
[Kao1996Randomized] comes within every `ε > 0` of the lower bound, for each number `m ≥ 2` of rays. -/
theorem obligation_optimal_time_rays_randomized_at_model :
    Claims.linear_search.obligation_optimal_time_rays_randomized_at_model :=
  ⟨SmartCowRays.obligation_Kao1996Randomized_rays_randomized_0,
    obligation_lb_Ma2026Cyclic_rays_randomized_0_at_model⟩

end MobilityMatters.Survey.LinearSearch.RaysRandomizedRemaining
