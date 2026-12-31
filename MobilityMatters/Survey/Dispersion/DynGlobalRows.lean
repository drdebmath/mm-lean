module

public import MobilityMatters.Survey.Dispersion.DynGlobalSolver
public import MobilityMatters.Survey.Dispersion.CapTimeLower

@[expose] public section

/-!
# The rows of `dynamic-global`, met by the shifting program (11 Nov 2026)

`model_dynamic_global` is the capability model (`composeCap`, over the parts of the axes and the
`1-interval` reading of the round graphs: present-edge sensing, 1-hop
visibility, global communication; the identifier counted).  The shifting program of
`DynGlobalSolver` meets the goal on every admitted instance, within `k - 1` rounds, with no memory
besides the identifier (`⌈log₂ k⌉` bits, charged by the model).  Hence, exactly as generated:

* `Kshemkalyani2020Dynamic_dynamic_global_0`: memory `O(log k)`, time `O(k)`;
* `Saxena2025PathConnected_dynamic_global_1`: since hub task 206 (19 Nov 2026) the case `T = 1`
  of [Saxena2025PathConnected] Thm 7.1 (`O(log k)` bits, `O(k)` rounds; [SP] p. 3: the three
  connectivity definitions agree at `T = 1`); general `T` is NOT STATED (no `T`-path connected
  reading);
* `Saxena2025Balanced_dynamic_global_2`: memory `O(log n)`, time `O(k)`; with `k ≤ n` balanced
  dispersion (every node ends with `⌊k/n⌋` or `⌈k/n⌉` agents) is dispersion;
* `lb_Kshemkalyani2020Dynamic_dynamic_global_0` (`Ω(k)`, `CapTimeLower`) is no longer vacuous;
* `optimal_time_dynamic_global`: `Θ(k)`.
-/

namespace MobilityMatters.Survey.Dispersion.DynGlobalRows

open MobilityMatters.Formalization MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.Models MobilityMatters.Survey.Dispersion.RingTimeLower
open MobilityMatters.Survey.Dispersion.DynGlobalSolver

/-- The axes of `model_dynamic_global` satisfy `VariantOk`: each of the four component checks of the
shifting program's hypothesis holds by `rfl`.  It is the side condition passed to `capBits_eq_zero`,
`solves`, `timeBound` and `capTime_le_team` below. -/
theorem variantOk : VariantOk axes_dynamic_global := ⟨rfl, rfl, rfl, rfl⟩

/-- The ceiling logarithm is at most the floor logarithm plus one: `⌈log₂ n⌉ ≤ ⌊log₂ n⌋ + 1`.  It
converts the identifier bound `Nat.clog 2 _` of `bits_le` into the `O(log)` form (`1 * Nat.log2 _ + 1`)
used in `claim_log_k` and in the balanced row. -/
theorem clog_le_log2_succ (n : ℕ) : Nat.clog 2 n ≤ Nat.log2 n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by norm_num) n).le

/-- An admitted instance of the model. -/
theorem admitted_ring :
    (Compose.partsOf axes_dynamic_global familyGoal).instanceOk axes_dynamic_global
      (ringInst 0 3 (by norm_num)) :=
  ringInst_ok axes_dynamic_global 0 3 (by norm_num) le_rfl rfl rfl rfl (Or.inl rfl) (Or.inl rfl) rfl

/-- The memory of the program: the identifier only. -/
theorem bits_le (w : GraphAgentInstance) :
    model_dynamic_global.bits program w ≤ Nat.clog 2 w.team := by
  change (Compose.partsOf axes_dynamic_global familyGoal).capBits
      Assumptions.Model.Dynamics.OneInterval.reading
      axes_dynamic_global capsG program w + (if true then capLabelCharge program w else 0) ≤ _
  rw [capBits_eq_zero variantOk, ite_eq_left rfl, zero_add]
  exact capLabelCharge_le program w

/-- **The program solves every admitted instance of `model_dynamic_global`.** -/
theorem solver_dynamic_global :
    ∃ u : model_dynamic_global.Algo, ∀ w, model_dynamic_global.admits u w →
      model_dynamic_global.Solves u w :=
  ⟨program, fun w hw => solves (goal := familyGoal) variantOk w hw.1⟩

/-- The claim of rows `dynamic_global_0` and `optimal_time_dynamic_global`. -/
theorem claim_log_k :
    ClaimT model_dynamic_global Bound.finite Bound.finite
      (Bound.bigO fun w => Nat.log2 (model_dynamic_global.team w))
      (Bound.bigO fun w => model_dynamic_global.team w) := by
  refine ⟨program, 0, ⟨⟨_, ⟨admitted_ring, fun h => by cases h⟩, trivial⟩, trivial, ⟨1, fun w _ => ?_⟩,
    ⟨⟨1, fun w hw => ?_⟩,
      fun w hw => ⟨_, timeBound (goal := familyGoal) variantOk w hw.1.1⟩⟩,
    fun w hw => solves (goal := familyGoal) variantOk w hw.1.1⟩⟩
  · have := (bits_le w).trans (clog_le_log2_succ w.team)
    change model_dynamic_global.bits program w ≤ 1 * Nat.log2 w.team + 1
    omega
  · have := capTime_le_team (goal := familyGoal) variantOk w hw.1.1
    change (Compose.partsOf axes_dynamic_global familyGoal).capTime
      Assumptions.Model.Dynamics.OneInterval.reading
      axes_dynamic_global capsG program w ≤ 1 * w.team + 1
    omega

/-- **Row `Kshemkalyani2020Dynamic_dynamic_global_0`** (memory `Θ(log k)`, time `Θ(k)`; the upper
bounds), exactly as generated. -/
theorem obligation_Kshemkalyani2020Dynamic_dynamic_global_0 :
    Claims.dispersion.obligation_Kshemkalyani2020Dynamic_dynamic_global_0 model_dynamic_global
      model_dynamic_global_assumptions :=
  claim_log_k

/-- **Row `Saxena2025PathConnected_dynamic_global_1`**, exactly as generated: since hub task 206
(R2 Option A, coordinator 2b, 19 Nov 2026) the row is the case `T = 1` of [Saxena2025PathConnected]
Thm 7.1, `O(log k)` bits and `O(k)` rounds on the `1-interval` graphs of the variant. -/
theorem obligation_Saxena2025PathConnected_dynamic_global_1 :
    Claims.dispersion.obligation_Saxena2025PathConnected_dynamic_global_1 model_dynamic_global
      model_dynamic_global_assumptions :=
  claim_log_k

/-- **Row `Saxena2025Balanced_dynamic_global_2`** (memory `O(log n)`, time `O(k)`), exactly as
generated: the goal is dispersion, which is balanced dispersion when `k ≤ n`. -/
theorem obligation_Saxena2025Balanced_dynamic_global_2 :
    Claims.dispersion.obligation_Saxena2025Balanced_dynamic_global_2 model_dynamic_global
      model_dynamic_global_assumptions := by
  refine ⟨program, 0, ⟨⟨_, ⟨admitted_ring, fun h => by cases h⟩, trivial⟩, trivial, ⟨1, fun w hw => ?_⟩,
    ⟨⟨1, fun w hw => ?_⟩,
      fun w hw => ⟨_, timeBound (goal := familyGoal) variantOk w hw.1.1⟩⟩,
    fun w hw => solves (goal := familyGoal) variantOk w hw.1.1⟩⟩
  · have hkn : w.team ≤ w.n := by
      have h1 := hw.1.1.1
      change Graphs.AtMostNodes w.team w.n at h1
      exact h1.2
    have := ((bits_le w).trans (Nat.clog_mono_right 2 hkn)).trans (clog_le_log2_succ w.n)
    change model_dynamic_global.bits program w ≤ 1 * Nat.log2 w.n + 1
    omega
  · have := capTime_le_team (goal := familyGoal) variantOk w hw.1.1
    change (Compose.partsOf axes_dynamic_global familyGoal).capTime
      Assumptions.Model.Dynamics.OneInterval.reading
      axes_dynamic_global capsG program w ≤ 1 * w.team + 1
    omega

/-- **Row `lb_Kshemkalyani2020Dynamic_dynamic_global_0`** (`Ω(k)`), exactly as generated, with its
non-vacuity witness in the same model. -/
theorem obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_nonvacuous :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0 model_dynamic_global
        model_dynamic_global_assumptions ∧
      ∃ u : model_dynamic_global.Algo, ∀ w, model_dynamic_global.admits u w →
        model_dynamic_global.Solves u w :=
  ⟨CapTimeLower.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0, solver_dynamic_global⟩

/-- **Row `optimal_time_dynamic_global`** (`Θ(k)`), exactly as generated. -/
theorem obligation_optimal_time_dynamic_global :
    Claims.dispersion.obligation_optimal_time_dynamic_global model_dynamic_global
      model_dynamic_global_assumptions :=
  ⟨claim_log_k, CapTimeLower.obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0⟩

#print axioms obligation_Kshemkalyani2020Dynamic_dynamic_global_0
#print axioms obligation_Saxena2025PathConnected_dynamic_global_1
#print axioms obligation_Saxena2025Balanced_dynamic_global_2
#print axioms obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0_nonvacuous
#print axioms obligation_optimal_time_dynamic_global

end MobilityMatters.Survey.Dispersion.DynGlobalRows
