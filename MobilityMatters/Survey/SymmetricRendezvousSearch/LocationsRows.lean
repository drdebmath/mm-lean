module

public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsTwoBlock
public import MobilityMatters.Survey.SymmetricRendezvousSearch.LocationsFaster
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

/-!
# Symmetric rendezvous search on `n` locations: the survey's rows (hub task #7287)

The four result rows of the generated file `Claims/SymmetricRendezvousSearch/Locations.lean`, over
`model_locations`.  Since 26 Dec 2026 three of the rows carry the time of their source (`RESULT_RESTATED`
of `scripts/formalize.py`); the row [Du2026Anderson] has its bound since 27 Dec 2026 and is proved in
`LocationsPartialTours.lean`.

| Source | Lean | Status |
|---|---|---|
| [Anderson1990Rendezvous], generated row, with its time | `anderson1990_locations_row` | PROVED |
| its time `0.8289 n + o(n)`: at most `c n + O(1)` for every `n` | `anderson1990_locations_time` | PROVED |
| its coefficient is exactly `c`; [Cembrano2026Asymptotics], Lemma 2, for `θ` | `anderson1990_locations_limit` | PROVED |
| `θ` is the best waiting probability in the limit (same lemma) | none | NOT STATED |
| its optimality for `n = 2` and `n = 3` | none | NOT STATED |
| [Cembrano2026Asymptotics], generated row, with its time | `cembrano2026Asymptotics_locations_row` | PROVED |
| its time, a coefficient below `c` | `cembrano2026Asymptotics_locations_time` | PROVED |
| its Theorem 1, p. 3: `lim sup R_n / n < c` | `cembrano2026Asymptotics_theorem1` | PROVED |
| [Cembrano2026Faster], generated row, with its time | `cembrano2026Faster_locations_row` | PROVED |
| its time `T_AW - Ω(n⁻⁸)`, for `n ≥ 5` | `cembrano2026Faster_locations_time` | PROVED |
| its Theorem 1, every `θ < 1`, `n = 4` exact and `n ≥ 5` | `LocationsFaster.lean` | PROVED |
| [Du2026Anderson], generated row | `du2026Anderson_locations_row` in `LocationsPartialTours.lean` | PROVED there, by our own strategy |
| its Theorem 1.1, upper end: `lim sup M_n / n ≤ 0.828459808205238` | `Du2026AndersonUpper` | STATED here, PROVED in `LocationsPartialTours.lean` (`du2026Anderson_upper`) |

**Limitations.**  The paper of Anderson and Weber (1990) was not available; its strategy and claim
are taken from [Cembrano2026Asymptotics], pp. 2-3.  All players start at different locations, as in
that paper; [Cembrano2026Faster] draws the starts independently and writes its Theorem 1 for the
time conditional on different starts, which is the time here.  The paper's own strategy for the row
[Du2026Anderson], with 32 private groups and a computer-checked certificate, is not formalized; the row
is proved with another strategy.
-/

namespace MobilityMatters.Survey.SymmetricRendezvousSearch.Locations

open MeasureTheory MobilityMatters.Formalization Filter
open scoped ENNReal Topology

/-! ### The Anderson-Weber strategy -/

/-- The algorithm of Anderson and Weber: the waiting probability `θ` for every `n`. -/
noncomputable def awAlgo : (m : ℕ) → Strategy m := andersonWeber awWait

theorem awAlgo_solves (w : LocationsWorld) : model_locations.Solves awAlgo w :=
  lt_of_le_of_lt (andersonWeber_expectedTime_le w.pos) ENNReal.ofReal_lt_top

/-- **The time of the row [Anderson1990Rendezvous]**: at most `c n + O(1)` for every `n`, with
`c = 0.82888…` (`awCoeff`), in the measures of the model. -/
theorem anderson1990_locations_time : ∃ C : ℝ, ∀ w : LocationsWorld,
    model_locations.timeBounded awAlgo w ∧
      model_locations.cost awAlgo w ≤ awCoeff * model_locations.size w + C := by
  refine ⟨awConst, fun w => ⟨awAlgo_solves w, ?_⟩⟩
  have h := andersonWeber_expectedTime_le w.pos
  have h0 : 0 ≤ awCoeff * ((w.others : ℝ) + 1) + awConst := by
    have := awCoeff_bounds.1
    have := missConst_ge
    unfold awConst; positivity
  have := ENNReal.toReal_le_of_le_ofReal h0 h
  simpa [model_locations, awAlgo] using this

/-- `c < 0.8289`: the coefficient of the row [Anderson1990Rendezvous], rounded up. -/
theorem awCoeff_lt : awCoeff < 0.8289 := by
  obtain ⟨h1, -⟩ := exp_neg_one_bounds
  have h2 := awCoeff_sq
  have h3 := awCoeff_bounds
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h3.1.le),
    mul_pos (sub_pos.2 h1) (sub_pos.2 (h3.2.trans (by norm_num : (0.829 : ℝ) < 1)))]

/-- **The survey's row [Anderson1990Rendezvous]**, with its bound `0.8289 n + o(n)` since 26 Dec
2026. -/
theorem anderson1990_locations_row :
    Claims.symmetric_rendezvous_search.obligation_Anderson1990Rendezvous_locations_0
      model_locations model_locations_assumptions := by
  obtain ⟨C, h⟩ := anderson1990_locations_time
  refine ⟨C, awAlgo, trivial, trivial, trivial, ⟨⟨1, one_pos⟩, trivial, trivial⟩,
    fun w _ _ => ⟨awAlgo_solves w, (h w).2.trans ?_⟩⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right awCoeff_lt.le (Nat.cast_nonneg _)) C

theorem tendsto_const_div (C : ℝ) : Tendsto (fun m : ℕ => C / ((m : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- **[Cembrano2026Asymptotics], Lemma 2 (p. 7), for the waiting probability `θ`**: the expected
time of the Anderson-Weber strategy divided by `n` tends to `c`. -/
theorem anderson1990_locations_limit :
    Tendsto (fun m : ℕ => (expectedTime (andersonWeber awWait m)).toReal / ((m : ℝ) + 1)) atTop
      (𝓝 awCoeff) := by
  have hc := awCoeff_bounds.1
  have l1 : Tendsto (fun m : ℕ => awCoeff - (2 * tourConst + 1) / ((m : ℝ) + 1)) atTop
      (𝓝 awCoeff) := by
    simpa using (tendsto_const_nhds (x := awCoeff)).sub (tendsto_const_div (2 * tourConst + 1))
  have l2 : Tendsto (fun m : ℕ => awCoeff + awConst / ((m : ℝ) + 1)) atTop (𝓝 awCoeff) := by
    simpa using (tendsto_const_nhds (x := awCoeff)).add (tendsto_const_div awConst)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (andersonWeber_expectedTime_le hm)
    have h := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (le_andersonWeber_expectedTime hm)
    rw [le_div_iff₀ m0, sub_mul, div_mul_cancel₀ _ m0.ne']
    exact h
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h0 : 0 ≤ awCoeff * ((m : ℝ) + 1) + awConst := by
      have := missConst_ge
      unfold awConst; positivity
    have h := ENNReal.toReal_le_of_le_ofReal h0 (andersonWeber_expectedTime_le hm)
    rw [div_le_iff₀ m0, add_mul, div_mul_cancel₀ _ m0.ne']
    exact h

/-! ### [Cembrano2026Asymptotics] -/

/-- The algorithm `S_δ` with `δ = 1/200`. -/
noncomputable def twoBlockAlgo : (m : ℕ) → Strategy m := fun m =>
  twoBlock m (m / 200) (Nat.div_le_self _ _)

theorem twoBlockAlgo_solves (w : LocationsWorld) : model_locations.Solves twoBlockAlgo w :=
  lt_of_le_of_lt (twoBlock_expectedTime_le w.pos) ENNReal.ofReal_lt_top

theorem twoBlockAlgo_cost_le (w : LocationsWorld) : model_locations.cost twoBlockAlgo w ≤
    (awCoeff - 1 / 400000) * model_locations.size w + (openConst + 1) := by
  have h := twoBlock_expectedTime_le w.pos
  have hK : 0 ≤ openConst := by
    have := missConst_ge
    unfold openConst awConst; positivity
  have h0 : 0 ≤ (awCoeff - 1 / 400000) * ((w.others : ℝ) + 1) + (openConst + 1) := by
    have hc : 0 ≤ awCoeff - 1 / 400000 := by have := awCoeff_bounds.1; linarith
    positivity
  have := ENNReal.toReal_le_of_le_ofReal h0 h
  simpa [model_locations, twoBlockAlgo] using this

/-- **The time of the row [Cembrano2026Asymptotics]**: at most `c' n + O(1)` for every `n`, with a
coefficient `c' < c`, in the measures of the model. -/
theorem cembrano2026Asymptotics_locations_time : ∃ c' C : ℝ, c' < awCoeff ∧
    ∀ w : LocationsWorld, model_locations.timeBounded twoBlockAlgo w ∧
      model_locations.cost twoBlockAlgo w ≤ c' * model_locations.size w + C :=
  ⟨awCoeff - 1 / 400000, openConst + 1, by linarith,
    fun w => ⟨twoBlockAlgo_solves w, twoBlockAlgo_cost_le w⟩⟩

/-- **The survey's row [Cembrano2026Asymptotics]**, with its bound since 26 Dec 2026: a coefficient below
that of Anderson and Weber. -/
theorem cembrano2026Asymptotics_locations_row :
    Claims.symmetric_rendezvous_search.obligation_Cembrano2026Asymptotics_locations_2
      model_locations model_locations_assumptions := by
  refine ⟨awCoeff - 1 / 400000, openConst + 1, ?_, twoBlockAlgo, trivial, trivial, trivial,
    ⟨⟨1, one_pos⟩, trivial, trivial⟩, fun w _ _ => ⟨twoBlockAlgo_solves w, ?_⟩⟩
  · show awCoeff - 1 / 400000 < awCoeff
    linarith
  · exact twoBlockAlgo_cost_le w

/-- **[Cembrano2026Asymptotics], Theorem 1 (p. 3)**: `lim sup R_n / n < c`, where `R_n` is the least
expected meeting time on `n = m + 1` locations.  With `anderson1990_locations_limit`, the
Anderson-Weber strategy is not optimal in the limit. -/
theorem cembrano2026Asymptotics_theorem1 :
    limsup (fun m : ℕ => optimalTime m / ((m + 1 : ℕ) : ℝ≥0∞)) atTop < ENNReal.ofReal awCoeff := by
  have hc := awCoeff_bounds.1
  have h1 : limsup (fun m : ℕ => optimalTime m / ((m + 1 : ℕ) : ℝ≥0∞)) atTop ≤
      ENNReal.ofReal (awCoeff - 1 / 800000) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    have hK := (tendsto_const_div (openConst + 1)).eventually_le_const
      (show (0 : ℝ) < 1 / 800000 by norm_num)
    filter_upwards [eventually_ge_atTop 1, hK] with m hm hK
    refine ENNReal.div_le_of_le_mul ?_
    have m0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : optimalTime m ≤ _ := (iInf_le _ _).trans (twoBlock_expectedTime_le hm)
    refine h2.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ m0] at hK
    push_cast
    linarith
  refine lt_of_le_of_lt h1 ?_
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

/-! ### [Cembrano2026Faster] -/

theorem awWait_lt_one : (awWait : ℝ) < 1 := by
  have h : (awWait : ℝ) = awWaitR := rfl
  have := awWaitR_bounds.2
  rw [h]; linarith

/-- First-Same-or-Different with the waiting probability `θ` for `n ≥ 4`, where it is defined, and
the Anderson-Weber strategy for `n = 2, 3`. -/
noncomputable def fsdAlgo : (m : ℕ) → Strategy m := fun m =>
  if hm : 3 ≤ m then firstSameOrDifferent awWait m hm else awAlgo m

/-- It is never slower than the Anderson-Weber strategy. -/
theorem fsdAlgo_le (m : ℕ) : expectedTime (fsdAlgo m) ≤ expectedTime (awAlgo m) := by
  unfold fsdAlgo
  by_cases hm : 3 ≤ m
  · rw [dite_eq_left hm]
    rcases Nat.eq_or_lt_of_le hm with rfl | h4
    · exact le_self_add.trans (cembrano2026Faster_theorem1_four awWait_lt_one).le
    · exact le_self_add.trans (cembrano2026Faster_theorem1 h4 awWait_lt_one)
  · rw [dite_eq_right hm]

theorem fsdAlgo_solves (w : LocationsWorld) : model_locations.Solves fsdAlgo w :=
  lt_of_le_of_lt (fsdAlgo_le w.others) (awAlgo_solves w)

/-- **The time of the row [Cembrano2026Faster]**, in the measures of the model: for `n ≥ 5` at least
`483 (1 - θ)⁶ / (n - 1)⁸` below the time of the Anderson-Weber strategy. -/
theorem cembrano2026Faster_locations_time (w : LocationsWorld) (hw : 4 ≤ w.others) :
    model_locations.timeBounded fsdAlgo w ∧
      model_locations.cost fsdAlgo w ≤ model_locations.cost awAlgo w -
        483 * (1 - (awWait : ℝ)) ^ 6 / ((model_locations.size w : ℝ) - 1) ^ 8 := by
  refine ⟨fsdAlgo_solves w, ?_⟩
  have h : expectedTime (fsdAlgo w.others) +
      ENNReal.ofReal (483 * (1 - (awWait : ℝ)) ^ 6 / (w.others : ℝ) ^ 8) ≤
        expectedTime (awAlgo w.others) := by
    unfold fsdAlgo
    rw [dite_eq_left (by omega : 3 ≤ w.others)]
    exact cembrano2026Faster_theorem1 hw awWait_lt_one
  have hω : (0 : ℝ) ≤ 1 - (awWait : ℝ) := by have := awWait_lt_one; linarith
  have h2 := ENNReal.toReal_mono (awAlgo_solves w).ne h
  rw [ENNReal.toReal_add (fsdAlgo_solves w).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h2
  have e : ((model_locations.size w : ℝ) - 1) = w.others := by
    simp [model_locations]
  rw [e]
  exact le_sub_iff_add_le.mpr h2

/-- **The survey's row [Cembrano2026Faster]**, with its bound `T_AW - Ω(n⁻⁸)` for `n ≥ 4` since 26 Dec
2026; the strategy it is compared with is `awAlgo`. -/
theorem cembrano2026Faster_locations_row :
    Claims.symmetric_rendezvous_search.obligation_Cembrano2026Faster_locations_3
      model_locations model_locations_assumptions (andersonWeber awWait) := by
  have hθ := awWait_lt_one
  have hω : (0 : ℝ) < 1 - (awWait : ℝ) := by linarith
  set θ : ℝ := (awWait : ℝ) with hθe
  have hθ0 : 0 ≤ θ := awWait.2.1
  have hd : 0 < 8 - (3 * θ ^ 2 - 2 * θ + 1) ^ 3 := by
    have h1 : 0 ≤ 3 * θ ^ 2 - 2 * θ + 1 := by nlinarith [sq_nonneg (3 * θ - 1)]
    have h2 : 3 * θ ^ 2 - 2 * θ + 1 < 2 := by nlinarith
    have := pow_lt_pow_left₀ h2 h1 (by norm_num : (3 : ℕ) ≠ 0)
    linarith
  have hg4 : 0 < 8 * (1 - θ) ^ 6 / (81 * (8 - (3 * θ ^ 2 - 2 * θ + 1) ^ 3)) := by positivity
  refine ⟨min (8 * (1 - θ) ^ 6 / (81 * (8 - (3 * θ ^ 2 - 2 * θ + 1) ^ 3))) (483 * (1 - θ) ^ 6),
    lt_min hg4 (by positivity), fsdAlgo, trivial, trivial, trivial,
    ⟨⟨3, by norm_num⟩, trivial, le_rfl⟩, fun w _ hw => ⟨fsdAlgo_solves w, ?_⟩⟩
  have hw3 : 3 ≤ w.others := Nat.le_of_succ_le_succ hw
  show model_locations.cost fsdAlgo w ≤ model_locations.cost awAlgo w - _
  rcases Nat.eq_or_lt_of_le hw3 with h3 | h4
  · have h : expectedTime (fsdAlgo w.others) + ENNReal.ofReal
        (8 * (1 - θ) ^ 6 / (81 * (8 - (3 * θ ^ 2 - 2 * θ + 1) ^ 3))) =
          expectedTime (awAlgo w.others) := by
      rw [← h3]
      unfold fsdAlgo
      rw [dite_eq_left le_rfl]
      exact cembrano2026Faster_theorem1_four hθ
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (fsdAlgo_solves w).ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hg4.le] at h2
    have h5 : min (8 * (1 - θ) ^ 6 / (81 * (8 - (3 * θ ^ 2 - 2 * θ + 1) ^ 3)))
        (483 * (1 - θ) ^ 6) / (model_locations.size w : ℝ) ^ 8 ≤
          8 * (1 - θ) ^ 6 / (81 * (8 - (3 * θ ^ 2 - 2 * θ + 1) ^ 3)) := by
      refine (div_le_self (lt_min hg4 (by positivity)).le ?_).trans (min_le_left _ _)
      exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4).trans hw)
    have h6 : model_locations.cost awAlgo w = (expectedTime (awAlgo w.others)).toReal := rfl
    have h7 : model_locations.cost fsdAlgo w = (expectedTime (fsdAlgo w.others)).toReal := rfl
    rw [h6, h7]
    linarith
  · refine (cembrano2026Faster_locations_time w h4).2.trans (sub_le_sub_left ?_ _)
    have e : ((model_locations.size w : ℝ) - 1) = w.others := by simp [model_locations]
    have e0 : (0 : ℝ) < w.others := by exact_mod_cast (by omega : 0 < w.others)
    have e1 : (model_locations.size w : ℝ) = (w.others : ℝ) + 1 := by linarith
    rw [e, e1]
    exact div_le_div₀ (by positivity) (min_le_right _ _) (by positivity) (by gcongr; linarith)

/-! ### [Du2026Anderson] -/

/-- **PROVED in `LocationsPartialTours.lean`** (`du2026Anderson_upper`): the upper end of [Du2026Anderson], Theorem 1.1, `lim sup M_n / n ≤ U`, with the
decimal of the paper's abstract.  The paper proves it with 32 private groups of locations and a
computer-checked certificate. -/
def Du2026AndersonUpper : Prop :=
  limsup (fun m : ℕ => optimalTime m / ((m + 1 : ℕ) : ℝ≥0∞)) atTop ≤
    ENNReal.ofReal 0.828459808205238

/-- The model separates algorithms: one admitted instance, one solver, one failing algorithm. -/
theorem model_locations_distinguishes : ∃ w : LocationsWorld,
    model_locations.admits awAlgo w ∧ model_locations.Solves awAlgo w ∧
      ¬ model_locations.Solves stayHome w :=
  ⟨⟨1, one_pos⟩, trivial, awAlgo_solves _, fun h => (ne_of_lt h) (stayHome_expectedTime one_pos)⟩

end MobilityMatters.Survey.SymmetricRendezvousSearch.Locations
