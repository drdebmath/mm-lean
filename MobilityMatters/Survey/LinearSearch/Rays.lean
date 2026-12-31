module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.Models.Common
public import MobilityMatters.Survey.LinearSearch.Models.Rays
public import MobilityMatters.Formalization.Claims.LinearSearch.Rays
public import MobilityMatters.Techniques.Search.Star

@[expose] public section

/-!
# One robot on `m` rays: the cyclic geometric strategy [BaezaYates1993Searching]

The restored upper bound is the competitive ratio

`1 + 2 · m^m / (m − 1)^{m − 1}`,

with `m = realParam .rays`. The strategy is the generalised linear spiral: on
the star of `m ≥ 2` rays, stage `j = 0, 1, …` walks out along ray `j mod m` to
depth `α^j` and back to the origin, where `α = m / (m − 1)`.

The time to reach a target at distance `D` on ray `ρ`, on the first stage `j ≡ ρ`
with `α^j ≥ D`, is `2(α^j − 1)/(α − 1) + D`. That is at most

`D · (1 + 2 α^m / (α − 1))`,

and `2 α^m / (α − 1) = 2 m^m / (m − 1)^{m − 1}`. The trajectory depends only on
`m`, which is part of the shape, so the strategy does not read the ray or the
distance of the target.

The matching lower bound is proved in `RaysLower.lean`.  (Until 11 Nov 2026 `SameShape` included
`ray` and `radius`, which determine the target on the star, so a strategy could walk straight
to the target and the lower bound was false as generated; the shape no longer has them,
`proof/plane-fcom-keep-terminate.md` §12.  This strategy never read them.)
At each generated variant used here, the migrated helper statements over
parts are definitionally equal to the reference-engine statements. Generated
survey row statements and their statuses are unchanged.
The elementary facts on the points of the star (`rayPoint_zero`, `dist_rayPoint_same`,
`dist_rayPoint_zero`) are in the shared module `Techniques/Search/Star.lean` (hub task 447).
-/

namespace MobilityMatters.Survey.LinearSearch.Rays

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Search
open MobilityMatters.Survey.LinearSearch.Models

noncomputable section

/-! ### The expansion and the survey's ratio -/

/-- The expansion `α = m / (m − 1)` of the cyclic strategy. -/
def expansion (m : ℕ) : ℝ := (m : ℝ) / ((m : ℝ) - 1)

/-- The survey's ratio `1 + 2 m^m / (m − 1)^{m − 1}`, and `0` for `m < 2`. -/
def rayRatio (m : ℕ) : ℝ :=
  if m ≤ 1 then 0 else
    (1 : ℝ) + (2 : ℝ) * (m : ℝ) ^ (m : ℝ) / ((m : ℝ) - 1) ^ ((m : ℝ) - 1)

/-- The expansion `expansion m = m / (m - 1)` exceeds `1` whenever `m ≥ 2`. The hypothesis `hm` gives `(m : ℝ) > 1`, so the denominator `(m : ℝ) - 1` is positive and smaller than `m`. -/
lemma expansion_gt_one {m : ℕ} (hm : 2 ≤ m) : 1 < expansion m := by
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hd : 0 < (m : ℝ) - 1 := by linarith
  unfold expansion
  rw [one_lt_div hd]
  linarith

/-- For `m ≥ 2`, subtracting `1` from the expansion `expansion m = m / (m - 1)` leaves the reciprocal `1 / ((m : ℝ) - 1)`. The hypothesis `hm` makes `(m : ℝ) - 1` nonzero, so the subtraction can be rewritten by clearing the denominator. -/
lemma expansion_sub_one {m : ℕ} (hm : 2 ≤ m) :
    expansion m - 1 = 1 / ((m : ℝ) - 1) := by
  have hb : (m : ℝ) - 1 ≠ 0 := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    linarith
  unfold expansion
  field_simp [hb]
  ring

/-- `2 α^m / (α − 1)` is the survey's sum `2 m^m / (m − 1)^{m − 1}`. -/
lemma expansion_ratio {m : ℕ} (hm : 2 ≤ m) :
    expansion m ^ m / (expansion m - 1) =
      (m : ℝ) ^ (m : ℝ) / ((m : ℝ) - 1) ^ ((m : ℝ) - 1) := by
  have h1 : 1 ≤ m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hpos : 0 < (m : ℝ) - 1 := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hb : (m : ℝ) - 1 ≠ 0 := ne_of_gt hpos
  have hα : expansion m = (m : ℝ) / ((m : ℝ) - 1) := rfl
  have hsub : expansion m - 1 = 1 / ((m : ℝ) - 1) := expansion_sub_one hm
  have hnum : (m : ℝ) ^ m = (m : ℝ) ^ (m : ℝ) :=
    (Real.rpow_natCast (m : ℝ) m).symm
  have hden : ((m : ℝ) - 1) ^ (m - 1) = ((m : ℝ) - 1) ^ ((m : ℝ) - 1) := by
    calc ((m : ℝ) - 1) ^ (m - 1)
        = ((m : ℝ) - 1) ^ ((m - 1 : ℕ) : ℝ) :=
          (Real.rpow_natCast ((m : ℝ) - 1) (m - 1)).symm
      _ = ((m : ℝ) - 1) ^ ((m : ℝ) - 1) := by rw [hcast]
  calc expansion m ^ m / (expansion m - 1)
      = ((m : ℝ) / ((m : ℝ) - 1)) ^ m / (1 / ((m : ℝ) - 1)) := by rw [hsub, hα]
    _ = ((m : ℝ) ^ m / ((m : ℝ) - 1) ^ m) / (1 / ((m : ℝ) - 1)) := by rw [div_pow]
    _ = ((m : ℝ) ^ m / ((m : ℝ) - 1) ^ m) * ((m : ℝ) - 1) := by
        field_simp [hb]
    _ = (m : ℝ) ^ m / ((m : ℝ) - 1) ^ (m - 1) := by
        have hpow : ((m : ℝ) - 1) ^ m =
            ((m : ℝ) - 1) ^ (m - 1) * ((m : ℝ) - 1) := by
          rw [← pow_succ, Nat.sub_add_cancel h1]
        rw [hpow]
        field_simp [hb]
    _ = (m : ℝ) ^ (m : ℝ) / ((m : ℝ) - 1) ^ ((m : ℝ) - 1) := by rw [hnum, hden]

/-- For `m ≥ 2`, the survey ratio `rayRatio m` is rewritten in terms of the expansion `α = expansion m` as `1 + 2 * α ^ m / (α - 1)`. The hypothesis `hm` takes the `m > 1` branch of the definition of `rayRatio` and lets `expansion_ratio` convert the sum `2 * m ^ (m : ℝ) / (m - 1) ^ ((m : ℝ) - 1)`. -/
lemma rayRatio_eq {m : ℕ} (hm : 2 ≤ m) :
    rayRatio m = 1 + 2 * expansion m ^ m / (expansion m - 1) := by
  have hnot : ¬ m ≤ 1 := by omega
  rw [rayRatio, ite_eq_right hnot]
  have h := expansion_ratio hm
  have h2 : (2 : ℝ) * (m : ℝ) ^ (m : ℝ) / ((m : ℝ) - 1) ^ ((m : ℝ) - 1) =
      2 * (expansion m ^ m / (expansion m - 1)) := by
    calc (2 : ℝ) * (m : ℝ) ^ (m : ℝ) / ((m : ℝ) - 1) ^ ((m : ℝ) - 1)
        = 2 * ((m : ℝ) ^ (m : ℝ) / ((m : ℝ) - 1) ^ ((m : ℝ) - 1)) := by ring
      _ = 2 * (expansion m ^ m / (expansion m - 1)) := by rw [← h]
  have h3 : 2 * (expansion m ^ m / (expansion m - 1)) =
      2 * expansion m ^ m / (expansion m - 1) := by ring
  rw [h2, h3]

/-! ### Stages -/

/-- Depth of stage `j`: `α^j`. -/
def depth (m j : ℕ) : ℝ := expansion m ^ j

/-- Time at which stage `j` starts: `2 (α^j − 1) / (α − 1)`. -/
def stageStart (m j : ℕ) : ℝ :=
  2 * (depth m j - 1) / (expansion m - 1)

/-- The depth of stage `j` for `m ≥ 2`, `depth m j = expansion m ^ j`, is positive. This follows from `expansion m > 1`, hence `expansion m > 0`, and positivity of a power. -/
lemma depth_pos {m j : ℕ} (hm : 2 ≤ m) : 0 < depth m j := by
  unfold depth
  exact pow_pos (by linarith [expansion_gt_one hm]) _

/-- For `m ≥ 2`, the depth of every stage `j` is at least `1`: `depth m j = expansion m ^ j` with base `expansion m ≥ 1`, so the power is at least `1 ^ j = 1`. -/
lemma one_le_depth {m j : ℕ} (hm : 2 ≤ m) : 1 ≤ depth m j := by
  unfold depth
  exact one_le_pow₀ (le_of_lt (expansion_gt_one hm))

/-- Stage `0` has depth `1` when `m ≥ 2`: `depth m 0 = expansion m ^ 0 = 1`. The hypothesis `hm` is not needed for the power computation but is kept for uniformity with the other stage facts. -/
lemma depth_zero {m : ℕ} (hm : 2 ≤ m) : depth m 0 = 1 := by
  unfold depth
  rw [pow_zero]

/-- Depths multiply when stage indices add: `depth m (a + b) = depth m a * depth m b`, because `depth m j = expansion m ^ j` and powers add exponents. No hypothesis on `m` is needed, since this is just `pow_add` for the expansion. -/
lemma depth_add {m a b : ℕ} : depth m (a + b) = depth m a * depth m b := by
  unfold depth
  rw [pow_add]

/-- Stage `0` starts at time `0` for `m ≥ 2`: `stageStart m 0 = 2 * (depth m 0 - 1) / (expansion m - 1) = 0` because `depth m 0 = 1`. -/
lemma stageStart_zero {m : ℕ} (hm : 2 ≤ m) : stageStart m 0 = 0 := by
  unfold stageStart
  rw [depth_zero hm]
  simp

/-- For `m ≥ 2`, the start of the next stage is the start of stage `j` plus the length `2 * depth m j` of stage `j` (out to depth `depth m j` and back). The hypothesis makes `expansion m - 1` nonzero and gives `depth m (j + 1) = expansion m * depth m j`. -/
lemma stageStart_succ {m j : ℕ} (hm : 2 ≤ m) :
    stageStart m (j + 1) = stageStart m j + 2 * depth m j := by
  unfold stageStart depth
  have hd : expansion m - 1 ≠ 0 := by linarith [expansion_gt_one hm]
  have hpow : expansion m ^ (j + 1) = expansion m ^ j * expansion m := by rw [pow_succ]
  field_simp [hd]
  ring

/-- For `m ≥ 2`, every stage starts at a nonnegative time. The numerator of `stageStart m j = 2 * (depth m j - 1) / (expansion m - 1)` is nonnegative because `depth m j ≥ 1`, and the denominator is nonnegative because `expansion m > 1`. -/
lemma stageStart_nonneg {m j : ℕ} (hm : 2 ≤ m) : 0 ≤ stageStart m j := by
  unfold stageStart
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_depth hm)))
    (sub_nonneg.mpr (le_of_lt (expansion_gt_one hm)))

/-- For `m ≥ 2`, stage start times are monotone in the stage index: if `i ≤ j` then `stageStart m i ≤ stageStart m j`. This follows by iterating `stageStart_succ`, which advances by the nonnegative quantity `2 * depth m j`. -/
lemma stageStart_mono {m : ℕ} (hm : 2 ≤ m) {i j : ℕ} (hij : i ≤ j) :
    stageStart m i ≤ stageStart m j := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hij
  subst hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, stageStart_succ hm]
    have ih' : stageStart m i ≤ stageStart m (i + k) := ih (Nat.le_add_right i k)
    linarith [ih', depth_pos (j := i + k) hm]

/-- Some stage starts after `t`, because `α^n` is unbounded. -/
theorem exists_stage (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : ∃ j, t < stageStart m (j + 1) := by
  have hα : 1 < expansion m := expansion_gt_one hm
  have hden : 0 < expansion m - 1 := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 + (|t| + 1) * (expansion m - 1)) hα
  have hn0 : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hn
    have : (0 : ℝ) < (|t| + 1) * (expansion m - 1) := by positivity
    linarith
  refine ⟨n - 1, ?_⟩
  have hidx : n - 1 + 1 = n := by omega
  rw [hidx]
  unfold stageStart depth
  rw [lt_div_iff₀ hden]
  have habs : t * (expansion m - 1) ≤ |t| * (expansion m - 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self t) hden.le
  have hpad : |t| * (expansion m - 1) ≤ (|t| + 1) * (expansion m - 1) := by
    nlinarith
  have hpow : (|t| + 1) * (expansion m - 1) < expansion m ^ n - 1 := by
    linarith
  have hpos : 0 < expansion m ^ n - 1 := by
    have hnn : (0 : ℝ) ≤ (|t| + 1) * (expansion m - 1) :=
      mul_nonneg (by linarith [abs_nonneg t]) hden.le
    linarith
  have hdouble : expansion m ^ n - 1 < 2 * (expansion m ^ n - 1) := by
    linarith
  linarith

/-- The stage that contains the time `t`: the least `j` with `t < stageStart (j+1)`. -/
def stageIdx (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : ℕ :=
  Nat.find (exists_stage m hm t)

/-- The defining property of `stageIdx m hm t`, the least index `j` with `t < stageStart m (j + 1)`: stage `stageIdx m hm t` has not yet finished by time `t`, i.e. `t < stageStart m (stageIdx m hm t + 1)`. The hypothesis `hm` provides the existence of such a stage, `exists_stage`. -/
lemma stageIdx_spec {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    t < stageStart m (stageIdx m hm t + 1) :=
  Nat.find_spec (exists_stage m hm t)

/-- For `m ≥ 2` and a nonnegative time `t`, the stage containing `t`, `stageIdx m hm t`, has already started: `stageStart m (stageIdx m hm t) ≤ t`. The hypothesis `hm` supplies `stageIdx` (via `exists_stage`), and `ht` excludes negative times, for which the statement need not hold. -/
lemma stageStart_le_stageIdx {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    stageStart m (stageIdx m hm t) ≤ t := by
  by_cases h0 : stageIdx m hm t = 0
  · rw [h0, stageStart_zero hm]
    exact ht
  · have hpred : stageIdx m hm t - 1 < stageIdx m hm t := by
      have : 0 < stageIdx m hm t := by omega
      omega
    have hnot := Nat.find_min (exists_stage m hm t) hpred
    have hidx : stageIdx m hm t - 1 + 1 = stageIdx m hm t := by omega
    rw [hidx] at hnot
    exact le_of_not_gt hnot

/-- For `m ≥ 2` and `0 ≤ t`, a stage `j` is the stage containing `t`, `stageIdx m hm t = j`, exactly when `t` lies in the half-open interval `[stageStart m j, stageStart m (j + 1))`: `h1` says `j` has started and `h2` says stage `j + 1` has not started yet. -/
lemma stageIdx_eq {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) (j : ℕ)
    (h1 : stageStart m j ≤ t) (h2 : t < stageStart m (j + 1)) :
    stageIdx m hm t = j := by
  have hspec := stageIdx_spec hm t
  have hle := stageStart_le_stageIdx hm ht
  rcases Nat.lt_trichotomy (stageIdx m hm t) j with h | h | h
  · exfalso
    have hmono := stageStart_mono hm (Nat.succ_le_of_lt h)
    linarith
  · exact h
  · exfalso
    have hnot := Nat.find_min (exists_stage m hm t) h
    linarith [le_of_not_gt hnot]

/-- For `m ≥ 2`, the stage index is monotone in time: if `0 ≤ s` and `s ≤ t` then `stageIdx m hm s ≤ stageIdx m hm t`. The hypothesis `hs` places `s` (hence `t`) in the nonnegative region where `stageStart_le_stageIdx` applies. -/
lemma stageIdx_mono {m : ℕ} (hm : 2 ≤ m) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    stageIdx m hm s ≤ stageIdx m hm t := by
  by_contra hlt
  push Not at hlt
  have hspec := stageIdx_spec hm t
  have hmono := stageStart_mono hm (Nat.succ_le_of_lt hlt)
  have hsle := stageStart_le_stageIdx hm hs
  linarith

/-- For `m ≥ 2` and `0 ≤ t`, the elapsed time `t - stageStart m j` in the containing stage `j = stageIdx m hm t` lies in `[0, 2 * depth m j)`: it is nonnegative by `stageStart_le_stageIdx`, and strictly less than the stage length `2 * depth m j` (out to depth `depth m j` and back) by `stageIdx_spec` and `stageStart_succ`. -/
lemma stage_local {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    let j := stageIdx m hm t
    0 ≤ t - stageStart m j ∧ t - stageStart m j < 2 * depth m j := by
  refine ⟨?_, ?_⟩
  · exact sub_nonneg.mpr (stageStart_le_stageIdx hm ht)
  · have hspec := stageIdx_spec hm t
    rw [stageStart_succ hm] at hspec
    linarith

/-! ### Radius along a stage, and the point on the star -/

/-- The tent map of a stage of depth `d`: out to `d`, then back to the origin. -/
def tent (d τ : ℝ) : ℝ := d - |τ - d|

/-- The outgoing leg of the tent map `tent d τ = d - |τ - d|`: while `τ ≤ d`, before the turning point at depth `d`, the radius is just the elapsed time `τ`. -/
lemma tent_out {d τ : ℝ} (h : τ ≤ d) : tent d τ = τ := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]
  ring

/-- The returning leg of the tent map `tent d τ = d - |τ - d|`: once `d ≤ τ`, the radius decreases linearly from `d` back toward `0`, as `2 * d - τ`. -/
lemma tent_back {d τ : ℝ} (h : d ≤ τ) : tent d τ = 2 * d - τ := by
  unfold tent
  rw [abs_of_nonneg (by linarith)]
  ring

/-- The tent map `tent d τ` is nonnegative when `0 ≤ τ` and `τ ≤ 2 * d`, i.e. while the stage of depth `d` is in progress: on the outgoing leg (`τ ≤ d`) it equals `τ`, and on the returning leg it equals `2 * d - τ ≥ 0`. -/
lemma tent_nonneg {d τ : ℝ} (h0 : 0 ≤ τ) (h2 : τ ≤ 2 * d) : 0 ≤ tent d τ := by
  by_cases h : τ ≤ d
  · rw [tent_out h]; exact h0
  · rw [tent_back (le_of_not_ge h)]; linarith

/-- For `0 ≤ τ`, the tent map `tent d τ` never exceeds the elapsed time `τ`: it equals `τ` on the outgoing leg and `2 * d - τ ≤ τ` on the returning leg (where `d ≤ τ`). -/
lemma tent_le_arg {d τ : ℝ} (h0 : 0 ≤ τ) : tent d τ ≤ τ := by
  by_cases h : τ ≤ d
  · rw [tent_out h]
  · rw [tent_back (le_of_not_ge h)]; linarith

/-- The tent map `tent d τ` is at most the remaining time `2 * d - τ` in the stage of depth `d`: it equals that on the returning leg (`d ≤ τ`) and is `τ ≤ 2 * d - τ` on the outgoing leg (`τ ≤ d`). No hypothesis on `d` or `τ` is needed. -/
lemma tent_le_remain {d τ : ℝ} : tent d τ ≤ 2 * d - τ := by
  by_cases h : τ ≤ d
  · rw [tent_out h]; linarith
  · rw [tent_back (le_of_not_ge h)]

/-- The tent map `tent d ·` is 1-Lipschitz in its time argument: `|tent d a - tent d b| ≤ |a - b|` for any times `a` and `b`, since `tent` is built from `|· - d|` by negation and translation. -/
lemma tent_lip (d a b : ℝ) : |tent d a - tent d b| ≤ |a - b| := by
  unfold tent
  have hsub : (d - |a - d|) - (d - |b - d|) = |b - d| - |a - d| := by ring
  rw [hsub]
  exact (abs_abs_sub_abs_le_abs_sub (b - d) (a - d)).trans <| by
    rw [show (b - d) - (a - d) = b - a by ring, abs_sub_comm]

/-- Distance from the origin during the stage that contains `t`. -/
def stageRadius (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : ℝ :=
  if ht : 0 ≤ t then
    tent (depth m (stageIdx m hm t)) (t - stageStart m (stageIdx m hm t))
  else 0

/-- The distance from the origin, `stageRadius m hm t`, is nonnegative for `m ≥ 2` at every time `t`. For `t ≥ 0` it is `tent (depth m (stageIdx m hm t)) (t - stageStart m (stageIdx m hm t))`, nonnegative by `stage_local` and `tent_nonneg`; for `t < 0` it is defined as `0`. -/
lemma stageRadius_nonneg {m : ℕ} (hm : 2 ≤ m) (t : ℝ) : 0 ≤ stageRadius m hm t := by
  unfold stageRadius
  split_ifs with ht
  · have hloc := stage_local hm ht
    exact tent_nonneg hloc.1 (le_of_lt hloc.2)
  · exact le_rfl

/-- For `m ≥ 2` and `0 ≤ t`, the radius `stageRadius m hm t` is at most the elapsed time `t - stageStart m (stageIdx m hm t)` in the containing stage: this is `tent_le_arg` applied to the local elapsed time, which `stage_local` shows is nonnegative. -/
lemma stageRadius_le_elapsed {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    stageRadius m hm t ≤ t - stageStart m (stageIdx m hm t) := by
  unfold stageRadius
  simp only [ht, dite_true]
  exact tent_le_arg (stage_local hm ht).1

lemma stageRadius_le_remain {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    stageRadius m hm t ≤ stageStart m (stageIdx m hm t + 1) - t := by
  have hsucc := stageStart_succ (j := stageIdx m hm t) hm
  unfold stageRadius
  simp only [ht, dite_true]
  have := tent_le_remain (d := depth m (stageIdx m hm t))
    (τ := t - stageStart m (stageIdx m hm t))
  linarith

/- `rayPoint_zero`, `dist_rayPoint_same`, `dist_rayPoint_zero`: the one copy is
`Techniques/Search/Star.lean` (hub task 447), re-exported here under the old names. -/
export MobilityMatters.Techniques.Search.Star (rayPoint_zero dist_rayPoint_same dist_rayPoint_zero)

/-- Position at time `t` on the star of `m` rays. For `m < 2` or `t < 0`, the origin. -/
def spiralPos (m : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if hm : 2 ≤ m then
    if ht : 0 ≤ t then
      rayPoint m (stageIdx m hm t % m) (stageRadius m hm t)
    else 0
  else 0

lemma spiralPos_zero {m : ℕ} (hm : 2 ≤ m) : spiralPos m 0 = 0 := by
  have hidx : stageIdx m hm 0 = 0 := by
    apply stageIdx_eq hm (le_rfl : (0 : ℝ) ≤ 0) 0
    · rw [stageStart_zero hm]
    · rw [stageStart_succ hm, stageStart_zero hm, depth_zero hm]
      norm_num
  have hrad : stageRadius m hm 0 = 0 := by
    unfold stageRadius
    simp only [le_rfl, dite_true, hidx, sub_zero, depth_zero hm, stageStart_zero hm]
    rw [tent_out (by norm_num : (0 : ℝ) ≤ 1)]
  rw [spiralPos, dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true (le_rfl : (0 : ℝ) ≤ 0)), hidx, hrad, Nat.zero_mod,
    rayPoint_zero]

lemma spiralPos_mem {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    spiralPos m t ∈ starPlane m := by
  rw [spiralPos, dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true ht)]
  exact ⟨stageIdx m hm t % m, stageRadius m hm t, rfl, stageRadius_nonneg hm t⟩

lemma spiralPos_speed {m : ℕ} (hm : 2 ≤ m) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (spiralPos m s) (spiralPos m t) ≤ t - s := by
  have ht : 0 ≤ t := le_trans hs hst
  rw [spiralPos, spiralPos, dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true ht)]
  have hmono := stageIdx_mono hm hs hst
  rcases eq_or_lt_of_le hmono with heq | hlt
  · rw [heq, dist_rayPoint_same]
    unfold stageRadius
    simp only [hs, ht, dite_true, heq]
    set d := depth m (stageIdx m hm t)
    set a := s - stageStart m (stageIdx m hm t)
    set b := t - stageStart m (stageIdx m hm t)
    have hab : |a - b| = t - s := by
      have : a - b = s - t := by ring
      rw [this, abs_of_nonpos (by linarith)]
      ring
    exact (tent_lip d a b).trans (by rw [hab])
  · have hrem := stageRadius_le_remain hm hs
    have hstart : stageStart m (stageIdx m hm s + 1) ≤ t := by
      exact (stageStart_mono hm (Nat.succ_le_of_lt hlt)).trans
        (stageStart_le_stageIdx hm ht)
    have helapsed := stageRadius_le_elapsed hm ht
    have hfrom : stageRadius m hm t ≤ t - stageStart m (stageIdx m hm s + 1) := by
      have hidx : stageStart m (stageIdx m hm s + 1) ≤ stageStart m (stageIdx m hm t) :=
        stageStart_mono hm (Nat.succ_le_of_lt hlt)
      linarith
    calc
      dist (rayPoint m (stageIdx m hm s % m) (stageRadius m hm s))
          (rayPoint m (stageIdx m hm t % m) (stageRadius m hm t))
        ≤ dist (rayPoint m (stageIdx m hm s % m) (stageRadius m hm s)) 0 +
            dist 0 (rayPoint m (stageIdx m hm t % m) (stageRadius m hm t)) :=
          dist_triangle _ 0 _
      _ = stageRadius m hm s + stageRadius m hm t := by
          rw [dist_rayPoint_zero, dist_comm, dist_rayPoint_zero,
            abs_of_nonneg (stageRadius_nonneg hm s),
            abs_of_nonneg (stageRadius_nonneg hm t)]
      _ ≤ (stageStart m (stageIdx m hm s + 1) - s) +
            (t - stageStart m (stageIdx m hm s + 1)) := add_le_add hrem hfrom
      _ = t - s := by ring

/-! ### The first deep enough visit to the target's ray -/

theorem exists_visit (m ρ : ℕ) (hm : 2 ≤ m) (D : ℝ) (hD : 0 < D) :
    ∃ t : ℕ, D ≤ depth m (ρ + t * m) := by
  have hαm : 1 < depth m m := by
    unfold depth
    exact one_lt_pow₀ (expansion_gt_one hm) (by omega : m ≠ 0)
  have hρ : 0 < depth m ρ := depth_pos hm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D / depth m ρ) hαm
  refine ⟨n, ?_⟩
  have hmul : depth m (ρ + n * m) = depth m ρ * depth m m ^ n := by
    unfold depth
    rw [show ρ + n * m = ρ + m * n by ring, pow_add, pow_mul]
  rw [hmul]
  have hn' : D / depth m ρ < depth m m ^ n := by simpa [depth] using hn
  rw [div_lt_iff₀ hρ, mul_comm] at hn'
  exact hn'.le

/-- The least `t` such that stage `ρ + t m` reaches depth `D`. -/
def visitStep (m ρ : ℕ) (hm : 2 ≤ m) (D : ℝ) (hD : 1 ≤ D) : ℕ :=
  Nat.find (exists_visit m ρ hm D (by linarith : 0 < D))

/-- The index of that stage. -/
def visitIdx (m ρ : ℕ) (hm : 2 ≤ m) (D : ℝ) (hD : 1 ≤ D) : ℕ :=
  ρ + visitStep m ρ hm D hD * m

lemma visit_depth {m ρ : ℕ} (hm : 2 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    D ≤ depth m (visitIdx m ρ hm D hD) :=
  Nat.find_spec (exists_visit m ρ hm D (by linarith : 0 < D))

lemma visitIdx_mod {m ρ : ℕ} (hm : 2 ≤ m) (hr : ρ < m) {D : ℝ} (hD : 1 ≤ D) :
    visitIdx m ρ hm D hD % m = ρ := by
  unfold visitIdx
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

lemma visit_prev {m ρ : ℕ} (hm : 2 ≤ m) {D : ℝ} (hD : 1 ≤ D)
    (ht : 0 < visitStep m ρ hm D hD) :
    depth m (ρ + (visitStep m ρ hm D hD - 1) * m) < D := by
  have hlt : visitStep m ρ hm D hD - 1 < visitStep m ρ hm D hD := by omega
  have hnot := Nat.find_min (exists_visit m ρ hm D (by linarith : 0 < D)) hlt
  exact lt_of_not_ge hnot

/-- The time at which stage `visitIdx` reaches depth `D`. -/
def hitTime (m ρ : ℕ) (hm : 2 ≤ m) (D : ℝ) (hD : 1 ≤ D) : ℝ :=
  stageStart m (visitIdx m ρ hm D hD) + D

lemma hitTime_nonneg {m ρ : ℕ} (hm : 2 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    0 ≤ hitTime m ρ hm D hD := by
  unfold hitTime
  linarith [stageStart_nonneg (j := visitIdx m ρ hm D hD) hm, hD]

lemma hit_in_stage {m ρ : ℕ} (hm : 2 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    stageStart m (visitIdx m ρ hm D hD) ≤ hitTime m ρ hm D hD ∧
      hitTime m ρ hm D hD < stageStart m (visitIdx m ρ hm D hD + 1) := by
  have hge : D ≤ depth m (visitIdx m ρ hm D hD) := visit_depth (ρ := ρ) hm hD
  have hd : 0 < depth m (visitIdx m ρ hm D hD) :=
    depth_pos (j := visitIdx m ρ hm D hD) hm
  refine ⟨?_, ?_⟩
  · unfold hitTime
    linarith
  · rw [stageStart_succ (j := visitIdx m ρ hm D hD) hm]
    unfold hitTime
    linarith

lemma stageIdx_hit {m ρ : ℕ} (hm : 2 ≤ m) {D : ℝ} (hD : 1 ≤ D) :
    stageIdx m hm (hitTime m ρ hm D hD) = visitIdx m ρ hm D hD := by
  have hin := hit_in_stage (ρ := ρ) hm hD
  exact stageIdx_eq hm (hitTime_nonneg (ρ := ρ) hm hD) _ hin.1 hin.2

/-- `α^j − 1 ≤ α^m · D` for the first stage `j` that covers the target. -/
lemma visit_growth {m ρ : ℕ} (hm : 2 ≤ m) (hr : ρ < m) {D : ℝ} (hD : 1 ≤ D) :
    expansion m ^ visitIdx m ρ hm D hD - 1 ≤
      expansion m ^ m * D := by
  set j := visitIdx m ρ hm D hD
  set s := visitStep m ρ hm D hD
  by_cases ht : s = 0
  · have hj : j < m := by
      have : j = ρ := by
        show ρ + s * m = ρ
        simp [ht]
      rw [this]
      exact hr
    have hα : 1 ≤ expansion m := le_of_lt (expansion_gt_one hm)
    have hle : expansion m ^ j ≤ expansion m ^ (m - 1) :=
      pow_le_pow_right₀ hα (by omega)
    have hlt : expansion m ^ (m - 1) < expansion m ^ m := by
      have hpos : 0 < expansion m ^ (m - 1) := pow_pos (by linarith [expansion_gt_one hm]) _
      have hmul := mul_lt_mul_of_pos_left (expansion_gt_one hm) hpos
      rw [mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)] at hmul
      exact hmul
    have hDm : expansion m ^ m ≤ expansion m ^ m * D := by
      have hpow : 0 < expansion m ^ m := pow_pos (by linarith [expansion_gt_one hm]) _
      nlinarith
    have hstrict : expansion m ^ j - 1 < expansion m ^ m := by
      have : expansion m ^ j < expansion m ^ m := lt_of_le_of_lt hle hlt
      linarith
    exact le_of_lt (lt_of_lt_of_le hstrict hDm)
  · have hstep : 0 < s := by omega
    have hprev := visit_prev (ρ := ρ) hm hD hstep
    have hsm : s * m = (s - 1) * m + m := by
      conv_lhs => rw [← Nat.sub_add_cancel hstep]
      rw [Nat.add_mul, Nat.one_mul]
    have hj : j = ρ + (s - 1) * m + m := by
      show ρ + s * m = ρ + (s - 1) * m + m
      rw [hsm, Nat.add_assoc]
    have hpow : expansion m ^ j =
        expansion m ^ (ρ + (s - 1) * m) * expansion m ^ m := by
      rw [hj, pow_add]
    have hαpos : 0 < expansion m ^ m := pow_pos (by linarith [expansion_gt_one hm]) _
    have hmul : expansion m ^ (ρ + (s - 1) * m) * expansion m ^ m <
        D * expansion m ^ m := by
      have hprev' : expansion m ^ (ρ + (s - 1) * m) < D := by
        simpa [depth, s] using hprev
      exact mul_lt_mul_of_pos_right hprev' hαpos
    have hlt : expansion m ^ j < expansion m ^ m * D := by
      rw [hpow]
      simpa [mul_comm] using hmul
    linarith [pow_pos (by linarith [expansion_gt_one hm] : 0 < expansion m) j]

lemma hitTime_le {m ρ : ℕ} (hm : 2 ≤ m) (hr : ρ < m) {D : ℝ} (hD : 1 ≤ D) :
    hitTime m ρ hm D hD ≤ rayRatio m * D := by
  have hden : 0 < expansion m - 1 := by linarith [expansion_gt_one hm]
  have hgrow := visit_growth hm hr hD
  set j := visitIdx m ρ hm D hD
  have hnum : 2 * (expansion m ^ j - 1) ≤ 2 * expansion m ^ m * D := by
    nlinarith
  have hsum : 2 * (expansion m ^ j - 1) / (expansion m - 1) ≤
      (2 * expansion m ^ m * D) / (expansion m - 1) :=
    div_le_div_of_nonneg_right hnum hden.le
  have hrewrite : (2 * expansion m ^ m * D) / (expansion m - 1) =
      (2 * expansion m ^ m / (expansion m - 1)) * D := by
    field_simp [(ne_of_gt hden)]
  have htime : hitTime m ρ hm D hD =
      2 * (expansion m ^ j - 1) / (expansion m - 1) + D := by
    unfold hitTime stageStart depth
    rfl
  rw [htime, rayRatio_eq hm]
  have hsplit : (1 + 2 * expansion m ^ m / (expansion m - 1)) * D =
      (2 * expansion m ^ m / (expansion m - 1)) * D + D := by ring
  rw [hsplit]
  linarith [hsum, hrewrite]

lemma spiral_hits {m ρ : ℕ} (hm : 2 ≤ m) (hr : ρ < m) {D : ℝ} (hD : 1 ≤ D) :
    spiralPos m (hitTime m ρ hm D hD) = rayPoint m ρ D := by
  have ht0 := hitTime_nonneg (ρ := ρ) hm hD
  rw [spiralPos, dite_eq_left_of_eq_true (eq_true hm), dite_eq_left_of_eq_true (eq_true ht0), stageIdx_hit (ρ := ρ) hm hD,
    visitIdx_mod hm hr hD]
  have hrad : stageRadius m hm (hitTime m ρ hm D hD) = D := by
    unfold stageRadius
    simp only [ht0, dite_true, stageIdx_hit hm hD]
    have hτ : hitTime m ρ hm D hD - stageStart m (visitIdx m ρ hm D hD) = D := by
      unfold hitTime
      ring
    rw [hτ]
    have hle : D ≤ depth m (visitIdx m ρ hm D hD) := visit_depth hm hD
    rw [tent_out hle]
  rw [hrad]

/-! ### The strategy -/

/-- Report the target when the spiral stands on it. -/
def spiralReports (w : SearchInstance) :
    Fin 1 → ℝ → Option (EuclideanSpace ℝ (Fin 2)) :=
  fun _ t => if spiralPos w.rays t = w.hidden then some w.hidden else none

/-- One robot. Stage `j` searches ray `j mod m` out to depth `(m/(m−1))^j`.
The claimed ratio, as a function of the number of rays, is the survey's ratio. -/
def spiralStrategy : SearchStrategy where
  k := 1
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ _ t => spiralPos w.rays t
  T := 0
  raysBound := rayRatio
  reports := spiralReports

lemma spiralReports_reliable (w : SearchInstance) (i : Fin 1) :
    Reliable (fun _ t => spiralPos w.rays t) w.hidden (spiralReports w) i := by
  constructor
  · intro t ht
    have ht' : spiralPos w.rays t = w.hidden := ht
    simp only [spiralReports]
    rw [ite_eq_left ht']
  · intro t y ht
    simp only [spiralReports] at ht
    by_cases hc : spiralPos w.rays t = w.hidden
    · simp [hc] at ht
      exact ht.symm
    · simp [hc] at ht

lemma sameShape_rays {w w' : SearchInstance} (h : SameShape w w') : w.rays = w'.rays :=
  h.2.2.2.2.2.2.2.2.1

theorem spiralStrategy_admissible : Compose.Admissible parts_rays spiralStrategy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro w hw _ i
    have hdom : Assumptions.Family.Domain.Rays.meaning.ok w := hw.2.2.1
    have hm : 2 ≤ w.rays := hdom.1
    have hstart : w.start = 0 := hdom.2.2.2.2.2.1
    show spiralPos w.rays 0 = w.start
    rw [spiralPos_zero hm, hstart]
  · intro w hw
    have hdom : Assumptions.Family.Domain.Rays.meaning.ok w := hw.2.2.1
    have hm : 2 ≤ w.rays := hdom.1
    intro i s t hs hst
    simpa [spiralStrategy] using spiralPos_speed hm hs hst
  · intro w hw _ _ t ht
    have hdom : Assumptions.Family.Domain.Rays.meaning.ok w := hw.2.2.1
    have hm : 2 ≤ w.rays := hdom.1
    have hdomain : w.domain = starPlane w.rays := hdom.2.2.2.2.1
    rw [hdomain]
    simpa [spiralStrategy] using spiralPos_mem hm ht
  · intro w w' _ _ hshape _ _ s hne
    exfalso
    have hrays := sameShape_rays hshape
    have heq : spiralPos w.rays s = spiralPos w'.rays s := by rw [hrays]
    exact hne (by simp [spiralStrategy, heq])
  · intro w _ i
    exact spiralReports_reliable w i
  · intro _ _ _ _ _ _
    rfl
  · intro _ _
    rfl

def spiralAlgorithm : Models.model_rays.Algo :=
  ⟨spiralStrategy, spiralStrategy_admissible⟩

lemma spiral_cost (w : Models.model_rays.World) :
    Models.model_rays.cost spiralAlgorithm w = rayRatio w.1.rays := by
  show spiralStrategy.dist.expect
      (fun _ => parts_rays.goal.measure parts_rays.domain parts_rays.speeds spiralStrategy w.1) =
    rayRatio w.1.rays
  have hmeasure : parts_rays.goal.measure parts_rays.domain parts_rays.speeds spiralStrategy w.1 =
      rayRatio w.1.rays := rfl
  rw [hmeasure, SearchDistribution.expect_const]

/-- The composed deadline, definitionally the reference deadline at this variant. -/
noncomputable abbrev raysTaskStrategy (alg : SearchStrategy) (w : SearchInstance) :=
  Compose.withDeadline alg (parts_rays.goal.deadline parts_rays.domain parts_rays.speeds alg w)

theorem spiral_solves (w : Models.model_rays.World) : Models.model_rays.Solves spiralAlgorithm w := by
  change parts_rays.goal.within parts_rays.algorithm
    (raysTaskStrategy spiralStrategy w.1) w.1
  have hw : Compose.WellFormed parts_rays w.1 := w.2
  have hdom : Assumptions.Family.Domain.Rays.meaning.ok w.1 := hw.2.2.1
  obtain ⟨hm, hr, hD, hhidden, -, hstart, -⟩ := hdom
  have hcard : w.1.faulty.card ≤ axes_rays.faultsBudget := hw.2.2.2.2.2.1
  have hempty : w.1.faulty = ∅ := by
    have : w.1.faulty.card = 0 := by simpa [axes_rays] using hcard
    exact Finset.card_eq_zero.mp this
  let i : Fin 1 := ⟨0, by decide⟩
  refine ⟨i, hitTime w.1.rays w.1.ray hm w.1.radius hD, ?_,
      hitTime_nonneg hm hD, ?_, ?_⟩
  · simp [hempty]
  · have hT : (raysTaskStrategy spiralStrategy w.1).T =
        rayRatio w.1.rays := rfl
    rw [hT, hstart, hhidden, dist_comm, dist_rayPoint_zero,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ w.1.radius)]
    exact hitTime_le hm hr hD
  · have hpos := spiral_hits hm hr hD
    simpa [spiralStrategy, raysTaskStrategy, hhidden] using hpos

/-- The canonical rays world is well formed by the shared parts-level constructor. -/
theorem canonical_instance_wellFormed :
    Compose.WellFormed parts_rays (Compose.instanceOf .rays .one 1) := by
  refine Compose.wellFormed_instanceOf parts_rays .rays .one 1 rfl (by decide)
    rfl ?_ (by trivial) ?_
  · refine ⟨by decide, by decide, le_rfl, rfl, rfl, rfl, ?_⟩
    simp [Compose.instanceOf, Compose.exitsOf]
  · intro h
    cases h

/-- **[BaezaYates1993Searching, the ratio on `m` rays].** The cyclic geometric
strategy meets the restored statement: on every admitted star it finds the
target, and the claimed ratio is `1 + 2 m^m / (m − 1)^{m − 1}`. -/
theorem obligation_BaezaYates1993Searching_rays_0 :
    Claims.linear_search.obligation_BaezaYates1993Searching_rays_0
      Models.model_rays rfl := by
  refine ⟨spiralAlgorithm, trivial, trivial, trivial, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := Compose.assemble_admits_some_instance axes_rays familyGoal parts_rays
      spiralAlgorithm (Compose.instanceOf .rays .one 1) canonical_instance_wellFormed rfl
    exact ⟨w, hw, trivial⟩
  · intro w _ _
    refine ⟨spiral_solves w, ?_⟩
    have hm : 2 ≤ w.val.rays := by
      have hw : Compose.WellFormed parts_rays w.val := w.property
      have hdom : Assumptions.Family.Domain.Rays.meaning.ok w.val := hw.2.2.1
      exact hdom.1
    rw [spiral_cost w, rayRatio, ite_eq_right (by omega : ¬ w.1.rays ≤ 1)]
    exact le_rfl

end

end MobilityMatters.Survey.LinearSearch.Rays
