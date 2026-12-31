module

public import MobilityMatters.Techniques.LineSearch.CrashCover
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.LinearSearch.Rays
public import MobilityMatters.Survey.LinearSearch.Proofs
public import MobilityMatters.Formalization.Claims.LinearSearch.LineCrash

@[expose] public section

/-!
# `k` robots on a line, one crash fault: the proportional schedules [Czyzowicz2019FaultyLine]

The restored statement of the variant "`k` robots on a line, `f` crash faults" (at the model's
budget `f = 1`) asks, for each team `k ∈ {2, 3}`, for a strategy of `k` robots whose
competitive ratio is at most `2ρ^ρ/(ρ−1)^{ρ−1} + 1`, `ρ = 2(f+1)/k = 4/k`
([Czyzowicz2019FaultyLine, Theorem 1]).  With one crash fault the target is found once two
distinct robots have reached it (one of them is reliable).

* `k = 2` (`ρ = 2`, the bound `9`): both robots run the doubling strategy (the spiral of
  `Rays.lean` on `m = 2` rays, which are the two halves of the line).
* `k = 3` (`ρ = 4/3`, the bound `(8/3)·4^{1/3} + 1 ≈ 5.233`): the proportional schedule
  `S_β(3)` with `β = 5/3`.  Robot `j` zigzags with expansion `4` and turning points at the
  depths `τ₀ r^j 4^i` (`τ₀ = 1/8`, `r = 4^{2/3}`, alternately on the right and on the left);
  since `r³ = 16`, the turning points of all robots on one side are `A r^n`, `n = 0, 1, …`, of
  robot `n mod 3`.  A point at depth `y ∈ (A r^n, A r^{n+1}]` is reached by the robots
  that turn at `A r^{n+1}` and `A r^{n+2}` on their way out, by the time
  `(2/3)·A r^{n+2} + y < ((2/3) r² + 1) y = ((8/3)·4^{1/3} + 1) y`.
-/

namespace MobilityMatters.Survey.LinearSearch.CrashLine

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Search
open MobilityMatters.Survey.LinearSearch

noncomputable section

/-! ## A zigzag of the line with expansion `α` and scale `c` -/

/-- Depth of stage `j`: `c α^j`. -/
def dep (α c : ℝ) (j : ℕ) : ℝ := c * α ^ j

/-- Start of stage `j`: `2c(α^j − 1)/(α − 1)`. -/
def st (α c : ℝ) (j : ℕ) : ℝ := 2 * c * (α ^ j - 1) / (α - 1)

section stages

variable {α c : ℝ}

/-- For `α > 1` and `c > 0`, every stage depth `c α^j` is positive. -/
lemma dep_pos (hα : 1 < α) (hc : 0 < c) (j : ℕ) : 0 < dep α c j := by
  unfold dep; exact mul_pos hc (pow_pos (by linarith) j)

/-- Stage `0` starts at time `0`. -/
lemma st_zero : st α c 0 = 0 := by unfold st; simp

/-- For `α > 1`, stage `j + 1` starts when stage `j` ends: `st (j+1) = st j + 2 · dep j` (out and back). -/
lemma st_succ (hα : 1 < α) (j : ℕ) : st α c (j + 1) = st α c j + 2 * dep α c j := by
  unfold st dep
  have hd : α - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- For `α > 1` and `c > 0`, every stage start time is nonnegative. -/
lemma st_nonneg (hα : 1 < α) (hc : 0 < c) (j : ℕ) : 0 ≤ st α c j := by
  unfold st
  apply div_nonneg _ (by linarith)
  have : 1 ≤ α ^ j := one_le_pow₀ hα.le
  have : 0 ≤ α ^ j - 1 := by linarith
  positivity

/-- For `α > 1` and `c > 0`, stage `j` starts no later than `2/(α−1) · c α^j`, a constant multiple of its depth. -/
lemma st_le (hα : 1 < α) (hc : 0 < c) (j : ℕ) : st α c j ≤ 2 / (α - 1) * dep α c j := by
  unfold st dep
  have hd : 0 < α - 1 := by linarith
  rw [div_le_iff₀ hd]
  field_simp
  nlinarith

/-- For `α > 1` and `c > 0`, the stage start times are monotone in the stage index. -/
lemma st_mono (hα : 1 < α) (hc : 0 < c) {i j : ℕ} (hij : i ≤ j) : st α c i ≤ st α c j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, st_succ hα]
    have := dep_pos hα hc (i + k)
    linarith [ih (Nat.le_add_right i k)]

/-- For `α > 1` and `c > 0`, every real time `t` lies before the start of some stage `j + 1` (the start times are unbounded). -/
theorem exists_stage (hα : 1 < α) (hc : 0 < c) (t : ℝ) : ∃ j, t < st α c (j + 1) := by
  have hd : 0 < α - 1 := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((|t| / c + 1) * (α - 1) + 1) hα
  refine ⟨n, ?_⟩
  have h1 : α ^ n ≤ α ^ (n + 1) := pow_le_pow_right₀ hα.le (by omega)
  have h2 : (|t| / c + 1) * (α - 1) < α ^ (n + 1) - 1 := by linarith
  have h3 : 2 * c * ((|t| / c + 1) * (α - 1)) = 2 * (|t| + c) * (α - 1) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 2 * c)
  have h5 : t * (α - 1) ≤ |t| * (α - 1) := mul_le_mul_of_nonneg_right (le_abs_self t) hd.le
  have h6 : 0 ≤ |t| * (α - 1) := mul_nonneg (abs_nonneg t) hd.le
  have h7 : 0 < c * (α - 1) := mul_pos hc hd
  rw [h3] at h4
  unfold st
  rw [lt_div_iff₀ hd]
  linarith

/-- The stage that contains the time `t`. -/
def sIdx (hα : 1 < α) (hc : 0 < c) (t : ℝ) : ℕ := Nat.find (exists_stage hα hc t)

/-- The time `t` lies before the start of the stage after `sIdx t`. -/
lemma sIdx_spec (hα : 1 < α) (hc : 0 < c) (t : ℝ) : t < st α c (sIdx hα hc t + 1) :=
  Nat.find_spec (exists_stage hα hc t)

/-- For `t ≥ 0`, the stage `sIdx t` has already started at time `t`. -/
lemma st_le_sIdx (hα : 1 < α) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    st α c (sIdx hα hc t) ≤ t := by
  by_cases h0 : sIdx hα hc t = 0
  · rw [h0, st_zero]; exact ht
  · have hpred : sIdx hα hc t - 1 < sIdx hα hc t := by omega
    have hnot := Nat.find_min (exists_stage hα hc t) hpred
    have hidx : sIdx hα hc t - 1 + 1 = sIdx hα hc t := by omega
    rw [hidx] at hnot
    exact le_of_not_gt hnot

/-- For `t ≥ 0`, if `st j ≤ t < st (j+1)` then the stage containing `t` is `j`. -/
lemma sIdx_eq (hα : 1 < α) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) (j : ℕ)
    (h1 : st α c j ≤ t) (h2 : t < st α c (j + 1)) : sIdx hα hc t = j := by
  have hspec := sIdx_spec hα hc t
  have hle := st_le_sIdx hα hc ht
  rcases Nat.lt_trichotomy (sIdx hα hc t) j with h | h | h
  · exfalso
    have hmono := st_mono hα hc (Nat.succ_le_of_lt h)
    linarith
  · exact h
  · exfalso
    have hnot := Nat.find_min (exists_stage hα hc t) h
    linarith [le_of_not_gt hnot]

/-- For `0 ≤ s ≤ t`, the stage containing `s` is at most the stage containing `t`. -/
lemma sIdx_mono (hα : 1 < α) (hc : 0 < c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    sIdx hα hc s ≤ sIdx hα hc t := by
  by_contra hlt
  push Not at hlt
  have hspec := sIdx_spec hα hc t
  have hmono := st_mono hα hc (Nat.succ_le_of_lt hlt)
  have hsle := st_le_sIdx hα hc hs
  linarith

/-- For `t ≥ 0`, the time elapsed in the current stage is nonnegative and less than the stage length `2 · dep`. -/
lemma s_local (hα : 1 < α) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - st α c (sIdx hα hc t) ∧ t - st α c (sIdx hα hc t) < 2 * dep α c (sIdx hα hc t) := by
  refine ⟨sub_nonneg.mpr (st_le_sIdx hα hc ht), ?_⟩
  have hspec := sIdx_spec hα hc t
  rw [st_succ hα] at hspec
  linarith

/-- Distance from the origin during the stage that contains `t`. -/
def sRad (hα : 1 < α) (hc : 0 < c) (t : ℝ) : ℝ :=
  if 0 ≤ t then Rays.tent (dep α c (sIdx hα hc t)) (t - st α c (sIdx hα hc t)) else 0

/-- The distance from the origin during the zigzag is nonnegative for every `t`. -/
lemma sRad_nonneg (hα : 1 < α) (hc : 0 < c) (t : ℝ) : 0 ≤ sRad hα hc t := by
  unfold sRad
  split_ifs with ht
  · have hloc := s_local hα hc ht
    exact Rays.tent_nonneg hloc.1 (le_of_lt hloc.2)
  · exact le_rfl

/-- For `t ≥ 0`, the distance from the origin is at most the time elapsed in the current stage. -/
lemma sRad_le_elapsed (hα : 1 < α) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    sRad hα hc t ≤ t - st α c (sIdx hα hc t) := by
  unfold sRad
  rw [ite_eq_left ht]
  exact Rays.tent_le_arg (s_local hα hc ht).1

/-- For `t ≥ 0`, the distance from the origin is at most the time remaining until the current stage ends. -/
lemma sRad_le_remain (hα : 1 < α) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    sRad hα hc t ≤ st α c (sIdx hα hc t + 1) - t := by
  have hsucc := st_succ (c := c) hα (sIdx hα hc t)
  unfold sRad
  rw [ite_eq_left ht]
  have := Rays.tent_le_remain (d := dep α c (sIdx hα hc t)) (τ := t - st α c (sIdx hα hc t))
  linarith

/-- The zigzag: stage `j` walks out along the half-line `j mod 2` (right for even `j`, left
for odd `j`) to the depth `c α^j` and back to the origin. -/
def lpos (α c : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if h : 1 < α ∧ 0 < c then
    if 0 ≤ t then rayPoint 2 (sIdx h.1 h.2 t % 2) (sRad h.1 h.2 t) else 0
  else 0

/-- For `α > 1` and `c > 0`, the zigzag starts at the origin. -/
lemma lpos_zero (hα : 1 < α) (hc : 0 < c) : lpos α c 0 = 0 := by
  have hidx : sIdx hα hc 0 = 0 := by
    apply sIdx_eq hα hc le_rfl 0
    · rw [st_zero]
    · rw [st_succ hα, st_zero]; have := dep_pos hα hc 0; linarith
  have hrad : sRad hα hc 0 = 0 := by
    unfold sRad
    rw [ite_eq_left le_rfl, hidx, st_zero, sub_zero]
    exact Rays.tent_out (dep_pos hα hc 0).le
  unfold lpos
  rw [dite_eq_left ⟨hα, hc⟩, ite_eq_left le_rfl, hrad, Rays.rayPoint_zero]

/-- For `α > 1`, `c > 0` and `0 ≤ s ≤ t`, the zigzag moves at speed at most `1`: `dist (lpos s) (lpos t) ≤ t − s`. Same stage: tent Lipschitz bound; different stages: go through the origin using the remaining and elapsed bounds. -/
lemma lpos_speed (hα : 1 < α) (hc : 0 < c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (lpos α c s) (lpos α c t) ≤ t - s := by
  have ht : 0 ≤ t := le_trans hs hst
  unfold lpos
  rw [dite_eq_left ⟨hα, hc⟩, dite_eq_left ⟨hα, hc⟩, ite_eq_left hs, ite_eq_left ht]
  have hmono := sIdx_mono hα hc hs hst
  rcases eq_or_lt_of_le hmono with heq | hlt
  · rw [heq, Rays.dist_rayPoint_same]
    unfold sRad
    rw [ite_eq_left hs, ite_eq_left ht, heq]
    have hab : |(s - st α c (sIdx hα hc t)) - (t - st α c (sIdx hα hc t))| = t - s := by
      rw [show (s - st α c (sIdx hα hc t)) - (t - st α c (sIdx hα hc t)) = s - t by ring,
        abs_of_nonpos (by linarith)]
      ring
    exact (Rays.tent_lip _ _ _).trans (le_of_eq hab)
  · have hrem := sRad_le_remain hα hc hs
    have helapsed := sRad_le_elapsed hα hc ht
    have hidx : st α c (sIdx hα hc s + 1) ≤ st α c (sIdx hα hc t) :=
      st_mono hα hc (Nat.succ_le_of_lt hlt)
    calc
      dist (rayPoint 2 (sIdx hα hc s % 2) (sRad hα hc s))
          (rayPoint 2 (sIdx hα hc t % 2) (sRad hα hc t))
        ≤ dist (rayPoint 2 (sIdx hα hc s % 2) (sRad hα hc s)) 0 +
            dist 0 (rayPoint 2 (sIdx hα hc t % 2) (sRad hα hc t)) :=
          dist_triangle _ 0 _
      _ = sRad hα hc s + sRad hα hc t := by
          rw [Rays.dist_rayPoint_zero, dist_comm, Rays.dist_rayPoint_zero,
            abs_of_nonneg (sRad_nonneg hα hc s), abs_of_nonneg (sRad_nonneg hα hc t)]
      _ ≤ (st α c (sIdx hα hc s + 1) - s) + (t - st α c (sIdx hα hc s + 1)) := by
          linarith
      _ = t - s := by ring

/-- **On its way out**, stage `i` reaches the depth `y ≤ c α^i` at the time `st i + y`. -/
lemma lpos_hit (hα : 1 < α) (hc : 0 < c) (i : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ dep α c i) : lpos α c (st α c i + y) = rayPoint 2 (i % 2) y := by
  have ht0 : 0 ≤ st α c i + y := by linarith [st_nonneg hα hc i]
  have hidx : sIdx hα hc (st α c i + y) = i := by
    apply sIdx_eq hα hc ht0 i (by linarith)
    rw [st_succ hα]; linarith [dep_pos hα hc i]
  unfold lpos
  rw [dite_eq_left ⟨hα, hc⟩, ite_eq_left ht0, hidx]
  congr 1
  unfold sRad
  rw [ite_eq_left ht0, hidx, show st α c i + y - st α c i = y by ring]
  exact Rays.tent_out hy

end stages

/-! ## The line as the star of two rays -/

/-- Every point of either of the two rays lies on the line axis (second coordinate `0`). -/
lemma rayPoint_two_mem (i : ℕ) (a : ℝ) : rayPoint 2 i a ∈ lineAxis := by
  show (rayPoint 2 i a) 1 = 0
  simp [rayPoint]
  right
  rw [show 2 * Real.pi * (i : ℝ) / 2 = i * Real.pi by ring]
  exact Real.sin_nat_mul_pi i

/-- The zigzag position always lies on the line axis, for all parameters and times. -/
lemma lpos_mem (α c t : ℝ) : lpos α c t ∈ lineAxis := by
  unfold lpos
  split_ifs
  · exact rayPoint_two_mem _ _
  · show (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; rfl
  · show (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0; rfl

/-- A point of the line is the point of one of the two rays at its distance. -/
lemma linePoint_eq_ray (x : ℝ) :
    (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = rayPoint 2 (if 0 < x then 0 else 1) |x| := by
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, abs_of_pos hx]
    simp [rayPoint]
  · rw [ite_eq_right hx, abs_of_nonpos (le_of_not_gt hx)]
    have : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    simp only [rayPoint]
    rw [this, Real.cos_pi, Real.sin_pi]
    simp

/-! ## A team of oblivious robots on the line -/

/-- A team of `k` robots, robot `i` on the path `P i` (not reading the instance); a robot
reports the target when it stands on it. -/
def teamStrategy (k : ℕ) (P : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun _ _ i t => P i.val t
  T := T
  reports := fun w i t => if P i.val t = w.hidden then some w.hidden else none

/-- The team is **admissible** for the variant "`k` robots on a line, crash faults": it starts
at the origin, moves at speed at most `1` on the line, does not read the instance, and a robot
reports the target exactly when it stands on it (a crashed robot never lies). -/
theorem teamStrategy_admissible {k : ℕ} (hk : 1 ≤ k) {P : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)}
    {T : ℝ} (h0 : ∀ i, P i 0 = 0)
    (hsp : ∀ i s t, 0 ≤ s → s ≤ t → dist (P i s) (P i t) ≤ t - s)
    (hline : ∀ i t, 0 ≤ t → P i t ∈ lineAxis) :
    Admissible Models.parts_line_crash (teamStrategy k P T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Problems.RobotsAny k
    exact hk
  · intro w hw r i
    obtain ⟨-, -, hdom, -⟩ := hw
    obtain ⟨-, -, -, hstart, -⟩ := hdom
    show P i.val 0 = w.start
    rw [h0, hstart]
  · intro w hw i s t hs hst
    show dist (P i.val s) (P i.val t) ≤ 1 * (t - s)
    rw [one_mul]
    exact hsp i.val s t hs hst
  · intro w hw r i t ht
    obtain ⟨-, -, hdom, -⟩ := hw
    obtain ⟨-, -, hdomaxis, -, -⟩ := hdom
    rw [hdomaxis]
    exact hline i.val t ht
  · intro w w' hw hw' hshape r i s hne
    exact absurd rfl hne
  · intro w hw
    show CrashFaultsOf (faultyRobots w) (fun i t => P i.val t) w.hidden
      (fun i t => if P i.val t = w.hidden then some w.hidden else none)
    have hnf : ∀ (i : Fin k) t y,
        (if P i.val t = w.hidden then some w.hidden else none) = some y → y = w.hidden := by
      intro i t y ht
      by_cases hc : P i.val t = w.hidden
      · rw [ite_eq_left hc] at ht; exact (Option.some.inj ht).symm
      · rw [ite_eq_right hc] at ht; exact absurd ht (by simp)
    refine ⟨fun i _ => ⟨fun t ht => ?_, fun t y ht => hnf i t y ht⟩,
      fun i _ t y ht => hnf i t y ht⟩
    have ht' : P i.val t = w.hidden := ht
    show (if P i.val t = w.hidden then some w.hidden else none) = some w.hidden
    rw [ite_eq_left ht']
  · intro _ w r r' i t
    rfl
  · intro _ i
    rfl

/-- **The team solves an instance** when every target at distance `≥ 1` is reached, within the
ratio `T`, by two distinct robots: one of them is reliable. -/
theorem teamStrategy_solves {k : ℕ} {P : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (adm : Admissible Models.parts_line_crash (teamStrategy k P T))
    (cover : ∀ x : ℝ, 1 ≤ |x| → ∃ a b : ℕ, a < k ∧ b < k ∧ a ≠ b ∧
      (∃ t, 0 ≤ t ∧ t ≤ T * |x| ∧ P a t = !₂[x, 0]) ∧
      (∃ t, 0 ≤ t ∧ t ≤ T * |x| ∧ P b t = !₂[x, 0]))
    (w : Models.model_line_crash.World) :
    Models.model_line_crash.Solves ⟨teamStrategy k P T, adm⟩ w := by
  have hw : WellFormed Models.parts_line_crash w.1 := w.2
  obtain ⟨-, -, hdom, -, -, hcard⟩ := hw
  obtain ⟨hh1, hlex, -, hstart, -⟩ := hdom
  have hbudget : w.1.faulty.card ≤ 1 := hcard.1
  have hx : 1 ≤ |w.1.hidden 0| := hlex
  have hdist : dist w.1.start w.1.hidden = |w.1.hidden 0| :=
    dist_start_hidden w.1 hstart hh1
  have hx' : w.1.hidden = !₂[w.1.hidden 0, 0] := hidden_eq_linePoint hh1
  show ∃ (i : Fin k) (t : ℝ), i.val ∉ w.1.faulty ∧ 0 ≤ t ∧
    t ≤ T * dist w.1.start w.1.hidden ∧ P i.val t = w.1.hidden
  obtain ⟨a, b, ha, hb, hab, ⟨ta, ha0, haT, hPa⟩, ⟨tb, hb0, hbT, hPb⟩⟩ := cover _ hx
  rw [hdist, hx']
  rcases Proofs.exists_reliable_of_card_le_one hab hbudget with h | h
  · exact ⟨⟨a, ha⟩, ta, h, ha0, haT, hPa⟩
  · exact ⟨⟨b, hb⟩, tb, h, hb0, hbT, hPb⟩

/-- The claimed ratio of the team is its competitive ratio in the model. -/
lemma teamStrategy_cost {k : ℕ} {P : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (adm : Admissible Models.parts_line_crash (teamStrategy k P T))
    (w : Models.model_line_crash.World) :
    Models.model_line_crash.cost ⟨teamStrategy k P T, adm⟩ w = T := by
  show (teamStrategy k P T).dist.expect
      (fun _ => measureOf Models.parts_line_crash (teamStrategy k P T) w.1) = T
  have hmeasure : measureOf Models.parts_line_crash (teamStrategy k P T) w.1 =
      T := rfl
  rw [hmeasure, SearchDistribution.expect_const]

/-! ## Two robots: both run the doubling strategy -/

/-- Both robots follow the spiral of `Rays.lean` on the two halves of the line. -/
def P2 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ t => Rays.spiralPos 2 t

/-- The doubling ratio of the spiral on `2` rays is `9`. -/
lemma rayRatio_two : Rays.rayRatio 2 = 9 := by
  rw [Rays.rayRatio_eq le_rfl, Rays.expansion]
  norm_num

/-- The two-robot doubling team with ratio `9` is admissible: it starts at the origin, has speed at most `1`, and stays on the line. -/
theorem P2_admissible : Admissible Models.parts_line_crash (teamStrategy 2 P2 9) := by
  apply teamStrategy_admissible (by norm_num)
  · intro i; exact Rays.spiralPos_zero le_rfl
  · intro i s t hs hst; exact Rays.spiralPos_speed le_rfl hs hst
  · intro i t ht
    obtain ⟨j, a, h, -⟩ := Rays.spiralPos_mem (m := 2) le_rfl ht
    show Rays.spiralPos 2 t ∈ lineAxis
    rw [h]; exact rayPoint_two_mem j a

/-- Every target at distance `|x| ≥ 1` is reached within time `9 |x|` by two distinct robots among `2` (both run the same spiral, so robots `0` and `1` coincide). -/
theorem P2_cover : ∀ x : ℝ, 1 ≤ |x| → ∃ a b : ℕ, a < 2 ∧ b < 2 ∧ a ≠ b ∧
    (∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧ P2 a t = !₂[x, 0]) ∧
    (∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧ P2 b t = !₂[x, 0]) := by
  intro x hx
  have hσ : (if 0 < x then 0 else 1) < 2 := by split_ifs <;> norm_num
  have hvisit : ∃ t, 0 ≤ t ∧ t ≤ 9 * |x| ∧ Rays.spiralPos 2 t = !₂[x, 0] := by
    refine ⟨Rays.hitTime 2 (if 0 < x then 0 else 1) le_rfl |x| hx,
      Rays.hitTime_nonneg (ρ := if 0 < x then 0 else 1) le_rfl hx, ?_, ?_⟩
    · have := Rays.hitTime_le (ρ := if 0 < x then 0 else 1) le_rfl hσ hx
      rwa [rayRatio_two] at this
    · rw [Rays.spiral_hits le_rfl hσ hx, linePoint_eq_ray x]
  exact ⟨0, 1, by norm_num, by norm_num, by norm_num, hvisit, hvisit⟩

/-! ## Three robots: the proportional schedule -/

/-- `r = q² = 4^{2/3}`, the proportionality ratio: `r³ = 16`. -/
def r3 : ℝ := q3 ^ 2

/-- `r3³ = 16`. -/
lemma r3_cube : r3 ^ 3 = 16 := by
  unfold r3
  rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, q3_cube]
  norm_num

/-- `r3 > 1`. -/
lemma r3_gt_one : 1 < r3 := by
  unfold r3; exact one_lt_pow₀ q3_gt_one (by norm_num)

/-- Robot `j` zigzags with expansion `4` from the scale `r^j / 8`. -/
def P3 : ℕ → ℝ → EuclideanSpace ℝ (Fin 2) := fun j t => lpos 4 (r3 ^ j / 8) t

/-- The scale `r3^j / 8` of robot `j` is positive. -/
lemma P3_scale_pos (j : ℕ) : 0 < r3 ^ j / 8 := by
  have := r3_gt_one; positivity

/-- The three-robot proportional team with ratio `T3` is admissible: each robot's zigzag starts at the origin, has speed at most `1`, and stays on the line. -/
theorem P3_admissible : Admissible Models.parts_line_crash (teamStrategy 3 P3 T3) := by
  apply teamStrategy_admissible (by norm_num)
  · intro i; exact lpos_zero (by norm_num) (P3_scale_pos i)
  · intro i s t hs hst; exact lpos_speed (by norm_num) (P3_scale_pos i) hs hst
  · intro i t _; exact lpos_mem _ _ _

/-- The stage `2l + σ` of robot `j` turns at the depth `4^σ/8 · r^{3l + j}`. -/
lemma P3_dep (j l σ : ℕ) :
    dep 4 (r3 ^ j / 8) (2 * l + σ) = 4 ^ σ / 8 * r3 ^ (3 * l + j) := by
  unfold dep
  have h16 : r3 ^ (3 * l) = 16 ^ l := by rw [pow_mul, r3_cube]
  have h4 : (4 : ℝ) ^ (2 * l + σ) = 16 ^ l * 4 ^ σ := by
    rw [pow_add, pow_mul]; norm_num
  rw [h4, pow_add, h16]
  ring

/-- Every target at distance `|x| ≥ 1` is reached within time `T3 |x|` by two distinct robots among `3`: those turning at `A r^{n+1}` and `A r^{n+2}`, where `A r^n < |x| ≤ A r^{n+1}`, on their way out. -/
theorem P3_cover : ∀ x : ℝ, 1 ≤ |x| → ∃ a b : ℕ, a < 3 ∧ b < 3 ∧ a ≠ b ∧
    (∃ t, 0 ≤ t ∧ t ≤ T3 * |x| ∧ P3 a t = !₂[x, 0]) ∧
    (∃ t, 0 ≤ t ∧ t ≤ T3 * |x| ∧ P3 b t = !₂[x, 0]) := by
  intro x hx
  set y := |x| with hy
  set σ : ℕ := if 0 < x then 0 else 1 with hσ_def
  have hσ : σ < 2 := by rw [hσ_def]; split_ifs <;> norm_num
  have hpt : (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) = rayPoint 2 σ y := linePoint_eq_ray x
  set A : ℝ := 4 ^ σ / 8 with hA_def
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 / 2 := by
    rw [hA_def]
    have : (4 : ℝ) ^ σ ≤ 4 := by
      calc (4 : ℝ) ^ σ ≤ 4 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    linarith
  have hr1 := r3_gt_one
  have hr0 : 0 < r3 := by linarith
  have hex : ∃ n : ℕ, y ≤ A * r3 ^ (n + 1) := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / A) hr1
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ hA0] at hn
    have : r3 ^ n ≤ r3 ^ (n + 1) := pow_le_pow_right₀ hr1.le (by omega)
    nlinarith
  set n := Nat.find hex with hn_def
  have hn : y ≤ A * r3 ^ (n + 1) := Nat.find_spec hex
  have hlow : A * r3 ^ n < y := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero, mul_one]; linarith
    · have hmin := Nat.find_min hex (show n - 1 < n by omega)
      rw [show n - 1 + 1 = n by omega] at hmin
      exact lt_of_not_ge hmin
  -- the robot turning at `A r^{n+d}` reaches `y` in time
  have hrob : ∀ d : ℕ, 1 ≤ d → d ≤ 2 →
      ∃ t, 0 ≤ t ∧ t ≤ T3 * y ∧ P3 ((n + d) % 3) t = !₂[x, 0] := by
    intro d hd1 hd2
    set j := (n + d) % 3
    set l := (n + d) / 3
    have hnd : n + d = 3 * l + j := (Nat.div_add_mod (n + d) 3).symm
    have hdep : dep 4 (r3 ^ j / 8) (2 * l + σ) = A * r3 ^ (n + d) := by
      rw [P3_dep, hnd]
    have hc := P3_scale_pos j
    have hle1 : A * r3 ^ (n + 1) ≤ A * r3 ^ (n + d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le (by omega)) hA0.le
    have hle2 : A * r3 ^ (n + d) ≤ A * r3 ^ (n + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1.le (by omega)) hA0.le
    have hy0 : 0 ≤ y := abs_nonneg x
    have hydep : y ≤ dep 4 (r3 ^ j / 8) (2 * l + σ) := by rw [hdep]; linarith
    refine ⟨st 4 (r3 ^ j / 8) (2 * l + σ) + y, ?_, ?_, ?_⟩
    · linarith [st_nonneg (by norm_num : (1 : ℝ) < 4) hc (2 * l + σ)]
    · have hst := st_le (by norm_num : (1 : ℝ) < 4) hc (2 * l + σ)
      rw [hdep] at hst
      have hr2 : r3 ^ (n + 2) = r3 ^ 2 * r3 ^ n := by rw [pow_add, mul_comm]
      have hq4 : r3 ^ 2 = 4 * q3 := by
        unfold r3; rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, q3_cube]
      have h1 : A * r3 ^ (n + 2) ≤ r3 ^ 2 * y := by
        rw [hr2]
        have := mul_le_mul_of_nonneg_left hlow.le (by positivity : (0 : ℝ) ≤ r3 ^ 2)
        nlinarith
      unfold T3
      rw [hq4] at h1
      norm_num at hst
      nlinarith
    · show lpos 4 (r3 ^ j / 8) (st 4 (r3 ^ j / 8) (2 * l + σ) + y) = !₂[x, 0]
      rw [lpos_hit (by norm_num) hc (2 * l + σ) hy0 hydep, hpt]
      congr 1
      omega
  obtain ⟨t1, h1⟩ := hrob 1 le_rfl (by norm_num)
  obtain ⟨t2, h2⟩ := hrob 2 (by norm_num) le_rfl
  exact ⟨(n + 1) % 3, (n + 2) % 3, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
    by omega, ⟨t1, h1⟩, ⟨t2, h2⟩⟩

/-- The survey's bound at `k = 3`, `f = 1`: `2ρ^ρ/(ρ−1)^{ρ−1} + 1 = (8/3)·4^{1/3} + 1`,
`ρ = 4/3`. -/
lemma bound_three :
    (2 * ((2 * (1 + 1)) / ((3 : ℕ) : ℝ)) ^ (((2 * (1 + 1)) / ((3 : ℕ) : ℝ)) : ℝ)) /
      ((((2 * (1 + 1)) / ((3 : ℕ) : ℝ)) - 1) ^ ((((2 * (1 + 1)) / ((3 : ℕ) : ℝ)) - 1) : ℝ)) + 1
      = T3 := by
  have e : (2 * (1 + 1 : ℝ)) / ((3 : ℕ) : ℝ) = 4 / 3 := by norm_num
  rw [e]
  have e2 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [e2]
  have e3 : (4 / 3 : ℝ) ^ ((4 / 3 : ℝ)) = 4 / 3 * (4 / 3 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 / 3 : ℝ) ^ ((4 / 3 : ℝ)) = (4 / 3 : ℝ) ^ ((1 : ℝ) + 1 / 3) by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have e4 : (4 / 3 : ℝ) ^ ((1 : ℝ) / 3) / (1 / 3 : ℝ) ^ ((1 : ℝ) / 3) = q3 := by
    rw [← Real.div_rpow (by norm_num) (by norm_num)]; unfold q3; norm_num
  rw [e3]
  have : 2 * (4 / 3 * (4 / 3 : ℝ) ^ ((1 : ℝ) / 3)) / (1 / 3 : ℝ) ^ ((1 : ℝ) / 3) =
      8 / 3 * ((4 / 3 : ℝ) ^ ((1 : ℝ) / 3) / (1 / 3 : ℝ) ^ ((1 : ℝ) / 3)) := by ring
  rw [this, e4]
  rfl

/-- The survey's bound at `k = 2`, `f = 1`: `ρ = 2`, `2·2²/1 + 1 = 9`. -/
lemma bound_two :
    (2 * ((2 * (1 + 1)) / ((2 : ℕ) : ℝ)) ^ (((2 * (1 + 1)) / ((2 : ℕ) : ℝ)) : ℝ)) /
      ((((2 * (1 + 1)) / ((2 : ℕ) : ℝ)) - 1) ^ ((((2 * (1 + 1)) / ((2 : ℕ) : ℝ)) - 1) : ℝ)) + 1
      = 9 := by
  have e : (2 * (1 + 1 : ℝ)) / ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [e]
  norm_num [Real.rpow_two]

/-! ## The row -/

/-- **[Czyzowicz2019FaultyLine, Theorem 1] at `f = 1`**: for `k = 2` robots the ratio `9`
(both robots double), for `k = 3` robots the ratio `(8/3)·4^{1/3} + 1 ≈ 5.233` (the
proportional schedule); in both cases `2ρ^ρ/(ρ−1)^{ρ−1} + 1`, `ρ = 4/k`. -/
theorem obligation_Czyzowicz2019FaultyLine_line_crash_0 :
    Claims.linear_search.obligation_Czyzowicz2019FaultyLine_line_crash_0
      Models.model_line_crash rfl := by
  intro k ⟨hk2, hk4⟩
  interval_cases k
  · refine ⟨⟨teamStrategy 2 P2 9, P2_admissible⟩, fun _ => rfl, trivial, trivial, ?_, ?_⟩
    · have hk : RobotsOk Models.parts_line_crash (teamStrategy 2 P2 9).k := by
        show Problems.RobotsAny 2; norm_num [Problems.RobotsAny]
      exact (admits_line_instance _ _ ⟨teamStrategy 2 P2 9, P2_admissible⟩ hk hk
        rfl rfl trivial (fun h => nomatch h)).imp
        fun w hw => ⟨hw, trivial⟩
    · intro w _ _
      refine ⟨teamStrategy_solves P2_admissible P2_cover w, ?_⟩
      rw [teamStrategy_cost, bound_two]
  · refine ⟨⟨teamStrategy 3 P3 T3, P3_admissible⟩, fun _ => rfl, trivial, trivial, ?_, ?_⟩
    · have hk : RobotsOk Models.parts_line_crash (teamStrategy 3 P3 T3).k := by
        show Problems.RobotsAny 3; norm_num [Problems.RobotsAny]
      exact (admits_line_instance _ _ ⟨teamStrategy 3 P3 T3, P3_admissible⟩ hk hk
        rfl rfl trivial (fun h => nomatch h)).imp
        fun w hw => ⟨hw, trivial⟩
    · intro w _ _
      refine ⟨teamStrategy_solves P3_admissible P3_cover w, ?_⟩
      rw [teamStrategy_cost, bound_three]

end

end MobilityMatters.Survey.LinearSearch.CrashLine
