module

public import MobilityMatters.Formalization.Bound.LinearSearch.LineThreeEmerging
public import MobilityMatters.Survey.LinearSearch.Shared.SliceAdmissibleCommon
public import MobilityMatters.Techniques.LinePlan.Motions
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Rows of the variant `line-three-emerging`: three wireless robots, upper bound `4.340445`

[Georgiou2026Emerging] (arXiv v1), Theorem 9 (Section 5.2, pp. 33-47; the upper bound of Theorem 7), for
three wireless robots and the fully-informed ratio (time over `max{|x|, τ}`).  The model is
`EmergingModels.model_line_three_emerging` (audit: hub task #870).

| Source | Lean name | Status |
|---|---|---|
| Theorem 9, fully-informed ratio at most `868089/200000` | `obligation_Georgiou2026Emerging_line_three_emerging_0_at_model` | PROVED |
| Definition 9, the three-peak paths with the parameters (73) | `outer`, `mirrored`, `middle`, `ref` | DEFINED |
| the visits and their evacuation times, for the parameters (73) | `one_scale`, `exists_visit` | PROVED |
| Theorem 9, emergence-aware ratio `4010599/1000000`, parameters (74) | none | NOT STATED here (the row is booked on the fully-informed ratio) |
| Section 5.2 for general parameters; Theorem 8 (one peak) | none | NOT STATED |

**The strategy.** Until the first detection the middle robot turns at `(-b)^q`.  Robot `1` stays on the
positive half-line: in the cycle of scale `S = b^(2q)` it turns at `S, u1 S, v1 S, u2 S, v2 S, u3 S` and
then at `b² S`.  Robot `2` makes the mirrored cycles at the odd powers of `b`.  At the first detection all
robots walk to the target.

**The proof.** A path is used only through its positions at the turns and its speed bound: at full speed
between two turns the position is forced (`visit_up`, `visit_down`), and near a turn the distance to the
target is bounded (`near`).  So every case is a set of linear inequalities in the distance `y` of the
target, with rational coefficients.
* `one_scale`: `y` lies in one of five bands of one scale.  If a visit is missed because the target has not
  emerged, the time of emergence is after that visit, and the next visit used is in time against it.
* `path_visit`: the scale is the first one of the side of the target at which the target is in reach and
  the middle robot returns over it after the emergence.
* `detect_facts`: a robot that leaves for the target at an earlier visit arrives no later than from a later
  one, so the bound for one visit gives the bound for the first detection.

**Differences from the paper's text** (the paper's class of strategies and its bound are unchanged).
* The cycles start at the scale `b⁻⁴`, not at `-∞`: the finite start of Section 2.2.
* The times at which the cycles start, `lag * S` and `c * S`, are rounded up at the ninth digit.  The robots
  wait for a moment at the end of a cycle instead of using the exact quotients `h` and `(b + 1)/(b - 1)`.
* Only the visits that the bound needs are used; the order of all visits (Lemma 13) and the order of the
  robots (Lemma 12) are not needed.

**Deviations.** Those of the model: `|x| ≥ 1` and deterministic strategies.
* `CausalE` compares all instances, also those that are not well formed.  On an instance whose target cannot
  be detected (not on the line, closer than `1`, or with a faulty robot) the robots search for ever
  (`Detectable`).
* The reports belong to the base strategy, which does not depend on `τ`: a robot reports the target when it
  is there for some emergence time.  The goal, the measure and the causality of the model do not read the
  reports.
-/

namespace MobilityMatters.Survey.LinearSearch.Rows.LineThreeEmergingUpper

open MobilityMatters.Formalization
open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Assemble.Search.Emergence
open MobilityMatters.Survey.EvacuationRows.LinePlan
open MobilityMatters.Survey.LinearSearch.EmergingModels

/-! ## Paths through given points -/

/-- A motion of speed at most `1`, on the whole time axis. -/
def Unit1 (p : ℝ → ℝ) : Prop := ∀ s t, |p t - p s| ≤ |t - s|

/-- **A path through given points**: if the positions `W n` at the times `T n` ask for speed at most `1`
from each to the next, and `W 0` can be reached from the origin by the time `T 0`, then some path of speed
at most `1` starts at the origin and is at `W n` at the time `T n` for every `n`. -/
theorem exists_path (T W : ℕ → ℝ) (h0 : |W 0| ≤ T 0)
    (hs : ∀ n, |W (n + 1) - W n| ≤ T (n + 1) - T n) :
    ∃ p : ℝ → ℝ, p 0 = 0 ∧ Unit1 p ∧ ∀ n, p (T n) = W n := by
  classical
  let T' : ℕ → ℝ := fun n => Nat.casesOn n 0 T
  let W' : ℕ → ℝ := fun n => Nat.casesOn n 0 W
  have hs' : ∀ n, |W' (n + 1) - W' n| ≤ T' (n + 1) - T' n := by
    rintro (_ | n)
    · show |W 0 - 0| ≤ T 0 - 0
      rwa [sub_zero, sub_zero]
    · exact hs n
  have hle : ∀ m k, |W' (m + k) - W' m| ≤ T' (m + k) - T' m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hs' (m + k)
      have h2 := abs_sub_le (W' (m + k + 1)) (W' (m + k)) (W' m)
      show |W' (m + k + 1) - W' m| ≤ T' (m + k + 1) - T' m
      linarith
  have hall : ∀ m n, |W' m - W' n| ≤ |T' m - T' n| := by
    intro m n
    rcases le_total m n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [abs_sub_comm (W' m), abs_sub_comm (T' m)]
      exact (hle m k).trans (le_abs_self _)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hle n k).trans (le_abs_self _)
  have hinv : ∀ n, T' (Function.invFun T' (T' n)) = T' n := fun n =>
    Function.invFun_eq ⟨n, rfl⟩
  have hval : ∀ n, W' (Function.invFun T' (T' n)) = W' n := fun n => by
    have h := hall (Function.invFun T' (T' n)) n
    rw [hinv n, sub_self, abs_zero] at h
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h)
  have hL : LipschitzOnWith 1 (fun t => W' (Function.invFun T' t)) (Set.range T') := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [Real.dist_eq, Real.dist_eq, hval, hval, NNReal.coe_one, one_mul]
    exact hall m n
  obtain ⟨p, hp, hpe⟩ := hL.extend_real
  have hp' : ∀ n, p (T' n) = W' n := fun n => (hpe ⟨n, rfl⟩).symm.trans (hval n)
  refine ⟨p, hp' 0, fun s t => ?_, fun n => hp' (n + 1)⟩
  have h := hp.dist_le_mul t s
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h

/-- **A self-similar path**: the turns `v i` at the times `r i` for `i < m`, then the same turns scaled by
`C` in space and by `|C|` in time, and so on. -/
theorem exists_similar_path (m : ℕ) (hm : 0 < m) (r v : ℕ → ℝ) (C : ℝ) (h0 : |v 0| ≤ r 0)
    (hs : ∀ i < m, |v (i + 1) - v i| ≤ r (i + 1) - r i) (hr : r m = |C| * r 0)
    (hv : v m = C * v 0) :
    ∃ p : ℝ → ℝ, p 0 = 0 ∧ Unit1 p ∧ ∀ q, ∀ i < m, p (|C| ^ q * r i) = C ^ q * v i := by
  obtain ⟨p, hp0, hp1, hp⟩ := exists_path (fun n => |C| ^ (n / m) * r (n % m))
    (fun n => C ^ (n / m) * v (n % m)) (by simpa using h0) (by
      intro n
      have hlt := Nat.mod_lt n hm
      have hstep : |C| ^ ((n + 1) / m) * r ((n + 1) % m) = |C| ^ (n / m) * r (n % m + 1) ∧
          C ^ ((n + 1) / m) * v ((n + 1) % m) = C ^ (n / m) * v (n % m + 1) := by
        have hn := Nat.div_add_mod n m
        rcases Nat.lt_or_ge (n % m + 1) m with h | h
        · have h1 : (n + 1) / m = n / m := by
            rw [show n + 1 = m * (n / m) + (n % m + 1) by omega, Nat.mul_add_div hm,
              Nat.div_eq_of_lt h, add_zero]
          have h2 : (n + 1) % m = n % m + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega), Nat.mod_eq_of_lt h]
          rw [h1, h2]; exact ⟨rfl, rfl⟩
        · have he : n % m + 1 = m := by omega
          have hn1 : n + 1 = m * (n / m + 1) := by rw [Nat.mul_succ]; omega
          have h1 : (n + 1) / m = n / m + 1 := by rw [hn1, Nat.mul_div_cancel_left _ hm]
          have h2 : (n + 1) % m = 0 := by rw [hn1, Nat.mul_mod_right]
          rw [h1, h2, he, hr, hv, pow_succ, pow_succ]
          exact ⟨by ring, by ring⟩
      show |C ^ ((n + 1) / m) * v ((n + 1) % m) - C ^ (n / m) * v (n % m)| ≤
        |C| ^ ((n + 1) / m) * r ((n + 1) % m) - |C| ^ (n / m) * r (n % m)
      rw [hstep.1, hstep.2, ← mul_sub, ← mul_sub, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (hs _ hlt) (pow_nonneg (abs_nonneg _) _))
  refine ⟨p, hp0, hp1, fun q i hi => ?_⟩
  have h := hp (m * q + i)
  have h1 : (m * q + i) / m = q := by
    rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
  have h2 : (m * q + i) % m = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simpa only [h1, h2] using h

/-- On a leg walked at full speed towards larger positions the path is where it must be. -/
theorem visit_up {p : ℝ → ℝ} (hp : Unit1 p) {T w T' w' y t : ℝ} (h : p T = w) (h' : p T' = w')
    (hd : T' - T = w' - w) (h1 : w ≤ y) (h2 : y ≤ w') (ht : t = T + (y - w)) : p t = y := by
  have a := hp T t
  have b := hp t T'
  rw [h, abs_of_nonneg (show 0 ≤ t - T by linarith)] at a
  rw [h', abs_of_nonneg (show 0 ≤ T' - t by linarith)] at b
  linarith [le_abs_self (p t - w), le_abs_self (w' - p t)]

/-- On a leg walked at full speed towards smaller positions the path is where it must be. -/
theorem visit_down {p : ℝ → ℝ} (hp : Unit1 p) {T w T' w' y t : ℝ} (h : p T = w) (h' : p T' = w')
    (hd : T' - T = w - w') (h1 : w' ≤ y) (h2 : y ≤ w) (ht : t = T + (w - y)) : p t = y := by
  have a := hp T t
  have b := hp t T'
  rw [h, abs_of_nonneg (show 0 ≤ t - T by linarith)] at a
  rw [h', abs_of_nonneg (show 0 ≤ T' - t by linarith)] at b
  linarith [neg_abs_le (p t - w), neg_abs_le (w' - p t)]

/-! ## The parameters -/

/-- The base of the scales ([Georgiou2026Emerging], (73)). -/
noncomputable def b : ℝ := 9302613 / 5000000
/-- The first outer turn. -/
noncomputable def u1 : ℝ := 44276717 / 20000000
/-- The first inner turn. -/
noncomputable def v1 : ℝ := 3081629 / 2000000
/-- The second outer turn. -/
noncomputable def u2 : ℝ := 17732868 / 6250000
/-- The second inner turn. -/
noncomputable def v2 : ℝ := 52566857 / 20000000
/-- The third outer turn. -/
noncomputable def u3 : ℝ := 501013001 / 100000000
/-- A side robot starts the cycle of scale `s` at the time `lag * s`; rounded up at the ninth digit. -/
noncomputable def lag : ℝ := 1487397627 / 500000000
/-- The middle robot is at its turn of distance `s` at the time `c * s`; `(b + 1)/(b - 1)` rounded up at
the ninth digit. -/
noncomputable def c : ℝ := 1662084529 / 500000000
/-- The ratio of the row. -/
noncomputable def ratio : ℝ := 868089 / 200000

/-- The turns of a side robot in the cycle of scale `1`; the next cycle starts at `b²`. -/
noncomputable def turn : ℕ → ℝ
  | 0 => 1
  | 1 => u1
  | 2 => v1
  | 3 => u2
  | 4 => v2
  | 5 => u3
  | _ => b ^ 2

/-- The times of the turns of a side robot in the cycle of scale `1`. -/
noncomputable def time : ℕ → ℝ
  | 0 => lag
  | 1 => lag + (u1 - 1)
  | 2 => lag + (u1 - 1) + (u1 - v1)
  | 3 => lag + (u1 - 1) + (u1 - v1) + (u2 - v1)
  | 4 => lag + (u1 - 1) + (u1 - v1) + (u2 - v1) + (u2 - v2)
  | 5 => lag + (u1 - 1) + (u1 - v1) + (u2 - v1) + (u2 - v2) + (u3 - v2)
  | _ => b ^ 2 * lag

/-- The turns of the middle robot in the leg of scale `1`: it leaves `1`, reaches `-b` at full speed and
waits there for the next leg. -/
noncomputable def midTurn : ℕ → ℝ
  | 0 => 1
  | _ => -b

/-- The times of `midTurn`. -/
noncomputable def midTime : ℕ → ℝ
  | 0 => c
  | 1 => c + (1 + b)
  | _ => b * c

/-! ## One scale -/

/-- **A path is near a point**: from a known position `w` at the time `T`, a path of speed at most `1` is
at the time `t` within `|t - T| + |w - y|` of `y`. -/
theorem near {p : ℝ → ℝ} (hp : Unit1 p) {T w t y D m : ℝ} (hT : p T = w) (hD : D ≤ m)
    (h1 : t + (t - T) + (w - y) ≤ ratio * D) (h2 : t + (t - T) + (y - w) ≤ ratio * D)
    (h3 : t + (T - t) + (w - y) ≤ ratio * D) (h4 : t + (T - t) + (y - w) ≤ ratio * D) :
    t + |p t - y| ≤ ratio * m := by
  have a := hp T t
  have e := abs_sub_le (p t) w y
  have hm : ratio * D ≤ ratio * m := mul_le_mul_of_nonneg_left hD (by norm_num [ratio])
  rw [hT] at a
  rcases abs_cases (t - T) with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases (w - y) with ⟨h', -⟩ | ⟨h', -⟩ <;>
    linarith

/-- **The positions at one scale**.  The middle robot is `A`, the robot of the side of the target is `M`
and the other one is `O`; the scale of the cycle of `M` before the last is `1`. -/
structure Scale (A M O : ℝ → ℝ) : Prop where
  hA : Unit1 A
  hM : Unit1 M
  hO : Unit1 O
  A0 : A c = 1
  A2 : A (b ^ 2 * c) = b ^ 2
  A3 : A (b ^ 3 * c) = -b ^ 3
  A3' : A (b ^ 3 * (c + (1 + b))) = b ^ 4
  A4 : A (b ^ 4 * c) = b ^ 4
  A4' : A (b ^ 4 * (c + (1 + b))) = -b ^ 5
  M0 : ∀ i < 6, M (time i) = turn i
  M2 : ∀ i < 6, M (b ^ 2 * time i) = b ^ 2 * turn i
  M4 : M (b ^ 4 * time 0) = b ^ 4 * turn 0
  O1 : ∀ i < 6, O (b * time i) = -b * turn i
  O3 : ∀ i < 6, O (b ^ 3 * time i) = -b ^ 3 * turn i

/-- **A visit in time for all**: `A` or `M` is at `y` at a time `t ≥ s` from which every robot reaches
`y` by `ratio * max y s`. -/
def Meets (A M O : ℝ → ℝ) (y s : ℝ) : Prop :=
  ∃ t, 0 ≤ t ∧ s ≤ t ∧ (A t = y ∨ M t = y) ∧ t + |A t - y| ≤ ratio * max y s ∧
    t + |M t - y| ≤ ratio * max y s ∧ t + |O t - y| ≤ ratio * max y s

/-- A visit of `M`: only the two other robots have to be bounded. -/
theorem Meets.of_M {A M O : ℝ → ℝ} {y s : ℝ} (t : ℝ) (h0 : 0 ≤ t) (h1 : s ≤ t) (h2 : M t = y)
    (h3 : t + |A t - y| ≤ ratio * max y s) (h4 : t + |O t - y| ≤ ratio * max y s) :
    Meets A M O y s := by
  refine ⟨t, h0, h1, Or.inr h2, h3, ?_, h4⟩
  rw [h2, sub_self, abs_zero]
  linarith [abs_nonneg (A t - y)]

/-- A visit of `A`: only the two other robots have to be bounded. -/
theorem Meets.of_A {A M O : ℝ → ℝ} {y s : ℝ} (t : ℝ) (h0 : 0 ≤ t) (h1 : s ≤ t) (h2 : A t = y)
    (h3 : t + |M t - y| ≤ ratio * max y s) (h4 : t + |O t - y| ≤ ratio * max y s) :
    Meets A M O y s := by
  refine ⟨t, h0, h1, Or.inl h2, ?_, h3, h4⟩
  rw [h2, sub_self, abs_zero]
  linarith [abs_nonneg (M t - y)]

set_option linter.unusedSimpArgs false

/-- The return of `A` from `b⁴` serves every target that `A` passed before `s` on its way to `b⁴`. -/
theorem meets_return {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (hy0 : 0 < y) (hy : y ≤ b ^ 4) (hs : s ≤ b ^ 4 * c + b ^ 4 - y) (h : b ^ 3 * c + (y - -b ^ 3) < s) :
    Meets A M O y s := by
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] at hy
  refine .of_A (b ^ 4 * c + (b ^ 4 - y)) ?_ (by linarith only [hs])
    (visit_down S.hA S.A4 S.A4' ?_ ?_ ?_ rfl)
    (near S.hM (S.M0 0 (by norm_num)) (D := b ^ 3 * c + (y - -b ^ 3)) (h.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
    (near S.hO (S.O1 0 (by norm_num)) (D := b ^ 3 * c + (y - -b ^ 3)) (h.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [hy0, hy]

/-- Targets at the distance at most `b²`, after the return of `A` from `b²`. -/
theorem meets_near {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (hy0 : 0 < y) (g : y ≤ b ^ 2) (hs : s ≤ b ^ 4 * c + b ^ 4 - y) (h : b ^ 2 * c + b ^ 2 - y < s) :
    Meets A M O y s := by
  have hy : y ≤ b ^ 4 := g.trans (pow_le_pow_right₀ (by norm_num [b]) (by norm_num))
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] at g
  rcases le_or_gt s (b ^ 3 * c + (y - -b ^ 3)) with hP | hP
  · refine .of_A (b ^ 3 * c + (y - -b ^ 3)) ?_ hP
      (visit_up S.hA S.A3 S.A3' ?_ ?_ ?_ rfl)
      (near S.hM (S.M2 2 (by norm_num)) (D := b ^ 2 * c + b ^ 2 - y) (h.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
      (near S.hO (S.O3 2 (by norm_num)) (D := b ^ 2 * c + b ^ 2 - y) (h.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
    simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [hy0, g]
  · exact meets_return S hy0 hy hs hP

/-- Targets between `b²` and the third outer turn `u3` of the earlier cycle: `M` passes them on the way to `u3`, and again at the start of the next cycle. -/
theorem meets_band_one {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (g : b ^ 2 < y) (g' : y ≤ u3) (hs : s ≤ b ^ 4 * c + b ^ 4 - y) :
    Meets A M O y s := by
  have hy0 : 0 < y := (by norm_num [b] : (0 : ℝ) < b ^ 2).trans g
  have hy : y ≤ b ^ 4 := g'.trans (by norm_num [b, u1, u2, u3])
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] at g g'
  rcases le_or_gt s (time 4 + (y - turn 4)) with h0 | h0
  · refine .of_M (time 4 + (y - turn 4)) ?_ h0
      (visit_up S.hM (S.M0 4 (by norm_num)) (S.M0 5 (by norm_num)) ?_ ?_ ?_ rfl)
      (near S.hA S.A0 (D := y) (le_max_left y s) ?_ ?_ ?_ ?_)
      (near S.hO (S.O1 0 (by norm_num)) (D := y) (le_max_left y s) ?_ ?_ ?_ ?_) <;>
    simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
  rcases le_or_gt s (b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) with h1 | h1
  · refine .of_M (b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) ?_ h1
      (visit_up S.hM (S.M2 0 (by norm_num)) (S.M2 1 (by norm_num)) ?_ ?_ ?_ rfl)
      (near S.hA S.A0 (D := time 4 + (y - turn 4)) (h0.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
      (near S.hO (S.O1 0 (by norm_num)) (D := time 4 + (y - turn 4)) (h0.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
    simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
  · rcases le_or_gt s (b ^ 3 * c + (y - -b ^ 3)) with hP | hP
    · refine .of_A (b ^ 3 * c + (y - -b ^ 3)) ?_ hP
        (visit_up S.hA S.A3 S.A3' ?_ ?_ ?_ rfl)
        (near S.hM S.M4 (D := b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
        (near S.hO (S.O3 2 (by norm_num)) (D := b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
      simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
    · exact meets_return S hy0 hy hs hP

/-- Targets between `u3` and `b² u1`: `M` passes them on the way to its first outer turn. -/
theorem meets_band_two {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (g : u3 < y) (g' : y ≤ b ^ 2 * u1) (hs : s ≤ b ^ 4 * c + b ^ 4 - y) :
    Meets A M O y s := by
  have hy0 : 0 < y := lt_trans (by norm_num [b, u1, u2, u3]) g
  have hy : y ≤ b ^ 4 := g'.trans (by norm_num [b, u1, u2, u3])
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] at g g'
  rcases le_or_gt s (b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) with h1 | h1
  · refine .of_M (b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) ?_ h1
      (visit_up S.hM (S.M2 0 (by norm_num)) (S.M2 1 (by norm_num)) ?_ ?_ ?_ rfl)
      (near S.hA S.A2 (D := y) (le_max_left y s) ?_ ?_ ?_ ?_)
      (near S.hO (S.O1 4 (by norm_num)) (D := y) (le_max_left y s) ?_ ?_ ?_ ?_) <;>
    simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
  · rcases le_or_gt s (b ^ 3 * c + (y - -b ^ 3)) with hP | hP
    · refine .of_A (b ^ 3 * c + (y - -b ^ 3)) ?_ hP
        (visit_up S.hA S.A3 S.A3' ?_ ?_ ?_ rfl)
        (near S.hM S.M4 (D := b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
        (near S.hO (S.O3 2 (by norm_num)) (D := b ^ 2 * time 0 + (y - b ^ 2 * turn 0)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
      simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
    · exact meets_return S hy0 hy hs hP

/-- Targets between `b² u1` and `b² u2`: `M` passes them on the way to its second outer turn. -/
theorem meets_band_three {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (g : b ^ 2 * u1 < y) (g' : y ≤ b ^ 2 * u2) (hs : s ≤ b ^ 4 * c + b ^ 4 - y) :
    Meets A M O y s := by
  have hy0 : 0 < y := lt_trans (by norm_num [b, u1, u2, u3]) g
  have hy : y ≤ b ^ 4 := g'.trans (by norm_num [b, u1, u2, u3])
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] at g g'
  rcases le_or_gt s (b ^ 2 * time 2 + (y - b ^ 2 * turn 2)) with h1 | h1
  · refine .of_M (b ^ 2 * time 2 + (y - b ^ 2 * turn 2)) ?_ h1
      (visit_up S.hM (S.M2 2 (by norm_num)) (S.M2 3 (by norm_num)) ?_ ?_ ?_ rfl)
      (near S.hA S.A2 (D := y) (le_max_left y s) ?_ ?_ ?_ ?_)
      (near S.hO (S.O3 0 (by norm_num)) (D := y) (le_max_left y s) ?_ ?_ ?_ ?_) <;>
    simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
  · rcases le_or_gt s (b ^ 3 * c + (y - -b ^ 3)) with hP | hP
    · refine .of_A (b ^ 3 * c + (y - -b ^ 3)) ?_ hP
        (visit_up S.hA S.A3 S.A3' ?_ ?_ ?_ rfl)
        (near S.hM (S.M0 0 (by norm_num)) (D := b ^ 2 * time 2 + (y - b ^ 2 * turn 2)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
        (near S.hO (S.O1 0 (by norm_num)) (D := b ^ 2 * time 2 + (y - b ^ 2 * turn 2)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
      simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
    · exact meets_return S hy0 hy hs hP

/-- Targets between `b² u2` and `b⁴`: `M` passes them on the way to its third outer turn. -/
theorem meets_band_four {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (g : b ^ 2 * u2 < y) (g' : y ≤ b ^ 4) (hs : s ≤ b ^ 4 * c + b ^ 4 - y) :
    Meets A M O y s := by
  have hy0 : 0 < y := lt_trans (by norm_num [b, u1, u2, u3]) g
  have hy := g'
  simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] at g g'
  rcases le_or_gt s (b ^ 2 * time 4 + (y - b ^ 2 * turn 4)) with h1 | h1
  · refine .of_M (b ^ 2 * time 4 + (y - b ^ 2 * turn 4)) ?_ h1
      (visit_up S.hM (S.M2 4 (by norm_num)) (S.M2 5 (by norm_num)) ?_ ?_ ?_ rfl)
      (near S.hA S.A2 (D := y) (le_max_left y s) ?_ ?_ ?_ ?_)
      (near S.hO (S.O3 0 (by norm_num)) (D := y) (le_max_left y s) ?_ ?_ ?_ ?_) <;>
    simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
  · rcases le_or_gt s (b ^ 3 * c + (y - -b ^ 3)) with hP | hP
    · refine .of_A (b ^ 3 * c + (y - -b ^ 3)) ?_ hP
        (visit_up S.hA S.A3 S.A3' ?_ ?_ ?_ rfl)
        (near S.hM (S.M0 0 (by norm_num)) (D := b ^ 2 * time 4 + (y - b ^ 2 * turn 4)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_)
        (near S.hO (S.O1 0 (by norm_num)) (D := b ^ 2 * time 4 + (y - b ^ 2 * turn 4)) (h1.le.trans (le_max_right y s)) ?_ ?_ ?_ ?_) <;>
      simp only [time, turn, b, u1, v1, u2, v2, u3, lag, c, ratio] <;> linarith only [g, g']
    · exact meets_return S hy0 hy hs hP

/-- **One scale** ([Georgiou2026Emerging], Section 5.2).  If the target is at the distance `y ≤ b⁴`, if `s`
is not after the return of `A` from `b⁴`, and if either `y > b²` or `s` is after the return of `A` from
`b²`, then some visit of `y` after `s` is in time for all three robots. -/
theorem one_scale {A M O : ℝ → ℝ} (S : Scale A M O) {y s : ℝ}
    (hy0 : 0 < y) (hy : y ≤ b ^ 4) (hs : s ≤ b ^ 4 * c + b ^ 4 - y)
    (hc : b ^ 2 < y ∨ b ^ 2 * c + b ^ 2 - y < s) :
    Meets A M O y s := by
  rcases le_or_gt y (b ^ 2) with g | g
  · exact meets_near S hy0 g hs (hc.resolve_left (not_lt.2 g))
  rcases le_or_gt y u3 with g' | g'
  · exact meets_band_one S g g' hs
  clear g; rename' g' => g
  rcases le_or_gt y (b ^ 2 * u1) with g' | g'
  · exact meets_band_two S g g' hs
  clear g; rename' g' => g
  rcases le_or_gt y (b ^ 2 * u2) with g' | g'
  · exact meets_band_three S g g' hs
  clear g; rename' g' => g
  exact meets_band_four S g hy hs


/-! ## The search paths -/

/-- The scale base `b` exceeds `1`, so the powers `b ^ k` grow and the cycles at successive scales expand. -/
theorem b_gt : 1 < b := by norm_num [b]

/-- The scale base `b` is positive, since `1 < b` by `b_gt`. -/
theorem b_pos : 0 < b := one_pos.trans b_gt

/-- A path of speed at most `1` with the turns of a side robot in all its cycles. -/
theorem exists_outer : ∃ p : ℝ → ℝ, p 0 = 0 ∧ Unit1 p ∧
    ∀ q, ∀ i < 6, p (|b ^ 2| ^ q * time i) = (b ^ 2) ^ q * turn i := by
  refine exists_similar_path 6 (by norm_num) time turn (b ^ 2) ?_ ?_ ?_ ?_
  · norm_num [turn, time, lag]
  · intro i hi
    interval_cases i <;> simp only [turn, time, b, u1, v1, u2, v2, u3, lag] <;>
      rw [abs_le] <;> constructor <;> norm_num
  · rw [abs_of_pos (pow_pos b_pos 2)]
    rfl
  · exact (mul_one _).symm

/-- A path of speed at most `1` with the turns of the middle robot. -/
theorem exists_mid : ∃ p : ℝ → ℝ, p 0 = 0 ∧ Unit1 p ∧
    ∀ q, ∀ i < 2, p (|-b| ^ q * midTime i) = (-b) ^ q * midTurn i := by
  refine exists_similar_path 2 (by norm_num) midTime midTurn (-b) ?_ ?_ ?_ ?_
  · norm_num [midTurn, midTime, c]
  · intro i hi
    interval_cases i <;> simp only [midTurn, midTime, b, c] <;>
      rw [abs_le] <;> constructor <;> norm_num
  · rw [abs_neg, abs_of_pos b_pos]
    rfl
  · exact (mul_one _).symm

/-- The path of the robot that searches the positive half-line: the turns of `turn`, scaled by `b²` from
each cycle to the next. -/
noncomputable def outer : ℝ → ℝ := exists_outer.choose

/-- The path of the middle robot: its turns are `(-b)^q`. -/
noncomputable def middle : ℝ → ℝ := exists_mid.choose

/-- The path of the robot that searches the negative half-line. -/
noncomputable def mirrored (t : ℝ) : ℝ := -b * outer (t / b)

/-- The side robot whose cycles have the scales `b^k` for the `k` of one parity. -/
noncomputable def sideRobot (k : ℕ) : ℝ → ℝ := if Even k then outer else mirrored

/-- `outer` has speed at most `1`: `|outer t - outer s| ≤ |t - s|` for all `s t`, that is `Unit1 outer`. -/
theorem outer_unit : Unit1 outer := exists_outer.choose_spec.2.1

/-- `middle` has speed at most `1`: `|middle t - middle s| ≤ |t - s|` for all `s t`, that is `Unit1 middle`. -/
theorem middle_unit : Unit1 middle := exists_mid.choose_spec.2.1

/-- `mirrored` has speed at most `1`: the rescaling `t ↦ -b * outer (t / b)` of `outer` preserves the speed bound, so `Unit1 mirrored`. -/
theorem mirrored_unit : Unit1 mirrored := by
  intro s t
  have h := outer_unit (s / b) (t / b)
  rw [← sub_div, abs_div, abs_of_pos b_pos, le_div_iff₀ b_pos] at h
  unfold mirrored
  rw [← mul_sub, abs_mul, abs_neg, abs_of_pos b_pos]
  linarith

/-- For every `k`, `sideRobot k` has speed at most `1`: it is `outer` when `k` is even and `mirrored` when `k` is odd, and both have speed at most `1`. -/
theorem sideRobot_unit (k : ℕ) : Unit1 (sideRobot k) := by
  unfold sideRobot
  split_ifs
  exacts [outer_unit, mirrored_unit]

/-- The positions of the side robots at their turns. -/
theorem sideRobot_at (k i : ℕ) (hi : i < 6) :
    sideRobot k (b ^ k * time i) = (-b) ^ k * turn i := by
  have h := fun q => exists_outer.choose_spec.2.2 q i hi
  simp only [abs_of_pos (pow_pos b_pos 2)] at h
  unfold sideRobot
  split_ifs with hk
  · obtain ⟨q, rfl⟩ := hk
    rw [← two_mul, pow_mul, pow_mul, neg_sq]
    exact h q
  · obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.1 hk
    have e : b ^ (2 * q + 1) * time i / b = (b ^ 2) ^ q * time i := by
      rw [pow_succ, pow_mul]
      field_simp [b_pos.ne']
    unfold mirrored
    rw [e, show outer ((b ^ 2) ^ q * time i) = _ from h q, pow_succ (-b), pow_mul (-b), neg_sq]
    ring

/-- The positions of the middle robot at its turns. -/
theorem middle_at (k i : ℕ) (hi : i < 2) :
    middle (b ^ k * midTime i) = (-b) ^ k * midTurn i := by
  have h : middle (|-b| ^ k * midTime i) = _ := exists_mid.choose_spec.2.2 k i hi
  rwa [abs_neg, abs_of_pos b_pos] at h

/-- A path seen at the scale `b^k`, on the side of that scale. -/
noncomputable def zoom (k : ℕ) (p : ℝ → ℝ) (t : ℝ) : ℝ := p (b ^ k * t) / (-b) ^ k

/-- The absolute value of `(-b) ^ k` is `b ^ k` for every `k`, since `b` is positive. -/
theorem abs_neg_b_pow (k : ℕ) : |(-b) ^ k| = b ^ k := by
  rw [abs_pow, abs_neg, abs_of_pos b_pos]

/-- `(-b) ^ k` is nonzero for every `k`, since `-b` is nonzero as `b` is positive. -/
theorem neg_b_pow_ne (k : ℕ) : (-b) ^ k ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 b_pos.ne')

/-- The change of scale keeps the speed at most `1`. -/
theorem zoom_unit {p : ℝ → ℝ} (hp : Unit1 p) (k : ℕ) : Unit1 (zoom k p) := by
  intro s t
  have hk := pow_pos b_pos k
  have h := hp (b ^ k * s) (b ^ k * t)
  rw [← mul_sub, abs_mul, abs_of_pos hk] at h
  unfold zoom
  rw [← sub_div, abs_div, abs_neg_b_pow, div_le_iff₀ hk]
  linarith

/-- A known position, seen at the scale `b^k`. -/
theorem zoom_at {p : ℝ → ℝ} {k j : ℕ} {T w : ℝ}
    (h : p (b ^ (k + j) * T) = (-b) ^ (k + j) * w) : zoom k p (b ^ j * T) = (-b) ^ j * w := by
  unfold zoom
  rw [← mul_assoc, ← pow_add, h, pow_add, mul_assoc, mul_div_cancel_left₀ _ (neg_b_pow_ne k)]

/-- The three paths have the positions of `Scale` at every scale. -/
theorem scale (k : ℕ) :
    Scale (zoom k middle) (zoom k (sideRobot k)) (zoom k (sideRobot (k + 1))) := by
  have e2 : sideRobot (k + 2) = sideRobot k := by simp [sideRobot, Nat.even_add]
  have e4 : sideRobot (k + 4) = sideRobot k := by
    have : Even 4 := by decide
    simp [sideRobot, Nat.even_add, this]
  have e3 : sideRobot (k + 3) = sideRobot (k + 1) := by
    rw [show k + 3 = k + 1 + 2 by ring]
    simp [sideRobot, Nat.even_add]
  have mid := fun j i hi => zoom_at (middle_at (k + j) i hi)
  have m0 := fun i hi => zoom_at (j := 0) (sideRobot_at k i hi)
  have m2 := fun i hi => zoom_at (sideRobot_at (k + 2) i hi)
  have m4 := zoom_at (sideRobot_at (k + 4) 0 (by norm_num))
  have o1 := fun i hi => zoom_at (sideRobot_at (k + 1) i hi)
  have o3 := fun i hi => zoom_at (sideRobot_at (k + 3) i hi)
  rw [e2] at m2
  rw [e4] at m4
  rw [e3] at o3
  refine ⟨zoom_unit middle_unit k, zoom_unit (sideRobot_unit _) k, zoom_unit (sideRobot_unit _) k,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [midTime, midTurn] using mid 0 0 (by norm_num)
  · exact (mid 2 0 (by norm_num)).trans (by simp only [midTurn]; ring)
  · exact (mid 3 0 (by norm_num)).trans (by simp only [midTurn]; ring)
  · exact (mid 3 1 (by norm_num)).trans (by simp only [midTurn]; ring)
  · exact (mid 4 0 (by norm_num)).trans (by simp only [midTurn]; ring)
  · exact (mid 4 1 (by norm_num)).trans (by simp only [midTurn]; ring)
  · intro i hi
    simpa using m0 i hi
  · exact fun i hi => (m2 i hi).trans (by ring)
  · exact m4.trans (by ring)
  · intro i hi
    simpa using o1 i hi
  · exact fun i hi => (o3 i hi).trans (by ring)

/-- The paths of the three robots, before the scaling that lets the search start at distance `1`. -/
noncomputable def path : Fin 3 → ℝ → ℝ := ![middle, outer, mirrored]

/-- Every point is on the side of the even scales or on that of the odd ones. -/
theorem exists_parity (x : ℝ) : ∃ i : ℕ, i ≤ 1 ∧ (-1) ^ i * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨0, by omega, by simp [abs_of_nonneg h]⟩
  · exact ⟨1, le_rfl, by simp [abs_of_nonpos h]⟩

/-- **The paths visit every point in time** ([Georgiou2026Emerging], Theorem 9): for `|x| ≥ b⁴` and every
`s ≥ 0`, some robot is at `x` at a time `t ≥ s` from which all three reach `x` by
`ratio * max{|x|, s}`. -/
theorem path_visit {x s : ℝ} (hx : b ^ 4 ≤ |x|) (hs : 0 ≤ s) :
    ∃ t, 0 ≤ t ∧ s ≤ t ∧ (∃ j, path j t = x) ∧
      ∀ j, t + |path j t - x| ≤ ratio * max |x| s := by
  classical
  have hb := b_gt
  have hb4 : 1 ≤ b ^ 4 := one_le_pow₀ hb.le
  have hc0 : 0 < c := by norm_num [c]
  have hx0 : 0 < |x| := by linarith
  obtain ⟨i, hi, hside⟩ := exists_parity x
  have hex : ∃ m : ℕ, |x| ≤ b ^ (i + 2 * m) * b ^ 4 ∧
      s ≤ b ^ (i + 2 * m) * (b ^ 4 * c + b ^ 4) - |x| := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (|x| + s) hb
    have h1 : b ^ m ≤ b ^ (i + 2 * m) := pow_le_pow_right₀ hb.le (by omega)
    have h2 : 0 ≤ b ^ (i + 2 * m) := (pow_pos b_pos _).le
    have h3 := mul_le_mul_of_nonneg_left hb4 h2
    have h4 := mul_nonneg h2 (mul_pos (pow_pos b_pos 4) hc0).le
    exact ⟨m, by linarith, by rw [mul_add]; linarith⟩
  obtain ⟨hd, hr⟩ := Nat.find_spec hex
  have hmin : ∀ n < Nat.find hex, ¬ _ := fun n hn => Nat.find_min hex hn
  generalize Nat.find hex = m at hd hr hmin
  have hsgn : (-1 : ℝ) ^ (i + 2 * m) = (-1) ^ i := by rw [pow_add, pow_mul]; simp
  have hcase : b ^ (i + 2 * m) * b ^ 2 < |x| ∨
      b ^ (i + 2 * m) * (b ^ 2 * c + b ^ 2) - |x| < s := by
    rcases m with _ | n
    · left
      have h1 : b ^ (i + 2 * 0) ≤ b ^ 1 := pow_le_pow_right₀ hb.le (by omega)
      have h2 : b ^ (i + 2 * 0) * b ^ 2 ≤ b ^ 1 * b ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (pow_pos b_pos 2).le
      have h3 : b ^ 1 * b ^ 2 < b ^ 4 := by
        rw [← pow_add]
        exact pow_lt_pow_right₀ hb (by norm_num)
      linarith
    · have e : b ^ (i + 2 * (n + 1)) = b ^ (i + 2 * n) * b ^ 2 := by rw [← pow_add]; congr 1
      have hf := hmin n (Nat.lt_succ_self n)
      by_cases hn : |x| ≤ b ^ (i + 2 * n) * b ^ 4
      · right
        have := not_le.1 fun h => hf ⟨hn, h⟩
        rw [e]
        linarith
      · left
        rw [e]
        linarith [not_le.1 hn]
  generalize i + 2 * m = k at hd hr hsgn hcase
  have hk := pow_pos b_pos k
  have ex : (-b) ^ k * (|x| / b ^ k) = x := by
    rw [neg_pow, hsgn, mul_assoc, mul_div_cancel₀ _ hk.ne', hside]
  obtain ⟨t, h0, hst, hv, hA, hM, hO⟩ := one_scale (scale k) (y := |x| / b ^ k) (s := s / b ^ k)
    (div_pos hx0 hk) ((div_le_iff₀ hk).2 (by linarith))
    (by rw [div_le_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']; linarith)
    (by
      rw [lt_div_iff₀ hk, lt_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
      rcases hcase with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
  have hmax : b ^ k * max (|x| / b ^ k) (s / b ^ k) = max |x| s := by
    rw [mul_max_of_nonneg _ _ hk.le, mul_div_cancel₀ _ hk.ne', mul_div_cancel₀ _ hk.ne']
  have at_x : ∀ p : ℝ → ℝ, zoom k p t = |x| / b ^ k → p (b ^ k * t) = x := by
    intro p h
    unfold zoom at h
    rw [← ex, ← h, mul_div_cancel₀ _ (neg_b_pow_ne k)]
  have back : ∀ p : ℝ → ℝ,
      t + |zoom k p t - |x| / b ^ k| ≤ ratio * max (|x| / b ^ k) (s / b ^ k) →
      b ^ k * t + |p (b ^ k * t) - x| ≤ ratio * max |x| s := by
    intro p h
    have e : p (b ^ k * t) - x = (-b) ^ k * (zoom k p t - |x| / b ^ k) := by
      unfold zoom
      rw [mul_sub, ex, mul_div_cancel₀ _ (neg_b_pow_ne k)]
    rw [e, abs_mul, abs_neg_b_pow, ← mul_add, ← hmax]
    linarith [mul_le_mul_of_nonneg_left h hk.le]
  have hsides : (sideRobot k = outer ∧ sideRobot (k + 1) = mirrored) ∨
      (sideRobot k = mirrored ∧ sideRobot (k + 1) = outer) := by
    by_cases h : Even k
    · exact Or.inl ⟨by simp [sideRobot, h], by simp [sideRobot, h, Nat.even_add_one]⟩
    · exact Or.inr ⟨by simp [sideRobot, h], by simp [sideRobot, h, Nat.even_add_one]⟩
  have bA := back _ hA
  have bM := back _ hM
  have bO := back _ hO
  refine ⟨b ^ k * t, mul_nonneg hk.le h0, by rw [div_le_iff₀ hk] at hst; linarith, ?_, ?_⟩
  · rcases hv with h | h
    · exact ⟨0, at_x _ h⟩
    · have := at_x _ h
      rcases hsides with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this
      exacts [⟨1, this⟩, ⟨2, this⟩]
  · intro j
    rcases hsides with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at bM <;> rw [e'] at bO <;> fin_cases j
    exacts [bA, bM, bO, bA, bO, bM]

/-- **The search paths** of the three robots before any detection: robot `0` is the middle one, robot `1`
searches the positive half-line and robot `2` the negative one.  They are `path`, scaled by `b⁻⁴`. -/
noncomputable def ref (i : Fin 3) (t : ℝ) : ℝ := path i (b ^ 4 * t) / b ^ 4

/-- For every `i : Fin 3`, `path i` has speed at most `1`: `path` is `![middle, outer, mirrored]`, and each of the three has speed at most `1`. -/
theorem path_unit (i : Fin 3) : Unit1 (path i) := by
  fin_cases i
  exacts [middle_unit, outer_unit, mirrored_unit]

/-- For every `i : Fin 3`, `path i 0 = 0`: all three robots start at the origin. -/
theorem path_zero (i : Fin 3) : path i 0 = 0 := by
  have h : outer 0 = 0 := exists_outer.choose_spec.1
  fin_cases i
  · exact exists_mid.choose_spec.1
  · exact h
  · show -b * outer (0 / b) = 0
    rw [zero_div, h, mul_zero]

/-- The robots start at the origin. -/
theorem ref_zero (i : Fin 3) : ref i 0 = 0 := by
  unfold ref
  rw [mul_zero, path_zero, zero_div]

/-- The search paths have speed at most `1`. -/
theorem ref_unit (i : Fin 3) : Unit1 (ref i) := by
  intro s t
  have hk := pow_pos b_pos 4
  have h := path_unit i (b ^ 4 * s) (b ^ 4 * t)
  rw [← mul_sub, abs_mul, abs_of_pos hk] at h
  unfold ref
  rw [← sub_div, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  linarith

/-- For every `i : Fin 3`, `ref i` is `Lip1`: for `0 ≤ s` and `s ≤ t`, `|ref i t - ref i s| ≤ t - s`, as the speed bound `ref_unit` gives. -/
theorem ref_lip (i : Fin 3) : Lip1 (ref i) := by
  intro s t _ hst
  have h := ref_unit i s t
  rwa [abs_of_nonneg (sub_nonneg.2 hst)] at h

/-- For every `i : Fin 3`, `ref i` is continuous, as its speed is at most `1` by `ref_unit`. -/
theorem ref_continuous (i : Fin 3) : Continuous (ref i) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun s t => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact ref_unit i t s

/-- **The search paths visit every target in time**: for `|x| ≥ 1` and `s ≥ 0`, some robot is at `x` at a
time `v ≥ s` from which all three reach `x` by `ratio * max{|x|, s}`. -/
theorem exists_visit {x s : ℝ} (hx : 1 ≤ |x|) (hs : 0 ≤ s) :
    ∃ v, 0 ≤ v ∧ s ≤ v ∧ (∃ j, ref j v = x) ∧ ∀ j, v + |ref j v - x| ≤ ratio * max |x| s := by
  have hk := pow_pos b_pos 4
  have hax : |b ^ 4 * x| = b ^ 4 * |x| := by rw [abs_mul, abs_of_pos hk]
  obtain ⟨t, h0, hst, ⟨j, hj⟩, hall⟩ := path_visit (x := b ^ 4 * x) (s := b ^ 4 * s)
    (by rw [hax]; exact le_mul_of_one_le_right hk.le hx) (mul_nonneg hk.le hs)
  have et : b ^ 4 * (t / b ^ 4) = t := mul_div_cancel₀ _ hk.ne'
  refine ⟨t / b ^ 4, div_nonneg h0 hk.le, (le_div_iff₀ hk).2 (by linarith), ⟨j, ?_⟩, fun i => ?_⟩
  · unfold ref
    rw [et, hj, mul_div_cancel_left₀ _ hk.ne']
  · have h := hall i
    rw [hax, ← mul_max_of_nonneg _ _ hk.le] at h
    have e : path i t - b ^ 4 * x = b ^ 4 * (ref i (t / b ^ 4) - x) := by
      unfold ref
      rw [et, mul_sub, mul_div_cancel₀ _ hk.ne']
    rw [e, abs_mul, abs_of_pos hk] at h
    refine le_of_mul_le_mul_left ?_ hk
    rw [mul_add, et]
    linarith

/-! ## The first detection -/

/-- The times from `tau` on at which some robot is at `x` on its search path. -/
def visits (tau x : ℝ) : Set ℝ := {t | 0 ≤ t ∧ tau ≤ t ∧ ∃ j, ref j t = x}

/-- The **first detection** of a target `x` that emerges at the time `tau`. -/
noncomputable def detect (tau x : ℝ) : ℝ := sInf (visits tau x)

theorem visits_bddBelow (tau x : ℝ) : BddBelow (visits tau x) := ⟨0, fun _ h => h.1⟩

/-- The first detection is a visit, and it is early enough for every robot: going to the target from an
earlier visit is never slower than going from a later one. -/
theorem detect_facts {tau x : ℝ} (ht : 0 ≤ tau) (hx : 1 ≤ |x|) :
    (0 ≤ detect tau x ∧ tau ≤ detect tau x ∧ ∃ j, ref j (detect tau x) = x) ∧
      ∀ j, detect tau x + |ref j (detect tau x) - x| ≤ ratio * max |x| tau := by
  obtain ⟨v, h0, hv, he, hb⟩ := exists_visit hx ht
  have hmem : v ∈ visits tau x := ⟨h0, hv, he⟩
  have hcl : IsClosed (visits tau x) := by
    refine (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_const continuous_id).inter ?_)
    show IsClosed {t | ∃ j, ref j t = x}
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq (ref_continuous j) continuous_const
  refine ⟨hcl.csInf_mem ⟨v, hmem⟩ (visits_bddBelow tau x), fun j => ?_⟩
  have hle : detect tau x ≤ v := csInf_le (visits_bddBelow tau x) hmem
  have h1 := ref_unit j v (detect tau x)
  rw [abs_sub_comm (detect tau x), abs_of_nonneg (sub_nonneg.2 hle)] at h1
  linarith [hb j, abs_sub_le (ref j (detect tau x)) (ref j v) x]

/-! ## The strategy -/

/-- The position of a robot when the target `x` emerges at `tau`: its search path until the first
detection, then the walk to the target.  The weight and the queen of the instance are not used. -/
noncomputable def pos (tau : ℝ) (_ : ℝ) (_ : ℕ) (x : ℝ) (i : Fin 3) : ℝ → ℝ :=
  follow (ref i) (detect tau x) x

/-- The **strategy** as an ordinary plan on the line, for a fixed emergence time. -/
noncomputable def plan (tau : ℝ) : SearchStrategy := linePlan (pos tau) ratio ∅

/-- The targets a robot can detect: on the line, at distance at least `1`, with no faulty robot.  Every
well-formed instance of the variant satisfies this (`detectable_of_wellFormed`). -/
def Detectable (w : SearchInstance) : Prop :=
  w.hidden 1 = 0 ∧ 1 ≤ |w.hidden 0| ∧ w.faulty = ∅

open Classical in
/-- The trajectories: the plan of the emergence time; on an instance whose target cannot be detected,
the search path for ever. -/
noncomputable def motion (tau : ℝ) (w : SearchInstance) (r : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  if Detectable w then (plan tau).γ w r i t else !₂[ref i t, 0]

open Classical in
/-- The **strategy for an emerging target**, of ratio `4.340445`. -/
noncomputable def strategy : EStrategy where
  base := { plan 0 with
    γ := motion 0
    reports := fun w i t =>
      if ∃ tau : ℝ, motion tau w (fun _ => 0) i t = w.hidden then some w.hidden else none }
  γE := motion

theorem motion_eq {w : SearchInstance} (hw : Detectable w) (tau : ℝ) :
    motion tau w = (plan tau).γ w := by
  funext r i t
  simp only [motion, hw, ↓reduceIte]

/-- Every well-formed instance has a detectable target. -/
theorem detectable_of_wellFormed {w : SearchInstance}
    (hw : Compose.WellFormed parts_line_three_emerging w) : Detectable w := by
  have hcard : w.faulty.card ≤ 0 := hw.2.2.2.2.2.1
  exact ⟨(domainOk_line rfl hw).1, (line_facts rfl hw).1,
    Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)⟩

/-- Some robot is at the target at the first detection. -/
theorem exists_finder {tau x : ℝ} (ht : 0 ≤ tau) (hx : 1 ≤ |x|) (W : ℝ) (q : ℕ) :
    ∃ j, pos tau W q x j (detect tau x) = x := by
  obtain ⟨j, hj⟩ := (detect_facts ht hx).1.2.2
  refine ⟨j, ?_⟩
  unfold pos
  rw [follow_le le_rfl, hj]

/-- **The plan is admissible** for every emergence time. -/
theorem plan_admissible {tau : ℝ} (ht : 0 ≤ tau) :
    Compose.Admissible parts_line_three_emerging (plan tau) := by
  have hx : ∀ w, Compose.WellFormed parts_line_three_emerging w → 1 ≤ |w.hidden 0| :=
    fun w hw => (line_facts rfl hw).1
  refine linePlan_admissible (pos tau) ratio ∅ parts_line_three_emerging rfl rfl rfl
    (show Problems.RobotsThree 3 from rfl) ?_ ?_ ?_ rfl
    Model.Algorithm.Deterministic.admitsCoinFree
  · intro w hw i
    unfold pos
    rw [follow_le (detect_facts ht (hx w hw)).1.1, ref_zero]
  · intro w _ i
    exact follow_lip (ref_lip i) _ _
  · intro w w' hw hw'
    refine commOk_parts rfl (c := .wireless) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_
    refine linePlan_commOk (pos tau) ratio ∅ parts_line_three_emerging .wireless rfl
      (fun _ _ i => ref i) ?_ w w' hw hw'
    intro v hv i s hne
    obtain ⟨j, hj⟩ := exists_finder ht (hx v hv) v.weight v.queen
    have hlt : detect tau (v.hidden 0) < s := follow_ne hne
    exact ⟨j, _, (detect_facts ht (hx v hv)).1.1, hlt.le, hj, hlt.le⟩

/-- **The strategy is admissible for every emergence time.** -/
theorem slice_admissible {tau : ℝ} (ht : 0 ≤ tau) :
    Compose.Admissible parts_line_three_emerging (strategy.slice tau) :=
  Shared.SliceAdmissibleCommon.slice_admissible_of_eq (plan_admissible ht) motion tau
    (fun _ _ _ _ _ => rfl) fun _ hw => motion_eq (detectable_of_wellFormed hw) tau

/-- A robot that is not on its search path follows an earlier detection. -/
theorem detected_of_ne {e : EmergingInstance} {i : Fin 3} {s : ℝ}
    (hne : strategy.traj e i s ≠ !₂[ref i s, 0]) : ∃ s' < s, Detected strategy e s' := by
  have hne' : motion e.tau e.w (fun _ => 0) i s ≠ !₂[ref i s, 0] := hne
  by_cases hd : Detectable e.w
  · obtain ⟨h1, hx, hf⟩ := hd
    rw [motion_eq ⟨h1, hx, hf⟩] at hne'
    have hp : pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i s ≠ ref i s := by
      intro h
      apply hne'
      show (!₂[pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i s, 0] :
        EuclideanSpace ℝ (Fin 2)) = _
      rw [h]
    obtain ⟨j, hj⟩ := exists_finder e.tau_nonneg hx e.w.weight e.w.queen
    refine ⟨_, follow_ne hp, j, _, by simp [hf], le_rfl,
      (detect_facts e.tau_nonneg hx).1.2.1, ?_⟩
    show motion e.tau e.w (fun _ => 0) j (detect e.tau (e.w.hidden 0)) = e.w.hidden
    rw [motion_eq ⟨h1, hx, hf⟩]
    show (!₂[pos e.tau e.w.weight e.w.queen (e.w.hidden 0) j (detect e.tau (e.w.hidden 0)), 0] :
      EuclideanSpace ℝ (Fin 2)) = e.w.hidden
    rw [hj]
    exact (Compose.hidden_eq_linePoint h1).symm
  · exact absurd (by simp only [motion, hd, ↓reduceIte]) hne'

/-- **The strategy is causal**: the robots leave their search path only after a detection. -/
theorem strategy_causal : CausalE strategy := by
  intro e e' _ i s hne
  by_cases h : strategy.traj e i s = !₂[ref i s, 0]
  · obtain ⟨s', hs, hd⟩ := detected_of_ne (e := e') (i := i) (s := s) fun h' =>
      hne (h.trans h'.symm)
    exact ⟨s', hs, Or.inr hd⟩
  · obtain ⟨s', hs, hd⟩ := detected_of_ne h
    exact ⟨s', hs, Or.inl hd⟩

/-- **All three robots are at the target**, after its emergence, by `ratio * max{|x|, τ}`. -/
theorem strategy_within (e : EmergingInstance)
    (hw : Compose.WellFormed parts_line_three_emerging e.w) :
    withinInformed .evacuation strategy e := by
  obtain ⟨hx, hdist, hpt, -⟩ := line_facts rfl hw
  obtain ⟨⟨-, h1, -⟩, h3⟩ := detect_facts e.tau_nonneg hx
  intro (i : Fin 3) _
  have hi := h3 i
  have h0 := abs_nonneg (ref i (detect e.tau (e.w.hidden 0)) - e.w.hidden 0)
  refine ⟨ratio * max |e.w.hidden 0| e.tau, by linarith, ?_, ?_⟩
  · show _ ≤ ratio * max (dist e.w.start e.w.hidden) e.tau
    rw [hdist]
  · show motion e.tau e.w (fun _ => 0) i _ = e.w.hidden
    rw [motion_eq (detectable_of_wellFormed hw)]
    show (!₂[pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i _, 0] :
      EuclideanSpace ℝ (Fin 2)) = e.w.hidden
    have harr : pos e.tau e.w.weight e.w.queen (e.w.hidden 0) i
        (ratio * max |e.w.hidden 0| e.tau) = e.w.hidden 0 := by
      refine follow_arrive (by linarith) ?_
      rw [abs_sub_comm]
      linarith
    rw [harr]
    exact hpt

/-! ## The row -/

/-- An instance of the variant: the target at `1`. -/
noncomputable def unitInst : SearchInstance where
  k := 3
  carrySpeed := 0
  hidden := linePoint 1
  exits := {linePoint 1}
  domain := lineAxis
  start := 0
  fence := lineAxis
  queen := 0
  active := 0
  rays := 0
  ray := 0
  radius := 0
  len := 0
  faulty := ∅
  crashed := 0

theorem unitInst_wellFormed : Compose.WellFormed parts_line_three_emerging unitInst := by
  refine ⟨rfl, ?_, ⟨rfl, ?_, rfl, rfl, ?_⟩, Nat.succ_pos 2, Nat.succ_pos 2, Nat.le_refl 0, trivial,
    fun h => nomatch h⟩
  · show ({linePoint 1} : Finset _).card = 1
    simp
  · show (1 : ℝ) ≤ |1|
    simp
  · simp [unitInst]

/-- **[Georgiou2026Emerging], Theorem 9, fully-informed ratio**: three wireless robots all reach the
emerging target within `868089/200000 = 4.340445` times `max{|x|, τ}`. -/
theorem obligation_Georgiou2026Emerging_line_three_emerging_0_at_model :
    Claims.linear_search.obligation_Georgiou2026Emerging_line_three_emerging_0_at_model := by
  have hfar : 1 ≤ dist unitInst.start unitInst.hidden := by
    obtain ⟨h1, h2, -⟩ := line_facts rfl unitInst_wellFormed
    rw [h2]
    exact h1
  refine ⟨(⟨strategy, fun _ ht => slice_admissible ht, strategy_causal⟩ :
      { a : EStrategy // AdmissibleE parts_line_three_emerging a }), trivial, trivial, trivial,
    fun _ => le_refl _,
    ⟨(⟨⟨unitInst, 0, le_rfl, hfar⟩, unitInst_wellFormed⟩ :
      { e : EmergingInstance // Compose.WellFormed parts_line_three_emerging e.w }), rfl⟩, ?_⟩
  intro w _
  exact strategy_within w.1 w.2

end MobilityMatters.Survey.LinearSearch.Rows.LineThreeEmergingUpper
