module

public import MobilityMatters.Survey.Separation.Async.SevenFirstTargets
public import MobilityMatters.Survey.Separation.Async.FourStart
public import MobilityMatters.Survey.Separation.Async.FiveBreak

@[expose] public section

/-!
# Seventh revision for `separation/async`: `LowLooks`, `FirstTargets` and `Span` are false

Hub task 7190.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, on p. 188 (signals and last signals): a *Look* when all followers are low gives no target below the range | `SevenLowLooks.not_lowLooks : ¬ SevenFirstTargets.LowLooks` | REFUTED: the negation is PROVED, no hypothesis |
| ours (task 7161): before the first complete break the followers' targets stay in their range | `SevenLowLooks.not_firstTargets : ¬ SevenSpan.FirstTargets` | REFUTED: the negation is PROVED, no hypothesis (by `SevenFirstTargets.firstTargets_iff`) |
| ours, S2 of task 7113: no target is more than `3 κ + 3` below the start before the first clean state | `SevenLowLooks.not_span : ¬ Span` | REFUTED: the negation is PROVED, no hypothesis |
| one admitted (so fair) run from an idle start that is a frame, with both targets below their ranges | `SevenLowLooks.bad_run`, by `track`, `t42` to `t44` | PROVED, `n = 6`, two colours, `δ = 1/100` |
| the thirteen *Looks* of the run | `SevenLowLooks.dest_2a`, `dest_3a`, `dest_1`, `dest_2b`, `dest_0b`, `dest_4`, `dest_3b`, `dest_5`, `dest_2c`, `dest_0c`, `dest_2d`, `dest_0d`, `dest_3c` | PROVED |
| the places of the run that are sound, and those that are not | `SevenLowLooks.sound_of`, `unsound` | PROVED |
| no state before the two *Looks* is clean | `SevenLowLooks.not_clean`, `never_clean` | PROVED, with `clean_keeps` |
| `HighLooks`, `TrueBreaks`, `OverClean`, `RowOver` | | not used here; `RowOver` falls with the same run (`SevenRowInside.not_rowOver`) |
| `PhiDrops`, `FewReturns` (both false), `StartLength`, `StartEnds` | | not used here |

## The run

Folded units, spacing `1`, all robots start idle on the height `0`; `c = √3/6 = 0.289`.  The robots `2` and `3` lead, with
the bases `-5/2` and `5/2`, and start at `c` **inside** their bases.  The followers `1` and `4` are the near ones, `0` and `5`
the far ones.  The colours are `1, 0, 1, 1, 0, 0`: follower `0` and both leaders have the rank `2`, the followers `1`, `4`,
`5` the rank `1`.  The times are those of the events.

1. (`0`-`5`)  Both leaders look: they are on no ray, so the view is unsound, and they go straight down.  Both moves will be
   stopped at the height `-c`.  On the way leader `2` is at `-1/6`: this is the signal point (`30°`) that calls follower `1` to
   the row of the **wrong** rank `2`.  Leader `3` is at `-c tan 15°`, on the true ray to follower `4`.
2. (`6`-`9`)  Follower `1` does not know its colour.  For the rank `2` the places are sound: it obeys, with the target
   `-5/2`.  It stops for a while at `-3/2`, the row of its true rank.
3. (`10`-`14`)  Leader `2`, now at the height `-c`, sees follower `1` more than `3/4` below: **out**, at the height `-c`.  On
   its way it passes the signal point (`60°`) that calls follower `0` to its true row under the same `Ξ = 0`.  Follower `0`
   obeys and will be stopped at `-c`.
4. (`15`-`24`)  Leader `3` goes on down through the wrong signal point of follower `4`, and does the same on its side:
   followers `4` and `5` obey signals for the wrong rank `2`.
5. (`25`-`30`)  The followers `1`, `4`, `5`, on their way to `-5/2`, stop at `-c - 3/2`; follower `0` rests at `-c`; both
   leaders are on their base columns at `-c`.  **Every place is sound for `Ξ = -c`**, but the followers `1`, `4`, `5` have old
   targets, so the state is not clean.  No break was complete: no leader was outside.
6. (`31`-`40`)  Leader `2` serves follower `0` under this `Ξ`: down to `-c - 5/2`.  It goes back to its base, and follower
   `0` gives its last signal.  Its target is `-c - 11/4 = -3.039`; `LowLooks` allows `-14/5`.
7. (`41`-`44`)  Follower `0` goes there.  Leader `3` ends its old move, `1/2` outside, looks, and goes straight down to
   `2 κ + 2 = 6` below the lowest follower: `-c - 35/4 = -9.039`; `Span` allows `-9`.

## Why the arguments by hand failed

* 'The other followers of a half cannot all be sent down before': they can.  A leader serves the near follower on its way
  down and the far one on its way **out**, under **one** `Ξ`, if the near one is just passing its true row.
* 'The `Ξ` that is read is at most `1/20` below the start': it can be `√3/6` below.  All followers are stopped so that they
  fit to a lower `Ξ`.  A follower gets below its true row under the old `Ξ` by a signal for a wrong rank.

## What falls and what does not

* False hypotheses, so these give nothing as they stand: `SevenSpan.span_of`, `SevenFirstTargets.span_of_looks`,
  `SevenLateLooks.span_of_low`, `SevenTrueBreaks` (`Span` from `FirstTargets`), and all that has `Span` as a hypothesis:
  `SevenMixed.mixedEnds_of`, `mixed_wide`, and the assemblies `cleanInTime_of`, `main_of_parts`, `theorem2_of_parts`,
  `theorem2_of_start`, `cleanInTime_of_startEnds`, `theorem2_of_startEnds`.
* **The constants are refuted, not the idea**: the run is below the two ranges by `0.239` and `0.039` only.  A statement with
  larger constants is **open**.  It needs a bound on the number of such lowerings before a clean state or a complete break;
  whether a run can repeat the lowering was not examined.
* `HighLooks` (`SevenLateLooks.highLooks`) and `SevenEvenClimb.trueBreaks` stay proved.  The program itself is not refuted.
* Odd `n` was not examined; the run uses two leaders.

## Search

None was run: the run was found by hand, and every *Look* of it is proved here in exact arithmetic.  The earlier searches
(tasks 7170, 7180) had reached no state in which all followers were low.

The lemmas `At.look`, `At.arrive`, `At.progress` repeat those of `SevenPhi` and `SevenFewReturns`, which are stated for the
teams of those files only.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenLowLooks

open Dodge (spotX foldX base_six cellOf inner_of spotX_mono cell_pos frame_at shape_at not_odd_six half_six IsFoll)

/-! ## The team and the numbers -/

/-- The colours: follower `0` and both leaders have the second colour. -/
def hue : Fin 6 → Fin 2 := ![1, 0, 1, 1, 0, 0]

/-- `√3/6`: the abscissa of the signal point at `30` degrees, and the depth of the one at `60` degrees. -/
def dep : ℝ := √3 / 6

/-- The depth of the ray at `15` degrees at the abscissa `dep`. -/
def slip : ℝ := dep * (Real.sin (Real.pi / 12) / Real.cos (Real.pi / 12))

theorem dep_sq : dep * dep = 1 / 12 := by
  unfold dep; have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num); nlinarith
theorem dep_pos : 0 < dep := by unfold dep; positivity
theorem dep_gt : 7 / 25 < dep := by nlinarith [dep_sq, dep_pos]
theorem dep_lt : dep < 29 / 100 := by nlinarith [dep_sq, dep_pos]

theorem cos_six : Real.cos (Real.pi / 6) / 3 = dep := by rw [Real.cos_pi_div_six]; unfold dep; ring
theorem sin_three : Real.sin (Real.pi / 3) / 3 = dep := by rw [Real.sin_pi_div_three]; unfold dep; ring

theorem c12_pos : 0 < Real.cos (Real.pi / 12) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
theorem s12_pos : 0 < Real.sin (Real.pi / 12) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- The ray at `15` degrees is above the point at `30` degrees. -/
theorem steep : dep * Real.sin (Real.pi / 12) < 1 / 6 * Real.cos (Real.pi / 12) := by
  have h : Real.sin (Real.pi / 6 - Real.pi / 12) = Real.sin (Real.pi / 12) := by congr 1; ring
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  have := s12_pos
  unfold dep; linarith

theorem slip_pos : 0 < slip := mul_pos dep_pos (div_pos s12_pos c12_pos)
theorem slip_lt : slip < 1 / 6 := by
  unfold slip; rw [mul_div_assoc', div_lt_iff₀ c12_pos]; exact steep

theorem card_pal : (palette hue).card = 2 := by unfold palette; decide
theorem mem_pal (a : Fin 2) : a ∈ palette hue := by revert a; unfold palette; decide

/-- The rank of a colour. -/
def rho (a : Fin 2) : ℕ := a.val + 1
theorem rk_pal (a : Fin 2) : rk (palette hue) a = rho a := by revert a; unfold rk palette rho; decide

theorem hue_two (i : Fin 6) : ∃ j, j ≠ i ∧ hue j = hue i := by revert i; decide

/-- The leaders of the run are on their base columns or inside. -/
def Rg (s : ℝ) : Prop := -(1 / 3) < s ∧ s ≤ 0
theorem Rg.ok {s : ℝ} (h : Rg s) : Dodge.Ok s := ⟨h.1, by linarith [h.2]⟩
theorem rg0 : Rg 0 := ⟨by norm_num, le_rfl⟩
theorem rg6 : Rg (-(1 / 6)) := ⟨by norm_num, by norm_num⟩
theorem rgd : Rg (-dep) := ⟨by linarith [dep_lt], by linarith [dep_pos]⟩

theorem base_l : Base 6 (-(5 / 2)) := (base_six _).2 (.inr rfl)
theorem base_r : Base 6 (5 / 2) := (base_six _).2 (.inl rfl)

theorem offs_l (u : ℝ) : offs (-(5 / 2)) u = -(5 / 2) - u := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; ring
theorem offs_r (u : ℝ) : offs (5 / 2) u = u - 5 / 2 := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]; ring

/-! ## Sets of robots -/

section scenes

variable {s s' v : ℝ} {h : Fin 6 → ℝ} {d : Fin 6 → Fin 2} {S Q : GridView 2} {J : Fin 6 → Prop} {i j : Fin 6}

/-- Robot `j`, with heights from `v`. -/
def scn (s s' v : ℝ) (h : Fin 6 → ℝ) (d : Fin 6 → Fin 2) (j : Fin 6) : (ℝ × ℝ) × Fin 2 := ((foldX s s' j, h j - v), d j)

/-- `S` consists of the robots `j` with `J j`. -/
def Is (S : GridView 2) (J : Fin 6 → Prop) (s s' v : ℝ) (h : Fin 6 → ℝ) (d : Fin 6 → Fin 2) : Prop :=
  ∀ q, q ∈ S ↔ ∃ j, J j ∧ q = scn s s' v h d j

theorem fx2 : foldX s s' 2 = -(5 / 2) - s := rfl
theorem fx3 : foldX s s' 3 = 5 / 2 + s' := rfl

theorem inner_j (hj : IsFoll j) : Inner 6 (foldX s s' j) := by
  rw [Dodge.foldX_foll hj]; exact inner_of (Dodge.baseX_foll hj).1

theorem col_j (hj : IsFoll j) : OnCol 6 (foldX s s' j) := by
  rw [Dodge.foldX_foll hj]; exact (Dodge.baseX_foll hj).2

theorem near_2 (hs : Rg s) : Near (foldX s s' 2) (-(5 / 2)) := by
  unfold Near; rw [fx2, abs_lt]; constructor <;> linarith [hs.1, hs.2]
theorem near_3 (hs : Rg s') : Near (foldX s s' 3) (5 / 2) := by
  unfold Near; rw [fx3, abs_lt]; constructor <;> linarith [hs.1, hs.2]

theorem foll_j (hs : Rg s) (hs' : Rg s') (hf : Foll 6 (foldX s s' j)) : IsFoll j :=
  ⟨fun e => hf _ base_l (e ▸ near_2 hs), fun e => hf _ base_r (e ▸ near_3 hs')⟩

theorem lead_j (hs : Rg s) (hs' : Rg s') {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX s s' j) b) :
    (j = 2 ∧ b = -(5 / 2)) ∨ (j = 3 ∧ b = 5 / 2) := by
  by_cases hj : IsFoll j
  · exact absurd hw (inner_j hj b hb)
  rcases Dodge.lead_cases hj with rfl | rfl
  · exact .inl ⟨rfl, wide_unique (by norm_num) hb base_l hw (wide_of_near (near_2 hs))⟩
  · exact .inr ⟨rfl, wide_unique (by norm_num) hb base_r hw (wide_of_near (near_3 hs'))⟩

theorem own_l (hj : IsFoll j) (ho : Own (-(5 / 2)) (foldX s s' j)) : j = 0 ∨ j = 1 := by
  obtain ⟨h2, h3⟩ := hj
  fin_cases j
  · exact .inl rfl
  · exact .inr rfl
  · exact absurd rfl h2
  · exact absurd rfl h3
  · change (0 : ℝ) ≤ 3 / 2 * -(5 / 2) at ho; norm_num at ho
  · change (0 : ℝ) ≤ 1 / 2 * -(5 / 2) at ho; norm_num at ho

theorem own_r (hj : IsFoll j) (ho : Own (5 / 2) (foldX s s' j)) : j = 5 ∨ j = 4 := by
  obtain ⟨h2, h3⟩ := hj
  fin_cases j
  · change (0 : ℝ) ≤ -(1 / 2) * (5 / 2) at ho; norm_num at ho
  · change (0 : ℝ) ≤ -(3 / 2) * (5 / 2) at ho; norm_num at ho
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact .inr rfl
  · exact .inl rfl

theorem own_0 : Own (-(5 / 2)) (foldX s s' 0) := by show (0 : ℝ) ≤ -(1 / 2) * -(5 / 2); norm_num
theorem own_1 : Own (-(5 / 2)) (foldX s s' 1) := by show (0 : ℝ) ≤ -(3 / 2) * -(5 / 2); norm_num
theorem own_4 : Own (5 / 2) (foldX s s' 4) := by show (0 : ℝ) ≤ 3 / 2 * (5 / 2); norm_num
theorem own_5 : Own (5 / 2) (foldX s s' 5) := by show (0 : ℝ) ≤ 1 / 2 * (5 / 2); norm_num

theorem f0 : IsFoll 0 := ⟨by decide, by decide⟩
theorem f1 : IsFoll 1 := ⟨by decide, by decide⟩
theorem f4 : IsFoll 4 := ⟨by decide, by decide⟩
theorem f5 : IsFoll 5 := ⟨by decide, by decide⟩

/-- The angle of the signal for robot `j` and the rank `k`. -/
def an (j : Fin 6) (k : ℕ) : ℝ := ((![2, 0, 0, 0, 0, 2] : Fin 6 → ℝ) j + k) * (Real.pi / 12)

theorem an_11 : an 1 1 = Real.pi / 12 := by show ((0 : ℝ) + ((1 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_12 : an 1 2 = Real.pi / 6 := by show ((0 : ℝ) + ((2 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_01 : an 0 1 = Real.pi / 4 := by show ((2 : ℝ) + ((1 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_02 : an 0 2 = Real.pi / 3 := by show ((2 : ℝ) + ((2 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_41 : an 4 1 = Real.pi / 12 := by show ((0 : ℝ) + ((1 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_42 : an 4 2 = Real.pi / 6 := by show ((0 : ℝ) + ((2 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_51 : an 5 1 = Real.pi / 4 := by show ((2 : ℝ) + ((1 : ℕ) : ℝ)) * _ = _; push_cast; ring
theorem an_52 : an 5 2 = Real.pi / 3 := by show ((2 : ℝ) + ((2 : ℕ) : ℝ)) * _ = _; push_cast; ring

theorem sig_l (hj : j = 0 ∨ j = 1) (Ξ : ℝ) (k : ℕ) : sig 6 (palette hue).card (-(5 / 2)) Ξ (foldX s s' j) k =
    (-(5 / 2) + Real.cos (an j k) / 3, Ξ - Real.sin (an j k) / 3) := by
  rw [card_pal]
  have key : ∀ u r : ℝ, u - -(5 / 2) = r + 1 → 0 ≤ r → sig 6 2 (-(5 / 2)) Ξ u k =
      (-(5 / 2) + Real.cos ((r * 2 + k) * (Real.pi / 12)) / 3, Ξ - Real.sin ((r * 2 + k) * (Real.pi / 12)) / 3) := by
    intro u r e hr
    unfold sig ang
    rw [e, Real.sign_of_pos (by linarith), abs_of_pos (by linarith)]
    push_cast
    rw [show (r + 1 - 1) * 2 + (k : ℝ) = r * 2 + k by ring, show (6 : ℝ) * 2 = 12 by norm_num, one_mul]
  rcases hj with rfl | rfl
  · rw [show foldX s s' 0 = -(1 / 2) from rfl, key _ 1 (by norm_num) (by norm_num), show an 0 k = (1 * 2 + (k : ℝ)) * (Real.pi / 12) by
      show ((2 : ℝ) + k) * _ = _; ring]
  · rw [show foldX s s' 1 = -(3 / 2) from rfl, key _ 0 (by norm_num) (by norm_num), show an 1 k = (0 * 2 + (k : ℝ)) * (Real.pi / 12) by
      show ((0 : ℝ) + k) * _ = _; ring]

theorem sig_r (hj : j = 5 ∨ j = 4) (Ξ : ℝ) (k : ℕ) : sig 6 (palette hue).card (5 / 2) Ξ (foldX s s' j) k =
    (5 / 2 - Real.cos (an j k) / 3, Ξ - Real.sin (an j k) / 3) := by
  rw [card_pal]
  have key : ∀ u r : ℝ, u - 5 / 2 = -(r + 1) → 0 ≤ r → sig 6 2 (5 / 2) Ξ u k =
      (5 / 2 - Real.cos ((r * 2 + k) * (Real.pi / 12)) / 3, Ξ - Real.sin ((r * 2 + k) * (Real.pi / 12)) / 3) := by
    intro u r e hr
    unfold sig ang
    rw [e, Real.sign_of_neg (by linarith), abs_neg, abs_of_pos (by linarith)]
    push_cast
    rw [show (r + 1 - 1) * 2 + (k : ℝ) = r * 2 + k by ring, show (6 : ℝ) * 2 = 12 by norm_num, neg_one_mul, ← sub_eq_add_neg]
  rcases hj with rfl | rfl
  · rw [show foldX s s' 5 = 1 / 2 from rfl, key _ 1 (by norm_num) (by norm_num), show an 5 k = (1 * 2 + (k : ℝ)) * (Real.pi / 12) by
      show ((2 : ℝ) + k) * _ = _; ring]
  · rw [show foldX s s' 4 = 3 / 2 from rfl, key _ 0 (by norm_num) (by norm_num), show an 4 k = (0 * 2 + (k : ℝ)) * (Real.pi / 12) by
      show ((0 : ℝ) + k) * _ = _; ring]

/-! ## Rays -/

/-- A leader `-s` inside its base, at the height `y`, is on the ray at the angle `φ` from its base at the height `X`. -/
def Ray (s y X φ : ℝ) : Prop := ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ -s = t * (Real.cos φ / 3) ∧ X - y = t * (Real.sin φ / 3)

theorem ray_30 : Ray (-dep) (-(1 / 6)) 0 (Real.pi / 6) :=
  ⟨1, zero_le_one, le_rfl, by rw [cos_six]; ring, by rw [Real.sin_pi_div_six]; norm_num⟩

theorem ray_60 (X : ℝ) : Ray (-(1 / 6)) (X - dep) X (Real.pi / 3) :=
  ⟨1, zero_le_one, le_rfl, by rw [Real.cos_pi_div_three]; norm_num, by rw [sin_three]; ring⟩

theorem ray_15 : Ray (-dep) (-slip) 0 (Real.pi / 12) := by
  have c0 := c12_pos
  refine ⟨3 * dep / Real.cos (Real.pi / 12), by have := dep_pos; positivity, ?_, by field_simp, by unfold slip; field_simp; ring⟩
  rw [div_le_one c0, ← cos_six]
  have : Real.cos (Real.pi / 6) ≤ Real.cos (Real.pi / 12) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

/-- No point at `45` degrees and more than `1/3` away is on a ray. -/
theorem no_ray_deep (φ : ℝ) : ¬ Ray (-dep) (-dep) 0 φ := by
  rintro ⟨t, t0, t1, e1, e2⟩
  have h := Real.sin_sq_add_cos_sq φ
  have d := dep_sq
  have e : dep * dep + dep * dep = t * t * (1 / 9) := by
    have a : dep = t * (Real.cos φ / 3) := by linarith
    have b : dep = t * (Real.sin φ / 3) := by linarith
    calc _ = (t * (Real.cos φ / 3)) * (t * (Real.cos φ / 3)) + (t * (Real.sin φ / 3)) * (t * (Real.sin φ / 3)) := by rw [← a, ← b]
      _ = t * t * (1 / 9) * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = _ := by rw [h, mul_one]
  nlinarith

/-- A leader inside its base at the height of `Ξ` is on no ray. -/
theorem no_ray_top {φ : ℝ} (hφ : φ = Real.pi / 12 ∨ φ = Real.pi / 3) : ¬ Ray (-dep) 0 0 φ := by
  rintro ⟨t, t0, t1, e1, e2⟩
  have h : 0 < Real.sin φ := by
    rcases hφ with rfl | rfl
    · exact s12_pos
    · have := sin_three; linarith [dep_pos]
  have ht : t = 0 := by
    have : t * (Real.sin φ / 3) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by linarith)
  rw [ht, zero_mul] at e1
  linarith [dep_pos]

/-! ## Sound places -/

theorem good_iff {Ξ : ℝ} : Good (palette hue) Ξ (scn s s' v h d j) ↔ h j - v = Ξ ∨ h j - v = Ξ - ((rho (d j) : ℝ) + 1 / 2) := by
  unfold Good Right row; rw [show (scn s s' v h d j).2 = d j from rfl, rk_pal]; rfl

theorem reach_l (hs : Rg s) (hs' : Rg s') (hS : Is S J s s' v h d) {Ξ : ℝ}
    (hr : Reach 6 (palette hue) S (-(5 / 2)) Ξ (foldX s s' 2, h 2 - v)) :
    (s = 0 ∧ h 2 - v = Ξ) ∨ Ray s (h 2 - v) Ξ (an 1 (rho (d 1))) ∨ Ray s (h 2 - v) Ξ (an 0 (rho (d 0))) := by
  rcases hr with e | ⟨q, hq, hf, ho, ⟨t, t0, t1, a1, a2⟩, -⟩
  · have e1 : -(5 / 2) - s = -(5 / 2) := congrArg Prod.fst e
    exact .inl ⟨by linarith, congrArg Prod.snd e⟩
  · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
    have hj := own_l (foll_j hs hs' hf) ho
    have e : sigOf 6 (palette hue) (-(5 / 2)) Ξ (scn s s' v h d j) = _ := sig_l (s := s) (s' := s') hj Ξ (rk (palette hue) (d j))
    rw [e, rk_pal] at a1 a2
    simp only at a1 a2
    have r : Ray s (h 2 - v) Ξ (an j (rho (d j))) :=
      ⟨t, t0, t1, by rw [fx2] at a1; linarith, by linarith⟩
    rcases hj with rfl | rfl
    · exact .inr (.inr r)
    · exact .inr (.inl r)

theorem reach_r (hs : Rg s) (hs' : Rg s') (hS : Is S J s s' v h d) {Ξ : ℝ}
    (hr : Reach 6 (palette hue) S (5 / 2) Ξ (foldX s s' 3, h 3 - v)) :
    (s' = 0 ∧ h 3 - v = Ξ) ∨ Ray s' (h 3 - v) Ξ (an 4 (rho (d 4))) ∨ Ray s' (h 3 - v) Ξ (an 5 (rho (d 5))) := by
  rcases hr with e | ⟨q, hq, hf, ho, ⟨t, t0, t1, a1, a2⟩, -⟩
  · have e1 : 5 / 2 + s' = 5 / 2 := congrArg Prod.fst e
    exact .inl ⟨by linarith, congrArg Prod.snd e⟩
  · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
    have hj := own_r (foll_j hs hs' hf) ho
    have e : sigOf 6 (palette hue) (5 / 2) Ξ (scn s s' v h d j) = _ := sig_r (s := s) (s' := s') hj Ξ (rk (palette hue) (d j))
    rw [e, rk_pal] at a1 a2
    simp only at a1 a2
    have r : Ray s' (h 3 - v) Ξ (an j (rho (d j))) :=
      ⟨t, t0, t1, by rw [fx3] at a1; linarith, by linarith⟩
    rcases hj with rfl | rfl
    · exact .inr (.inr r)
    · exact .inr (.inl r)

theorem Ray.shift {y X φ : ℝ} (v : ℝ) (H : Ray s y X φ) : Ray s (y - v) (X - v) φ := by
  obtain ⟨t, t0, t1, a, b⟩ := H
  exact ⟨t, t0, t1, a, by linarith⟩

/-- **Sound places** of a service under `X`. -/
theorem sound_of (hs : Rg s) (hs' : Rg s') (hS : Is S (fun _ => True) s s' v h d) {X : ℝ}
    (hd : ∃ i j, IsFoll i ∧ IsFoll j ∧ d i ≠ d j)
    (hg : ∀ j, IsFoll j → h j = X ∨ h j = X - ((rho (d j) : ℝ) + 1 / 2))
    (hl : (s = 0 ∧ h 2 = X) ∨ Ray s (h 2) X (an 1 (rho (d 1))) ∨
      (h 1 = X - ((rho (d 1) : ℝ) + 1 / 2) ∧ Ray s (h 2) X (an 0 (rho (d 0)))))
    (hr : (s' = 0 ∧ h 3 = X) ∨ Ray s' (h 3) X (an 4 (rho (d 4))) ∨
      (h 4 = X - ((rho (d 4) : ℝ) + 1 / 2) ∧ Ray s' (h 3) X (an 5 (rho (d 5))))) : Sound 6 (palette hue) S := by
  have m : ∀ j, scn s s' v h d j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  refine ⟨fun b hb l hl' hw => ?_, X - v, .inl ⟨?_, fun q hq hf => .inl ?_, fun b hb l hl' hw => ?_⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hS l).1 hl'
    rcases lead_j hs hs' hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨near_2 (s' := s') hs, fun ho => ?_⟩
      change Outside _ (foldX s s' 2) at ho
      unfold Outside at ho
      rw [fx2, ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at ho
      linarith [hs.2]
    · refine ⟨near_3 (s := s) hs', fun ho => ?_⟩
      change Outside _ (foldX s s' 3) at ho
      unfold Outside at ho
      rw [fx3, ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)] at ho
      linarith [hs'.2]
  · obtain ⟨i, j, hi, hj, hij⟩ := hd
    exact ⟨_, m i, _, m j, (inner_j (s := s) (s' := s') hi).foll, (inner_j (s := s) (s' := s') hj).foll, hij⟩
  · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
    rw [good_iff]
    rcases hg j (foll_j hs hs' hf) with e | e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e]; ring)
  · obtain ⟨j, -, rfl⟩ := (hS l).1 hl'
    rcases lead_j hs hs' hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have mk : ∀ {i : Fin 6}, (i = 0 ∨ i = 1) → IsFoll i → Own (-(5 / 2)) (foldX s s' i) → Ray s (h 2) X (an i (rho (d i))) →
          (∀ j, IsFoll j → Own (-(5 / 2)) (foldX s s' j) → |foldX s s' j - -(5 / 2)| < |foldX s s' i - -(5 / 2)| →
            h j = X - ((rho (d j) : ℝ) + 1 / 2)) → Reach 6 (palette hue) S (-(5 / 2)) (X - v) (scn s s' v h d 2).1 := by
        intro i hi hfi hoi hR hn
        obtain ⟨t, t0, t1, a, b⟩ := hR.shift v
        have e : sigOf 6 (palette hue) (-(5 / 2)) (X - v) (scn s s' v h d i) = _ :=
          sig_l (s := s) (s' := s') hi (X - v) (rk (palette hue) (d i))
        rw [rk_pal] at e
        refine .inr ⟨_, m i, (inner_j (s := s) (s' := s') hfi).foll, hoi, ⟨t, t0, t1, ?_, ?_⟩, fun q hq hf ho hlt => ?_⟩
        · rw [e]; show -(5 / 2) - s - -(5 / 2) = _; simp only; linarith
        · rw [e]; show h 2 - v - (X - v) = _; simp only; linarith
        · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
          have := hn j (foll_j hs hs' hf) ho hlt
          show h j - v = row _ (rk (palette hue) (d j))
          rw [rk_pal, this]; unfold row; ring
      rcases hl with ⟨rfl, e⟩ | hR | ⟨e, hR⟩
      · exact .inl (Prod.ext (by show -(5 / 2) - (0 : ℝ) = _; ring) (by show h 2 - v = _; rw [e]))
      · refine mk (.inr rfl) f1 own_1 hR fun j hj ho hlt => absurd hlt ?_
        rcases own_l hj ho with rfl | rfl
        · show ¬ |-(1 / 2 : ℝ) - -(5 / 2)| < |-(3 / 2 : ℝ) - -(5 / 2)|; norm_num [abs_of_pos]
        · exact lt_irrefl _
      · refine mk (.inl rfl) f0 own_0 hR fun j hj ho hlt => ?_
        rcases own_l hj ho with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact e
    · have mk : ∀ {i : Fin 6}, (i = 5 ∨ i = 4) → IsFoll i → Own (5 / 2) (foldX s s' i) → Ray s' (h 3) X (an i (rho (d i))) →
          (∀ j, IsFoll j → Own (5 / 2) (foldX s s' j) → |foldX s s' j - 5 / 2| < |foldX s s' i - 5 / 2| →
            h j = X - ((rho (d j) : ℝ) + 1 / 2)) → Reach 6 (palette hue) S (5 / 2) (X - v) (scn s s' v h d 3).1 := by
        intro i hi hfi hoi hR hn
        obtain ⟨t, t0, t1, a, b⟩ := hR.shift v
        have e : sigOf 6 (palette hue) (5 / 2) (X - v) (scn s s' v h d i) = _ :=
          sig_r (s := s) (s' := s') hi (X - v) (rk (palette hue) (d i))
        rw [rk_pal] at e
        refine .inr ⟨_, m i, (inner_j (s := s) (s' := s') hfi).foll, hoi, ⟨t, t0, t1, ?_, ?_⟩, fun q hq hf ho hlt => ?_⟩
        · rw [e]; show 5 / 2 + s' - 5 / 2 = _; simp only; linarith
        · rw [e]; show h 3 - v - (X - v) = _; simp only; linarith
        · obtain ⟨j, -, rfl⟩ := (hS q).1 hq
          have := hn j (foll_j hs hs' hf) ho hlt
          show h j - v = row _ (rk (palette hue) (d j))
          rw [rk_pal, this]; unfold row; ring
      rcases hr with ⟨rfl, e⟩ | hR | ⟨e, hR⟩
      · exact .inl (Prod.ext (by show 5 / 2 + (0 : ℝ) = _; ring) (by show h 3 - v = _; rw [e]))
      · refine mk (.inr rfl) f4 own_4 hR fun j hj ho hlt => absurd hlt ?_
        rcases own_r hj ho with rfl | rfl
        · show ¬ |(1 / 2 : ℝ) - 5 / 2| < |(3 / 2 : ℝ) - 5 / 2|; norm_num [abs_of_neg]
        · exact lt_irrefl _
      · refine mk (.inl rfl) f5 own_5 hR fun j hj ho hlt => ?_
        rcases own_r hj ho with rfl | rfl
        · exact absurd hlt (lt_irrefl _)
        · exact e

/-- **Unsound places**: followers `0` and `5` are on `0`, and one leader is on no ray under `0`. -/
theorem unsound (hs : Rg s) (hS : Is S (fun _ => True) s (-dep) v h d) (hd : ∀ j, IsFoll j → d j = hue j)
    (h0 : h 0 = 0) (h5 : h 5 = 0) (h2 : s = -dep ∨ h 2 = -dep)
    (hb : (s = -dep ∧ (h 2 = 0 ∨ h 2 = -dep)) ∨ h 3 = -dep) : ¬ Sound 6 (palette hue) S := by
  have m : ∀ j, scn s (-dep) v h d j ∈ S := fun j => (hS _).2 ⟨j, trivial, rfl⟩
  have d0 : d 0 = 1 := hd 0 f0
  have d1 : d 1 = 0 := hd 1 f1
  have d4 : d 4 = 0 := hd 4 f4
  have d5 : d 5 = 0 := hd 5 f5
  have r0 : (rho 0 : ℝ) = 1 := by unfold rho; norm_num
  have r1 : (rho 1 : ℝ) = 2 := by unfold rho; norm_num
  rintro ⟨-, Ξ, ⟨-, hg, hl⟩ | ⟨hg, -⟩⟩
  · have g0 : Good (palette hue) Ξ (scn s (-dep) v h d 0) := by
      refine (hg _ (m 0) (inner_j (s := s) (s' := -dep) f0).foll).resolve_right ?_
      rintro ⟨b, hb', ho, ⟨-, hlt⟩, l, hlS, hw, e⟩
      obtain ⟨j, -, rfl⟩ := (hS l).1 hlS
      have hb2 : b = -(5 / 2) := by
        rcases (base_six _).1 hb' with rfl | rfl
        · rcases own_r (s := s) (s' := -dep) f0 ho with h | h <;> exact absurd h (by decide)
        · rfl
      subst hb2
      rcases lead_j hs rgd hb' hw with ⟨rfl, -⟩ | ⟨-, h⟩
      swap
      · norm_num at h
      have e' := e.trans (sig_l (s := s) (s' := -dep) (.inl rfl) Ξ (rk (palette hue) (d 0)))
      rw [rk_pal, d0, show rho 1 = 2 from rfl, an_02, Real.cos_pi_div_three, sin_three] at e'
      have e1 : -(5 / 2) - s = -(5 / 2) + 1 / 2 / 3 := congrArg Prod.fst e'
      have e2 : h 2 - v = Ξ - dep := congrArg Prod.snd e'
      change h 0 - v < Ξ at hlt
      rcases h2 with h2 | h2
      · linarith [dep_gt]
      · linarith
    have g5 : Good (palette hue) Ξ (scn s (-dep) v h d 5) := by
      refine (hg _ (m 5) (inner_j (s := s) (s' := -dep) f5).foll).resolve_right ?_
      rintro ⟨b, hb', ho, -, l, hlS, hw, e⟩
      obtain ⟨j, -, rfl⟩ := (hS l).1 hlS
      have hb2 : b = 5 / 2 := by
        rcases (base_six _).1 hb' with rfl | rfl
        · rfl
        · rcases own_l (s := s) (s' := -dep) f5 ho with h | h <;> exact absurd h (by decide)
      subst hb2
      rcases lead_j hs rgd hb' hw with ⟨-, h⟩ | ⟨rfl, -⟩
      · norm_num at h
      have e' := e.trans (sig_r (s := s) (s' := -dep) (.inl rfl) Ξ (rk (palette hue) (d 5)))
      rw [rk_pal, d5, show rho 0 = 1 from rfl, an_51, Real.cos_pi_div_four] at e'
      have e1 : 5 / 2 + -dep = 5 / 2 - √2 / 2 / 3 := congrArg Prod.fst e'
      have e3 : √2 = 6 * dep := by linarith
      have e4 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      rw [e3] at e4
      linarith [dep_sq]
    rw [good_iff, d0, r1, h0] at g0
    rw [good_iff, d5, r0, h5] at g5
    have hΞ : Ξ = 0 - v := by
      rcases g0 with g0 | g0
      · exact g0.symm
      · rcases g5 with g5 | g5
        · exact g5.symm
        · linarith
    subst hΞ
    have unshift : ∀ {s y φ : ℝ}, Ray s (y - v) (0 - v) φ → Ray s y 0 φ := fun {s y φ} H => by
      have := H.shift (-v)
      rwa [show y - v - -v = y by ring, show 0 - v - -v = (0 : ℝ) by ring] at this
    rcases hb with ⟨rfl, hb⟩ | hb
    · have a := reach_l rgd rgd hS (hl _ base_l _ (m 2) (wide_of_near (near_2 (s' := -dep) rgd)))
      rw [d0, d1, show rho 1 = 2 from rfl, show rho 0 = 1 from rfl, an_11, an_02] at a
      rcases a with ⟨a, -⟩ | a
      · linarith [dep_pos]
      · have a := a.imp unshift unshift
        rcases hb with hb | hb <;> rw [hb] at a
        · rcases a with a | a
          · exact no_ray_top (.inl rfl) a
          · exact no_ray_top (.inr rfl) a
        · rcases a with a | a <;> exact no_ray_deep _ a
    · have a := reach_r hs rgd hS (hl _ base_r _ (m 3) (wide_of_near (near_3 (s := s) rgd)))
      rcases a with ⟨a, -⟩ | a
      · linarith [dep_pos]
      · have a := a.imp unshift unshift
        rw [hb] at a
        rcases a with a | a <;> exact no_ray_deep _ a
  · have g0 := (abs_le.1 (hg _ (m 0) (inner_j (s := s) (s' := -dep) f0).foll).1).2
    have g5 := (abs_le.1 (hg _ (m 5) (inner_j (s := s) (s' := -dep) f5).foll).1).1
    change h 0 - v - row Ξ (rk (palette hue) (d 0)) ≤ _ at g0
    change _ ≤ h 5 - v - row Ξ (rk (palette hue) (d 5)) at g5
    rw [rk_pal, d0, h0] at g0
    rw [rk_pal, d5, h5] at g5
    unfold row at g0 g5
    rw [r1] at g0
    rw [r0] at g5
    linarith

/-! ## The view of a robot -/

/-- The places in folded grid units. -/
def fld (s s' : ℝ) (h : Fin 6 → ℝ) (j : Fin 6) : ℝ × ℝ := (foldX s s' j, h j)

/-- What robot `i` sees, heights from `i`. -/
abbrev Eye (s s' : ℝ) (h : Fin 6 → ℝ) (i : Fin 6) (Q : GridView 2) : Prop := Sight (lower (h i) (fld s s' h)) hue i Q

theorem Eye.is (hQ : Eye s s' h i Q) : Is Q (· ≠ i) s s' (h i) h hue := hQ

theorem Eye.mem (hQ : Eye s s' h i Q) (hj : j ≠ i) : scn s s' (h i) h hue j ∈ Q := (hQ _).2 ⟨j, hj, rfl⟩

theorem Eye.ins (hQ : Eye s s' h i Q) (a : Fin 2) :
    Is (insert ((foldX s s' i, 0), a) Q) (fun _ => True) s s' (h i) h (Function.update hue i a) := by
  intro q
  rw [Finset.mem_insert]
  constructor
  · rintro (rfl | hq)
    · refine ⟨i, trivial, ?_⟩
      unfold scn; rw [sub_self, Function.update_self]
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      refine ⟨j, trivial, ?_⟩
      unfold scn; rw [Function.update_of_ne hj]; rfl
  · rintro ⟨j, -, rfl⟩
    by_cases hj : j = i
    · subst hj; left; unfold scn; rw [sub_self, Function.update_self]
    · right
      have := hQ.mem hj
      unfold scn at this ⊢
      rwa [Function.update_of_ne hj]

theorem Eye.spot (hQ : Eye s s' h i Q) (j : Fin 6) : (foldX s s' j, h j - h i) ∈ pts Q (foldX s s' i) := by
  rw [mem_pts]
  by_cases hj : j = i
  · subst hj; left; rw [sub_self]
  · exact .inr ⟨_, hQ.mem hj, rfl⟩

theorem Eye.neat (hQ : Eye s s' h i Q) (hs : Rg s) (hs' : Rg s') : tidy 6 Q = Q := by
  refine tidy_eq fun q hq b hb hw => ?_
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  rcases lead_j hs hs' hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact near_2 (s' := s') hs
  · exact near_3 (s := s) hs'

/-- No homecoming and no complete break. -/
theorem Eye.calm (hQ : Eye s s' h i Q) (hs : Rg s) (hh : s < 0 ∨ h 0 ≠ h 1) :
    (¬ ∃ H, HomeAt 6 (pts Q (foldX s s' i)) H) ∧ ¬ ∃ H, WaitAt 6 (pts Q (foldX s s' i)) H := by
  constructor
  · rintro ⟨H, h1, h2, -⟩
    rcases hh with hh | hh
    · have := (h2 _ (hQ.spot 2) _ base_l (wide_of_near (near_2 (s' := s') hs))).1.1
      change 0 ≤ offs _ (foldX s s' 2) at this
      rw [fx2, offs_l] at this; linarith
    · have a := h1 _ (hQ.spot 0) (inner_j (s := s) (s' := s') f0)
      have b := h1 _ (hQ.spot 1) (inner_j (s := s) (s' := s') f1)
      change h 0 - h i = H at a
      change h 1 - h i = H at b
      exact hh (by linarith)
  · rintro ⟨H, h1, -⟩
    have := (h1 _ (hQ.spot 2) _ base_l (wide_of_near (near_2 (s' := s') hs))).1
    change offs _ (foldX s s' 2) = _ at this
    rw [fx2, offs_l] at this; linarith [hs.2]

/-- A follower whose gate is open. -/
theorem Eye.gate (hQ : Eye s s' h i Q) (hi : IsFoll i)
    (hS : ∀ S, Is S (fun _ => True) s s' (h i) h (Function.update hue i 1) → Sound 6 (palette hue) S) :
    Gate 6 (palette hue) Q (foldX s s' i) := by
  refine ⟨1, mem_pal 1, fun _ => 1, fun _ => mem_pal 1, hS _ fun q => ?_⟩
  have key : ∀ j, ((scn s s' (h i) h (Function.update hue i 1) j).1,
      if Inner 6 (scn s s' (h i) h (Function.update hue i 1) j).1.1 then (scn s s' (h i) h (Function.update hue i 1) j).2
        else (1 : Fin 2)) = scn s s' (h i) h (Function.update hue i 1) j := by
    intro j
    by_cases hj : IsFoll j
    · rw [ite_eq_left (show Inner 6 (scn s s' (h i) h (Function.update hue i 1) j).1.1 from inner_j hj)]
    · have e : Function.update hue i 1 j = 1 := by
        rcases Dodge.lead_cases hj with rfl | rfl
        · rw [Function.update_of_ne hi.1.symm]; rfl
        · rw [Function.update_of_ne hi.2.symm]; rfl
      refine Prod.ext rfl ?_
      show (if _ then Function.update hue i 1 j else (1 : Fin 2)) = Function.update hue i 1 j
      rw [e, ite_self]
  unfold Paint
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨j, -, rfl⟩ := (hQ.ins 1 p).1 hp
    exact ⟨j, trivial, key j⟩
  · rintro ⟨j, -, rfl⟩
    exact ⟨_, (hQ.ins 1 _).2 ⟨j, trivial, rfl⟩, key j⟩

/-- **A follower obeys a signal for the rank `2`**, right or wrong, from its place on `X`. -/
theorem Eye.obeys (hQ : Eye s s' h i Q) (hi : IsFoll i) (hs : Rg s) (hs' : Rg s') (hh : s < 0 ∨ h 0 ≠ h 1) {l : Fin 6} {b X : ℝ}
    (hb : Base 6 b) (hl : l ≠ i) (hn : Near (foldX s s' l) b) (ho : Own b (foldX s s' i)) (hX : h i = X)
    (he : (foldX s s' l, h l - h i) = sig 6 (palette hue).card b 0 (foldX s s' i) 2)
    (hg : ∀ j, j ≠ i → IsFoll j → Own b (foldX s s' j) → h j = X ∨ h j = X - ((rho (hue j) : ℝ) + 1 / 2))
    (hS : ∀ S, Is S (fun _ => True) s s' (h i) h (Function.update hue i 1) → Sound 6 (palette hue) S) :
    GridStep 1 6 (palette hue) Q (foldX s s' i) (foldX s s' i, -(5 / 2)) := by
  obtain ⟨c1, c2⟩ := hQ.calm hs hh
  have sg : Signals 6 (palette hue) Q b (scn s s' (h i) h hue l).1 0 (foldX s s' i, 0) 2 := by
    refine ⟨he, by norm_num, by rw [card_pal], ho, (inner_j hi).foll, fun q hq hf ho' _ => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    refine good_iff.2 ?_
    rcases hg j hj (foll_j hs hs' hf) ho' with e | e
    · exact .inl (by rw [e, hX, sub_self])
    · exact .inr (by rw [e, hX]; ring)
  have er : (foldX s s' i, -(5 / 2 : ℝ)) = (foldX s s' i, row 0 2) := by unfold row; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨inner_j hi, .inl ⟨hQ.gate hi hS, .inl ?_⟩⟩⟩⟩
  rw [hQ.neat hs hs', er]
  have hd : Two.Heed 6 (palette hue) Q (foldX s s' i) (foldX s s' i, row 0 2) :=
    ⟨b, hb, _, hQ.mem hl, hn, 0, 2, sg, by unfold row; norm_num, le_rfl, rfl⟩
  exact ⟨⟨_, b, hb, _, hQ.mem hl, hn, 0, 2, sg, rfl⟩, .inl ⟨⟨_, hd⟩, hd⟩⟩

/-- **A leader in an unsound view**, inside its base: out if a follower is more than `3/4` below, else straight down. -/
theorem Eye.breaks (hQ : Eye s s' h i Q) (hs : Rg s) (hs' : Rg s') (hh : s < 0 ∨ h 0 ≠ h 1) {b o m : ℝ}
    (hb : Base 6 b) (hw : Wide (foldX s s' i) b) (ho : offs b (foldX s s' i) = o) (ho0 : o ≤ 0)
    (hm : ∃ j, j ≠ i ∧ IsFoll j ∧ h j = m) (hm' : ∀ j, IsFoll j → m ≤ h j) (h6 : m < h i + 6)
    (hS : ∀ c S, Is S (fun _ => True) s s' (h i) h (Function.update hue i c) → ¬ Sound 6 (palette hue) S) {t : ℝ × ℝ}
    (ht : (m - h i + 3 / 4 < 0 ∧ t = (b + outward 1 b (foldX s s' i) / 2, 0)) ∨
      (¬ m - h i + 3 / 4 < 0 ∧ t = (foldX s s' i, m - h i - 6))) :
    GridStep 1 6 (palette hue) Q (foldX s s' i) t := by
  obtain ⟨c1, c2⟩ := hQ.calm hs hh
  refine .inr ⟨c1, .inr ⟨c2, .inr ⟨fun hi => hi b hb hw, b, hb, hw, .inr ⟨?_, m - h i, ?_, .inr ⟨?_, .inr ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · rintro ⟨c, -, hc⟩
    exact hS c _ (hQ.ins c) hc
  · rw [hQ.neat hs hs']
    obtain ⟨j, hj, hjf, e⟩ := hm
    refine ⟨⟨_, hQ.mem hj, (inner_j hjf).foll, by show h j - h i = _; rw [e]⟩, fun q hq hf => ?_⟩
    obtain ⟨k, -, rfl⟩ := (hQ q).1 hq
    show _ ≤ h k - h i
    linarith [hm' k (foll_j hs hs' hf)]
  · rw [ho]; linarith
  · rw [card_pal]; push_cast; linarith
  · rcases ht with ⟨a, e⟩ | ⟨a, e⟩
    · exact .inl ⟨⟨by rw [ho]; linarith, a⟩, e⟩
    · exact .inr ⟨fun k => a k.2, by rw [e, card_pal]; push_cast; norm_num; ring⟩

/-- A leader on its base column shows no signal. -/
theorem dark (hs : Rg s) (hs' : Rg s') {b y Ξ : ℝ} (hb : Base 6 b) {T : ℝ × ℝ} {k : ℕ}
    (hT : ∃ j, T.1 = foldX s s' j) : ¬ Signals 6 (palette hue) Q b (b, y) Ξ T k := by
  rintro ⟨e, k1, k2, ho, hf, -⟩
  obtain ⟨j, hj⟩ := hT
  rw [hj] at e ho hf
  obtain ⟨σ, θ, hσ, ⟨t0, t1⟩, e'⟩ := SevenFirstTargets.signal_form hb (col_j (foll_j hs hs' hf)) ho hf k1 k2 Ξ
  have e1 : b = b + σ * (Real.cos θ / 3) := congrArg Prod.fst (e.trans e')
  have := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  rcases hσ with rfl | rfl <;> linarith

/-- The first cases of the rule of leader `2`, if leader `3` is on its base column and no leader is outside. -/
theorem Eye.lead_step (hQ : Eye s 0 h 2 Q) (hs : Rg s) (hh : s < 0 ∨ h 0 ≠ h 1)
    (hS : ∀ S, Is S (fun _ => True) s 0 (h 2) h hue → Sound 6 (palette hue) S)
    (hL : ¬ ∃ Ξ, Two.Live 6 (palette hue) Q (-(5 / 2)) (foldX s 0 2, 0) Ξ) {t : ℝ × ℝ}
    (ht : Sel (∃ Ξ, Reading 6 (palette hue) Q Ξ ∧ Legit 6 (palette hue) Q Ξ)
          (∃ Ξ, (Reading 6 (palette hue) Q Ξ ∧ Legit 6 (palette hue) Q Ξ) ∧ CallStep 6 (palette hue) Q (-(5 / 2)) (foldX s 0 2) Ξ t)
          (Sel ((¬ ∃ Ξ, Reading 6 (palette hue) Q Ξ) ∧ ∃ Ξ, Servable 6 (palette hue) Q Ξ)
            (∃ Ξ, Servable 6 (palette hue) Q Ξ ∧
              Sel (Ready 6 (palette hue) Q (-(5 / 2)) (foldX s 0 2) Ξ) (SignalStep 1 6 (palette hue) Q (-(5 / 2)) (foldX s 0 2) Ξ t)
                (t = (-(5 / 2), Ξ)))
            (Three.BreakMove 1 6 Q (-(5 / 2)) (foldX s 0 2) t))) :
    GridStep 1 6 (palette hue) Q (foldX s 0 2) t := by
  obtain ⟨c1, c2⟩ := hQ.calm hs hh
  have hw : Wide (foldX s 0 2) (-(5 / 2)) := wide_of_near (near_2 hs)
  refine .inr ⟨c1, .inr ⟨c2, .inr ⟨fun hi => hi _ base_l hw, _, base_l, hw, .inl ⟨⟨1, mem_pal 1, hS _ ?_⟩, ?_⟩⟩⟩⟩
  · have := hQ.ins 1
    rwa [show Function.update hue 2 1 = hue from Function.update_eq_self 2 hue] at this
  unfold Three.LeaderStep
  rw [hQ.neat hs rg0]
  refine .inr ⟨hL, .inr ⟨?_, .inr ⟨?_, ht⟩⟩⟩
  · rintro ⟨-, hB | ⟨l, hl, b', hb', -, hw', ho⟩⟩
    · unfold Outside at hB
      rw [fx2, ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at hB
      linarith [hs.2]
    · obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
      rcases lead_j hs rg0 hb' hw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · change Outside _ (foldX s 0 2) at ho
        unfold Outside at ho
        rw [fx2, ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)] at ho
        linarith [hs.2]
      · change Outside _ (foldX s 0 3) at ho
        unfold Outside at ho
        rw [fx3, ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)] at ho
        linarith
  · rintro ⟨Ξ, b', hb', hne, l, hl, hn, q, hq, k, hk, -⟩
    obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    rcases lead_j hs rg0 hb' (wide_of_near hn) with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact hj rfl
    · obtain ⟨j', -, rfl⟩ := (hQ q).1 hq
      have e : (scn s 0 (h 2) h hue 3).1 = (5 / 2, h 3 - h 2) := Prod.ext (by show (5 / 2 : ℝ) + 0 = _; ring) rfl
      have hk' : Signals 6 (palette hue) Q (5 / 2) (5 / 2, h 3 - h 2) Ξ (scn s 0 (h 2) h hue j').1 k := by rw [← e]; exact hk
      exact dark hs rg0 base_r ⟨j', rfl⟩ hk'

theorem r0 : (rho 0 : ℝ) = 1 := by unfold rho; norm_num
theorem r1 : (rho 1 : ℝ) = 2 := by unfold rho; norm_num

theorem off_scn {Ξ : ℝ} : off (palette hue) Ξ (scn s s' v h d j) = h j - v - (Ξ - ((rho (d j) : ℝ) + 1 / 2)) := by
  unfold off row; rw [show (scn s s' v h d j).2 = d j from rfl, rk_pal]; rfl

/-- **Leader `2` begins the service** under the lowered `Ξ`: only follower `0` is not on its row. -/
theorem Eye.serve (hQ : Eye 0 0 h 2 Q) {X : ℝ} (h0 : h 0 = X) (h1 : h 1 = X - 3 / 2) (h2 : h 2 = X) (h3 : h 3 = X)
    (h4 : h 4 = X - 3 / 2) (h5 : h 5 = X - 3 / 2)
    (hS : ∀ S, Is S (fun _ => True) 0 0 (h 2) h hue → Sound 6 (palette hue) S) :
    GridStep 1 6 (palette hue) Q (foldX 0 0 2) (-(5 / 2) + 1 / 6, -dep) := by
  have good : ∀ q ∈ Q, Foll 6 q.1.1 → (q = scn 0 0 (h 2) h hue 0 ∧ q.1.2 = 0) ∨ Right (palette hue) 0 q := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    have hj := foll_j rg0 rg0 hf
    have row1 : ∀ j, hue j = 0 → h j = X - 3 / 2 → Right (palette hue) 0 (scn 0 0 (h 2) h hue j) := fun j e e' => by
      refine (sub_eq_zero (a := (scn 0 0 (h 2) h hue j).1.2)).1 ?_
      show off _ _ _ = 0
      rw [off_scn, e, r0, e', h2]; ring
    obtain ⟨k2, k3⟩ := hj
    fin_cases j
    · exact .inl ⟨rfl, by show h 0 - h 2 = 0; rw [h0, h2]; ring⟩
    · exact .inr (row1 1 rfl h1)
    · exact absurd rfl k2
    · exact absurd rfl k3
    · exact .inr (row1 4 rfl h4)
    · exact .inr (row1 5 rfl h5)
  have x2 : foldX 0 0 2 = -(5 / 2) := by rw [fx2]; ring
  have nr : ¬ Right (palette hue) 0 (scn 0 0 (h 2) h hue 0) := by
    intro e
    have e : off (palette hue) 0 (scn 0 0 (h 2) h hue 0) = 0 := sub_eq_zero.2 e
    rw [off_scn, show hue 0 = 1 from rfl, r1, h0, h2] at e
    norm_num at e
  have m0 : scn 0 0 (h 2) h hue 0 ∈ Q := hQ.mem (by decide)
  have m5 : scn 0 0 (h 2) h hue 5 ∈ Q := hQ.mem (by decide)
  have fo0 : Foll 6 (scn 0 0 (h 2) h hue 0).1.1 := (inner_j (s := 0) (s' := 0) f0).foll
  have fo5 : Foll 6 (scn 0 0 (h 2) h hue 5).1.1 := (inner_j (s := 0) (s' := 0) f5).foll
  have noR : ¬ ∃ Ξ, Reading 6 (palette hue) Q Ξ := by
    rintro ⟨Ξ, ⟨⟨-, hp, -⟩, -⟩, -⟩
    have a := (abs_le.1 (hp _ m0 fo0).1).2
    have b := (abs_le.1 (hp _ m5 fo5).1).1
    rw [off_scn, show hue 0 = 1 from rfl, r1, h0, h2] at a
    rw [off_scn, show hue 5 = 0 from rfl, r0, h5, h2] at b
    linarith
  have sv : Servable 6 (palette hue) Q 0 := ⟨fun q hq hf => (good q hq hf).imp And.right id, _, m0, fo0, nr⟩
  have side : ∀ b, SideOK 6 (palette hue) Q b (b, 0) 0 := fun b =>
    ⟨fun q hq hf _ => sv.1 q hq hf, le_rfl, by simp only [sub_self, abs_zero]; norm_num, fun _ => rfl⟩
  have todo : Todo 6 (palette hue) (-(5 / 2)) 0 (scn 0 0 (h 2) h hue 0) := ⟨fo0, own_0 (s := 0) (s' := 0), nr⟩
  refine hQ.lead_step rg0 (.inr (by rw [h0, h1]; linarith)) hS ?_ (.inr ⟨fun ⟨Ξ, h, _⟩ => noR ⟨Ξ, h⟩, .inl ⟨⟨noR, 0, sv⟩, 0, sv, .inl ⟨?_, ?_⟩⟩⟩)
  · rintro ⟨Ξ, q, hq, k, hk, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    rw [x2] at hk
    exact dark rg0 rg0 base_l ⟨j, rfl⟩ hk
  · unfold Ready
    rw [hQ.neat rg0 rg0, x2]
    refine ⟨side _, fun b' hb' hne l hl hw => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    rcases lead_j rg0 rg0 hb' hw with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hj
    · have e : (scn 0 0 (h 2) h hue 3).1 = (5 / 2, 0) :=
        Prod.ext (by show (5 / 2 : ℝ) + 0 = _; ring) (by show h 3 - h 2 = 0; rw [h3, h2]; ring)
      change SideOK 6 (palette hue) Q (5 / 2) (scn 0 0 (h 2) h hue 3).1 0
      rw [e]; exact side _
  · refine .inl ⟨⟨x2, rfl⟩, .inl ⟨⟨_, m0, todo⟩, _, m0, todo, fun q' hq' hd => ?_, ?_⟩⟩
    · rcases good q' hq' hd.1 with ⟨rfl, -⟩ | e
      · exact .inr ⟨rfl, le_rfl⟩
      · exact absurd e hd.2.2
    · have e : sigOf 6 (palette hue) (-(5 / 2)) 0 (scn 0 0 (h 2) h hue 0) = _ :=
        sig_l (s := 0) (s' := 0) (.inl rfl) 0 (rk (palette hue) (hue 0))
      rw [e, rk_pal, show rho (hue 0) = 2 from rfl, an_02, sin_three, Real.cos_pi_div_three]
      norm_num

/-- All followers are on their rows under the relative `Ξ`. -/
theorem rows_of {X : ℝ} (hs : Rg s) (hs' : Rg s') (hS : Is S J s s' v h d) (hd : ∀ j, IsFoll j → d j = hue j) (h0 : h 0 = X - 5 / 2)
    (h1 : h 1 = X - 3 / 2) (h4 : h 4 = X - 3 / 2) (h5 : h 5 = X - 3 / 2) : ∀ q ∈ S, Foll 6 q.1.1 → off (palette hue) (X - v) q = 0 := by
  intro q hq hf
  obtain ⟨j, -, rfl⟩ := (hS q).1 hq
  have hj := foll_j hs hs' hf
  rw [off_scn, hd j hj]
  obtain ⟨k2, k3⟩ := hj
  fin_cases j
  · show h 0 - v - (X - v - ((rho 1 : ℝ) + 1 / 2)) = 0; rw [h0, r1]; ring
  · show h 1 - v - (X - v - ((rho 0 : ℝ) + 1 / 2)) = 0; rw [h1, r0]; ring
  · exact absurd rfl k2
  · exact absurd rfl k3
  · show h 4 - v - (X - v - ((rho 0 : ℝ) + 1 / 2)) = 0; rw [h4, r0]; ring
  · show h 5 - v - (X - v - ((rho 0 : ℝ) + 1 / 2)) = 0; rw [h5, r0]; ring

/-- If all followers are on their rows, that `Ξ` is read, and it is legitimate. -/
theorem read_of {Ξ : ℝ} (hr : ∀ q ∈ S, Foll 6 q.1.1 → off (palette hue) Ξ q = 0) (hne : ∃ q ∈ S, Foll 6 q.1.1) :
    Reading 6 (palette hue) S Ξ ∧ Legit 6 (palette hue) S Ξ := by
  have nc : ∀ q ∈ S, Foll 6 q.1.1 → ∀ b, ¬ Calls 6 (palette hue) S Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hr q hq hf] at h <;> exact lt_irrefl _ h
  have leg : Legit 6 (palette hue) S Ξ := fun q hq hf b hc => absurd hc (nc q hq hf b)
  obtain ⟨q0, hq0, hf0⟩ := hne
  refine ⟨⟨⟨⟨⟨q0, hq0, hf0, sub_eq_zero.1 (hr q0 hq0 hf0)⟩, fun q hq hf => ⟨by rw [hr q hq hf, abs_zero]; norm_num, fun h => absurd (hr q hq hf) h⟩,
    fun q hq q' _ hf _ b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' _ hf _ h => absurd (hr q hq hf) h⟩, .inl leg, ?_⟩, leg⟩
  rintro Ξ' ⟨⟨⟨q, hq, hf, e⟩, -⟩, -⟩ -
  have e1 := hr q hq hf
  have e2 : off (palette hue) Ξ' q = 0 := sub_eq_zero.2 e
  unfold off row at e1 e2
  linarith

/-- **Leader `2` has served follower `0`** and goes back to its base. -/
theorem Eye.back (hQ : Eye (-(1 / 6)) 0 h 2 Q) {X : ℝ} (h0 : h 0 = X - 5 / 2) (h1 : h 1 = X - 3 / 2) (h2 : h 2 = X - dep)
    (h4 : h 4 = X - 3 / 2) (h5 : h 5 = X - 3 / 2)
    (hS : ∀ S, Is S (fun _ => True) (-(1 / 6)) 0 (h 2) h hue → Sound 6 (palette hue) S) :
    GridStep 1 6 (palette hue) Q (foldX (-(1 / 6)) 0 2) (-(5 / 2), dep) := by
  have R := read_of (rows_of rg6 rg0 hQ.is (fun _ _ => rfl) h0 h1 h4 h5)
    ⟨_, hQ.mem (j := 0) (by decide), (inner_j (s := -(1 / 6)) (s' := 0) f0).foll⟩
  have e : X - h 2 = dep := by rw [h2]; ring
  rw [e] at R
  refine hQ.lead_step rg6 (.inl (by norm_num)) hS ?_ (.inl ⟨⟨_, R⟩, _, R, .inl ⟨.inl ?_, rfl⟩⟩)
  · rintro ⟨Ξ, q, hq, k, ⟨hl, k1, k2, ho, hf, -⟩, hlt, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    have hj := own_l (foll_j rg6 rg0 hf) ho
    have e' := hl.trans (sig_l (s := -(1 / 6)) (s' := 0) hj Ξ k)
    have a1 : -(5 / 2) - -(1 / 6) = -(5 / 2) + Real.cos (an j k) / 3 := congrArg Prod.fst e'
    have a2 : (0 : ℝ) = Ξ - Real.sin (an j k) / 3 := congrArg Prod.snd e'
    have hc : Real.cos (an j k) = Real.cos (Real.pi / 3) := by rw [Real.cos_pi_div_three]; linarith
    have big : ∀ θ, 0 ≤ θ → θ < Real.pi / 3 → Real.cos θ ≠ Real.cos (Real.pi / 3) := fun θ t0 t1 =>
      (Real.cos_lt_cos_of_nonneg_of_le_pi t0 (by linarith [Real.pi_pos]) t1).ne'
    have pp := Real.pi_pos
    rw [card_pal] at k2
    rcases hj with rfl | rfl <;> interval_cases k
    · rw [an_01] at hc; exact big _ (by linarith) (by linarith) hc
    · rw [an_02, sin_three] at a2
      change row Ξ 2 < h 0 - h 2 at hlt
      unfold row at hlt
      rw [h0, h2] at hlt
      push_cast at hlt
      linarith
    · rw [an_11] at hc; exact big _ (by linarith) (by linarith) hc
    · rw [an_12] at hc; exact big _ (by linarith) (by linarith) hc
  · rw [fx2]; norm_num

/-- **The last signal** of follower `0` under the lowered `Ξ`. -/
theorem Eye.last (hQ : Eye 0 0 h 0 Q) {X : ℝ} (h0 : h 0 = X - 5 / 2) (h1 : h 1 = X - 3 / 2) (h2 : h 2 = X) (h3 : h 3 = X)
    (h4 : h 4 = X - 3 / 2) (h5 : h 5 = X - 3 / 2)
    (hS : ∀ S, Is S (fun _ => True) 0 0 (h 0) h (Function.update hue 0 1) → Sound 6 (palette hue) S) :
    GridStep 1 6 (palette hue) Q (foldX 0 0 0) (foldX 0 0 0, -(1 / 4)) := by
  have hu : Function.update hue 0 1 = hue := Function.update_eq_self 0 hue
  obtain ⟨c1, c2⟩ := hQ.calm rg0 (.inr (by rw [h0, h1]; linarith))
  have hI := hQ.ins 1
  rw [hu] at hI
  have hr := rows_of rg0 rg0 hI (fun _ _ => rfl) h0 h1 h4 h5
  have e : X - h 0 = 5 / 2 := by rw [h0]; ring
  rw [e] at hr
  obtain ⟨S, hSd⟩ : ∃ S, S = insert ((foldX 0 0 0, (0 : ℝ)), (1 : Fin 2)) Q := ⟨_, rfl⟩
  rw [← hSd] at hI hr
  have m : ∀ j, scn 0 0 (h 0) h hue j ∈ S := fun j => (hI _).2 ⟨j, trivial, rfl⟩
  have R := read_of hr ⟨_, m 0, (inner_j (s := 0) (s' := 0) f0).foll⟩
  have b2 : (scn 0 0 (h 0) h hue 2).1 = (-(5 / 2), 5 / 2) :=
    Prod.ext (by show -(5 / 2 : ℝ) - 0 = _; ring) (by show h 2 - h 0 = _; rw [h2, h0]; ring)
  have b3 : (scn 0 0 (h 0) h hue 3).1 = (5 / 2, 5 / 2) :=
    Prod.ext (by show (5 / 2 : ℝ) + 0 = _; ring) (by show h 3 - h 0 = _; rw [h3, h0]; ring)
  have leads : ∀ {b l}, Base 6 b → l ∈ S → Near l.1.1 b → l.1 = (b, 5 / 2) ∧ l.2 = 1 := by
    intro b l hb hl hn
    obtain ⟨j, -, rfl⟩ := (hI l).1 hl
    rcases lead_j rg0 rg0 hb (wide_of_near hn) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨b2, rfl⟩
    · exact ⟨b3, rfl⟩
  have rk1 : rk (palette hue) 1 = 2 := rk_pal 1
  have need : Needs 6 (palette hue) S (5 / 2) (foldX 0 0 0) 1 (-(5 / 2)) := by
    refine ⟨base_l, fun q hq hf hc => ?_, _, m 2, congrArg Prod.fst b2, rfl, ?_⟩
    · obtain ⟨j, -, rfl⟩ := (hI q).1 hq
      have hj := foll_j rg0 rg0 hf
      have hc : hue j = 1 := hc
      obtain ⟨k2, k3⟩ := hj
      fin_cases j
      · exact le_rfl
      · exact absurd hc (by decide)
      · exact absurd rfl k2
      · exact absurd rfl k3
      · exact absurd hc (by decide)
      · exact absurd hc (by decide)
    · rw [b2, rk1]; unfold row; norm_num
  have rep : Reply 6 (palette hue) S (foldX 0 0 0) 1 (5 / 2) (foldX 0 0 0, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own_0⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(leads hb hl hn).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(leads hb hl hn).1]; exact ⟨rfl, .inl rfl⟩
    · rw [rk1]; unfold row; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨inner_j f0, .inl ⟨hQ.gate f0 hS, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hQ.neat rg0 rg0]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, hk, -⟩
    rw [(leads hb (by rw [hSd]; exact Finset.mem_insert_of_mem hl) hn).1] at hk
    exact dark rg0 rg0 hb ⟨0, rfl⟩ hk
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    rcases lead_j rg0 rg0 hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (congrArg Prod.fst b2)
    · exact hne (congrArg Prod.fst b3)
  · rw [hQ.neat rg0 rg0]; exact ⟨1, mem_pal 1, _, hSd ▸ R.1⟩
  · rw [hQ.neat rg0 rg0]; exact ⟨1, mem_pal 1, 5 / 2, hSd ▸ R.1, hSd ▸ rep⟩

end scenes

/-! ## The destinations of the run -/

/-- The places in the plane. -/
abbrev plc (s s' : ℝ) (h : Fin 6 → ℝ) : Fin 6 → P := cexPos (spotX s s') h

/-- The heights of the start. -/
def h₀ : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 0]

/-- The world: all robots on the height `0`, both leaders `√3/6` inside their bases. -/
def team : ColouredWorld := ⟨6, 2, hue, plc (-dep) (-dep) h₀⟩

theorem plc_inj {s s' : ℝ} (hs : Dodge.Ok s) (hs' : Dodge.Ok s') (h : Fin 6 → ℝ) : Function.Injective (plc s s' h) :=
  cexPos_inj (spotX_mono hs hs')

theorem team_wf : team.WellFormed := ⟨by show 0 < 6; norm_num, plc_inj rgd.ok rgd.ok _, hue_two⟩

/-- The world, with its conditions. -/
abbrev tw : SepWorld := ⟨team, team_wf⟩

theorem shape_plc {s s' : ℝ} (hs : Dodge.Ok s) (hs' : Dodge.Ok s') (h : Fin 6 → ℝ) : shape 6 1 0 (plc s s' h) = fld s s' h :=
  funext fun j => shape_at hs hs' _ j

/-- **From the grid rules to the plane**: the destination of robot `i`. -/
theorem dest_of {s s' : ℝ} (hs : Dodge.Ok s) (hs' : Dodge.Ok s') (h : Fin 6 → ℝ) (i : Fin 6) {z : ℝ × ℝ} {x y : ℝ}
    (H : ∀ Q, Eye s s' h i Q → GridStep 1 6 (palette hue) Q (foldX s s' i) z)
    (hx : spotX s s' i + (z.1 - foldX s s' i) = x) (hy : z.2 + h i = y) :
    worldDest 1 (plc s s' h i) (othersOf (fun j => (plc s s' h j, hue j)) i) = pt x y := by
  have hc := cell_pos hs hs' h
  have hF : Framed 1 0 (plc s s' h) (plc s s' h) := ⟨one_pos, cellOf, fun j => ⟨hc j, hc j⟩⟩
  have hv := Two.viewOf (plc_inj hs hs' h) (c := hue) hue_two i
  have hD := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (w := team) team_wf (plc_inj hs hs' h) i)
  obtain ⟨Q, t, hQ, hg, eD, hcD⟩ := step_units (w := tw) (α := 1) (c := 0) (p := plc s s' h) (e := cellOf)
    (by show 5 ≤ 6; norm_num) (by show ∃ i j, hue i ≠ hue j; decide) hF hc hv (.inl rfl) hD
  have es : shape tw.1.n 1 0 (plc s s' h) = fld s s' h := shape_plc hs hs' h
  rw [es] at hQ hg
  have hfa : Facts 6 (palette hue) Q (foldX s s' i) :=
    Settle.facts_of (x := lower (h i) (fld s s' h)) (e := cellOf) (by norm_num) (fun j => Dodge.cell_at hs hs' j) hQ
  have hz : t = z := (gridStep_existsUnique (.inl rfl) hfa).unique hg (H Q hQ)
  rw [hz] at eD
  change worldDest 1 (plc s s' h i) (othersOf (fun j => (plc s s' h j, hue j)) i) = _
  change spot 6 1 0 (plc s s' h i 1) (worldDest 1 (plc s s' h i) (othersOf (fun j => (plc s s' h j, hue j)) i)) = z at eD
  change FCol 6 (cellOf i) (fold 6
    ((worldDest 1 (plc s s' h i) (othersOf (fun j => (plc s s' h j, hue j)) i) 0 - 0) / 1)) at hcD
  generalize worldDest 1 (plc s s' h i) (othersOf (fun j => (plc s s' h j, hue j)) i) = D at eD hcD ⊢
  have a1 : fold 6 ((D 0 - 0) / 1) = z.1 := congrArg Prod.fst eD
  have a2 : (D 1 - plc s s' h i 1) / 1 = z.2 := congrArg Prod.snd eD
  have a3 := Service.fold_sub (n := 6) (by norm_num) (cellOf i).isLt (hc i) hcD
  have a4 : fold 6 ((plc s s' h i 0 - 0) / 1) = foldX s s' i := congrArg Prod.fst (congrFun (shape_plc hs hs' h) i)
  have a5 : plc s s' h i 0 = spotX s s' i := pt_zero _ _
  have a6 : plc s s' h i 1 = h i := pt_one _ _
  rw [a1, a4, a5] at a3
  rw [a6] at a2
  exact eq_pt (by linarith) (by linarith)

/-- The six heights. -/
abbrev hts (a0 a1 a2 a3 a4 a5 : ℝ) : Fin 6 → ℝ := ![a0, a1, a2, a3, a4, a5]

/-- A property of all followers. -/
theorem all_foll {p : Fin 6 → Prop} (p0 : p 0) (p1 : p 1) (p4 : p 4) (p5 : p 5) : ∀ j, IsFoll j → p j := by
  rintro j ⟨k2, k3⟩
  fin_cases j
  · exact p0
  · exact p1
  · exact absurd rfl k2
  · exact absurd rfl k3
  · exact p4
  · exact p5

theorem hue_foll {i : Fin 6} (hi : ¬ IsFoll i) (c : Fin 2) : ∀ j, IsFoll j → Function.update hue i c j = hue j :=
  fun j hj => Function.update_of_ne (fun e : j = i => hi (by rw [← e]; exact hj)) _ _

theorem out_l (u : ℝ) : outward 1 (-(5 / 2)) u = -1 := by
  unfold outward; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]
theorem out_r (u : ℝ) : outward 1 (5 / 2) u = 1 := by
  unfold outward; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]

theorem gap32 : (-(3 / 2) : ℝ) = 0 - ((rho 0 : ℝ) + 1 / 2) := by rw [r0]; norm_num

theorem dest_2a : worldDest 1 (plc (-dep) (-dep) h₀ 2) (othersOf (fun j => (plc (-dep) (-dep) h₀ j, hue j)) 2) =
    pt (-(1 / 2) + dep) (-6) := by
  refine dest_of rgd.ok rgd.ok h₀ 2 (z := (foldX (-dep) (-dep) 2, 0 - 0 - 6)) (fun Q hQ => ?_)
    (by show -(1 / 2) - -dep + (_ - _) = _; ring) (by show (0 - 0 - 6 : ℝ) + 0 = _; norm_num)
  refine hQ.breaks rgd rgd (.inl (by linarith [dep_pos])) base_l (wide_of_near (near_2 rgd)) (offs_l _)
    (by rw [fx2]; linarith [dep_pos]) ⟨0, by decide, f0, rfl⟩ (all_foll le_rfl le_rfl le_rfl le_rfl)
    (by show (0 : ℝ) < 0 + 6; norm_num) (fun c S hS => ?_) (.inr ⟨?_, rfl⟩)
  · exact unsound rgd hS (hue_foll (fun k => k.1 rfl) c) rfl rfl (.inl rfl) (.inl ⟨rfl, .inl rfl⟩)
  · show ¬ (0 - 0 + 3 / 4 : ℝ) < 0; norm_num

theorem dest_3a : worldDest 1 (plc (-dep) (-dep) h₀ 3) (othersOf (fun j => (plc (-dep) (-dep) h₀ j, hue j)) 3) =
    pt (1 / 2 - dep) (-6) := by
  refine dest_of rgd.ok rgd.ok h₀ 3 (z := (foldX (-dep) (-dep) 3, 0 - 0 - 6)) (fun Q hQ => ?_)
    (by show 1 / 2 + -dep + (_ - _) = _; ring) (by show (0 - 0 - 6 : ℝ) + 0 = _; norm_num)
  refine hQ.breaks rgd rgd (.inl (by linarith [dep_pos])) base_r (wide_of_near (near_3 rgd)) (offs_r _)
    (by rw [fx3]; linarith [dep_pos]) ⟨0, by decide, f0, rfl⟩ (all_foll le_rfl le_rfl le_rfl le_rfl)
    (by show (0 : ℝ) < 0 + 6; norm_num) (fun c S hS => ?_) (.inr ⟨?_, rfl⟩)
  · exact unsound rgd hS (hue_foll (fun k => k.2 rfl) c) rfl rfl (.inl rfl) (.inl ⟨rfl, .inl rfl⟩)
  · show ¬ (0 - 0 + 3 / 4 : ℝ) < 0; norm_num

theorem sig_near_l {y : ℝ} (hy : y = -(1 / 6)) {s' : ℝ} : (foldX (-dep) s' 2, y) = sig 6 (palette hue).card (-(5 / 2)) 0 (foldX (-dep) s' 1) 2 := by
  rw [sig_l (.inr rfl), an_12, cos_six, Real.sin_pi_div_six, hy]
  exact Prod.ext (by rw [fx2]; ring) (by norm_num)
theorem sig_near_r {y : ℝ} (hy : y = -(1 / 6)) {s : ℝ} : (foldX s (-dep) 3, y) = sig 6 (palette hue).card (5 / 2) 0 (foldX s (-dep) 4) 2 := by
  rw [sig_r (.inr rfl), an_42, cos_six, Real.sin_pi_div_six, hy]
  exact Prod.ext (by rw [fx3]; ring) (by norm_num)
theorem sig_far_l {y : ℝ} (hy : y = -dep) {s' : ℝ} :
    (foldX (-(1 / 6)) s' 2, y) = sig 6 (palette hue).card (-(5 / 2)) 0 (foldX (-(1 / 6)) s' 0) 2 := by
  rw [sig_l (.inl rfl), an_02, sin_three, Real.cos_pi_div_three, hy]
  exact Prod.ext (by rw [fx2]; ring) (by ring)
theorem sig_far_r {y : ℝ} (hy : y = -dep) {s : ℝ} :
    (foldX s (-(1 / 6)) 3, y) = sig 6 (palette hue).card (5 / 2) 0 (foldX s (-(1 / 6)) 5) 2 := by
  rw [sig_r (.inl rfl), an_52, sin_three, Real.cos_pi_div_three, hy]
  exact Prod.ext (by rw [fx3]; ring) (by ring)

theorem ray_60' : Ray (-(1 / 6)) (-dep) 0 (Real.pi / 3) := by have := ray_60 0; rwa [zero_sub] at this

/-- The heights when follower `1` looks. -/
abbrev h₁ : Fin 6 → ℝ := hts 0 0 (-(1 / 6)) (-slip) 0 0

theorem dest_1 : worldDest 1 (plc (-dep) (-dep) h₁ 1) (othersOf (fun j => (plc (-dep) (-dep) h₁ j, hue j)) 1) =
    pt (-(3 / 2)) (-(5 / 2)) := by
  refine dest_of rgd.ok rgd.ok h₁ 1 (z := (foldX (-dep) (-dep) 1, -(5 / 2))) (fun Q hQ => ?_)
    (by show -(3 / 2) + (_ - _) = _; ring) (by show (-(5 / 2) : ℝ) + 0 = _; norm_num)
  refine hQ.obeys f1 rgd rgd (.inl (by linarith [dep_pos])) base_l (l := 2) (X := 0) (by decide) (near_2 rgd) own_1 rfl
    (sig_near_l (by show (-(1 / 6) : ℝ) - 0 = _; ring)) (fun j _ hj _ => .inl (all_foll (p := fun j => h₁ j = 0) rfl rfl rfl rfl j hj)) fun S hS => ?_
  refine sound_of rgd rgd hS (X := 0) ⟨1, 4, f1, f4, by decide⟩ (fun j hj => .inl (all_foll (p := fun j => h₁ j = 0) rfl rfl rfl rfl j hj))
    (.inr (.inl ?_)) (.inr (.inl ?_))
  · rw [show rho (Function.update hue 1 1 1) = 2 from rfl, an_12]; exact ray_30
  · rw [show rho (Function.update hue 1 1 4) = 1 from rfl, an_41]; exact ray_15

theorem dest_2b {h : Fin 6 → ℝ} (e : h = hts 0 (-(3 / 2)) (-dep) (-slip) 0 0) :
    worldDest 1 (plc (-dep) (-dep) h 2) (othersOf (fun j => (plc (-dep) (-dep) h j, hue j)) 2) = pt (-1) (-dep) := by
  subst e
  refine dest_of rgd.ok rgd.ok _ 2 (z := (-3, 0)) (fun Q hQ => ?_)
    (by show -(1 / 2) - -dep + (-3 - (-(5 / 2) - -dep)) = _; ring) (by show (0 : ℝ) + -dep = _; ring)
  refine hQ.breaks rgd rgd (.inl (by linarith [dep_pos])) base_l (wide_of_near (near_2 rgd)) (offs_l _)
    (by rw [fx2]; linarith [dep_pos]) (m := -(3 / 2)) ⟨1, by decide, f1, rfl⟩
    (all_foll (by show (-(3 / 2) : ℝ) ≤ 0; norm_num) le_rfl (by show (-(3 / 2) : ℝ) ≤ 0; norm_num) (by show (-(3 / 2) : ℝ) ≤ 0; norm_num))
    (by show (-(3 / 2) : ℝ) < -dep + 6; linarith [dep_lt]) (fun c S hS => ?_) (.inl ⟨?_, ?_⟩)
  · exact unsound rgd hS (hue_foll (fun k => k.1 rfl) c) rfl rfl (.inl rfl) (.inl ⟨rfl, .inr rfl⟩)
  · show (-(3 / 2) - -dep + 3 / 4 : ℝ) < 0; linarith [dep_lt]
  · rw [out_l]; norm_num

theorem dest_0b {h : Fin 6 → ℝ} (e : h = hts 0 (-(3 / 2)) (-dep) (-slip) 0 0) :
    worldDest 1 (plc (-(1 / 6)) (-dep) h 0) (othersOf (fun j => (plc (-(1 / 6)) (-dep) h j, hue j)) 0) =
      pt (-(5 / 2)) (-(5 / 2)) := by
  subst e
  refine dest_of rg6.ok rgd.ok _ 0 (z := (foldX (-(1 / 6)) (-dep) 0, -(5 / 2))) (fun Q hQ => ?_)
    (by show -(5 / 2) + (_ - _) = _; ring) (by show (-(5 / 2) : ℝ) + 0 = _; norm_num)
  have g : ∀ j, IsFoll j → hts 0 (-(3 / 2)) (-dep) (-slip) 0 0 j = 0 ∨
      hts 0 (-(3 / 2)) (-dep) (-slip) 0 0 j = 0 - ((rho (hue j) : ℝ) + 1 / 2) :=
    all_foll (.inl rfl) (.inr gap32) (.inl rfl) (.inl rfl)
  refine hQ.obeys f0 rg6 rgd (.inl (by norm_num)) base_l (l := 2) (X := 0) (by decide) (near_2 rg6) own_0 rfl
    (sig_far_l (by show -dep - 0 = _; ring)) (fun j _ hj _ => g j hj) fun S hS => ?_
  rw [show Function.update hue 0 1 = hue from Function.update_eq_self 0 hue] at hS
  refine sound_of rg6 rgd hS (X := 0) ⟨0, 4, f0, f4, by decide⟩ g (.inr (.inr ⟨gap32, ?_⟩)) (.inr (.inl ?_))
  · rw [show rho (hue 0) = 2 from rfl, an_02]; exact ray_60'
  · rw [show rho (hue 4) = 1 from rfl, an_41]; exact ray_15

theorem dest_4 {h : Fin 6 → ℝ} (e : h = hts 0 (-(3 / 2)) (-dep) (-(1 / 6)) 0 0) :
    worldDest 1 (plc (-(1 / 6)) (-dep) h 4) (othersOf (fun j => (plc (-(1 / 6)) (-dep) h j, hue j)) 4) =
      pt (3 / 2) (-(5 / 2)) := by
  subst e
  refine dest_of rg6.ok rgd.ok _ 4 (z := (foldX (-(1 / 6)) (-dep) 4, -(5 / 2))) (fun Q hQ => ?_)
    (by show 3 / 2 + (_ - _) = _; ring) (by show (-(5 / 2) : ℝ) + 0 = _; norm_num)
  refine hQ.obeys f4 rg6 rgd (.inl (by norm_num)) base_r (l := 3) (X := 0) (by decide) (near_3 rgd) own_4 rfl
    (sig_near_r (by show (-(1 / 6) : ℝ) - 0 = _; ring)) (fun j hj hf ho => ?_) fun S hS => ?_
  · rcases own_r hf ho with rfl | rfl
    · exact .inl rfl
    · exact absurd rfl hj
  refine sound_of rg6 rgd hS (X := 0) ⟨0, 1, f0, f1, by decide⟩ (all_foll (.inl rfl) (.inr gap32) (.inl rfl) (.inl rfl))
    (.inr (.inr ⟨gap32, ?_⟩)) (.inr (.inl ?_))
  · rw [show rho (Function.update hue 4 1 0) = 2 from rfl, an_02]; exact ray_60'
  · rw [show rho (Function.update hue 4 1 4) = 2 from rfl, an_42]; exact ray_30

theorem dest_3b {h : Fin 6 → ℝ} (e : h = hts 0 (-(3 / 2)) (-dep) (-dep) (-(3 / 2)) 0) :
    worldDest 1 (plc (-(1 / 6)) (-dep) h 3) (othersOf (fun j => (plc (-(1 / 6)) (-dep) h j, hue j)) 3) = pt 1 (-dep) := by
  subst e
  refine dest_of rg6.ok rgd.ok _ 3 (z := (3, 0)) (fun Q hQ => ?_)
    (by show 1 / 2 + -dep + (3 - (5 / 2 + -dep)) = _; ring) (by show (0 : ℝ) + -dep = _; ring)
  refine hQ.breaks rg6 rgd (.inl (by norm_num)) base_r (wide_of_near (near_3 rgd)) (offs_r _)
    (by rw [fx3]; linarith [dep_pos]) (m := -(3 / 2)) ⟨1, by decide, f1, rfl⟩
    (all_foll (by show (-(3 / 2) : ℝ) ≤ 0; norm_num) le_rfl le_rfl (by show (-(3 / 2) : ℝ) ≤ 0; norm_num))
    (by show (-(3 / 2) : ℝ) < -dep + 6; linarith [dep_lt]) (fun c S hS => ?_) (.inl ⟨?_, ?_⟩)
  · exact unsound rg6 hS (hue_foll (fun k => k.2 rfl) c) rfl rfl (.inr rfl) (.inr rfl)
  · show (-(3 / 2) - -dep + 3 / 4 : ℝ) < 0; linarith [dep_lt]
  · rw [out_r]; norm_num

theorem dest_5 {h : Fin 6 → ℝ} (e : h = hts 0 (-(3 / 2)) (-dep) (-dep) (-(3 / 2)) 0) :
    worldDest 1 (plc (-(1 / 6)) (-(1 / 6)) h 5) (othersOf (fun j => (plc (-(1 / 6)) (-(1 / 6)) h j, hue j)) 5) =
      pt (5 / 2) (-(5 / 2)) := by
  subst e
  refine dest_of rg6.ok rg6.ok _ 5 (z := (foldX (-(1 / 6)) (-(1 / 6)) 5, -(5 / 2))) (fun Q hQ => ?_)
    (by show 5 / 2 + (_ - _) = _; ring) (by show (-(5 / 2) : ℝ) + 0 = _; norm_num)
  refine hQ.obeys f5 rg6 rg6 (.inl (by norm_num)) base_r (l := 3) (X := 0) (by decide) (near_3 rg6) own_5 rfl
    (sig_far_r (by show -dep - 0 = _; ring)) (fun j hj hf ho => ?_) fun S hS => ?_
  · rcases own_r hf ho with rfl | rfl
    · exact absurd rfl hj
    · exact .inr gap32
  refine sound_of rg6 rg6 hS (X := 0) ⟨0, 1, f0, f1, by decide⟩ (all_foll (.inl rfl) (.inr gap32) (.inr gap32) (.inl rfl))
    (.inr (.inr ⟨gap32, ?_⟩)) (.inr (.inr ⟨gap32, ?_⟩))
  · rw [show rho (Function.update hue 5 1 0) = 2 from rfl, an_02]; exact ray_60'
  · rw [show rho (Function.update hue 5 1 5) = 2 from rfl, an_52]; exact ray_60'

/-- The row of rank `1` under the lowered `Ξ = -dep`. -/
abbrev low : ℝ := -dep - 3 / 2

theorem gapl : low = -dep - ((rho 0 : ℝ) + 1 / 2) := by rw [r0]; norm_num [low]
theorem gapm : -dep - 5 / 2 = -dep - ((rho 1 : ℝ) + 1 / 2) := by rw [r1]; norm_num

theorem dest_2c {h : Fin 6 → ℝ} (e : h = hts (-dep) low (-dep) (-dep) low low) :
    worldDest 1 (plc 0 0 h 2) (othersOf (fun j => (plc 0 0 h j, hue j)) 2) = pt (-(1 / 2) + 1 / 6) (-dep - dep) := by
  subst e
  refine dest_of rg0.ok rg0.ok _ 2 (z := (-(5 / 2) + 1 / 6, -dep)) (fun Q hQ => ?_)
    (by show -(1 / 2) - 0 + (-(5 / 2) + 1 / 6 - (-(5 / 2) - 0)) = _; ring) (by show -dep + -dep = _; ring)
  refine hQ.serve (X := -dep) rfl rfl rfl rfl rfl rfl fun S hS => ?_
  exact sound_of rg0 rg0 hS (X := -dep) ⟨0, 1, f0, f1, by decide⟩ (all_foll (.inl rfl) (.inr gapl) (.inr gapl) (.inr gapl))
    (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)

theorem dest_0c {h : Fin 6 → ℝ} (e : h = hts (-dep) low (-dep - dep) (-dep) low low) :
    worldDest 1 (plc (-(1 / 6)) 0 h 0) (othersOf (fun j => (plc (-(1 / 6)) 0 h j, hue j)) 0) = pt (-(5 / 2)) (-dep - 5 / 2) := by
  subst e
  refine dest_of rg6.ok rg0.ok _ 0 (z := (foldX (-(1 / 6)) 0 0, -(5 / 2))) (fun Q hQ => ?_)
    (by show -(5 / 2) + (_ - _) = _; ring) (by show (-(5 / 2) : ℝ) + -dep = _; ring)
  refine hQ.obeys f0 rg6 rg0 (.inl (by norm_num)) base_l (l := 2) (X := -dep) (by decide) (near_2 rg6) own_0 rfl
    (sig_far_l (by show -dep - dep - -dep = _; ring)) (fun j hj hf ho => ?_) fun S hS => ?_
  · rcases own_l hf ho with rfl | rfl
    · exact absurd rfl hj
    · exact .inr gapl
  rw [show Function.update hue 0 1 = hue from Function.update_eq_self 0 hue] at hS
  refine sound_of rg6 rg0 hS (X := -dep) ⟨0, 1, f0, f1, by decide⟩ (all_foll (.inl rfl) (.inr gapl) (.inr gapl) (.inr gapl))
    (.inr (.inr ⟨gapl, ?_⟩)) (.inl ⟨rfl, rfl⟩)
  rw [show rho (hue 0) = 2 from rfl, an_02]; exact ray_60 _

theorem dest_2d {h : Fin 6 → ℝ} (e : h = hts (-dep - 5 / 2) low (-dep - dep) (-dep) low low) :
    worldDest 1 (plc (-(1 / 6)) 0 h 2) (othersOf (fun j => (plc (-(1 / 6)) 0 h j, hue j)) 2) = pt (-(1 / 2)) (-dep) := by
  subst e
  refine dest_of rg6.ok rg0.ok _ 2 (z := (-(5 / 2), dep)) (fun Q hQ => ?_)
    (by show -(1 / 2) - -(1 / 6) + (-(5 / 2) - (-(5 / 2) - -(1 / 6))) = _; ring) (by show dep + (-dep - dep) = _; ring)
  refine hQ.back (X := -dep) rfl rfl rfl rfl rfl fun S hS => ?_
  refine sound_of rg6 rg0 hS (X := -dep) ⟨0, 1, f0, f1, by decide⟩ (all_foll (.inr gapm) (.inr gapl) (.inr gapl) (.inr gapl))
    (.inr (.inr ⟨gapl, ?_⟩)) (.inl ⟨rfl, rfl⟩)
  rw [show rho (hue 0) = 2 from rfl, an_02]; exact ray_60 _

/-- **The last signal below the range.** -/
theorem dest_0d {h : Fin 6 → ℝ} (e : h = hts (-dep - 5 / 2) low (-dep) (-dep) low low) :
    worldDest 1 (plc 0 0 h 0) (othersOf (fun j => (plc 0 0 h j, hue j)) 0) = pt (-(5 / 2)) (-dep - 11 / 4) := by
  subst e
  refine dest_of rg0.ok rg0.ok _ 0 (z := (foldX 0 0 0, -(1 / 4))) (fun Q hQ => ?_)
    (by show -(5 / 2) + (_ - _) = _; ring) (by show (-(1 / 4) : ℝ) + (-dep - 5 / 2) = _; ring)
  refine hQ.last (X := -dep) rfl rfl rfl rfl rfl rfl fun S hS => ?_
  rw [show Function.update hue 0 1 = hue from Function.update_eq_self 0 hue] at hS
  exact sound_of rg0 rg0 hS (X := -dep) ⟨0, 1, f0, f1, by decide⟩ (all_foll (.inr gapm) (.inr gapl) (.inr gapl) (.inr gapl))
    (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)

/-! ## The events -/

/-- The least move. -/
abbrev dl : ℝ := 1 / 100

/-- The event runs on this world. -/
abbrev TRun := SepERun (axesAt dl) program tw.1 tw.junk

/-- The states of these runs. -/
abbrev TState := EState (colouredSystem (axesAt dl) 6 2) (Fin 2)

/-- One event, with compass frames; a *Look* at this event leads to a move that stops at the fraction `τ`. -/
def go (τ : ℝ) (s : TState) (e : Ev 6 P) : TState :=
  s.run (progAlg (axesAt dl) program 6 2 tw.junk) (colouredPaths (axesAt dl) 6 2) (stopAdv τ) e

/-- The robots are at the places `p`. -/
def At (s : TState) (p : Fin 6 → P) : Prop := ∀ j, s.conf j = ((p j, hue j), hue j)

/-- Where a move with the fraction `τ` stops. -/
def Stops (τ : ℝ) (a D q : P) : Prop := q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ dl ≤ τ * dist a D ∧ q = a + τ • (D - a)

theorem stop_at {p : Fin 6 → P} {i : Fin 6} {τ : ℝ} {D q : P} (hD : worldDest 1 (p i) (othersOf (fun j => (p j, hue j)) i) = D)
    (hq : Stops τ (p i) D q) : Two.stopBy program dl (stopAdv τ) (fun j => (p j, hue j)) i = q := by
  have hl := program_look dl (stopAdv τ) (fun j => (p j, hue j)) i (stopAdv_ok dl τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have hl := hl.trans hD
  rw [← stop_eq (δ := dl) (τ := τ) (p := p i) (D := D) (q := q) hq, ← hl]
  rfl

/-- ***Look*** and ***Compute*** of robot `i`. -/
theorem At.look {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} (hi : s.phase i = .idle) (τ τ' : ℝ) {q : P}
    (hq : Two.stopBy program dl (stopAdv τ) (fun j => (p j, hue j)) i = q) :
    At (go τ s (.look i)) p ∧ Two.aimBy program (go τ s (.look i)) i = q ∧ At (go τ' (go τ s (.look i)) (.compute i)) p ∧
      (∀ j, j ≠ i → (go τ' (go τ s (.look i)) (.compute i)).phase j = s.phase j) ∧
      (go τ' (go τ s (.look i)) (.compute i)).phase i = .moving q := by
  have hseen : s.seen = fun j => (p j, hue j) := funext fun j => congrArg Prod.fst (h j)
  have e1 : go τ s (.look i) = { s with phase := Function.update s.phase i (.looked (stopAdv τ) s.seen) } :=
    run_look s (stopAdv τ) i hi
  rw [hseen] at e1
  have hc1 : At (go τ s (.look i)) p := fun j => by rw [e1]; exact h j
  have hph : (go τ s (.look i)).phase i = .looked (stopAdv τ) fun j => (p j, hue j) := by
    rw [e1]; exact Function.update_self ..
  have hph' : ∀ j, j ≠ i → (go τ s (.look i)).phase j = s.phase j := fun j hj => by
    rw [e1]; exact Function.update_of_ne hj _ _
  refine ⟨hc1, by unfold Two.aimBy; rw [hph]; exact hq, ?_⟩
  generalize go τ s (.look i) = s₁ at *
  have e2 : go τ' s₁ (.compute i) =
      { conf := Function.update s₁.conf i (((s₁.conf i).1.1, (s₁.conf i).2), (s₁.conf i).2),
        phase := Function.update s₁.phase i (.moving (Two.stopBy program dl (stopAdv τ) (fun j => (p j, hue j)) i)) } :=
    run_compute s₁ (stopAdv τ) (stopAdv τ') (fun j => (p j, hue j)) i hph
  refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [e2]
    show Function.update s₁.conf i _ j = _
    by_cases hj : j = i
    · subst hj; exact (Function.update_self ..).trans (by rw [hc1 j]; rfl)
    · exact (Function.update_of_ne hj _ _).trans (hc1 j)
  · rw [e2]; exact (Function.update_of_ne hj _ _).trans (hph' j hj)
  · rw [e2]
    exact (Function.update_self ..).trans (congrArg Phase.moving hq)

/-- The end of a move. -/
theorem At.arrive {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} {y : P} (hi : s.phase i = .moving y) (τ : ℝ) :
    At (go τ s (.arrive i)) (Function.update p i y) ∧ (go τ s (.arrive i)).phase i = .idle ∧
      ∀ j, j ≠ i → (go τ s (.arrive i)).phase j = s.phase j := by
  have e : go τ s (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2),
        phase := Function.update s.phase i .idle } := run_arrive s (stopAdv τ) i y hi
  refine ⟨fun j => ?_, by rw [e]; exact Function.update_self .., fun j hj => by rw [e]; exact Function.update_of_ne hj _ _⟩
  rw [e]
  show Function.update s.conf i _ j = _
  by_cases hj : j = i
  · subst hj; rw [Function.update_self (f := p)]
    exact (Function.update_self ..).trans (by rw [h j]; rfl)
  · rw [Function.update_of_ne (f := p) hj]; exact (Function.update_of_ne hj _ _).trans (h j)

/-- A moving robot goes on to the point `q` of its way. -/
theorem At.progress {s : TState} {p : Fin 6 → P} (h : At s p) {i : Fin 6} {y q : P} (hi : s.phase i = .moving y) (τ : ℝ)
    (hq : q ∈ segment ℝ (p i) y) : At (go τ s (.progress i q)) (Function.update p i q) ∧
      ∀ j, (go τ s (.progress i q)).phase j = s.phase j := by
  have hq' : (colouredPaths (axesAt dl) 6 2).on (s.conf i).1.1 y q := by rw [h i]; exact hq
  have e : go τ s (.progress i q) =
      { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } :=
    run_progress s (stopAdv τ) i y q hi hq'
  refine ⟨fun j => ?_, fun j => by rw [e]⟩
  rw [e]
  show Function.update s.conf i _ j = _
  by_cases hj : j = i
  · subst hj; rw [Function.update_self (f := p)]
    exact (Function.update_self ..).trans (by rw [h j]; rfl)
  · rw [Function.update_of_ne (f := p) hj]; exact (Function.update_of_ne hj _ _).trans (h j)

/-! ## The run -/

/-- The fraction of the way from `a` to `d` at which `y` is. -/
def part (a y d : ℝ) : ℝ := (y - a) / (d - a)

/-- The events. -/
def evs : ℕ → Ev 6 P
  | 0 => .look 2
  | 1 => .compute 2
  | 2 => .look 3
  | 3 => .compute 3
  | 4 => .progress 2 (pt (-(1 / 2) - -dep) (-(1 / 6)))
  | 5 => .progress 3 (pt (1 / 2 + -dep) (-slip))
  | 6 => .look 1
  | 7 => .compute 1
  | 8 => .arrive 2
  | 9 => .progress 1 (pt (-(3 / 2)) (-(3 / 2)))
  | 10 => .look 2
  | 11 => .compute 2
  | 12 => .progress 2 (pt (-(1 / 2) - -(1 / 6)) (-dep))
  | 13 => .look 0
  | 14 => .compute 0
  | 15 => .progress 3 (pt (1 / 2 + -dep) (-(1 / 6)))
  | 16 => .look 4
  | 17 => .compute 4
  | 18 => .arrive 3
  | 19 => .progress 4 (pt (3 / 2) (-(3 / 2)))
  | 20 => .look 3
  | 21 => .compute 3
  | 22 => .progress 3 (pt (1 / 2 + -(1 / 6)) (-dep))
  | 23 => .look 5
  | 24 => .compute 5
  | 25 => .progress 1 (pt (-(3 / 2)) low)
  | 26 => .progress 4 (pt (3 / 2) low)
  | 27 => .progress 5 (pt (5 / 2) low)
  | 28 => .arrive 0
  | 29 => .arrive 2
  | 30 => .progress 3 (pt (1 / 2 + 0) (-dep))
  | 31 => .look 2
  | 32 => .compute 2
  | 33 => .arrive 2
  | 34 => .look 0
  | 35 => .compute 0
  | 36 => .arrive 0
  | 37 => .look 2
  | 38 => .compute 2
  | 39 => .arrive 2
  | 40 => .look 0
  | 41 => .compute 0
  | 42 => .arrive 0
  | 43 => .arrive 3
  | 44 => .look 3
  | _ => .idle

/-- The stops. -/
def stops : ℕ → ℝ
  | 0 => part 0 (-dep) (-6)
  | 2 => part 0 (-dep) (-6)
  | 10 => part (-(1 / 2) - -dep) (-(1 / 2)) (-1)
  | 13 => part 0 (-dep) (-(5 / 2))
  | _ => 1

theorem stops_v {x a y d : ℝ} (h1 : y + dl ≤ a) (h2 : d < y) : Stops (part a y d) (pt x a) (pt x d) (pt x y) := by
  have hd : (0 : ℝ) < dl := by norm_num
  have h3 : a - d ≠ 0 := by linarith
  have e : part a y d = (a - y) / (a - d) := by unfold part; rw [← neg_div_neg_eq]; congr 1 <;> ring
  have e2 : (a - y) / (a - d) * (a - d) = a - y := div_mul_cancel₀ _ h3
  rw [e]
  refine .inr ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_, (eq_pt ?_ ?_).symm⟩
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, dist_self, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_of_pos (by linarith), e2]
    linarith
  · show (pt x a) 0 + (a - y) / (a - d) * ((pt x d) 0 - (pt x a) 0) = _
    rw [pt_zero, pt_zero]; ring
  · show (pt x a) 1 + (a - y) / (a - d) * ((pt x d) 1 - (pt x a) 1) = _
    rw [pt_one, pt_one]; linarith

theorem stops_h {x a y d : ℝ} (h1 : y + dl ≤ a) (h2 : d < y) : Stops (part a y d) (pt a x) (pt d x) (pt y x) := by
  have hd : (0 : ℝ) < dl := by norm_num
  have h3 : a - d ≠ 0 := by linarith
  have e : part a y d = (a - y) / (a - d) := by unfold part; rw [← neg_div_neg_eq]; congr 1 <;> ring
  have e2 : (a - y) / (a - d) * (a - d) = a - y := div_mul_cancel₀ _ h3
  rw [e]
  refine .inr ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_, (eq_pt ?_ ?_).symm⟩
  · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt_zero, pt_zero, pt_one, pt_one, dist_self, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq dist_nonneg, Real.dist_eq, abs_of_pos (by linarith), e2]
    linarith
  · show (pt a x) 0 + (a - y) / (a - d) * ((pt d x) 0 - (pt a x) 0) = _
    rw [pt_zero, pt_zero]; linarith
  · show (pt a x) 1 + (a - y) / (a - d) * ((pt d x) 1 - (pt a x) 1) = _
    rw [pt_one, pt_one]; ring

/-- A point between two points of one column or of one row. -/
theorem seg {a b x y a' b' β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hx : x = a + β * (a' - a)) (hy : y = b + β * (b' - b)) :
    pt x y ∈ segment ℝ (pt a b) (pt a' b') := by
  refine ⟨1 - β, β, by linarith, h0, by ring, eq_pt ?_ ?_⟩
  · show (1 - β) * (pt a b) 0 + β * (pt a' b') 0 = _
    rw [pt_zero, pt_zero, hx]; ring
  · show (1 - β) * (pt a b) 1 + β * (pt a' b') 1 = _
    rw [pt_one, pt_one, hy]; ring

theorem seg_v {x a y d : ℝ} (h1 : y ≤ a) (h2 : d ≤ y) (h3 : d < a) : pt x y ∈ segment ℝ (pt x a) (pt x d) := by
  have e2 : (a - y) / (a - d) * (a - d) = a - y := div_mul_cancel₀ _ (by linarith)
  exact seg (β := (a - y) / (a - d)) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    (by ring) (by linarith)

theorem seg_h {x a y d : ℝ} (h1 : a ≤ y) (h2 : y ≤ d) (h3 : a < d) : pt y x ∈ segment ℝ (pt a x) (pt d x) := by
  have e2 : (y - a) / (d - a) * (d - a) = y - a := div_mul_cancel₀ _ (by linarith)
  exact seg (β := (y - a) / (d - a)) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    (by linarith) (by ring)

theorem seg_h' {x a y d : ℝ} (h1 : y ≤ a) (h2 : d ≤ y) (h3 : d < a) : pt y x ∈ segment ℝ (pt a x) (pt d x) := by
  have e2 : (a - y) / (a - d) * (a - d) = a - y := div_mul_cancel₀ _ (by linarith)
  exact seg (β := (a - y) / (a - d)) (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    (by linarith) (by ring)

/-- The run, before it is made fair. -/
def run₀ : TRun := ⟨startConf (axesAt dl) team, evs, fun t => stopAdv (stops t)⟩

/-- Leader `2` is on its base column or inside. -/
def Fine (s : TState) : Prop := ∃ a b h, Rg a ∧ Dodge.Ok b ∧ At s (plc a b h)

/-- The phase of a robot without or with a pending target. -/
def ph : Option P → Phase (colouredSystem (axesAt dl) 6 2)
  | none => .idle
  | some y => .moving y

/-- **The state at time `t`**: places and pending targets; every earlier state was `Fine`. -/
structure Tk (t : ℕ) (a b : ℝ) (h : Fin 6 → ℝ) (g : Fin 6 → Option P) : Prop where
  ha : Rg a
  hb : Dodge.Ok b
  at_ : At (run₀.state t) (plc a b h)
  phase : ∀ j : Fin 6, (run₀.state t).phase j = ph (g j)
  old : ∀ u < t, Fine (run₀.state u)

theorem Tk.fine {t : ℕ} {a b : ℝ} {h : Fin 6 → ℝ} {g : Fin 6 → Option P} (H : Tk t a b h g) : ∀ u ≤ t, Fine (run₀.state u) := by
  intro u hu
  rcases hu.lt_or_eq with h' | rfl
  · exact H.old u h'
  · exact ⟨a, b, h, H.ha, H.hb, H.at_⟩

theorem Tk.look {t : ℕ} {a b : ℝ} {h : Fin 6 → ℝ} {g g' : Fin 6 → Option P} (H : Tk t a b h g) (i : Fin 6)
    (e1 : evs t = .look i) (e2 : evs (t + 1) = .compute i) (hi : g i = none) {D q : P}
    (hD : worldDest 1 (plc a b h i) (othersOf (fun j => (plc a b h j, hue j)) i) = D) (hq : Stops (stops t) (plc a b h i) D q)
    (hg : g' = Function.update g i (some q)) : Tk (t + 2) a b h g' := by
  subst hg
  have hp : (run₀.state t).phase i = .idle := by rw [H.phase, hi]; rfl
  obtain ⟨a1, -, a2, a3, a4⟩ := H.at_.look hp (stops t) (stops (t + 1)) (stop_at hD hq)
  have s1 : run₀.state (t + 1) = go (stops t) (run₀.state t) (.look i) := by rw [← e1]; rfl
  have s2 : run₀.state (t + 2) = go (stops (t + 1)) (go (stops t) (run₀.state t) (.look i)) (.compute i) := by
    rw [← s1, ← e2]; rfl
  refine ⟨H.ha, H.hb, by rw [s2]; exact a2, fun j => ?_, fun u hu => ?_⟩
  · rw [s2]
    by_cases hj : j = i
    · subst hj; rw [a4, Function.update_self]; rfl
    · rw [a3 j hj, Function.update_of_ne hj]; exact H.phase j
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h' | rfl
    · exact H.fine u (by omega)
    · exact ⟨a, b, h, H.ha, H.hb, by rw [s1]; exact a1⟩

theorem Tk.arrive {t : ℕ} {a b a' b' : ℝ} {h h' : Fin 6 → ℝ} {g g' : Fin 6 → Option P} (H : Tk t a b h g) (i : Fin 6) {q : P}
    (e1 : evs t = .arrive i) (hi : g i = some q) (ha' : Rg a') (hb' : Dodge.Ok b') (hq : plc a' b' h' i = q)
    (hp : ∀ j, j ≠ i → plc a' b' h' j = plc a b h j) (hg : g' = Function.update g i none) : Tk (t + 1) a' b' h' g' := by
  subst hg
  have hph : (run₀.state t).phase i = .moving q := by rw [H.phase, hi]; rfl
  obtain ⟨a1, a2, a3⟩ := H.at_.arrive hph (stops t)
  have s1 : run₀.state (t + 1) = go (stops t) (run₀.state t) (.arrive i) := by rw [← e1]; rfl
  refine ⟨ha', hb', ?_, fun j => ?_, fun u hu => H.fine u (by omega)⟩
  · rw [s1, update_ext (f := plc a' b' h') (g := plc a b h) hq hp]; exact a1
  · rw [s1]
    by_cases hj : j = i
    · subst hj; rw [a2, Function.update_self]; rfl
    · rw [a3 j hj, Function.update_of_ne hj]; exact H.phase j

theorem Tk.go {t : ℕ} {a b a' b' : ℝ} {h h' : Fin 6 → ℝ} {g : Fin 6 → Option P} (H : Tk t a b h g) (i : Fin 6) {q y : P}
    (e1 : evs t = .progress i q) (hi : g i = some y) (ha' : Rg a') (hb' : Dodge.Ok b') (hq : plc a' b' h' i = q)
    (hp : ∀ j, j ≠ i → plc a' b' h' j = plc a b h j) (hs : q ∈ segment ℝ (plc a b h i) y) : Tk (t + 1) a' b' h' g := by
  have hph : (run₀.state t).phase i = .moving y := by rw [H.phase, hi]; rfl
  obtain ⟨a1, a2⟩ := H.at_.progress hph (stops t) hs
  have s1 : run₀.state (t + 1) = SevenLowLooks.go (stops t) (run₀.state t) (.progress i q) := by rw [← e1]; rfl
  refine ⟨ha', hb', ?_, fun j => ?_, fun u hu => H.fine u (by omega)⟩
  · rw [s1, update_ext (f := plc a' b' h') (g := plc a b h) hq hp]; exact a1
  · rw [s1, a2]; exact H.phase j

/-- The old target of the followers `1`, `4` and `5`: the row of the wrong rank `2` under `Ξ = 0`. -/
abbrev old (x : ℝ) : Option P := some (pt x (-(5 / 2)))

/-! The states of the run, one after the other.  `Tk t a b h g`: at time `t` leader `2` is `-a` and leader `3` is `-b` inside,
the heights are `h`, the pending targets `g`. -/

theorem t0 : Tk 0 (-dep) (-dep) h₀ ![none, none, none, none, none, none] :=
  ⟨rgd, rgd.ok, fun _ => rfl, fun j => by fin_cases j <;> rfl, fun u hu => absurd hu (Nat.not_lt_zero u)⟩

theorem t2 : Tk 2 (-dep) (-dep) h₀ ![none, none, some (pt (-(1 / 2) - -dep) (-dep)), none, none, none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  refine t0.look 2 rfl rfl rfl dest_2a ?_ (by funext j; fin_cases j <;> rfl)
  have := stops_v (x := -(1 / 2) - -dep) (a := 0) (y := -dep) (d := -6) (by norm_num; linarith) (by linarith)
  rwa [show pt (-(1 / 2) + dep) (-6) = pt (-(1 / 2) - -dep) (-6) by rw [sub_neg_eq_add]]

theorem t4 : Tk 4 (-dep) (-dep) h₀ ![none, none, some (pt (-(1 / 2) - -dep) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  refine t2.look 3 rfl rfl rfl dest_3a ?_ (by funext j; fin_cases j <;> rfl)
  have := stops_v (x := 1 / 2 + -dep) (a := 0) (y := -dep) (d := -6) (by norm_num; linarith) (by linarith)
  rwa [show pt (1 / 2 - dep) (-6) = pt (1 / 2 + -dep) (-6) by rw [sub_eq_add_neg]]

theorem t5 : Tk 5 (-dep) (-dep) (hts 0 0 (-(1 / 6)) 0 0 0)
    ![none, none, some (pt (-(1 / 2) - -dep) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  exact t4.go 2 rfl rfl rgd rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := -(1 / 2) - -dep) (a := 0) (by norm_num) (by linarith) (by linarith))

theorem t6 : Tk 6 (-dep) (-dep) h₁
    ![none, none, some (pt (-(1 / 2) - -dep) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t5.go 3 rfl rfl rgd rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := 1 / 2 + -dep) (a := 0) (by linarith) (by linarith) (by linarith))

theorem t8 : Tk 8 (-dep) (-dep) h₁ ![none, old (-(3 / 2)), some (pt (-(1 / 2) - -dep) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] :=
  t6.look 1 rfl rfl rfl dest_1 (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t9 : Tk 9 (-dep) (-dep) (hts 0 0 (-dep) (-slip) 0 0)
    ![none, old (-(3 / 2)), none, some (pt (1 / 2 + -dep) (-dep)), none, none] :=
  t8.arrive 2 rfl rfl rgd rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (by funext j; fin_cases j <;> rfl)

theorem t10 : Tk 10 (-dep) (-dep) (hts 0 (-(3 / 2)) (-dep) (-slip) 0 0)
    ![none, old (-(3 / 2)), none, some (pt (1 / 2 + -dep) (-dep)), none, none] :=
  t9.go 1 rfl rfl rgd rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := -(3 / 2)) (a := 0) (by norm_num) (by norm_num) (by norm_num))

theorem t12 : Tk 12 (-dep) (-dep) (hts 0 (-(3 / 2)) (-dep) (-slip) 0 0)
    ![none, old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  refine t10.look 2 rfl rfl rfl (dest_2b rfl) ?_ (by funext j; fin_cases j <;> rfl)
  exact stops_h (x := -dep) (a := -(1 / 2) - -dep) (y := -(1 / 2)) (d := -1) (by norm_num; linarith) (by norm_num)

theorem t13 : Tk 13 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-slip) 0 0)
    ![none, old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t12.go 2 rfl rfl rg6 rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_h' (x := -dep) (a := -(1 / 2) - -dep) (by linarith) (by norm_num) (by linarith))

theorem t15 : Tk 15 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-slip) 0 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  refine t13.look 0 rfl rfl rfl (dest_0b rfl) ?_ (by funext j; fin_cases j <;> rfl)
  exact stops_v (x := -(5 / 2)) (a := 0) (y := -dep) (d := -(5 / 2)) (by norm_num; linarith) (by linarith)

theorem t16 : Tk 16 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-(1 / 6)) 0 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt (1 / 2 + -dep) (-dep)), none, none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t15.go 3 rfl rfl rg6 rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := 1 / 2 + -dep) (a := -slip) (by linarith) (by linarith) (by linarith))

theorem t18 : Tk 18 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-(1 / 6)) 0 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt (1 / 2 + -dep) (-dep)), old (3 / 2), none] :=
  t16.look 4 rfl rfl rfl (dest_4 rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t19 : Tk 19 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-dep) 0 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), none, old (3 / 2), none] :=
  t18.arrive 3 rfl rfl rg6 rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (by funext j; fin_cases j <;> rfl)

theorem t20 : Tk 20 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-dep) (-(3 / 2)) 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), none, old (3 / 2), none] :=
  t19.go 4 rfl rfl rg6 rgd.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := 3 / 2) (a := 0) (by norm_num) (by norm_num) (by norm_num))

theorem t22 : Tk 22 (-(1 / 6)) (-dep) (hts 0 (-(3 / 2)) (-dep) (-dep) (-(3 / 2)) 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), none] :=
  t20.look 3 rfl rfl rfl (dest_3b rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t23 : Tk 23 (-(1 / 6)) (-(1 / 6)) (hts 0 (-(3 / 2)) (-dep) (-dep) (-(3 / 2)) 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), none] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t22.go 3 rfl rfl rg6 rg6.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_h (x := -dep) (a := 1 / 2 + -dep) (by linarith) (by norm_num) (by linarith))

theorem t25 : Tk 25 (-(1 / 6)) (-(1 / 6)) (hts 0 (-(3 / 2)) (-dep) (-dep) (-(3 / 2)) 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t23.look 5 rfl rfl rfl (dest_5 rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t26 : Tk 26 (-(1 / 6)) (-(1 / 6)) (hts 0 low (-dep) (-dep) (-(3 / 2)) 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t25.go 1 rfl rfl rg6 rg6.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := -(3 / 2)) (a := -(3 / 2)) (by unfold low; linarith) (by unfold low; linarith) (by norm_num))

theorem t27 : Tk 27 (-(1 / 6)) (-(1 / 6)) (hts 0 low (-dep) (-dep) low 0)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t26.go 4 rfl rfl rg6 rg6.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := 3 / 2) (a := -(3 / 2)) (by unfold low; linarith) (by unfold low; linarith) (by norm_num))

theorem t28 : Tk 28 (-(1 / 6)) (-(1 / 6)) (hts 0 low (-dep) (-dep) low low)
    ![some (pt (-(5 / 2)) (-dep)), old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] := by
  have p1 := dep_gt
  have p2 := dep_lt
  have p3 := slip_pos
  have p4 := slip_lt
  exact t27.go 5 rfl rfl rg6 rg6.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_v (x := 5 / 2) (a := 0) (by unfold low; linarith) (by unfold low; linarith) (by norm_num))

theorem t29 : Tk 29 (-(1 / 6)) (-(1 / 6)) (hts (-dep) low (-dep) (-dep) low low)
    ![none, old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t28.arrive 0 rfl rfl rg6 rg6.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (by funext j; fin_cases j <;> rfl)

theorem t30 : Tk 30 0 (-(1 / 6)) (hts (-dep) low (-dep) (-dep) low low)
    ![none, old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t29.arrive 2 rfl rfl rg0 rg6.ok (by show pt (-(1 / 2) - 0) (-dep) = _; rw [sub_zero])
    (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)

theorem t31 : Tk 31 0 0 (hts (-dep) low (-dep) (-dep) low low)
    ![none, old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t30.go 3 rfl rfl rg0 rg0.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_h (x := -dep) (a := 1 / 2 + -(1 / 6)) (by norm_num) (by norm_num) (by norm_num))

theorem t33 : Tk 33 0 0 (hts (-dep) low (-dep) (-dep) low low)
    ![none, old (-(3 / 2)), some (pt (-(1 / 2) + 1 / 6) (-dep - dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t31.look 2 rfl rfl rfl (dest_2c rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t34 : Tk 34 (-(1 / 6)) 0 (hts (-dep) low (-dep - dep) (-dep) low low)
    ![none, old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t33.arrive 2 rfl rfl rg6 rg0.ok (by show pt (-(1 / 2) - -(1 / 6)) (-dep - dep) = _; rw [sub_neg_eq_add])
    (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)

theorem t36 : Tk 36 (-(1 / 6)) 0 (hts (-dep) low (-dep - dep) (-dep) low low)
    ![some (pt (-(5 / 2)) (-dep - 5 / 2)), old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t34.look 0 rfl rfl rfl (dest_0c rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t37 : Tk 37 (-(1 / 6)) 0 (hts (-dep - 5 / 2) low (-dep - dep) (-dep) low low)
    ![none, old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t36.arrive 0 rfl rfl rg6 rg0.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (by funext j; fin_cases j <;> rfl)

theorem t39 : Tk 39 (-(1 / 6)) 0 (hts (-dep - 5 / 2) low (-dep - dep) (-dep) low low)
    ![none, old (-(3 / 2)), some (pt (-(1 / 2)) (-dep)), some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t37.look 2 rfl rfl rfl (dest_2d rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

/-- **The state at time `40`.** -/
theorem track : Tk 40 0 0 (hts (-dep - 5 / 2) low (-dep) (-dep) low low)
    ![none, old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t39.arrive 2 rfl rfl rg0 rg0.ok (by show pt (-(1 / 2) - 0) (-dep) = _; rw [sub_zero])
  (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)

/-- The heights before the last signal. -/
abbrev hEnd : Fin 6 → ℝ := hts (-dep - 5 / 2) low (-dep) (-dep) low low

/-- The heights after it. -/
abbrev hLast : Fin 6 → ℝ := hts (-dep - 11 / 4) low (-dep) (-dep) low low

theorem ok_half : Dodge.Ok (1 / 2) := ⟨by norm_num, le_rfl⟩

/-- **Leader `3`, now `1/2` outside**, goes straight down to `2 κ + 2` below the lowest follower. -/
theorem dest_3c : worldDest 1 (plc 0 (1 / 2) hLast 3) (othersOf (fun j => (plc 0 (1 / 2) hLast j, hue j)) 3) =
    pt 1 (-dep - 35 / 4) := by
  refine dest_of rg0.ok ok_half _ 3 (z := (foldX 0 (1 / 2) 3, -(11 / 4) - 6)) (fun Q hQ => ?_)
    (by show 1 / 2 + 1 / 2 + (_ - _) = (1 : ℝ); ring) (by show (-(11 / 4) - 6 : ℝ) + -dep = _; ring)
  have w3 : Wide (foldX 0 (1 / 2) 3) (5 / 2) := Dodge.wide_r ok_half
  have o3 : offs (5 / 2) (foldX 0 (1 / 2) 3) = 1 / 2 := by rw [offs_r, fx3]; ring
  have neat : tidy 6 Q = Q := by
    refine tidy_eq fun q hq b hb hw => ?_
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    by_cases hf : IsFoll j
    · exact absurd hw (inner_j (s := 0) (s' := 1 / 2) hf b hb)
    · obtain rfl : j = 2 := (Dodge.lead_cases hf).resolve_right hj
      have n2 := near_2 (s' := 1 / 2) rg0
      obtain rfl := wide_unique (by norm_num) hb base_l hw (wide_of_near n2)
      exact n2
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun hi => hi _ base_r w3, _, base_r, w3, .inr ⟨?_, -(11 / 4), ?_, .inr ⟨?_, .inr ⟨?_, .inr ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rintro ⟨H, -, h2, -⟩
    have := (h2 _ (hQ.spot 3) _ base_r w3).1.2
    change offs _ (foldX 0 (1 / 2) 3) ≤ _ at this
    rw [o3] at this; norm_num at this
  · rintro ⟨H, h1, -⟩
    have := (h1 _ (hQ.spot 3) _ base_r w3).1
    change offs _ (foldX 0 (1 / 2) 3) = _ at this
    rw [o3] at this; norm_num at this
  · rintro ⟨c, -, hS⟩
    have := (hS.1 _ base_r _ (Finset.mem_insert_self _ _) w3).1
    change |foldX 0 (1 / 2) 3 - 5 / 2| < 1 / 3 at this
    rw [fx3] at this; norm_num [abs_of_pos] at this
  · rw [neat]
    refine ⟨⟨_, hQ.mem (j := 0) (by decide), (inner_j (s := 0) (s' := 1 / 2) f0).foll, by show -dep - 11 / 4 - -dep = _; ring⟩,
      fun q hq hf => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    have hj' : IsFoll j := ⟨fun e => hf _ base_l (by rw [e]; exact near_2 (s' := 1 / 2) rg0), hj⟩
    show _ ≤ hLast j - -dep
    refine all_foll (p := fun j => -(11 / 4) ≤ hLast j - -dep) ?_ ?_ ?_ ?_ j hj'
    · show -(11 / 4) ≤ -dep - 11 / 4 - -dep; linarith
    all_goals show -(11 / 4) ≤ -dep - 3 / 2 - -dep; linarith
  · rw [o3]; norm_num
  · rw [card_pal]; norm_num
  · rintro ⟨h, -⟩
    rw [o3] at h; norm_num at h
  · rw [card_pal]; push_cast; norm_num

theorem t42 : Tk 42 0 0 hEnd
    ![some (pt (-(5 / 2)) (-dep - 11 / 4)), old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  track.look 0 rfl rfl rfl (dest_0d rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl)

theorem t43 : Tk 43 0 0 hLast ![none, old (-(3 / 2)), none, some (pt 1 (-dep)), old (3 / 2), old (5 / 2)] :=
  t42.arrive 0 rfl rfl rg0 rg0.ok rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (by funext j; fin_cases j <;> rfl)

theorem t44 : Tk 44 0 (1 / 2) hLast ![none, old (-(3 / 2)), none, none, old (3 / 2), old (5 / 2)] :=
  t43.arrive 3 rfl rfl rg0 ok_half (by show pt (1 / 2 + 1 / 2) (-dep) = _; norm_num)
    (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)

/-- **One admitted run from an idle start that is a frame.**  Up to time `40` leader `2` is on its base column or inside;
then follower `0` gets a target at `-√3/6 - 11/4`, and at time `45` leader `3` gets one at `-√3/6 - 35/4`. -/
theorem bad_run : ∃ r : TRun, EAdmitted (axesAt dl) tw.1 r ∧
    (∀ u ≤ 40, ∃ a b h, Rg a ∧ Dodge.Ok b ∧ r.posAt u = plc a b h) ∧
    (r.posAt 40 = plc 0 0 hEnd ∧ aimAt r 40 (0 : Fin 6) = plc 0 0 hEnd 0 ∧ aimAt r 40 (1 : Fin 6) = pt (-(3 / 2)) (-(5 / 2)) ∧
      aimAt r 41 (0 : Fin 6) = pt (-(5 / 2)) (-dep - 11 / 4)) ∧
    r.posAt 44 = plc 0 (1 / 2) hLast ∧ aimAt r 45 (3 : Fin 6) = pt 1 (-dep - 35 / 4) := by
  have H := track
  have H' := t44
  have hs := glue_state run₀ 45 tailEv (fun _ => stopAdv 1)
  have hadm : EAdmitted (axesAt dl) tw.1 (glue run₀ 45 tailEv (fun _ => stopAdv 1)) := ⟨rfl, glue_fair run₀ 45 _,
    glue_adv run₀ 45 _ _ _ (fun _ => stopAdv_ok dl _) fun _ => stopAdv_ok dl 1⟩
  obtain ⟨r, hr⟩ : ∃ r : TRun, r = glue run₀ 45 tailEv (fun _ => stopAdv 1) := ⟨_, rfl⟩
  rw [← hr] at hs hadm
  refine ⟨r, hadm, ?_⟩
  have pos : ∀ t ≤ 45, ∀ p, At (run₀.state t) p → r.posAt t = p := fun t ht p hA => by
    funext i
    exact (congrArg (fun s : TState => (s.conf i).1.1) (hs t ht)).trans (congrArg (fun c => c.1.1) (hA i))
  have aim : ∀ t ≤ 45, ∀ i : Fin 6, aimAt r t i = Two.aimBy program (run₀.state t) i := fun t ht i =>
    congrArg (fun s : TState => Two.aimBy program s i) (hs t ht)
  have i0 : (run₀.state 40).phase (0 : Fin 6) = .idle := H.phase 0
  have i1 : (run₀.state 40).phase (1 : Fin 6) = .moving (pt (-(3 / 2)) (-(5 / 2))) := H.phase 1
  have i3 : (run₀.state 44).phase (3 : Fin 6) = .idle := H'.phase 3
  have L := H.at_.look i0 1 1 (stop_at (τ := 1) (dest_0d rfl) (.inl ⟨rfl, rfl⟩))
  have L' := H'.at_.look i3 1 1 (stop_at (τ := 1) dest_3c (.inl ⟨rfl, rfl⟩))
  refine ⟨fun u hu => ?_, ⟨pos 40 (by norm_num) _ H.at_, ?_, ?_, ?_⟩, pos 44 (by norm_num) _ H'.at_, ?_⟩
  · obtain ⟨a, b, h, ha, hb, hA⟩ := H.fine u hu
    exact ⟨a, b, h, ha, hb, pos u (by omega) _ hA⟩
  · rw [aim 40 (by norm_num)]
    unfold Two.aimBy; rw [i0]
    exact congrArg (fun c => c.1.1) (H.at_ 0)
  · rw [aim 40 (by norm_num)]
    unfold Two.aimBy; rw [i1]
  · exact (aim 41 (by norm_num) 0).trans L.2.1
  · exact (aim 45 le_rfl 3).trans L'.2.1

/-! ## The refutation -/

theorem start_frame : IsFrame tw.1.n 1 0 (Finset.univ.image tw.1.start) := frame_at rgd.ok rgd.ok _

theorem start_height (i : Fin tw.1.n) : tw.1.start i 1 = 0 := by
  have key : ∀ i : Fin 6, h₀ i = 0 := fun i => by fin_cases i <;> rfl
  exact (pt_one _ _).trans (key i)

theorem team_colours : ∃ i j, tw.1.col i ≠ tw.1.col j := by show ∃ i j, hue i ≠ hue j; decide

theorem team_card : ((palette tw.1.col).card : ℝ) = 2 := by
  show ((palette hue).card : ℝ) = 2; rw [card_pal]; norm_num

/-- If a state is not clean, no earlier state was. -/
theorem never_clean {r : TRun} (hr : EAdmitted (axesAt dl) tw.1 r) {N s : ℕ} (h : ¬ Clean 1 0 (r.posAt N) (aimAt r N) tw.1.col)
    (hs : s ≤ N) : ¬ Clean 1 0 (r.posAt s) (aimAt r s) tw.1.col := by
  intro hC
  have key : ∀ k, Clean 1 0 (r.posAt (s + k)) (aimAt r (s + k)) tw.1.col := fun k => by
    induction k with
    | zero => exact hC
    | succ k ih => exact clean_keeps dl (by norm_num) tw r hr (by show 5 ≤ 6; norm_num) team_colours 1 0 (s + k) ih
  have := key (N - s)
  rw [show s + (N - s) = N by omega] at this
  exact h this

/-- **The state at time `40` is not clean**: the old target of follower `1` is on no row that its place allows. -/
theorem not_clean {g : Fin 6 → P} (hg : g 1 = pt (-(3 / 2)) (-(5 / 2))) : ¬ Clean 1 0 (plc 0 0 hEnd) g hue := by
  rintro ⟨⟨-, -, Ξ, hC⟩, -⟩
  rw [shape_plc rg0.ok rg0.ok] at hC
  have hy : shape 6 1 0 g 1 = (foldX 0 0 1, -(5 / 2)) := by
    refine Eq.trans ?_ (shape_at rg0.ok rg0.ok (fun _ => -(5 / 2)) 1)
    show spot 6 1 0 0 (g 1) = _
    rw [hg]; rfl
  have hf : Foll 6 (fld 0 0 hEnd 1).1 := (inner_j (s := 0) (s' := 0) f1).foll
  have p1 := dep_gt
  have p2 := dep_lt
  rcases hC with hC | hC
  · obtain ⟨-, ⟨e, -⟩ | ⟨-, -, -, b, l, ⟨hb, hw⟩, ho, e, -⟩⟩ := hC.foll 1 hf
    · rw [hy] at e
      have e : (-(5 / 2) : ℝ) = -dep - 3 / 2 := congrArg Prod.snd e
      linarith
    · have hb2 : b = -(5 / 2) := by
        rcases (base_six _).1 hb with rfl | rfl
        · rcases own_r (s := 0) (s' := 0) f1 ho with h | h <;> exact absurd h (by decide)
        · rfl
      subst hb2
      rcases lead_j rg0 rg0 hb hw with ⟨rfl, -⟩ | ⟨-, h⟩
      swap
      · norm_num at h
      have e' := e.trans (sig_l (s := 0) (s' := 0) (.inr rfl) Ξ (rk (palette hue) (hue 1)))
      rw [rk_pal, show rho (hue 1) = 1 from rfl, an_11] at e'
      have e1 : -(5 / 2) - (0 : ℝ) = -(5 / 2) + Real.cos (Real.pi / 12) / 3 := congrArg Prod.fst e'
      linarith [c12_pos]
  · obtain ⟨-, a, b⟩ := hC.foll 1 hf
    have a := (abs_le.1 a).2
    have b := (abs_le.1 b).1
    unfold gap at a b
    rw [hy] at b
    change -dep - 3 / 2 - rowOf hue Ξ 1 ≤ _ at a
    change _ ≤ -(5 / 2) - rowOf hue Ξ 1 at b
    linarith

/-- **`LowLooks` is false.** -/
theorem not_lowLooks : ¬ SevenFirstTargets.LowLooks := by
  intro H
  obtain ⟨r, hr, hF, ⟨hp, ha, ha1, hz⟩, -⟩ := bad_run
  have p1 := dep_gt
  have p2 := dep_lt
  have ex : SevenSpan.plc r 1 0 40 = fld 0 0 hEnd := by
    show shape 6 1 0 (r.posAt 40) = _
    rw [hp]; exact shape_plc rg0.ok rg0.ok _
  have nc : ¬ Clean 1 0 (r.posAt 40) (aimAt r 40) tw.1.col := by rw [hp]; exact not_clean ha1
  have early : SevenFirstTargets.Early r 1 0 40 := by
    refine fun s hs => ⟨never_clean hr nc hs, ?_⟩
    rintro ⟨h, hW, -⟩
    obtain ⟨a, b, h', ha', hb', e⟩ := hF s hs
    have e2 : SevenSpan.plc r 1 0 s = fld a b h' := by
      show shape 6 1 0 (r.posAt s) = _
      rw [e]; exact shape_plc ha'.ok hb' _
    rw [e2] at hW
    have := (hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ (2 : Fin 6))) _ base_l (wide_of_near (near_2 (s' := b) ha'))).1
    change offs _ (foldX a b 2) = _ at this
    rw [fx2, offs_l] at this
    linarith [ha'.2]
  have K := H dl (by norm_num) tw (by show 5 ≤ 6; norm_num) team_colours r hr 1 0 start_frame 0 (fun i => (start_height i).ge) 40
    early (0 : Fin 6) ?_ ?_ ?_
  · have hz' : aimAt r (40 + 1) (0 : Fin 6) 1 = -dep - 11 / 4 := by
      show aimAt r 41 (0 : Fin 6) 1 = _
      rw [hz]; exact pt_one _ _
    rw [team_card] at K
    have K := K.trans_eq hz'
    linarith
  · rw [ex]; exact inner_j (s := 0) (s' := 0) f0
  · intro e
    have e := congrArg (fun p : P => p 1) (hz.symm.trans (e.trans ha))
    have e : -dep - 11 / 4 = -dep - 5 / 2 := (pt_one _ _).symm.trans (e.trans (pt_one _ _))
    linarith
  · have ht : ∀ f : Fin 6, r.posAt 40 f 1 = hEnd f := fun f => by rw [hp]; exact pt_one _ _
    refine ⟨fun f hf => ?_, .inr ⟨fun b l hl => ?_, ?_⟩⟩
    · rw [ex] at hf
      have hf' : Inner 6 (foldX 0 0 f) := hf
      refine (ht f).trans_lt ?_
      refine all_foll (p := fun f => hEnd f < 0 - 3 / 10 * 1) ?_ ?_ ?_ ?_ f (foll_j rg0 rg0 hf'.foll)
      · show -dep - 5 / 2 < (_ : ℝ); linarith
      · show -dep - 3 / 2 < (_ : ℝ); linarith
      · show -dep - 3 / 2 < (_ : ℝ); linarith
      · show -dep - 3 / 2 < (_ : ℝ); linarith
    · rw [ex] at hl ⊢
      rcases lead_j rg0 rg0 hl.1 hl.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · show -(5 / 2) - (0 : ℝ) = _; ring
      · show 5 / 2 + (0 : ℝ) = _; ring
    · rw [team_card]
      refine (ht 0).trans_lt ?_
      show -dep - 5 / 2 < (_ : ℝ); linarith

/-- **`FirstTargets` is false too**: it is equivalent to `LowLooks` and `HighLooks`. -/
theorem not_firstTargets : ¬ SevenSpan.FirstTargets := fun h => not_lowLooks (SevenFirstTargets.firstTargets_iff.1 h).1

/-- **`Span` is false**: leader `3` gets a target `35/4 + √3/6 > 9 = 3 κ + 3` below the start before any state is clean. -/
theorem not_span : ¬ Span := by
  intro H
  obtain ⟨r, hr, -, -, hp, hz⟩ := bad_run
  have nc : ¬ Clean 1 0 (r.posAt 44) (aimAt r 44) tw.1.col := by
    rw [hp]
    rintro ⟨⟨-, hN, -⟩, -⟩
    have w3 : Wide (foldX 0 (1 / 2) 3) (5 / 2) := Dodge.wide_r ok_half
    have e : shape tw.1.n 1 0 (plc 0 (1 / 2) hLast) = fld 0 (1 / 2) hLast := shape_plc rg0.ok ok_half _
    rw [e] at hN
    have := hN (5 / 2) (3 : Fin 6) ⟨base_r, w3⟩
    change |foldX 0 (1 / 2) 3 - 5 / 2| < 1 / 3 at this
    rw [fx3] at this; norm_num [abs_of_pos] at this
  have K := (H dl (by norm_num) tw (by show 5 ≤ 6; norm_num) team_colours r hr 1 0 start_frame 0 0
    (fun i => ⟨(start_height i).ge, (start_height i).le⟩) 45 (fun s hs => never_clean hr nc (by omega)) (3 : Fin 6)).1
  have hz' : aimAt r 45 (3 : Fin 6) 1 = -dep - 35 / 4 := by rw [hz]; exact pt_one _ _
  rw [team_card] at K
  have K := K.trans_eq hz'
  linarith [dep_gt]

end SevenLowLooks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
