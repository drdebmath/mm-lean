module

public import MobilityMatters.Survey.Separation.Async.SevenRowInside

@[expose] public section

/-!
# Seventh revision for `separation/async`: `CrossEnds` of `SevenRowEven` is false as stated

Hub task 7194.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, S5 for even `n`, every old way meets `2/5` and one does not end there (task 7183) | `SevenRowCross.not_crossEnds : ¬ SevenRowEven.CrossEnds` | REFUTED: the negation is PROVED, no hypothesis |
| one admitted (so fair) run through a start of `CrossEnds` that is never over near that row | `SevenRowCross.cross_far`, by `cross_run`, `late_state` | PROVED, `n = 6`, two colours, `δ = 1/100` |
| ours, on p. 187 (rule C): the start is no frame, and its leaders go to their equidistant places | `SevenRowCross.not_frame`, `dest_row`, `dest_c2`, `dest_c3` | PROVED for this start |
| ours, rule W in a transient complete break; rule H in a transient homecoming | `SevenRowCross.eye_wait`, `eye_home` | PROVED for these places |
| ours, on p. 188: all robots level and both leaders at home, a leader begins to signal its near follower | `SevenRowCross.eye_first` | PROVED for this team |
| `InsideEnds` of `SevenRowEven`, `RowOver` | | already refuted in `Async/SevenRowInside.lean` (task 7193); not used |
| `CalledEnds`, `RowOverFor Odd` | | not used, not decided here |
| `PhiDrops`, `FewReturns`, `Span` (all false), `StartLength`, `StartEnds` | | not used here |

## The run

Folded units, spacing `1`, `κ = 2`; the statement allows heights down to `3 κ + 3 = 9` below the row.  The row has the height
`1/10`.  `dep = √3/6 = 0.289`, `slip = dep · tan 15° = 0.077`, `far = 2/5 - 4 slip = 0.091`.  Team and colours are those of
`SevenLowLooks.bad_run` (task 7190).  The times are those of the events.

1. (`0`-`5`)  The run starts with both leaders `3/5` outside their bases, so the places are no frame.  Rule C sends both to
   their bases; both moves will be stopped at `far`.  At time `6` both are at `2/5`.  **This is the start of `CrossEnds`**: a
   level row, both leaders with place and target outside, both ways meet `2/5`, neither ends there.
2. (`6`-`17`)  The places are a complete break.  Rule W gives all four followers the target `0`, which is `1/10` below the row.
   They stop for a while at the height `slip`.
3. (`18`-`25`)  The leaders end their old moves at `far`, still on `1/10 = slip + far / 4`.  **The places are a homecoming** to the
   height `slip`, and rule H calls both leaders home.  It is transient: the followers have old targets.
4. (`26`-`31`)  All robots are level at `slip`, both leaders on their bases.  This is sound, so each leader goes to the signal
   point of its near follower, at `15°`, and is stopped `dep` inside its base.  This place has the height `0`.
5. (`32`-`35`)  The followers end their moves of rule W at `0`.  Now all robots rest on the height `0`, both leaders `dep`
   inside: **this state is the start of `SevenLowLooks.bad_run`** (`late_state`).
6. (`36`-`79`)  The 44 events of that run.  At time `80` a fall begins (`SevenRowInside.Fall`): whenever the start is over
   after it, some robot is at `-dep - 35/4 = -9.039` or lower, so `9.139` below the row.
7. Before time `80` no state is over.  None is clean, since clean states stay clean and that at time `80` is not.  None is a
   homecoming without old targets, since that would last until time `80`, where two followers have different heights.  None is
   settled, since leader `2` has its place or its target not at `2/5`.

## Why the idea of the proof fails

A leader outside its base makes all views unsound, so while one stays outside no follower is called.  But the transient
homecoming takes **both** leaders in at one time.  After it the views are sound while the followers still have the old targets
of rule W; the leaders get inside their bases by an honest service, and the end of the old moves spoils the places.  So a start
of `CrossEnds` can lead to a start of `InsideEnds` that is `1/10` lower.

## What falls and what does not

* `SevenRowEven.rowOver_even_of` has two false hypotheses now, `InsideEnds` and `CrossEnds`.
* **Only the distance `3 κ + 3` is refuted, by `0.139`.**  In this run the start does end.  `CrossEnds` with a larger distance is
  **open**, and so is its time.  It needs the same bound as `InsideEnds` and `Span`: how often the followers can be called for a
  lower `Ξ` before the start is over.  This was not examined.
* The program itself is not refuted.  `SevenRowEven.rowOver_even_out`, `rowOver_even_wait`, `rowOver_even_home` and
  `rowOver_even_idle` stay proved.
* Odd `n` was not examined: the run uses two leaders.

## Search

None was run for this task: the run was found by hand, and every step is proved here in exact arithmetic.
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

namespace SevenRowCross

open SevenLowLooks
open Settle (Cells same_lead same_inner lead_one lead_ex)
open SevenOver (HomeX WaitX offs_abs)
open SevenRowInside (Fall aims44 fall44 fall_far homing_lasts)
open Dodge (spotX foldX base_six cellOf inner_of spotX_mono cell_pos frame_at shape_at not_odd_six half_six IsFoll Ok)

/-! ## The numbers -/

/-- The place outside the base at which both old moves of rule C end: `2/5 - 4 · slip = 0.0906`. -/
def far : ℝ := 2 / 5 - 4 * slip

theorem slip_small : slip < 1 / 10 := by
  have h : Real.sin (Real.pi / 6 - Real.pi / 12) = Real.sin (Real.pi / 12) := by congr 1; ring
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  have s0 := s12_pos
  have c0 := c12_pos
  have r3 : (17 / 10 : ℝ) < √3 := by nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have p1 := mul_pos (sub_pos.2 r3) s0
  have h1 : Real.sin (Real.pi / 12) / Real.cos (Real.pi / 12) < 1 / 3 := by
    rw [div_lt_iff₀ c0]; linarith
  have h2 : 0 < Real.sin (Real.pi / 12) / Real.cos (Real.pi / 12) := div_pos s0 c0
  unfold slip
  nlinarith [dep_lt, dep_pos]

theorem far_pos : 0 < far := by unfold far; linarith [slip_small]
theorem far_lt : far < 2 / 5 := by unfold far; linarith [slip_pos]
theorem ok_far : Ok far := ⟨by linarith [far_pos], by linarith [far_lt]⟩
theorem ok_two : Ok (2 / 5) := ⟨by norm_num, by norm_num⟩

/-! ## Rule C: a level row that is no frame -/

/-- The abscissae of the start: both leaders are `3/5` outside. -/
abbrev wideX : Fin 6 → ℝ := spotX (3 / 5) (3 / 5)

/-- All robots on the height `1/10`. -/
def top : Fin 6 → ℝ := fun _ => 1 / 10

theorem wideX_mono : StrictMono wideX := by
  apply strictMono6 <;> norm_num [wideX, spotX, Matrix.cons_val]

/-- The folded abscissa in the six cases. -/
theorem fold_vals (v : ℝ) : (v = 0 ∧ fold 6 v = 0) ∨ (0 < v ∧ v ≤ 1 ∧ fold 6 v = v + 2) ∨ (-1 ≤ v ∧ v < 0 ∧ fold 6 v = v - 2) ∨
    (1 < v ∧ v < 3 ∧ fold 6 v = 3 - v) ∨ (-3 < v ∧ v < -1 ∧ fold 6 v = -3 - v) ∨ (3 ≤ v ∧ fold 6 v = v + 1) ∨
    (v ≤ -3 ∧ fold 6 v = v - 1) := by
  have last : 3 ≤ |v| → fold 6 v = v + Real.sign v := fun h => by
    unfold fold
    rw [ite_eq_right not_odd_six, ite_eq_right (by linarith), ite_eq_right (by push_cast; linarith)]
  rcases lt_trichotomy v 0 with h | rfl | h
  · have a := abs_of_neg h
    have s := Real.sign_of_neg h
    rcases le_or_gt (-1) v with h1 | h1
    · refine .inr (.inr (.inl ⟨h1, h, ?_⟩))
      rw [Dodge.fold_near (by rw [a]; linarith), s]; ring
    · rcases lt_or_ge (-3) v with h3 | h3
      · refine .inr (.inr (.inr (.inr (.inl ⟨h3, h1, ?_⟩))))
        rw [Dodge.fold_mid (by rw [a]; linarith) (by rw [a]; linarith), s]; ring
      · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨h3, ?_⟩)))))
        rw [last (by rw [a]; linarith), s]; ring
  · refine .inl ⟨rfl, ?_⟩
    rw [Dodge.fold_near (by norm_num), Real.sign_zero]; ring
  · have a := abs_of_pos h
    have s := Real.sign_of_pos h
    rcases le_or_gt v 1 with h1 | h1
    · refine .inr (.inl ⟨h, h1, ?_⟩)
      rw [Dodge.fold_near (by rw [a]; linarith), s]; ring
    · rcases lt_or_ge v 3 with h3 | h3
      · refine .inr (.inr (.inr (.inl ⟨h1, h3, ?_⟩)))
        rw [Dodge.fold_mid (by rw [a]; linarith) (by rw [a]; linarith), s]; ring
      · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨h3, ?_⟩)))))
        rw [last (by rw [a]; linarith), s]

/-- A robot on a follower column of a frame of six robots. -/
theorem fcol_foll {i : ℕ} {v u : ℝ} (h : FCol 6 i v) (hu : (i : ℝ) - 5 / 2 = u) (h1 : u ≠ 5 / 2) (h2 : u ≠ -(5 / 2)) : v = u := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · rw [half_six, hu] at h
    rcases (base_six _).1 h with e | e
    · exact absurd e h1
    · exact absurd e h2
  · rw [h, half_six, hu]

/-- The true abscissa of a robot on column `i` of a frame of six robots. -/
theorem fcol_true {i : ℕ} {v : ℝ} (h : FCol 6 i (fold 6 v)) :
    (i = 0 → |v| ≤ 1 ∧ v < 0) ∧ (i = 1 → v = -(3 / 2)) ∧ (i = 2 → v = -(5 / 2)) ∧ (i = 3 → v = 5 / 2) ∧
      (i = 4 → v = 3 / 2) ∧ (i = 5 → |v| ≤ 1 ∧ 0 < v) := by
  have a := abs_le.1 h.abs
  rw [half_six] at a
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · push_cast at a
    rw [abs_le]
    rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> rw [e] at a <;>
      first | (exfalso; linarith [a.1, a.2]) | exact ⟨⟨by linarith, by linarith⟩, h2⟩
  · have e' := fcol_foll h (u := -(3 / 2)) (by norm_num) (by norm_num) (by norm_num)
    rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> linarith
  · have e' := fcol_foll h (u := -(1 / 2)) (by norm_num) (by norm_num) (by norm_num)
    rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> linarith
  · have e' := fcol_foll h (u := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> linarith
  · have e' := fcol_foll h (u := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
    rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> linarith
  · push_cast at a
    rw [abs_le]
    rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> rw [e] at a <;>
      first | (exfalso; linarith [a.1, a.2]) | exact ⟨⟨by linarith, by linarith⟩, h1⟩

/-- **The start is no frame.** -/
theorem not_frame (α c : ℝ) : ¬ IsFrame 6 α c (Finset.univ.image (cexPos wideX top)) := by
  rintro ⟨hα, h⟩
  have get : ∀ i < 6, ∃ j : Fin 6, FCol 6 i (fold 6 ((wideX j - c) / α)) := fun i hi => by
    obtain ⟨p, hp, hc⟩ := h i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨j, by rwa [show cexPos wideX top j 0 = wideX j from pt_zero _ _] at hc⟩
  obtain ⟨j2, h2⟩ := get 0 (by norm_num)
  obtain ⟨j1, h1⟩ := get 1 (by norm_num)
  obtain ⟨j0, h0⟩ := get 2 (by norm_num)
  obtain ⟨j5, h5⟩ := get 3 (by norm_num)
  obtain ⟨j4, h4⟩ := get 4 (by norm_num)
  obtain ⟨j3, h3⟩ := get 5 (by norm_num)
  have h2 := (fcol_true h2).1 rfl
  have h1 := (fcol_true h1).2.1 rfl
  have h0 := (fcol_true h0).2.2.1 rfl
  have h5 := (fcol_true h5).2.2.2.1 rfl
  have h4 := (fcol_true h4).2.2.2.2.1 rfl
  have h3 := (fcol_true h3).2.2.2.2.2 rfl
  have lt : ∀ {a b : Fin 6}, (wideX a - c) / α < (wideX b - c) / α → a.val < b.val := fun {a b} hh =>
    wideX_mono.lt_iff_lt.1 (by have := (div_lt_div_iff_of_pos_right hα).1 hh; linarith)
  have a2 := abs_le.1 h2.1
  have a3 := abs_le.1 h3.1
  have l01 := lt (a := j0) (b := j1) (by rw [h0, h1]; norm_num)
  have l12 := lt (a := j1) (b := j2) (by rw [h1]; linarith)
  have l23 := lt (a := j2) (b := j3) (by linarith)
  have l34 := lt (a := j3) (b := j4) (by rw [h4]; linarith)
  have l45 := lt (a := j4) (b := j5) (by rw [h4, h5]; norm_num)
  obtain rfl : j0 = 0 := Fin.ext (by have := j5.isLt; show j0.val = 0; omega)
  obtain rfl : j5 = 5 := Fin.ext (by have := j5.isLt; show j5.val = 5; omega)
  obtain rfl : j3 = 3 := Fin.ext (by have := j3.isLt; show j3.val = 3; omega)
  rw [div_eq_iff hα.ne'] at h0 h5
  have a3 := (div_le_iff₀ hα).1 a3.2
  have e0 : wideX 0 = -(5 / 2) := rfl
  have e5 : wideX 5 = 5 / 2 := rfl
  have e3 : wideX 3 = 1 / 2 + 3 / 5 := rfl
  rw [e0] at h0
  rw [e5] at h5
  rw [e3] at a3
  linarith

/-- **Rule C at the start**: a robot goes to its equidistant place `z`. -/
theorem dest_row (i : Fin 6) {z : ℝ} (hz : 5 * z = (5 - (i : ℕ) : ℝ) * wideX 0 + (i : ℕ) * wideX 5)
    (hl : ∀ j < i, wideX j < z) (hr : ∀ j > i, z < wideX j) :
    worldDest 1 (cexPos wideX top i) (othersOf (fun j => (cexPos wideX top j, hue j)) i) = pt z (1 / 10) := by
  have hx := wideX_mono
  have hinj : Function.Injective (cexPos wideX top) := cexPos_inj hx
  have hv := Two.viewOf hinj (c := hue) hue_two i
  have hv' := Two.viewOf hinj (c := cexCol) (by decide) i
  have hpos : pos (cexPos wideX top i) (othersOf (fun j => (cexPos wideX top j, hue j)) i) =
      pos (cexPos wideX top i) (Async.sees wideX top i) := hv.pos_eq.trans hv'.pos_eq.symm
  have hsc := scene_of_world (w := ⟨6, 2, hue, cexPos wideX top⟩) ⟨by show 0 < 6; norm_num, hinj, hue_two⟩ hinj i
  change Scene (cexPos wideX top i) (hue i) (othersOf (fun j => (cexPos wideX top j, hue j)) i) at hsc
  have hstep : Step 1 (cexPos wideX top i) (othersOf (fun j => (cexPos wideX top j, hue j)) i) (pt z (1 / 10)) := by
    have hp : ¬ (pal (othersOf (fun j => (cexPos wideX top j, hue j)) i)).card ≤ 1 := fun h =>
      absurd (hv.pal_iff.1 h 0 1) (by decide)
    have hc := hv.card
    refine .inr ⟨fun h => hp h.1, .inr ⟨fun h => ?_, .inr ⟨hp, .inr ⟨by omega, .inl ⟨⟨hv.row.2 fun a b => ?_, ?_⟩, ?_⟩⟩⟩⟩⟩
    · obtain ⟨p, hp, q, hq, hne, e⟩ := h
      rw [hv.pos_eq] at hp hq
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
      have e : wideX a = wideX b := by simpa [cexPos] using e
      exact hne (by rw [hx.injective e])
    · simp [cexPos, top]
    · rintro ⟨α, c, h⟩
      rw [hc, hv.pos_eq] at h
      exact not_frame α c h
    · refine ⟨by simp [cexPos, top], ?_⟩
      rw [hpos, Async.ex_pos6]
      refine ⟨0, ?_⟩
      rw [Async.ex_pos6]
      refine ⟨5, ?_, z, ?_, .inr ⟨?_, by simp⟩⟩
      · rw [Async.all_pos6]
        intro j
        simp only [cexPos, pt_zero]
        exact ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩
      · have hi5 : ((5 - (i : ℕ) : ℕ) : ℝ) = 5 - (i : ℕ) := by
          rw [Nat.cast_sub (by omega)]; norm_num
        unfold IsSpot
        have e : cexPos wideX top i 0 = wideX i := by simp [cexPos]
        rw [e, leftOf_sees hx, rightOf_sees hx, hi5]
        simp only [cexPos, pt_zero]
        linarith
      · rintro ⟨q, hq, h⟩
        obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
        simp only [cexPos, pt_zero] at h
        rcases lt_or_gt_of_ne hj with hj | hj
        · nlinarith [hx hj, hl j hj]
        · nlinarith [hx hj, hr j hj]
  exact only_eq hstep fun t' h' => step_unique (.inl rfl) hsc h' hstep

theorem dest_c2 : worldDest 1 (cexPos wideX top 2) (othersOf (fun j => (cexPos wideX top j, hue j)) 2) =
    pt (-(1 / 2)) (1 / 10) := by
  refine dest_row 2 (by norm_num [wideX, spotX, Matrix.cons_val]) (fun j hj => ?_) fun j hj => ?_
  all_goals fin_cases j <;> first | exact absurd hj (by decide) | norm_num [wideX, spotX, Matrix.cons_val]

theorem dest_c3 : worldDest 1 (cexPos wideX top 3) (othersOf (fun j => (cexPos wideX top j, hue j)) 3) =
    pt (1 / 2) (1 / 10) := by
  refine dest_row 3 (by norm_num [wideX, spotX, Matrix.cons_val]) (fun j hj => ?_) fun j hj => ?_
  all_goals fin_cases j <;> first | exact absurd hj (by decide) | norm_num [wideX, spotX, Matrix.cons_val]

/-! ## The transient complete break and the transient homecoming -/

section looks

variable {s s' : ℝ} {h : Fin 6 → ℝ} {i : Fin 6} {Q : GridView 2}

/-- The leaders, also outside their bases. -/
theorem lead_ok (hs : Ok s) (hs' : Ok s') {j : Fin 6} {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX s s' j) b) :
    (j = 2 ∧ b = -(5 / 2)) ∨ (j = 3 ∧ b = 5 / 2) := by
  by_cases hj : IsFoll j
  · exact absurd hw (inner_j hj b hb)
  rcases Dodge.lead_cases hj with rfl | rfl
  · exact .inl ⟨rfl, wide_unique (by norm_num) hb base_l hw (Dodge.wide_l hs)⟩
  · exact .inr ⟨rfl, wide_unique (by norm_num) hb base_r hw (Dodge.wide_r hs')⟩

/-- How far the leaders are outside. -/
theorem lead_offs (hs : Ok s) {j : Fin 6} {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX s s j) b) :
    offs b (foldX s s j) = s := by
  rcases lead_ok hs hs hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [offs_l, fx2]; ring
  · rw [offs_r, fx3]; ring

/-- The points of a view. -/
theorem eye_pts (hQ : Eye s s' h i Q) {p : ℝ × ℝ} (hp : p ∈ pts Q (foldX s s' i)) :
    ∃ j, p = (foldX s s' j, h j - h i) := by
  rcases mem_pts.1 hp with rfl | ⟨q, hq, rfl⟩
  · exact ⟨i, by rw [sub_self]⟩
  · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact ⟨j, rfl⟩

/-- A robot of a view that is a follower. -/
theorem foll_ok (hs : Ok s) (hs' : Ok s') {j : Fin 6} (hf : Inner 6 (foldX s s' j)) : IsFoll j :=
  ⟨fun e => hf _ base_l (e ▸ Dodge.wide_l hs), fun e => hf _ base_r (e ▸ Dodge.wide_r hs')⟩

/-- **Rule W**: both leaders are at `2/5` on the row, so a follower goes `1/10` down. -/
theorem eye_wait (hQ : Eye (2 / 5) (2 / 5) top i Q) (hi : IsFoll i) :
    GridStep 1 6 (palette hue) Q (foldX (2 / 5) (2 / 5) i) (foldX (2 / 5) (2 / 5) i, -(1 / 10)) := by
  have hW : WaitAt 6 (pts Q (foldX (2 / 5) (2 / 5) i)) 0 := by
    refine ⟨fun p hp b hb hw => ?_, fun p hp _ => ?_⟩
    · obtain ⟨j, rfl⟩ := eye_pts hQ hp
      exact ⟨lead_offs ok_two hb hw, by show top j - top i = 0; unfold top; ring⟩
    · obtain ⟨j, rfl⟩ := eye_pts hQ hp
      show 0 - 1 / 10 ≤ top j - top i
      unfold top; norm_num
  refine .inr ⟨?_, .inl ⟨⟨0, hW⟩, 0, hW, .inl ⟨inner_j hi, by rw [zero_sub]⟩⟩⟩
  rintro ⟨H, h1, h2, -⟩
  have a := h1 _ (hQ.spot 0) (inner_j (s := 2 / 5) (s' := 2 / 5) f0)
  have b := (h2 _ (hQ.spot 2) _ base_l (Dodge.wide_l ok_two)).2
  change top 0 - top i = H at a
  change top 2 - top i = H + offs _ (foldX (2 / 5) (2 / 5) 2) / 4 at b
  rw [fx2, offs_l] at b
  unfold top at a b
  linarith

theorem dest_w (hi : IsFoll i) {x : ℝ} (hx : spotX (2 / 5) (2 / 5) i = x) :
    worldDest 1 (plc (2 / 5) (2 / 5) top i) (othersOf (fun j => (plc (2 / 5) (2 / 5) top j, hue j)) i) = pt x 0 :=
  SevenLowLooks.dest_of ok_two ok_two top i (fun _ hQ => eye_wait hQ hi) (by show _ + (_ - _) = _; rw [hx]; ring)
    (by show -(1 / 10) + top i = 0; unfold top; norm_num)

/-- The heights of the transient homecoming. -/
abbrev hH : Fin 6 → ℝ := hts slip slip (1 / 10) (1 / 10) slip slip

/-- **Rule H**: a leader is called home to the height `slip`. -/
theorem eye_home (hQ : Eye far far hH i Q) {b : ℝ} (hb : Base 6 b) (hw : Wide (foldX far far i) b) :
    GridStep 1 6 (palette hue) Q (foldX far far i) (b, slip - 1 / 10) := by
  have hi : hH i = 1 / 10 := by
    rcases lead_ok ok_far ok_far hb hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  have hH' : HomeAt 6 (pts Q (foldX far far i)) (slip - 1 / 10) := by
    refine ⟨fun p hp hf => ?_, fun p hp b' hb' hw' => ?_, _, hQ.spot i, b, hb, hw, fun e => ?_⟩
    · obtain ⟨j, rfl⟩ := eye_pts hQ hp
      show hH j - hH i = _
      rw [hi, all_foll (p := fun j => hH j = slip) rfl rfl rfl rfl j (foll_ok ok_far ok_far hf)]
    · obtain ⟨j, rfl⟩ := eye_pts hQ hp
      have e := lead_offs ok_far hb' hw'
      have e' : hH j = 1 / 10 := by rcases lead_ok ok_far ok_far hb' hw' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
      show (0 ≤ offs b' (foldX far far j) ∧ offs b' (foldX far far j) ≤ 2 / 5) ∧
        hH j - hH i = slip - 1 / 10 + offs b' (foldX far far j) / 4
      rw [e, e', hi]
      exact ⟨⟨far_pos.le, far_lt.le⟩, by unfold far; ring⟩
    · have e1 := lead_offs ok_far hb hw
      have e : foldX far far i = b := e
      rw [e, SevenOver.offs_self] at e1
      exact far_pos.ne e1
  exact .inl ⟨⟨_, hH'⟩, _, hH', .inr ⟨fun hf => hf b hb hw, b, hb, hw, rfl⟩⟩

theorem dest_h2 : worldDest 1 (plc far far hH 2) (othersOf (fun j => (plc far far hH j, hue j)) 2) = pt (-(1 / 2)) slip :=
  SevenLowLooks.dest_of ok_far ok_far hH 2 (fun _ hQ => eye_home hQ base_l (Dodge.wide_l ok_far))
    (by show -(1 / 2) - far + (-(5 / 2) - (-(5 / 2) - far)) = _; ring) (by show slip - 1 / 10 + 1 / 10 = _; ring)

theorem dest_h3 : worldDest 1 (plc far far hH 3) (othersOf (fun j => (plc far far hH j, hue j)) 3) = pt (1 / 2) slip :=
  SevenLowLooks.dest_of ok_far ok_far hH 3 (fun _ hQ => eye_home hQ base_r (Dodge.wide_r ok_far))
    (by show 1 / 2 + far + (5 / 2 - (5 / 2 + far)) = _; ring) (by show slip - 1 / 10 + 1 / 10 = _; ring)

/-! ## The first signals -/

/-- All robots on the height `slip`. -/
def flat : Fin 6 → ℝ := fun _ => slip

/-- **All robots on one height, both leaders at home**: a leader begins to signal its near follower `f`, whose rank is `1`. -/
theorem eye_first (hQ : Eye 0 0 flat i Q) {b : ℝ} (hb : Base 6 b) (hx : foldX 0 0 i = b) (hu : hue i = 1) (hi : ¬ IsFoll i)
    {f : Fin 6} (hf : IsFoll f) (hof : Own b (foldX 0 0 f)) (hr : hue f = 0)
    (hn : ∀ j, IsFoll j → Own b (foldX 0 0 j) → j = f ∨ |foldX 0 0 f - b| < |foldX 0 0 j - b|) :
    GridStep 1 6 (palette hue) Q (foldX 0 0 i) (sig 6 (palette hue).card b 0 (foldX 0 0 f) 1) := by
  have at_base : ∀ {j : Fin 6} {b' : ℝ}, Base 6 b' → Wide (foldX 0 0 j) b' → foldX 0 0 j = b' := fun {j b'} hb' hw => by
    rcases lead_j rg0 rg0 hb' hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [fx2]; ring
    · rw [fx3]; ring
  have zero : ∀ j, flat j - flat i = 0 := fun j => sub_self _
  have neat := hQ.neat rg0 rg0
  have hw : Wide (foldX 0 0 i) b := by
    rw [hx]
    rcases (base_six b).1 hb with rfl | rfl
    · simp [Wide]
    · simp [Wide]
  have hdark : ∀ {b' : ℝ} {j : Fin 6}, Base 6 b' → Wide (foldX 0 0 j) b' → ∀ (y Ξ : ℝ) (k : ℕ) (j' : Fin 6) (v : ℝ),
      ¬ Signals 6 (palette hue) Q b' (foldX 0 0 j, y) Ξ (foldX 0 0 j', v) k := fun {b' j} hb' hw' y Ξ k j' v hS => by
    rw [at_base hb' hw'] at hS
    exact dark rg0 rg0 hb' ⟨j', rfl⟩ hS
  have good : ∀ q ∈ Q, q.1.2 = 0 := fun q hq => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact zero j
  have nr : ∀ q ∈ Q, ¬ Right (palette hue) 0 q := fun q hq e => by
    have e : q.1.2 = row 0 (rk (palette hue) q.2) := e
    rw [good q hq] at e
    unfold row at e
    linarith [Nat.cast_nonneg (α := ℝ) (rk (palette hue) q.2)]
  have mem : ∀ {j}, IsFoll j → scn 0 0 (flat i) flat hue j ∈ Q := fun {j} hj => hQ.mem fun e => hi (e ▸ hj)
  have fo : ∀ {j}, IsFoll j → Foll 6 (scn 0 0 (flat i) flat hue j).1.1 := fun {j} hj =>
    (inner_j (s := 0) (s' := 0) hj).foll
  have noR : ¬ ∃ Ξ, Reading 6 (palette hue) Q Ξ := by
    rintro ⟨Ξ, ⟨⟨-, hp, -⟩, -⟩, -⟩
    have a := (abs_le.1 (hp _ (mem f0) (fo f0)).1).2
    have b := (abs_le.1 (hp _ (mem f5) (fo f5)).1).1
    rw [off_scn, show hue 0 = 1 from rfl, r1, zero] at a
    rw [off_scn, show hue 5 = 0 from rfl, r0, zero] at b
    linarith
  have sv : Servable 6 (palette hue) Q 0 := ⟨fun q hq _ => .inl (good q hq), _, mem hf, fo hf, nr _ (mem hf)⟩
  have side : ∀ b, SideOK 6 (palette hue) Q b (b, 0) 0 := fun b =>
    ⟨fun q hq hf _ => sv.1 q hq hf, le_rfl, by simp only [sub_self, abs_zero]; norm_num, fun _ => rfl⟩
  have todo : Todo 6 (palette hue) b 0 (scn 0 0 (flat i) flat hue f) := ⟨fo hf, hof, nr _ (mem hf)⟩
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨fun k => k b hb hw, b, hb, hw, .inl ⟨⟨1, mem_pal 1, ?_⟩, ?_⟩⟩⟩⟩
  · rintro ⟨H, -, -, p, hp, b', hb', hw', hne⟩
    obtain ⟨j, rfl⟩ := eye_pts hQ hp
    exact hne (at_base hb' hw')
  · rintro ⟨H, h1, -⟩
    have := (h1 _ (hQ.spot i) b hb hw).1
    change offs b (foldX 0 0 i) = _ at this
    rw [hx, SevenOver.offs_self] at this
    norm_num at this
  · have hI := hQ.ins 1
    rw [show Function.update hue i 1 = hue by rw [← hu]; exact Function.update_eq_self i hue] at hI
    exact sound_of rg0 rg0 hI (X := slip) ⟨0, 1, f0, f1, by decide⟩ (fun j _ => .inl rfl) (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
  unfold Three.LeaderStep
  refine .inr ⟨?_, .inr ⟨?_, .inr ⟨?_, .inr ⟨?_, .inl ⟨⟨?_, 0, ?_⟩, 0, ?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · rw [neat]
    rintro ⟨Ξ, q, hq, k, hk, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact hdark hb hw _ _ _ _ _ hk
  · rintro ⟨hB, -⟩
    refine hB fun q hq q' hq' _ _ => ?_
    rw [neat] at hq hq'
    rw [good q hq, good q' hq']
  · rw [neat]
    rintro ⟨Ξ, b', hb', hne, l, hl, hn', q, hq, k, hk, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    obtain ⟨j', -, rfl⟩ := (hQ q).1 hq
    exact hdark hb' (wide_of_near hn') _ _ _ _ _ hk
  · rw [neat]
    exact fun ⟨Ξ, h, _⟩ => noR ⟨Ξ, h⟩
  · rw [neat]; exact noR
  · rw [neat]; exact sv
  · rw [neat]; exact sv
  · unfold Ready
    rw [neat, hx]
    refine ⟨side _, fun b' hb' hne l hl hw' => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (hQ l).1 hl
    have e : (scn 0 0 (flat i) flat hue j).1 = (b', 0) := Prod.ext (at_base hb' hw') (zero j)
    change SideOK 6 (palette hue) Q b' (scn 0 0 (flat i) flat hue j).1 0
    rw [e]; exact side _
  · rw [neat]
    refine .inl ⟨⟨hx, rfl⟩, .inl ⟨⟨_, mem hf, todo⟩, _, mem hf, todo, fun q' hq' hd => ?_, ?_⟩⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q').1 hq'
      rcases hn j (foll_j rg0 rg0 hd.1) hd.2.1 with rfl | e
      · exact .inr ⟨rfl, le_rfl⟩
      · exact .inl e
    · unfold sigOf
      show _ = sig 6 (palette hue).card b 0 (foldX 0 0 f) (rk (palette hue) (hue f))
      rw [rk_pal, hr]; rfl

theorem dest_s2 : worldDest 1 (plc 0 0 flat 2) (othersOf (fun j => (plc 0 0 flat j, hue j)) 2) =
    pt (-(1 / 2) + Real.cos (Real.pi / 12) / 3) (slip - Real.sin (Real.pi / 12) / 3) := by
  refine SevenLowLooks.dest_of rg0.ok rg0.ok flat 2 (z := (-(5 / 2) + Real.cos (Real.pi / 12) / 3, 0 - Real.sin (Real.pi / 12) / 3)) (fun Q hQ => ?_)
    (by show -(1 / 2) - 0 + (-(5 / 2) + Real.cos (Real.pi / 12) / 3 - (-(5 / 2) - 0)) = _; ring)
    (by show 0 - Real.sin (Real.pi / 12) / 3 + slip = _; ring)
  have := eye_first hQ base_l (by rw [fx2]; ring) rfl (fun k => k.1 rfl) f1 own_1 rfl fun j hj ho => by
    rcases own_l hj ho with rfl | rfl
    · right; show |-(3 / 2 : ℝ) - -(5 / 2)| < |-(1 / 2 : ℝ) - -(5 / 2)|; norm_num [abs_of_pos]
    · exact .inl rfl
  rwa [sig_l (.inr rfl), an_11] at this

theorem dest_s3 : worldDest 1 (plc 0 0 flat 3) (othersOf (fun j => (plc 0 0 flat j, hue j)) 3) =
    pt (1 / 2 - Real.cos (Real.pi / 12) / 3) (slip - Real.sin (Real.pi / 12) / 3) := by
  refine SevenLowLooks.dest_of rg0.ok rg0.ok flat 3 (z := (5 / 2 - Real.cos (Real.pi / 12) / 3, 0 - Real.sin (Real.pi / 12) / 3)) (fun Q hQ => ?_)
    (by show 1 / 2 + 0 + (5 / 2 - Real.cos (Real.pi / 12) / 3 - (5 / 2 + 0)) = _; ring)
    (by show 0 - Real.sin (Real.pi / 12) / 3 + slip = _; ring)
  have := eye_first hQ base_r (by rw [fx3]; ring) rfl (fun k => k.2 rfl) f4 own_4 rfl fun j hj ho => by
    rcases own_r hj ho with rfl | rfl
    · right; show |(3 / 2 : ℝ) - 5 / 2| < |(1 / 2 : ℝ) - 5 / 2|; norm_num [abs_of_neg]
    · exact .inl rfl
  rwa [sig_r (.inr rfl), an_41] at this

end looks

/-! ## The first 36 events -/

/-- The world: all robots on the height `1/10`, both leaders `3/5` outside their bases. -/
def rowTeam : ColouredWorld := ⟨6, 2, hue, cexPos wideX top⟩

theorem rowTeam_wf : rowTeam.WellFormed := ⟨by show 0 < 6; norm_num, cexPos_inj wideX_mono, hue_two⟩

/-- The world, with its conditions. -/
abbrev rw₀ : SepWorld := ⟨rowTeam, rowTeam_wf⟩

/-- The event runs on this world. -/
abbrev RRun := SepERun (axesAt dl) program rw₀.1 rw₀.junk

/-- The events up to the start of the run of task 7190. -/
def pre : ℕ → Ev 6 P
  | 0 => .look 2
  | 1 => .compute 2
  | 2 => .look 3
  | 3 => .compute 3
  | 4 => .progress 2 (pt (-(1 / 2) - 2 / 5) (1 / 10))
  | 5 => .progress 3 (pt (1 / 2 + 2 / 5) (1 / 10))
  | 6 => .look 0
  | 7 => .compute 0
  | 8 => .look 1
  | 9 => .compute 1
  | 10 => .look 4
  | 11 => .compute 4
  | 12 => .look 5
  | 13 => .compute 5
  | 14 => .progress 0 (pt (-(5 / 2)) slip)
  | 15 => .progress 1 (pt (-(3 / 2)) slip)
  | 16 => .progress 4 (pt (3 / 2) slip)
  | 17 => .progress 5 (pt (5 / 2) slip)
  | 18 => .arrive 2
  | 19 => .arrive 3
  | 20 => .look 2
  | 21 => .compute 2
  | 22 => .look 3
  | 23 => .compute 3
  | 24 => .arrive 2
  | 25 => .arrive 3
  | 26 => .look 2
  | 27 => .compute 2
  | 28 => .look 3
  | 29 => .compute 3
  | 30 => .arrive 2
  | 31 => .arrive 3
  | 32 => .arrive 0
  | 33 => .arrive 1
  | 34 => .arrive 4
  | 35 => .arrive 5
  | _ => .idle

/-- The fraction of the way to the first signal at which a leader is `√3/6` inside. -/
def short : ℝ := 3 * dep / Real.cos (Real.pi / 12)

/-- The stops. -/
def preStops : ℕ → ℝ
  | 0 => part (-(1 / 2) - 3 / 5) (-(1 / 2) - far) (-(1 / 2))
  | 2 => part (1 / 2 + 3 / 5) (1 / 2 + far) (1 / 2)
  | 26 => short
  | 28 => short
  | _ => 1

/-- The first events, before the run is continued. -/
def run₁ : RRun := ⟨startConf (axesAt dl) rowTeam, pre, fun t => stopAdv (preStops t)⟩

/-- A move to the right that is stopped at `y`. -/
theorem stops_up {x a y d : ℝ} (h1 : a + dl ≤ y) (h2 : y < d) : Stops (part a y d) (pt a x) (pt d x) (pt y x) := by
  have hd : (0 : ℝ) < dl := by norm_num
  have h3 : d - a ≠ 0 := by linarith
  have e2 : (y - a) / (d - a) * (d - a) = y - a := div_mul_cancel₀ _ h3
  have p0 : 0 ≤ (y - a) / (d - a) := div_nonneg (by linarith) (by linarith)
  unfold part
  refine .inr ⟨p0, (div_lt_one (by linarith)).2 (by linarith), ?_, (eq_pt ?_ ?_).symm⟩
  · have := mul_le_mul_of_nonneg_left (Dodge.dist_zero (pt a x) (pt d x)) p0
    rw [pt_zero, pt_zero, abs_sub_comm, abs_of_pos (by linarith), e2] at this
    exact (show dl ≤ y - a by linarith).trans this
  · show (pt a x) 0 + (y - a) / (d - a) * ((pt d x) 0 - (pt a x) 0) = _
    rw [pt_zero, pt_zero]; linarith
  · show (pt a x) 1 + (y - a) / (d - a) * ((pt d x) 1 - (pt a x) 1) = _
    rw [pt_one, pt_one]; ring

/-- The way to the first signal, stopped `√3/6` inside: this point is on the height `0`. -/
theorem stops_short {a ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Stops short (pt a slip) (pt (a + ε * (Real.cos (Real.pi / 12) / 3)) (slip - Real.sin (Real.pi / 12) / 3)) (pt (a + ε * dep) 0) := by
  have c0 := c12_pos
  have d0 := dep_pos
  have p0 : 0 ≤ short := by unfold short; positivity
  have e : short * (Real.cos (Real.pi / 12) / 3) = dep := by unfold short; field_simp
  have lt : Real.cos (Real.pi / 6) < Real.cos (Real.pi / 12) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  refine .inr ⟨p0, ?_, ?_, (eq_pt ?_ ?_).symm⟩
  · unfold short
    rw [div_lt_one c0]; linarith [cos_six]
  · have := mul_le_mul_of_nonneg_left (Dodge.dist_zero (pt a slip)
      (pt (a + ε * (Real.cos (Real.pi / 12) / 3)) (slip - Real.sin (Real.pi / 12) / 3))) p0
    rw [pt_zero, pt_zero] at this
    have e3 : |a - (a + ε * (Real.cos (Real.pi / 12) / 3))| = Real.cos (Real.pi / 12) / 3 := by
      rw [show a - (a + ε * (Real.cos (Real.pi / 12) / 3)) = -ε * (Real.cos (Real.pi / 12) / 3) by ring, abs_mul,
        abs_of_pos (show 0 < Real.cos (Real.pi / 12) / 3 by positivity)]
      rcases hε with rfl | rfl <;> norm_num
    rw [e3, e] at this
    have h1 : (dl : ℝ) ≤ dep := by have := dep_gt; norm_num; linarith
    exact h1.trans this
  · show (pt a slip) 0 + short * ((pt (a + ε * (Real.cos (Real.pi / 12) / 3)) (slip - Real.sin (Real.pi / 12) / 3)) 0 - (pt a slip) 0) = _
    rw [pt_zero, pt_zero]
    rw [show a + short * (a + ε * (Real.cos (Real.pi / 12) / 3) - a) = a + ε * (short * (Real.cos (Real.pi / 12) / 3)) by ring, e]
  · show (pt a slip) 1 + short * ((pt (a + ε * (Real.cos (Real.pi / 12) / 3)) (slip - Real.sin (Real.pi / 12) / 3)) 1 - (pt a slip) 1) = _
    rw [pt_one, pt_one]
    have : short * (Real.sin (Real.pi / 12) / 3) = slip := by unfold short slip; field_simp
    linarith

/-- Leader `2` is not at `2/5`, or it has a target that is not. -/
def Moves (p : Fin 6 → P) (g : Fin 6 → Option P) : Prop := p 2 0 ≠ -(9 / 10) ∨ ∃ z : P, g 2 = some z ∧ z 0 ≠ -(9 / 10)

/-- The same for a state. -/
def Loose (s : TState) : Prop := ∃ p, At s p ∧ (p 2 0 ≠ -(9 / 10) ∨ ∃ z : P, s.phase 2 = .moving z ∧ z 0 ≠ -(9 / 10))

/-- **The state at time `t`** of the first events: places `p` and pending targets `g`. -/
structure St (t : ℕ) (p : Fin 6 → P) (g : Fin 6 → Option P) : Prop where
  at_ : At (run₁.state t) p
  phase : ∀ j : Fin 6, (run₁.state t).phase j = ph (g j)
  loose : 6 ≤ t → Moves p g
  old : ∀ u < t, 6 ≤ u → Loose (run₁.state u)

theorem St.now {t : ℕ} {p : Fin 6 → P} {g : Fin 6 → Option P} (H : St t p g) (ht : 6 ≤ t) : Loose (run₁.state t) := by
  refine ⟨p, H.at_, (H.loose ht).imp id ?_⟩
  rintro ⟨z, hz, h⟩
  exact ⟨z, by rw [H.phase, hz]; rfl, h⟩

theorem St.till {t : ℕ} {p : Fin 6 → P} {g : Fin 6 → Option P} (H : St t p g) : ∀ u ≤ t, 6 ≤ u → Loose (run₁.state u) := by
  intro u hu h6
  rcases hu.lt_or_eq with h' | rfl
  · exact H.old u h' h6
  · exact H.now h6

/-- The phases after a *Look*. -/
theorem look_phase {s : TState} {τ : ℝ} {i : Fin 6} (hi : s.phase i = .idle) :
    (go τ s (.look i)).phase = Function.update s.phase i (.looked (stopAdv τ) s.seen) :=
  congrArg EState.phase (run_look s (stopAdv τ) i hi)

theorem St.look {t : ℕ} {p : Fin 6 → P} {g g' : Fin 6 → Option P} (H : St t p g) (i : Fin 6)
    (e1 : pre t = .look i) (e2 : pre (t + 1) = .compute i) (hi : g i = none) {D q : P}
    (hD : worldDest 1 (p i) (othersOf (fun j => (p j, hue j)) i) = D) (hq : Stops (preStops t) (p i) D q)
    (hg : g' = Function.update g i (some q)) (hl : 6 ≤ t + 2 → Moves p g) : St (t + 2) p g' := by
  subst hg
  have hp : (run₁.state t).phase i = .idle := by rw [H.phase, hi]; rfl
  obtain ⟨a1, -, a2, a3, a4⟩ := H.at_.look hp (preStops t) (preStops (t + 1)) (stop_at hD hq)
  have s1 : run₁.state (t + 1) = go (preStops t) (run₁.state t) (.look i) := by rw [← e1]; rfl
  have s2 : run₁.state (t + 2) = go (preStops (t + 1)) (go (preStops t) (run₁.state t) (.look i)) (.compute i) := by
    rw [← s1, ← e2]; rfl
  refine ⟨by rw [s2]; exact a2, fun j => ?_, fun h6 => ?_, fun u hu h6 => ?_⟩
  · rw [s2]
    by_cases hj : j = i
    · subst hj; rw [a4, Function.update_self]; rfl
    · rw [a3 j hj, Function.update_of_ne hj]; exact H.phase j
  · refine (hl h6).imp id ?_
    rintro ⟨z, hz, h⟩
    refine ⟨z, ?_, h⟩
    rw [Function.update_of_ne]
    · exact hz
    · rintro rfl; rw [hi] at hz; exact absurd hz (by simp)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h' | rfl
    · exact H.till u (Nat.le_of_lt_succ h') h6
    · refine ⟨p, by rw [s1]; exact a1, (hl (Nat.le_succ_of_le h6)).imp id ?_⟩
      rintro ⟨z, hz, h⟩
      refine ⟨z, ?_, h⟩
      have hne : (2 : Fin 6) ≠ i := by rintro rfl; rw [hi] at hz; exact absurd hz (by simp)
      rw [s1, look_phase hp, Function.update_of_ne hne, H.phase, hz]; rfl

theorem St.arrive {t : ℕ} {p p' : Fin 6 → P} {g g' : Fin 6 → Option P} (H : St t p g) (i : Fin 6) {q : P}
    (e1 : pre t = .arrive i) (hi : g i = some q) (hq : p' i = q) (hp : ∀ j, j ≠ i → p' j = p j)
    (hg : g' = Function.update g i none) (hl : 6 ≤ t + 1 → Moves p' g') : St (t + 1) p' g' := by
  subst hg
  have hph : (run₁.state t).phase i = .moving q := by rw [H.phase, hi]; rfl
  obtain ⟨a1, a2, a3⟩ := H.at_.arrive hph (preStops t)
  have s1 : run₁.state (t + 1) = go (preStops t) (run₁.state t) (.arrive i) := by rw [← e1]; rfl
  refine ⟨?_, fun j => ?_, hl, fun u hu h6 => H.till u (by omega) h6⟩
  · rw [s1, update_ext (f := p') (g := p) hq hp]; exact a1
  · rw [s1]
    by_cases hj : j = i
    · subst hj; rw [a2, Function.update_self]; rfl
    · rw [a3 j hj, Function.update_of_ne hj]; exact H.phase j

theorem St.go {t : ℕ} {p p' : Fin 6 → P} {g : Fin 6 → Option P} (H : St t p g) (i : Fin 6) {q y : P}
    (e1 : pre t = .progress i q) (hi : g i = some y) (hq : p' i = q) (hp : ∀ j, j ≠ i → p' j = p j)
    (hs : q ∈ segment ℝ (p i) y) (hl : 6 ≤ t + 1 → Moves p' g) : St (t + 1) p' g := by
  have hph : (run₁.state t).phase i = .moving y := by rw [H.phase, hi]; rfl
  obtain ⟨a1, a2⟩ := H.at_.progress hph (preStops t) hs
  have s1 : run₁.state (t + 1) = SevenLowLooks.go (preStops t) (run₁.state t) (.progress i q) := by rw [← e1]; rfl
  refine ⟨?_, fun j => ?_, hl, fun u hu h6 => H.till u (by omega) h6⟩
  · rw [s1, update_ext (f := p') (g := p) hq hp]; exact a1
  · rw [s1, a2]; exact H.phase j

/-- The target of a follower by rule W. -/
abbrev dn (x : ℝ) : Option P := some (pt x 0)
/-- The old target of leader `2`. -/
abbrev ol : Option P := some (pt (-(1 / 2) - far) (1 / 10))
/-- The old target of leader `3`. -/
abbrev or' : Option P := some (pt (1 / 2 + far) (1 / 10))

theorem moves_old {p : Fin 6 → P} {g : Fin 6 → Option P} (h : g 2 = ol) : Moves p g :=
  .inr ⟨_, h, by rw [pt_zero]; linarith [far_lt]⟩

theorem moves_place {a b : ℝ} {h : Fin 6 → ℝ} {g : Fin 6 → Option P} (ha : a < 2 / 5) : Moves (plc a b h) g :=
  .inl (by show (pt (-(1 / 2) - a) (h 2)) 0 ≠ _; rw [pt_zero]; intro e; linarith)

theorem s0 : St 0 (plc (3 / 5) (3 / 5) top) ![none, none, none, none, none, none] :=
  ⟨fun _ => rfl, fun j => by fin_cases j <;> rfl, fun h => absurd h (by norm_num), fun u hu => absurd hu (Nat.not_lt_zero u)⟩

theorem s2 : St 2 (plc (3 / 5) (3 / 5) top) ![none, none, ol, none, none, none] :=
  s0.look 2 rfl rfl rfl dest_c2 (stops_up (x := 1 / 10) (a := -(1 / 2) - 3 / 5) (by have := far_lt; norm_num; linarith) (by linarith [far_pos]))
    (by funext j; fin_cases j <;> rfl) fun h => absurd h (by norm_num)

theorem s4 : St 4 (plc (3 / 5) (3 / 5) top) ![none, none, ol, or', none, none] :=
  s2.look 3 rfl rfl rfl dest_c3 (stops_h (x := 1 / 10) (a := 1 / 2 + 3 / 5) (by have := far_lt; norm_num; linarith) (by linarith [far_pos]))
    (by funext j; fin_cases j <;> rfl) fun h => absurd h (by norm_num)

theorem s5 : St 5 (plc (2 / 5) (3 / 5) top) ![none, none, ol, or', none, none] :=
  s4.go 2 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_h (x := 1 / 10) (a := -(1 / 2) - 3 / 5) (by norm_num) (by linarith [far_lt]) (by linarith [far_lt])) fun _ => moves_old rfl

/-- **The start of `CrossEnds`**: both leaders are at `2/5`, with old targets at `far`. -/
theorem s6 : St 6 (plc (2 / 5) (2 / 5) top) ![none, none, ol, or', none, none] :=
  s5.go 3 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (seg_h' (x := 1 / 10) (a := 1 / 2 + 3 / 5) (by norm_num) (by linarith [far_lt]) (by linarith [far_lt])) fun _ => moves_old rfl

theorem s8 : St 8 (plc (2 / 5) (2 / 5) top) ![dn (-(5 / 2)), none, ol, or', none, none] :=
  s6.look 0 rfl rfl rfl (dest_w f0 rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl) fun _ => moves_old rfl
theorem s10 : St 10 (plc (2 / 5) (2 / 5) top) ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', none, none] :=
  s8.look 1 rfl rfl rfl (dest_w f1 rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl) fun _ => moves_old rfl
theorem s12 : St 12 (plc (2 / 5) (2 / 5) top) ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', dn (3 / 2), none] :=
  s10.look 4 rfl rfl rfl (dest_w f4 rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl) fun _ => moves_old rfl
theorem s14 : St 14 (plc (2 / 5) (2 / 5) top) ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', dn (3 / 2), dn (5 / 2)] :=
  s12.look 5 rfl rfl rfl (dest_w f5 rfl) (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl) fun _ => moves_old rfl

/-- The way of a follower from the row to the height `slip`. -/
theorem seg_dn (x : ℝ) : pt x slip ∈ segment ℝ (pt x (1 / 10)) (pt x 0) :=
  seg_v (by linarith [slip_small]) slip_pos.le (by norm_num)

theorem s15 : St 15 (plc (2 / 5) (2 / 5) (hts slip (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10)))
    ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', dn (3 / 2), dn (5 / 2)] :=
  s14.go 0 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (seg_dn _) fun _ => moves_old rfl
theorem s16 : St 16 (plc (2 / 5) (2 / 5) (hts slip slip (1 / 10) (1 / 10) (1 / 10) (1 / 10)))
    ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', dn (3 / 2), dn (5 / 2)] :=
  s15.go 1 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (seg_dn _) fun _ => moves_old rfl
theorem s17 : St 17 (plc (2 / 5) (2 / 5) (hts slip slip (1 / 10) (1 / 10) slip (1 / 10)))
    ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', dn (3 / 2), dn (5 / 2)] :=
  s16.go 4 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (seg_dn _) fun _ => moves_old rfl
/-- The heights of the followers `0` to `4` do not change. -/
theorem same_hH : ∀ j : Fin 6, j ≠ 5 → plc (2 / 5) (2 / 5) hH j = plc (2 / 5) (2 / 5) (hts slip slip (1 / 10) (1 / 10) slip (1 / 10)) j := by
  have key : ∀ j : Fin 6, j ≠ 5 → ∀ c c' : ℝ, hts slip slip (1 / 10) (1 / 10) slip c j = hts slip slip (1 / 10) (1 / 10) slip c' j := by
    intro j hj c c'
    fin_cases j <;> first | exact absurd rfl hj | simp [hts]
  exact fun j hj => congrArg (pt _) (key j hj _ _)

theorem s18 : St 18 (plc (2 / 5) (2 / 5) hH) ![dn (-(5 / 2)), dn (-(3 / 2)), ol, or', dn (3 / 2), dn (5 / 2)] :=
  s17.go 5 rfl rfl rfl same_hH (seg_dn _) fun _ => moves_old rfl

theorem s19 : St 19 (plc far (2 / 5) hH) ![dn (-(5 / 2)), dn (-(3 / 2)), none, or', dn (3 / 2), dn (5 / 2)] :=
  s18.arrive 2 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place far_lt
/-- **The transient homecoming.** -/
theorem s20 : St 20 (plc far far hH) ![dn (-(5 / 2)), dn (-(3 / 2)), none, none, dn (3 / 2), dn (5 / 2)] :=
  s19.arrive 3 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place far_lt
theorem s22 : St 22 (plc far far hH) ![dn (-(5 / 2)), dn (-(3 / 2)), some (pt (-(1 / 2)) slip), none, dn (3 / 2), dn (5 / 2)] :=
  s20.look 2 rfl rfl rfl dest_h2 (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl) fun _ => moves_place far_lt
theorem s24 : St 24 (plc far far hH)
    ![dn (-(5 / 2)), dn (-(3 / 2)), some (pt (-(1 / 2)) slip), some (pt (1 / 2) slip), dn (3 / 2), dn (5 / 2)] :=
  s22.look 3 rfl rfl rfl dest_h3 (.inl ⟨rfl, rfl⟩) (by funext j; fin_cases j <;> rfl) fun _ => moves_place far_lt
theorem s25 : St 25 (plc 0 far (hts slip slip slip (1 / 10) slip slip))
    ![dn (-(5 / 2)), dn (-(3 / 2)), none, some (pt (1 / 2) slip), dn (3 / 2), dn (5 / 2)] :=
  s24.arrive 2 rfl rfl (by show pt (-(1 / 2) - 0) slip = _; rw [sub_zero])
    (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place (by norm_num)
/-- **All robots are level**, the followers with old targets. -/
theorem s26 : St 26 (plc 0 0 flat) ![dn (-(5 / 2)), dn (-(3 / 2)), none, none, dn (3 / 2), dn (5 / 2)] :=
  s25.arrive 3 rfl rfl (by show pt (1 / 2 + 0) slip = _; rw [add_zero])
    (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place (by norm_num)

theorem s28 : St 28 (plc 0 0 flat) ![dn (-(5 / 2)), dn (-(3 / 2)), some (pt (-(1 / 2) - -dep) 0), none, dn (3 / 2), dn (5 / 2)] := by
  refine s26.look 2 rfl rfl rfl dest_s2 ?_ (by funext j; fin_cases j <;> rfl) fun _ => moves_place (by norm_num)
  have := stops_short (a := -(1 / 2)) (.inl rfl)
  rw [one_mul, one_mul] at this
  show Stops short (pt (-(1 / 2) - 0) slip) _ _
  rwa [sub_zero, sub_neg_eq_add]

theorem s30 : St 30 (plc 0 0 flat)
    ![dn (-(5 / 2)), dn (-(3 / 2)), some (pt (-(1 / 2) - -dep) 0), some (pt (1 / 2 + -dep) 0), dn (3 / 2), dn (5 / 2)] := by
  refine s28.look 3 rfl rfl rfl dest_s3 ?_ (by funext j; fin_cases j <;> rfl) fun _ => moves_place (by norm_num)
  have := stops_short (a := 1 / 2) (.inr rfl)
  rw [neg_one_mul, neg_one_mul, ← sub_eq_add_neg] at this
  show Stops short (pt (1 / 2 + 0) slip) _ _
  rwa [add_zero]

theorem in_dep : -dep < 2 / 5 := by linarith [dep_pos]

theorem s31 : St 31 (plc (-dep) 0 (hts slip slip 0 slip slip slip))
    ![dn (-(5 / 2)), dn (-(3 / 2)), none, some (pt (1 / 2 + -dep) 0), dn (3 / 2), dn (5 / 2)] :=
  s30.arrive 2 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place in_dep
theorem s32 : St 32 (plc (-dep) (-dep) (hts slip slip 0 0 slip slip)) ![dn (-(5 / 2)), dn (-(3 / 2)), none, none, dn (3 / 2), dn (5 / 2)] :=
  s31.arrive 3 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place in_dep
theorem s33 : St 33 (plc (-dep) (-dep) (hts 0 slip 0 0 slip slip)) ![none, dn (-(3 / 2)), none, none, dn (3 / 2), dn (5 / 2)] :=
  s32.arrive 0 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place in_dep
theorem s34 : St 34 (plc (-dep) (-dep) (hts 0 0 0 0 slip slip)) ![none, none, none, none, dn (3 / 2), dn (5 / 2)] :=
  s33.arrive 1 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place in_dep
theorem s35 : St 35 (plc (-dep) (-dep) (hts 0 0 0 0 0 slip)) ![none, none, none, none, none, dn (5 / 2)] :=
  s34.arrive 4 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place in_dep
/-- **The start of the run of task 7190.** -/
theorem s36 : St 36 (plc (-dep) (-dep) h₀) ![none, none, none, none, none, none] :=
  s35.arrive 5 rfl rfl rfl (fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (by funext j; fin_cases j <;> rfl)
    fun _ => moves_place in_dep

/-! ## The whole run -/

/-- The first 36 events, then the events of the run of task 7190. -/
def run₂ : RRun := glue run₁ 36 evs fun k => stopAdv (stops k)

/-- **From time `36` on the states are those of the run of task 7190.** -/
theorem late_state (k : ℕ) : run₂.state (36 + k) = run₀.state k := by
  induction k with
  | zero =>
    have e : run₂.state 36 = run₁.state 36 := glue_state run₁ 36 _ _ 36 le_rfl
    refine e.trans ?_
    have h1 : (run₁.state 36).conf = (run₀.state 0).conf := funext fun j => (s36.at_ j).trans (t0.at_ j).symm
    have h2 : (run₁.state 36).phase = (run₀.state 0).phase := funext fun j => (s36.phase j).trans (t0.phase j).symm
    generalize run₁.state 36 = a at h1 h2
    generalize run₀.state 0 = b at h1 h2
    cases a; cases b
    cases h1; cases h2; rfl
  | succ k ih =>
    have h1 : run₂.ev (36 + k) = evs k := glue_ev run₁ 36 _ _ k
    have h2 : run₂.adv (36 + k) = stopAdv (stops k) :=
      (ite_eq_right (by omega) : run₂.adv (36 + k) = stopAdv (stops (36 + k - 36))).trans (by rw [Nat.add_sub_cancel_left])
    show (run₂.state (36 + k)).run _ _ (run₂.adv (36 + k)) (run₂.ev (36 + k)) = _
    rw [ih, h1, h2]; rfl

/-- A robot at rest, or on its way, has this target. -/
theorem aim_of {s : TState} {p : Fin 6 → P} (hA : At s p) (g : Fin 6 → Option P) (hg : ∀ j, s.phase j = ph (g j)) (i : Fin 6) :
    Two.aimBy program s i = (g i).getD (p i) := by
  unfold Two.aimBy
  rw [hg]
  cases g i with
  | none => exact congrArg (fun c => c.1.1) (hA i)
  | some z => rfl

/-- **The run up to time `80`**: the start of `CrossEnds` at time `6`, the fall at time `80`, and leader `2` never waits. -/
theorem cross_run : ∃ r : RRun, EAdmitted (axesAt dl) rw₀.1 r ∧
    (r.posAt 6 = plc (2 / 5) (2 / 5) top ∧ aimAt r 6 = plc far far top) ∧
    (r.posAt 80 = plc 0 (1 / 2) hLast ∧ aimAt r 80 = plc 0 (1 / 2) aims44) ∧
    ∀ u, 6 ≤ u → u ≤ 80 → r.posAt u (2 : Fin 6) 0 ≠ -(9 / 10) ∨ aimAt r u (2 : Fin 6) 0 ≠ -(9 / 10) := by
  have hs := glue_state run₂ 80 tailEv (fun _ => stopAdv 1)
  have hadm : EAdmitted (axesAt dl) rw₀.1 (glue run₂ 80 tailEv (fun _ => stopAdv 1)) := ⟨rfl, glue_fair run₂ 80 _,
    glue_adv run₂ 80 _ _ _ (glue_adv run₁ 36 _ _ _ (fun _ => stopAdv_ok dl _) fun _ => stopAdv_ok dl _) fun _ => stopAdv_ok dl 1⟩
  obtain ⟨r, hr⟩ : ∃ r : RRun, r = glue run₂ 80 tailEv (fun _ => stopAdv 1) := ⟨_, rfl⟩
  rw [← hr] at hs hadm
  have early : ∀ u ≤ 36, r.state u = run₁.state u := fun u hu =>
    (hs u (by omega)).trans (glue_state run₁ 36 _ _ u hu)
  have late : ∀ k ≤ 44, r.state (36 + k) = run₀.state k := fun k hk => (hs _ (by omega)).trans (late_state k)
  have pos : ∀ {t p} {s : TState}, r.state t = s → At s p → r.posAt t = p := fun {t p s} e hA => by
    funext i
    exact (congrArg (fun s : TState => (s.conf i).1.1) e).trans (congrArg (fun c => c.1.1) (hA i))
  have aim : ∀ {t : ℕ} {p : Fin 6 → P} {g : Fin 6 → Option P} {s : TState}, r.state t = s → At s p → (∀ j, s.phase j = ph (g j)) → ∀ i : Fin 6, aimAt r t i = (g i).getD (p i) :=
    fun {t p g s} e hA hg i => (congrArg (fun s : TState => Two.aimBy program s i) e).trans (aim_of hA g hg i)
  refine ⟨r, hadm, ⟨pos (early 6 (by norm_num)) s6.at_, funext fun i => ?_⟩, ⟨pos (late 44 le_rfl) t44.at_, funext fun i => ?_⟩,
    fun u h6 h80 => ?_⟩
  · refine (aim (early 6 (by norm_num)) s6.at_ s6.phase i).trans ?_
    fin_cases i <;> rfl
  · refine (aim (late 44 le_rfl) t44.at_ t44.phase i).trans ?_
    fin_cases i <;> rfl
  · rcases le_total u 36 with hu | hu
    · obtain ⟨p, hA, h | ⟨z, hz, h⟩⟩ := s36.till u hu h6
      · exact .inl (by rw [pos (early u hu) hA]; exact h)
      · refine .inr ?_
        have e : aimAt r u (2 : Fin 6) = z := (congrArg (fun s : TState => Two.aimBy program s 2) (early u hu)).trans
          (by unfold Two.aimBy; rw [hz])
        rw [e]; exact h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
      obtain ⟨a, b, h, ha, -, hA⟩ := t44.fine k (by omega)
      left
      rw [pos (late k (by omega)) hA]
      show (pt (-(1 / 2) - a) (h 2)) 0 ≠ _
      rw [pt_zero]
      intro e; linarith [ha.2]

/-! ## The start of `CrossEnds` -/

/-- Robots further left stay so for all places of the leaders. -/
theorem spot_lt {a b a' b' : ℝ} (ha : Ok a) (hb : Ok b) (ha' : Ok a') (hb' : Ok b') {i j : Fin 6} (h : i < j) :
    spotX a b i < spotX a' b' j := by
  have p1 := ha.1; have p2 := ha.2; have p3 := hb.1; have p4 := hb.2
  have q1 := ha'.1; have q2 := ha'.2; have q3 := hb'.1; have q4 := hb'.2
  fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | (norm_num [spotX]; done)
    | (norm_num [spotX]; linarith)

/-- **The start is a level row** with old targets of rule C. -/
theorem cross_row : RowPhase (plc (2 / 5) (2 / 5) top) (plc far far top) := by
  have p0 := far_pos
  have p1 := far_lt
  have hx : ∀ i, plc (2 / 5) (2 / 5) top i 0 = spotX (2 / 5) (2 / 5) i := fun i => pt_zero _ _
  have hg : ∀ i, plc far far top i 0 = spotX far far i := fun i => pt_zero _ _
  have hy : ∀ a b i, plc a b top i 1 = 1 / 10 := fun a b i => pt_one _ _
  refine ⟨-(5 / 2), 5 / 2, Equiv.refl _, by norm_num, fun i j => by rw [hy, hy], fun i => by rw [hy, hy], fun i j hij => ?_,
    fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have hij : i < j := hij
    rw [hx, hx, hg, hg]
    exact ⟨spot_lt ok_two ok_two ok_two ok_two hij, spot_lt ok_far ok_far ok_two ok_two hij,
      spot_lt ok_two ok_two ok_far ok_far hij, spot_lt ok_far ok_far ok_far ok_far hij⟩
  · rw [hx, hg]
    unfold Two.place
    fin_cases i
    · left; constructor <;> norm_num [spotX]
    · left; constructor <;> norm_num [spotX]
    · left; constructor <;> norm_num [spotX] <;> linarith
    · right; constructor <;> norm_num [spotX] <;> linarith
    · left; constructor <;> norm_num [spotX]
    · left; constructor <;> norm_num [spotX]
  · obtain rfl : i = 0 := Fin.ext hi
    exact hx 0
  · obtain rfl : i = 5 := Fin.ext hi
    exact hx 5

theorem cross_wide : 2 * ((1 : ℝ) * half rw₀.1.n) ≤ width rw₀.1 + 2 * height rw₀.1 := by
  have e0 : rw₀.1.start (0 : Fin 6) 0 = -(5 / 2) := pt_zero _ _
  have e5 : rw₀.1.start (5 : Fin 6) 0 = 5 / 2 := pt_zero _ _
  have bd : ∀ k, BddAbove (Set.range fun i => rw₀.1.start i k) := fun k => (Set.finite_range _).bddAbove
  have bd' : ∀ k, BddBelow (Set.range fun i => rw₀.1.start i k) := fun k => (Set.finite_range _).bddBelow
  have a : rw₀.1.start (5 : Fin 6) 0 ≤ ⨆ i, rw₀.1.start i 0 := le_ciSup (bd 0) (5 : Fin 6)
  have a' : ⨅ i, rw₀.1.start i 0 ≤ rw₀.1.start (0 : Fin 6) 0 := ciInf_le (bd' 0) (0 : Fin 6)
  have c : rw₀.1.start (0 : Fin 6) 1 ≤ ⨆ i, rw₀.1.start i 1 := le_ciSup (bd 1) (0 : Fin 6)
  have c' : ⨅ i, rw₀.1.start i 1 ≤ rw₀.1.start (0 : Fin 6) 1 := ciInf_le (bd' 1) (0 : Fin 6)
  have h6 : half rw₀.1.n = 5 / 2 := half_six
  unfold width height
  rw [h6]
  linarith

theorem cross_colours : ∃ i j, rw₀.1.col i ≠ rw₀.1.col j := by show ∃ i j, hue i ≠ hue j; decide

theorem cross_card : ((palette rw₀.1.col).card : ℝ) = 2 := by
  show ((palette hue).card : ℝ) = 2; rw [card_pal]; norm_num

/-- If a state is not clean, no earlier state was. -/
theorem cross_clean {r : RRun} (hr : EAdmitted (axesAt dl) rw₀.1 r) {N s : ℕ}
    (h : ¬ Clean 1 0 (r.posAt N) (aimAt r N) rw₀.1.col) (hs : s ≤ N) : ¬ Clean 1 0 (r.posAt s) (aimAt r s) rw₀.1.col := by
  intro hC
  have key : ∀ k, Clean 1 0 (r.posAt (s + k)) (aimAt r (s + k)) rw₀.1.col := fun k => by
    induction k with
    | zero => exact hC
    | succ k ih => exact clean_keeps dl (by norm_num) rw₀ r hr (by show 5 ≤ 6; norm_num) cross_colours 1 0 (s + k) ih
  have := key (N - s)
  rw [show s + (N - s) = N by omega] at this
  exact h this

/-- A robot on the way of leader `2` that is `2/5` outside has the abscissa `-9/10`. -/
theorem two_true {v : ℝ} (h : offs (-(5 / 2)) (fold 6 v) = 2 / 5) : v = -(9 / 10) := by
  rw [offs_l] at h
  rcases fold_vals v with ⟨h1, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;> linarith

/-- **One admitted run from a start of `CrossEnds` in which the start is never over near the row**: whenever it is over, some
robot is more than `9 = 3 κ + 3` below the row. -/
theorem cross_far : ∃ r : RRun, EAdmitted (axesAt dl) rw₀.1 r ∧ Framed 1 0 (r.posAt 6) (aimAt r 6) ∧
    RowPhase (r.posAt 6) (aimAt r 6) ∧ (∀ b l, Leads (placesAt r 1 0 6) b l →
      offs b (placesAt r 1 0 6 l).1 = 2 / 5 ∧ offs b (aimsAt r 1 0 6 l).1 = far) ∧
    ∀ T, ¬ SevenRowRest.OverNear r 1 0 6 T := by
  obtain ⟨r, hr, ⟨hp0, ha0⟩, ⟨hp, ha⟩, hF⟩ := cross_run
  have p1 := dep_gt
  have hδ : (0 : ℝ) < dl := by norm_num
  have h5 : 5 ≤ rw₀.1.n := by show 5 ≤ 6; norm_num
  have ho : ¬ Odd rw₀.1.n := not_odd_six
  have hFr : Framed 1 0 (r.posAt 6) (aimAt r 6) := by
    rw [hp0, ha0]
    exact ⟨one_pos, cellOf, fun j => ⟨cell_pos ok_two ok_two top j, cell_pos ok_far ok_far top j⟩⟩
  have fr : ∀ t ≥ 6, Framed 1 0 (r.posAt t) (aimAt r t) := p2_frame dl hδ rw₀ r hr h5 cross_colours 1 0 6 hFr
  have x0 : placesAt r 1 0 6 = fld (2 / 5) (2 / 5) top := by
    show shape 6 1 0 (r.posAt 6) = _
    rw [hp0]; exact shape_plc ok_two ok_two _
  have y0 : aimsAt r 1 0 6 = fld far far top := by
    show shape 6 1 0 (aimAt r 6) = _
    rw [ha0]; exact shape_plc ok_far ok_far _
  have x4 : placesAt r 1 0 80 = fld 0 (1 / 2) hLast := by
    show shape 6 1 0 (r.posAt 80) = _
    rw [hp]; exact shape_plc rg0.ok ok_half _
  have y4 : aimsAt r 1 0 80 = fld 0 (1 / 2) aims44 := by
    show shape 6 1 0 (aimAt r 80) = _
    rw [ha]; exact shape_plc rg0.ok ok_half _
  have i0 : Inner rw₀.1.n (placesAt r 1 0 80 (0 : Fin 6)).1 := by rw [x4]; exact inner_j (s := 0) (s' := 1 / 2) f0
  have i1 : Inner rw₀.1.n (placesAt r 1 0 80 (1 : Fin 6)).1 := by rw [x4]; exact inner_j (s := 0) (s' := 1 / 2) f1
  have hfall : Fall (-dep - 35 / 4) (-dep - 11 / 4) (placesAt r 1 0 80) (aimsAt r 1 0 80) (5 / 2) (3 : Fin 6) (0 : Fin 6) := by
    rw [x4, y4]; exact fall44
  refine ⟨r, hr, hFr, by rw [hp0, ha0]; exact cross_row, fun b l hl => ?_, ?_⟩
  · rw [x0] at hl ⊢
    rw [y0]
    refine ⟨lead_offs ok_two hl.1 hl.2, ?_⟩
    have hw : Wide (foldX far far l) b := by
      rcases lead_ok ok_two ok_two hl.1 hl.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Dodge.wide_l ok_far
      · exact Dodge.wide_r ok_far
    exact lead_offs ok_far hl.1 hw
  rintro T ⟨u, h6, -, hO, hN⟩
  rcases le_total 80 u with hu | hu
  · obtain ⟨i, hi⟩ := fall_far hδ hr ho h5 cross_colours (fr 80 (by norm_num)) (by rw [cross_card]; ring)
      ⟨(0 : Fin 6), (1 : Fin 6), i0, i1, by show hue 0 ≠ hue 1; decide⟩ hfall hu hO
    have hi : (r.posAt u i 1 - 0) / 1 ≤ -dep - 35 / 4 := hi
    have a := (abs_le.1 (hN i).1).1
    have e0 : r.posAt 6 i 1 = 1 / 10 := by rw [hp0]; exact pt_one _ _
    rw [cross_card, e0] at a
    linarith
  · have nc : ¬ Clean 1 0 (r.posAt 80) (aimAt r 80) rw₀.1.col := fun hC => by
      have hN : |(placesAt r 1 0 80 (3 : Fin 6)).1 - 5 / 2| < 1 / 3 :=
        ((Six.Service.clean_iff h5 cross_colours rw₀.2.2.2).1 hC).2.1 _ _ hfall.out.1
      rw [← offs_abs] at hN
      linarith [le_abs_self (offs (5 / 2) (placesAt r 1 0 80 (3 : Fin 6)).1), hfall.out.2.1]
    rcases hO with hO | hO | hO
    · exact cross_clean hr nc hu hO
    · obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr h5 cross_colours hFr
      have l6 : Leads (placesAt r 1 0 6) (-(5 / 2)) (2 : Fin 6) := by
        rw [x0]; exact ⟨base_l, Dodge.wide_l ok_two⟩
      have lu : Leads (placesAt r 1 0 u) (-(5 / 2)) (2 : Fin 6) := same_lead h5 (hc 6 le_rfl) (hc u h6) l6
      obtain ⟨⟨a, a'⟩, -⟩ := hO _ _ lu
      have a : offs (-(5 / 2)) (fold 6 ((r.posAt u (2 : Fin 6) 0 - 0) / 1)) = 2 / 5 := a
      have a' : offs (-(5 / 2)) (fold 6 ((aimAt r u (2 : Fin 6) 0 - 0) / 1)) = 2 / 5 := a'
      have a := two_true a
      have a' := two_true a'
      rw [sub_zero, div_one] at a a'
      exact (hF u h6 hu).elim (fun h => h a) fun h => h a'
    · obtain ⟨H, hH⟩ := homing_lasts hδ hr ho h5 cross_colours (fr u h6) hu hO fun t _ ht => cross_clean hr nc ht
      have e := (hH _ i0).trans (hH _ i1).symm
      rw [x4] at e
      have e : -dep - 11 / 4 = -dep - 3 / 2 := e
      linarith

/-! ## The refutation -/

/-- **`CrossEnds` of `SevenRowEven` is false**: the bound `3 κ + 3` on the way down is too small. -/
theorem not_crossEnds : ¬ SevenRowEven.CrossEnds := by
  rintro ⟨C, H⟩
  obtain ⟨r, hr, hFr, hR, hl, hno⟩ := cross_far
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C * epochs dl rw₀.1) 6
  obtain ⟨e, he⟩ := hFr.2
  obtain ⟨b, l, h⟩ := lead_ex (x := placesAt r 1 0 6) (e := e) (by show 5 ≤ 6; norm_num) fun j => (he j).1
  refine hno T (H dl (by norm_num) rw₀ (by show 5 ≤ 6; norm_num) not_odd_six cross_colours r hr 1 0 6 hFr hR
    ⟨b, l, h, by rw [(hl b l h).1]; norm_num, by rw [(hl b l h).2]; exact far_pos⟩ (fun b l h => ?_)
    ⟨b, l, h, by rw [(hl b l h).2]; exact far_lt.ne⟩ cross_wide T hT)
  unfold SevenRowEven.Meets
  rw [(hl b l h).1, sub_self, zero_mul]

end SevenRowCross
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
