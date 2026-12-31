module

public import MobilityMatters.Survey.Separation.Async.SevenNoSink
public import MobilityMatters.Survey.Separation.Async.SevenManyLooks

@[expose] public section

/-!
# Seventh revision for `separation/async`: `QuietEnds` for odd `n`

Hub task 7198.  This is about OUR REVISED PROGRAM (`Revised.Three.Four.Five.Six.Seven.program`), never about the printed
one.  No survey row is booked by this file, and it proves no time bound for the survey.

Source: [Flocchini2025Separation], Theorem 2 (pp. 186-189), the result our program is meant for.  The statement `SevenStartEnds.QuietEnds` and the count of epochs are ours, not the source's.

## The statement

`QuietEnds`: a stretch of `C * size` epochs in which no *Look* of a leader has a good view ends the start (`Over`).

## What is proved, for odd `n`

For odd `n` there is one base column, `0`, and one leader, the middle one.

* `rule_zero`: each *Look* of the middle leader without a good view is a break (`Goes`): out to `1/2`, sideways to `2/5`, or
  straight down to `2κ + 2` below the lowest follower.
* `noWait_of`: before the start is over there is no complete break (from `SevenManyLooks.trueBreaks_odd`).
* `Solo.mono_run`: the leader never comes back inside, and never goes up.
* `Solo.quiet_far`, `Solo.quiet_low`: from `1/3` off the middle column, or `κ + 1` below one follower, no follower gets a new
  target any more.
* `Solo.sink`: while the leader is on the middle column, some follower does not sink at all.
* `Solo.phase`, `Solo.ends_quiet`, `Solo.breaks`: the count of the phases.
* `quiet_run`: the conclusion of `QuietEnds` for each run with odd `n` that keeps the bounds of `Span`, with `C = 267`.

## Status

| Statement | Status | Hypotheses |
|---|---|---|
| `quiet_run` (one run, odd `n`) | proved | `hS`: the bounds of `Span` hold in this run up to `T` |
| `quietEnds_odd : SpanOdd → QuietEndsOdd` | proved | `SpanOdd` |
| `quietEnds_of` : `QuietEnds` | proved from its hypotheses | `SpanOdd`, and `QuietEnds` for even `n` |
| `SpanOdd` (`Span` for odd `n`) | STATED ONLY here; its text is PROVED later, with no hypothesis (`SevenSpanMid.spanOdd`, task 7207) | |
| `QuietEnds` for even `n` | OPEN, not treated here | |

`QuietEnds` itself is neither proved nor refuted here.  The full `Span` is FALSE (`SevenLowLooks.not_span`, a run with `n = 6`), so
a theorem from the full `Span` would be vacuous; that is why the hypothesis here is `SpanOdd`, which that run does not refute.
`SpanOdd` was open when this file was written; its text is now proved (`SevenSpanMid.spanOdd`, task 7207).  No search and no simulation was run for this file.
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

namespace SevenQuiet

open Settle (Cells facts_of lt_mix mix_lt le_mix mix_le)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (Stay)
open SevenMixed (Turn Snd Moved)
open SevenNoSink (Moves last_move looks_same mix_mem uIcc_diff)

/-! ## One *Look* of the middle leader -/

section units

theorem offs0 (u : ℝ) : offs 0 u = |u| := by unfold offs; rw [ite_eq_left rfl]

theorem abs_mix {u v β : ℝ} (h : 0 ≤ u * v) (b0 : 0 ≤ β) (b1 : β ≤ 1) : |u + β * (v - u)| = |u| + β * (|v| - |u|) := by
  have := SevenOver.offs_mix (b := 0) (fun _ => h) b0 b1
  rwa [offs0, offs0, offs0] at this

theorem abs_sub_al {u v : ℝ} (h : 0 ≤ u * v) : |v - u| = |(|v| - |u|)| := by
  rcases mul_nonneg_iff.1 h with ⟨a, a'⟩ | ⟨a, a'⟩
  · rw [abs_of_nonneg a, abs_of_nonneg a']
  · rw [abs_of_nonpos a, abs_of_nonpos a', ← abs_neg]; congr 1; ring

/-- On the way to a target between the place and `2/5` the gap to `2/5` does not grow. -/
theorem gap_mix {p q β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : (2 / 5 ≤ q ∧ q ≤ p) ∨ (p ≤ q ∧ q ≤ 2 / 5)) :
    |p + β * (q - p) - 2 / 5| ≤ |p - 2 / 5| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith [le_mix b0 b1 (h1.trans h2) h1]), abs_of_nonneg (by linarith)]
    linarith [mix_le b0 b1 le_rfl h2]
  · rw [abs_of_nonpos (by linarith [mix_le b0 b1 (h1.trans h2) h2]), abs_of_nonpos (by linarith)]
    linarith [le_mix b0 b1 le_rfl h1]

/-- A target nearer to `2/5` by `ρ` makes the gap smaller by `ρ/2` or more. -/
theorem gap_look {p q ρ : ℝ} (hρ : 0 < ρ) (h : (p + ρ ≤ q ∧ q ≤ 2 / 5) ∨ (2 / 5 ≤ q ∧ q + ρ ≤ p)) :
    |q - 2 / 5| + ρ / 2 ≤ |p - 2 / 5| := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem way_one (a z : ℝ × ℝ) : partWay a z 1 = z := by
  unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- A way at one height: finished, or at least `ρ` long. -/
theorem side_step {a t z : ℝ × ℝ} {β ρ : ℝ} (hρ : 0 < ρ) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : 0 ≤ a.1 * t.1) (h2 : t.2 = a.2)
    (hz : z = partWay a t β) (hd : β = 1 ∨ ρ ^ 2 ≤ Service.sqDist a z) :
    z = t ∨ (z.2 = a.2 ∧ |z.1| = |a.1| + β * (|t.1| - |a.1|) ∧ ρ ≤ β * |(|t.1| - |a.1|)|) := by
  have e1 : z.1 = a.1 + β * (t.1 - a.1) := by rw [hz]; rfl
  have e2 : z.2 = a.2 := by rw [hz]; show a.2 + β * (t.2 - a.2) = a.2; rw [h2]; ring
  rcases hd with hd | hd
  · left; rw [hz, hd, way_one]
  · refine .inr ⟨e2, by rw [e1, abs_mix h b0 b1], ?_⟩
    have e3 : Service.sqDist a z = (β * (t.1 - a.1)) ^ 2 := by unfold Service.sqDist; rw [e1, e2]; ring
    rw [e3] at hd
    have := sq_le_sq.1 hd
    rwa [abs_of_pos hρ, abs_mul, abs_of_nonneg b0, abs_sub_al h] at this

/-- A way straight down: finished, or at least `ρ` long. -/
theorem down_step {a t z : ℝ × ℝ} {β ρ : ℝ} (hρ : 0 < ρ) (b0 : 0 ≤ β) (h1 : t.1 = a.1) (h2 : t.2 ≤ a.2)
    (hz : z = partWay a t β) (hd : β = 1 ∨ ρ ^ 2 ≤ Service.sqDist a z) : z = t ∨ (z.1 = a.1 ∧ z.2 ≤ a.2 - ρ) := by
  have e1 : z.1 = a.1 := by rw [hz]; show a.1 + β * (t.1 - a.1) = a.1; rw [h1]; ring
  have e2 : z.2 = a.2 + β * (t.2 - a.2) := by rw [hz]; rfl
  rcases hd with hd | hd
  · left; rw [hz, hd, way_one]
  · refine .inr ⟨e1, ?_⟩
    have e3 : Service.sqDist a z = (β * (a.2 - t.2)) ^ 2 := by unfold Service.sqDist; rw [e1, e2]; ring
    rw [e3] at hd
    have := sq_le_sq.1 hd
    rw [abs_of_pos hρ, abs_of_nonneg (mul_nonneg b0 (sub_nonneg.2 h2))] at this
    rw [e2]; linarith

/-- **What the break does to the middle leader** at `a`: the new target is `z`; `w` is the least height of a follower. -/
def Goes (ρ κ : ℝ) (a : ℝ × ℝ) (w : ℝ) (z : ℝ × ℝ) : Prop :=
  0 ≤ a.1 * z.1 ∧
  ((w + 1 / 10 < a.2 ∧ |a.1| ≤ 2 / 5 ∧ z.2 = a.2 ∧ |a.1| ≤ |z.1| ∧ (1 / 2 ≤ |z.1| ∨ |a.1| + ρ ≤ |z.1|)) ∨
   (a.2 ≤ w - 2 * κ - 2 ∧ z.2 = a.2 ∧ (|z.1| = 2 / 5 ∨ (|a.1| + ρ ≤ |z.1| ∧ |z.1| ≤ 2 / 5) ∨
      (2 / 5 ≤ |z.1| ∧ |z.1| + ρ ≤ |a.1|))) ∨
   (w - 2 * κ - 2 < a.2 ∧ z.1 = a.1 ∧ z.2 ≤ a.2 ∧ (z.2 = w - 2 * κ - 2 ∨ z.2 ≤ a.2 - ρ)))

/-- The target is on the side of the leader, not further inside than it or than `2/5`, and not higher. -/
def Ahead (p q : ℝ × ℝ) : Prop := 0 ≤ p.1 * q.1 ∧ min (2 / 5) |p.1| ≤ |q.1| ∧ q.2 ≤ p.2

theorem Goes.ahead {ρ κ w : ℝ} {a z : ℝ × ℝ} (hρ : 0 < ρ) (h : Goes ρ κ a w z) : Ahead a z := by
  refine ⟨h.1, ?_⟩
  have k1 := min_le_left (2 / 5) |a.1|
  have k2 := min_le_right (2 / 5) |a.1|
  rcases h.2 with ⟨-, -, h1, h2, -⟩ | ⟨-, h1, h2 | ⟨h2, -⟩ | ⟨h2, -⟩⟩ | ⟨-, h1, h2, -⟩
  · exact ⟨k2.trans h2, h1.le⟩
  · exact ⟨by rw [h2]; exact k1, h1.le⟩
  · exact ⟨by linarith, h1.le⟩
  · exact ⟨k1.trans h2, h1.le⟩
  · exact ⟨by rw [h1]; exact k2, h2⟩

theorem Ahead.mix {p q : ℝ × ℝ} (h : Ahead p q) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Ahead (partWay p q β) q ∧ min (2 / 5) |p.1| ≤ |(partWay p q β).1| ∧ (partWay p q β).2 ≤ p.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : |(partWay p q β).1| = |p.1| + β * (|q.1| - |p.1|) := abs_mix h1 b0 b1
  have k2 := min_le_right (2 / 5) |p.1|
  refine ⟨⟨?_, ?_, ?_⟩, by rw [e]; exact le_mix b0 b1 k2 h2, mix_le b0 b1 le_rfl h3⟩
  · have : (partWay p q β).1 * q.1 = (1 - β) * (p.1 * q.1) + β * (q.1 * q.1) := by unfold partWay; simp only; ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg b0 (mul_self_nonneg _))
  · rw [e]
    rcases le_or_gt (2 / 5) |q.1| with h | h
    · exact (min_le_left _ _).trans h
    · have h5 : |p.1| ≤ |q.1| := (min_le_iff.1 h2).resolve_left (not_le.2 h)
      exact (min_le_right _ _).trans (mix_le b0 b1 h5 le_rfl)
  · exact le_mix b0 b1 h3 le_rfl

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i l : Fin n} {z : ℝ × ℝ}

/-- **One *Look* of the middle leader** in a view that is no homecoming, no complete break and not sound. -/
theorem rule_zero (hn : 5 ≤ n) (ho : Odd n) (hc : Cells x e) (hl : Leads x 0 i) (hρ : 0 < ρ) (hT : Turn col x i ρ z)
    (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) :
    ∃ w, (∃ g, Inner n (x g).1 ∧ (x g).2 = w) ∧ (∀ g, Inner n (x g).1 → w ≤ (x g).2) ∧
      Goes ρ (palette col).card (x i) w z := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu 0 hl.1)
  obtain rfl : b' = 0 := (base_odd ho).1 hb'
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hSo⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hSo
    have h := Length.sound_down (-(x i).2) hSo
    rwa [back] at h
  have hlow' : ∀ g, Inner n (x g).1 → w + (x i).2 ≤ (x g).2 := fun g hg => by
    have hgi : g ≠ i := fun h => hg 0 hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
    change w ≤ (x g).2 - (x i).2 at this
    linarith
  refine ⟨w + (x i).2, ?_, hlow', ?_⟩
  · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    exact ⟨j, h2, by rw [← hqw]; show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ × ℝ, t' = (t.1, t.2 + (x i).2) := ⟨_, rfl⟩
  rw [← ht'] at hz
  have side : 0 ≤ (x i).1 * t'.1 → 0 ≤ (x i).1 * z.1 := fun h => by
    have : (x i).1 * z.1 = (1 - β) * ((x i).1 * (x i).1) + β * ((x i).1 * t'.1) := by rw [hz]; unfold partWay; simp only; ring
    rw [this]
    exact add_nonneg (mul_nonneg (by linarith) (mul_self_nonneg _)) (mul_nonneg b0 h)
  have half1 : |(0 : ℝ) + outward σ 0 (x i).1 / 2| = 1 / 2 := by
    have := Settle.outward_abs (b := 0) (u := (x i).1) hσ (x := 1 / 2) (by norm_num)
    rwa [sub_zero, mul_one_div] at this
  have half2 : 0 ≤ (x i).1 * (0 + outward σ 0 (x i).1 / 2) := by
    have := Settle.outward_side (b := 0) (σ := σ) (u := (x i).1) (x := 1 / 2) (by norm_num) rfl
    rwa [mul_one_div] at this
  have two1 : |(0 : ℝ) + outward σ 0 (x i).1 * (2 / 5)| = 2 / 5 := by
    have := Settle.outward_abs (b := 0) (u := (x i).1) hσ (x := 2 / 5) (by norm_num)
    rwa [sub_zero] at this
  have two2 := Settle.outward_side (b := 0) (σ := σ) (u := (x i).1) (x := 2 / 5) (by norm_num) rfl
  -- out to `1/2`
  have out : t = (0 + outward σ 0 (x i).1 / 2, 0) → w + 1 / 10 < 0 → |(x i).1| ≤ 2 / 5 →
      Goes ρ (palette col).card (x i) (w + (x i).2) z := fun h h1 h2 => by
    have a1 : |t'.1| = 1 / 2 := by rw [ht', h]; exact half1
    have a2 : 0 ≤ (x i).1 * t'.1 := by rw [ht', h]; exact half2
    have a3 : t'.2 = (x i).2 := by rw [ht', h]; exact zero_add _
    refine ⟨side a2, .inl ⟨by linarith, h2, ?_⟩⟩
    rcases side_step hρ b0 b1 a2 a3 hz hd with h | ⟨h3, h4, h5⟩
    · rw [h, a1]; exact ⟨a3, by linarith, .inl le_rfl⟩
    · rw [a1] at h4 h5
      rw [abs_of_nonneg (by linarith)] at h5
      exact ⟨h3, by linarith, .inr (by linarith)⟩
  unfold BreakAt at hB
  simp only [offs0] at hB
  rcases hB with ⟨h, ⟨⟨l, -, b'', hb'', hne, -⟩, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨h5, ht⟩⟩⟩ | ⟨h, ⟨h5, ht⟩ | ⟨h5, ⟨h6, ht⟩ | ⟨-, ht⟩⟩⟩
  · exact absurd ((base_odd ho).1 hb'') hne
  · refine absurd ⟨(x i).2, fun β j hj => ?_, fun f hf => by linarith [hlow' f hf]⟩ hW
    obtain rfl := (base_odd ho).1 hj.1
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    exact ⟨by rw [offs0]; exact h, rfl⟩
  · exact out ht (not_le.1 h5) h.le
  · have a1 : |t'.1| = 2 / 5 := by rw [ht', ht]; exact two1
    have a2 : 0 ≤ (x i).1 * t'.1 := by rw [ht', ht]; exact two2
    have a3 : t'.2 = (x i).2 := by rw [ht', ht]; exact zero_add _
    refine ⟨side a2, .inr (.inl ⟨by linarith, ?_⟩)⟩
    rcases side_step hρ b0 b1 a2 a3 hz hd with h | ⟨h3, h4, h6⟩
    · rw [h, a1]; exact ⟨a3, .inl rfl⟩
    · rw [a1] at h4 h6
      refine ⟨h3, .inr ?_⟩
      rcases le_total |(x i).1| (2 / 5) with h7 | h7
      · rw [abs_of_nonneg (by linarith)] at h6
        exact .inl ⟨by linarith, by nlinarith⟩
      · rw [abs_of_nonpos (by linarith)] at h6
        exact .inr ⟨by nlinarith, by linarith⟩
  · exact out ht (by linarith [h6.2]) h6.1.le
  · have a1 : t'.1 = (x i).1 := by rw [ht', ht]
    have a2 : t'.2 = w + (x i).2 - 2 * (palette col).card - 2 := by rw [ht', ht]; simp only; ring
    have a3 := not_le.1 h5
    have a4 : t'.2 ≤ (x i).2 := by rw [a2]; linarith
    refine ⟨side (by rw [a1]; exact mul_self_nonneg _), .inr (.inr ⟨by linarith, ?_⟩)⟩
    rcases down_step hρ b0 a1 a4 hz hd with h | ⟨h1, h2⟩
    · rw [h]; exact ⟨a1, a4, .inl a2⟩
    · exact ⟨h1, by linarith, .inr h2⟩

/-- **What a *Look* that moves follower `i` to `z` has read** while the middle leader `l` is on its base column: the reading
`Ξ`, and `c` for the own colour.  All followers are on their rows or at most `1/4` below; and with the true colour a robot
goes down only if it has the colour of the leader and is a closest one. -/
structure Rd (col : Fin n → Fin m) (l : Fin n) (x : Fin n → ℝ × ℝ) (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (c : Fin m) : Prop where
  mem : c ∈ palette col
  other : ∀ j, Inner n (x j).1 → j ≠ i → Ξ - 1 / 4 ≤ (x j).2 + rk (palette col) (col j) + 1 / 2 ∧
    (x j).2 + rk (palette col) (col j) + 1 / 2 ≤ Ξ
  own : Ξ - 1 / 4 ≤ (x i).2 + rk (palette col) c + 1 / 2 ∧ (x i).2 + rk (palette col) c + 1 / 2 ≤ Ξ
  goal : Ξ - 1 / 4 ≤ z.2 + rk (palette col) c + 1 / 2 ∧ z.2 + rk (palette col) c + 1 / 2 ≤ Ξ
  down : c = col i → (x i).2 ≤ z.2 ∨ (col i = col l ∧ ∀ k, Inner n (x k).1 → col k = col i → |(x i).1| ≤ |(x k).1|)

/-- **Every *Look* that moves a follower**, for odd `n`: a signal of the leader, or a `Rd`. -/
theorem foll_odd (hn : 5 ≤ n) (ho : Odd n) (hc : Cells x e) (hi : Inner n (x i).1) (hT : Turn col x i ρ z)
    (hW : ¬ ∃ h, WaitX x h) (hz : z ≠ x i) (hl : Leads x 0 l) :
    ((x l).1 ≠ 0 ∧ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).1 = (sig n (palette col).card 0 Ξ (x i).1 k).1) ∨
      ((x l).1 = 0 ∧ ∃ Ξ c, Rd col l x i z Ξ c) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd hi hu
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c₀, hcK₀, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c₀) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hNear : ∀ q ∈ Q, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b := fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have hT : tidy n Q = Q := tidy_eq hNear
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  have hcol : OnCol n (x i).1 := by
    rcases hc i with ⟨hb', hw'⟩ | ⟨-, e'⟩
    · exact absurd hw' (hi _ hb')
    · exact ⟨e i, (e i).isLt, e'⟩
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hnear, Ξ, k, ⟨hsig, k1, k2, ho₁, -, -⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, ⟨-, c, hcK, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal
    obtain rfl := (base_odd ho).1 hb₁
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    have hj : Leads x 0 j := ⟨hb₁, wide_of_near hnear⟩
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    have hsig' : (x j).1 = (sig n (palette col).card 0 Ξ (x i).1 k).1 := by
      have h := congrArg Prod.fst hsig
      exact h
    exact .inl ⟨fun h => SevenMixed.sig_off hb₁ hcol ho₁ hi.foll k1 k2 (hsig'.symm.trans h), Ξ, k, k1, k2, hsig'⟩
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  -- the final phase
  have hon : (x l).1 = 0 := by
    by_contra hne
    exact hno ⟨0, hl.1, _, hQ.mem (hli hl), hl.2, hne⟩
  refine .inr ⟨hon, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Function.update col i c := ⟨_, rfl⟩
  have ai : a i = c := by rw [ha, Function.update_self]
  have aj : ∀ {j}, j ≠ i → a j = col j := fun h => by rw [ha, Function.update_of_ne h]
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), c) Q := ⟨_, rfl⟩
  rw [← hWd] at hR hRep
  have mem : ∀ j, ((((x j).1, (x j).2 - (x i).2) : ℝ × ℝ), a j) ∈ W := fun j => by
    rw [hWd]
    by_cases hj : j = i
    · subst hj; rw [ai, sub_self]; exact Finset.mem_insert_self _ _
    · rw [aj hj]; exact Finset.mem_insert_of_mem (hQ.mem hj)
  have all : ∀ q ∈ W, ∃ j, q = (((x j).1, (x j).2 - (x i).2), a j) := fun q hq => by
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, by rw [ai, sub_self]⟩
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact ⟨j, by rw [aj hj]; rfl⟩
  have offe : ∀ j, off (palette col) Ξ (((x j).1, (x j).2 - (x i).2), a j) =
      (x j).2 + rk (palette col) (a j) + 1 / 2 - (Ξ + (x i).2) := fun j => by
    unfold off row; simp only; ring
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hR
  have lev : ∀ j, Inner n (x j).1 → Ξ + (x i).2 - 1 / 4 ≤ (x j).2 + rk (palette col) (a j) + 1 / 2 ∧
      (x j).2 + rk (palette col) (a j) + 1 / 2 ≤ Ξ + (x i).2 := fun j hj => by
    obtain ⟨h1, h2⟩ := hP _ (mem j) hj.foll
    have h1 := abs_le.1 h1
    rw [offe] at h1 h2
    refine ⟨by linarith [h1.1], ?_⟩
    by_contra h
    obtain ⟨β', hb', -, ⟨h3, -⟩ | ⟨-, h3⟩⟩ := h2 fun h' => h (by linarith)
    · rw [offe] at h3; exact h (by linarith)
    · refine h3 ?_
      rw [(base_odd ho).1 hb']
      show 0 ≤ (x j).1 * 0
      rw [mul_zero]
  have li := lev i hi
  rw [ai] at li
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have oth : ∀ j, Inner n (x j).1 → j ≠ i → Ξ + (x i).2 - 1 / 4 ≤ (x j).2 + rk (palette col) (col j) + 1 / 2 ∧
      (x j).2 + rk (palette col) (col j) + 1 / 2 ≤ Ξ + (x i).2 := fun j hj h => by rw [← aj h]; exact lev j hj
  refine ⟨Ξ + (x i).2, c, ?_⟩
  rcases hRep with ⟨⟨h, -⟩, -⟩ | ⟨-, ⟨⟨⟨γ, hγ⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨hno', ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ho h
  · -- a last signal
    have et : t.2 = Ξ - (rk (palette col) c + 1 / 2) - 1 / 4 := by rw [ht]; rfl
    refine ⟨hcK, oth, li, ⟨by rw [ez, et]; nlinarith [li.1, li.2], by rw [ez, et]; nlinarith [li.1, li.2]⟩, fun hci => .inr ?_⟩
    obtain ⟨hβ, hcl, q, hq, h1, h2, -⟩ := hγ
    obtain rfl := (base_odd ho).1 hβ
    obtain ⟨j, rfl⟩ := all q hq
    have hj : Leads x 0 j := ⟨hβ, by
      change (x j).1 = 0 at h1
      rw [h1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    have h2 : a j = c := h2
    rw [aj (hli hl)] at h2
    refine ⟨hci.symm.trans h2.symm, fun k hk hkc => ?_⟩
    have := hcl _ (mem k) hk.foll (by
      show a k = c
      by_cases hki : k = i
      · subst hki; exact ai
      · rw [aj hki, hkc, hci])
    change |(x i).1 - 0| ≤ |(x k).1 - 0| at this
    rwa [sub_zero, sub_zero] at this
  · refine absurd ⟨γ, hγ, ?_⟩ hno'
    rw [(base_odd ho).1 hγ.1]
    show 0 ≤ (x i).1 * 0
    rw [mul_zero]
  · exact absurd ht stay
  · -- back to the row
    have et : t.2 = Ξ - (rk (palette col) c + 1 / 2) := by rw [ht]; rfl
    refine ⟨hcK, oth, li, ⟨by rw [ez, et]; nlinarith [li.1, li.2], by rw [ez, et]; nlinarith [li.1, li.2]⟩, fun _ => .inl ?_⟩
    rw [ez, et]
    nlinarith [li.1, li.2, mul_nonneg b0 (by linarith [li.2] : 0 ≤ Ξ - (rk (palette col) c + 1 / 2))]

/-- A follower on each column between the bases. -/
theorem pick (hn : 5 ≤ n) (ho : Odd n) (hc : Cells x e) {v : ℝ} (hv : v ≠ 0) (k : ℕ) (hk : k < n) (h : (k : ℝ) - half n = v) :
    ∃ g, Inner n (x g).1 ∧ (x g).1 = v := by
  have h' := hc (e.symm ⟨k, hk⟩)
  rw [Equiv.apply_symm_apply] at h'
  have hnb : ¬ Base n ((k : ℝ) - half n) := fun hb => hv (h.symm.trans ((base_odd ho).1 hb))
  rcases id h' with ⟨hb', -⟩ | ⟨-, e'⟩
  · exact absurd hb' hnb
  · exact ⟨_, inner_of_fcol hn hnb h', e'.trans h⟩

/-- Followers on the columns `1`, `-1`, `2`, `-2`. -/
theorem four (hn : 5 ≤ n) (ho : Odd n) (hc : Cells x e) : ∃ g₁ g₂ g₃ g₄, (Inner n (x g₁).1 ∧ (x g₁).1 = 1) ∧
    (Inner n (x g₂).1 ∧ (x g₂).1 = -1) ∧ (Inner n (x g₃).1 ∧ (x g₃).1 = 2) ∧ Inner n (x g₄).1 ∧ (x g₄).1 = -2 := by
  obtain ⟨h, hh⟩ := ho
  have hh2 : 2 ≤ h := by omega
  have e1 : half n = h := by unfold half; rw [hh]; push_cast; ring
  obtain ⟨g₁, h1⟩ := pick (x := x) (v := 1) hn ⟨h, hh⟩ hc (by norm_num) (h + 1) (by omega) (by rw [e1]; push_cast; ring)
  obtain ⟨g₂, h2⟩ := pick (x := x) (v := -1) hn ⟨h, hh⟩ hc (by norm_num) (h - 1) (by omega)
    (by rw [e1, Nat.cast_sub (by omega)]; push_cast; ring)
  obtain ⟨g₃, h3⟩ := pick (x := x) (v := 2) hn ⟨h, hh⟩ hc (by norm_num) (h + 2) (by omega) (by rw [e1]; push_cast; ring)
  obtain ⟨g₄, h4⟩ := pick (x := x) (v := -2) hn ⟨h, hh⟩ hc (by norm_num) (h - 2) (by omega)
    (by rw [e1, Nat.cast_sub hh2]; push_cast; ring)
  exact ⟨g₁, g₂, g₃, g₄, h1, h2, h3, h4⟩

end units

/-! ## A run with odd `n` -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n}

theorem looks_in {u v : ℕ} (h : r.EpochsBetween 1 u v) (i : Fin w.1.n) : ∃ a, u ≤ a ∧ a < v ∧ r.Looks a i := by
  obtain ⟨v', ⟨-, h⟩, hv⟩ := h
  have hv : v' ≤ v := hv
  obtain ⟨a, a', h1, h2, h3, h4, -⟩ := h i
  exact ⟨a, h1, by omega, h4⟩

/-- The setting: an admitted run with odd `n`, the cells `e` of the robots, and the middle leader `l`. -/
structure Solo (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) : Prop where
  pos : 0 < δ
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  odd : Odd w.1.n
  stay : ∀ t, Stay r α c e t
  lead : ∀ t, Leads (plc r α c t) 0 l

/-- No break is complete up to time `T`. -/
def NoWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (T : ℕ) : Prop := ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h

/-- Every *Look* of the leader from `s` to `T` is a break. -/
def Breaking (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t < T → r.Looks t l → ∃ v, (∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = v) ∧
    (∀ g, Inner w.1.n (plc r α c t g).1 → v ≤ (plc r α c t g).2) ∧
    Goes (δ / α) (palette w.1.col).card (plc r α c t l) v (tgt r α c (t + 1) l)

/-- No follower gets a new target from `u` to `T`. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (T u : ℕ) : Prop :=
  ∀ t, u ≤ t → t < T → ∀ g, Inner w.1.n (plc r α c t g).1 → r.Looks t g → tgt r α c (t + 1) g = plc r α c t g

namespace Solo

variable (D : Solo r α c e l)

include D

theorem cells (t : ℕ) : Cells (plc r α c t) e := fun j => ((D.stay t).2 j).1

theorem step_pos : 0 < δ / α := div_pos D.pos (D.stay 0).1

theorem inner {t : ℕ} (t' : ℕ) {g : Fin w.1.n} (h : Inner w.1.n (plc r α c t g).1) : Inner w.1.n (plc r α c t' g).1 :=
  Settle.same_inner D.n5 (D.cells t) (D.cells t') h

theorem column {t : ℕ} (t' : ℕ) {g : Fin w.1.n} (h : Inner w.1.n (plc r α c t g).1) :
    (plc r α c t' g).1 = (plc r α c t g).1 :=
  (Settle.inner_at D.n5 (D.cells t') (D.inner t' h)).trans (Settle.inner_at D.n5 (D.cells t) h).symm

theorem third {t : ℕ} {β : ℝ} {j : Fin w.1.n} (h : Leads (plc r α c t) β j) : β = 0 ∧ j = l := by
  obtain rfl := (base_odd D.odd).1 h.1
  exact ⟨rfl, SevenSpan.lead_one D.n5 (D.cells t) h (D.lead t)⟩

theorem look {t : ℕ} {i : Fin w.1.n} (h : r.Looks t i) : tgt r α c t i = plc r α c t i ∧
    plc r α c (t + 1) = plc r α c t ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := by
  have hFr := (D.stay t).framed
  have hx := hFr.inj D.n5
  have he := (D.stay t).2
  have hα := (D.stay t).1
  obtain ⟨z, σ, d, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, hd, hD⟩ :=
    (run_event D.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 i h
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units D.n5 D.two hFr (fun i => (he i).1) hv hσ hD
  refine ⟨by unfold plc tgt shape; rw [hi], by unfold plc; rw [hp], Q, σ, β, s, hσ, hQ, hs, b0, b1, ?_, hd.imp_right fun hd => ?_⟩
  · have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 d) β := by
      unfold plc tgt shape
      rw [hg, Function.update_self]
      exact shape_mix D.n5 (e i).isLt (he i).1 hcD b0 b1 hz
    rw [e1, ← eD]
    congr 1
    unfold plc shape spot
    refine Prod.ext rfl ?_
    simp only; ring
  · have cz : FCol w.1.n (e i) (fold w.1.n ((z 0 - c) / α)) := by
      rw [hz 0]; exact plane_between D.n5 hα (he i).1 hcD (on_way b0 b1)
    have h5 := Service.sqDist_spot (h := 0) D.n5 (e i).isLt D.pos.le (he i).1 cz hd
    have h6 : spot w.1.n α c 0 z = tgt r α c (t + 1) i := by
      unfold tgt shape; rw [hg, Function.update_self]
    rw [h6] at h5
    exact h5

theorem one (t : ℕ) (i : Fin w.1.n) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
      tgt r α c (t + 1) i = tgt r α c t i) ∨
    (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) = plc r α c t) := by
  by_cases hl : r.Looks t i
  · exact .inr ⟨hl, (D.look hl).1, (D.look hl).2.1⟩
  have ht : tgt r α c (t + 1) i = tgt r α c t i := by
    have : aimAt r (t + 1) i = aimAt r t i := by
      by_contra h; exact hl (SevenMixed.looks_of_change D.adm h)
    unfold tgt shape; rw [this]
  have still : plc r α c (t + 1) i = plc r α c t i →
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
        tgt r α c (t + 1) i = tgt r α c t i := fun h =>
    ⟨0, le_rfl, zero_le_one, by rw [h]; unfold partWay; simp, ht⟩
  refine .inl ?_
  rcases SevenTrueBreaks.run_sees D.adm D.n5 D.two (D.stay t).framed with ⟨hx, -⟩ | ⟨j, β, b0, b1, hx, hj, -⟩ | ⟨j, -, hx, -, -⟩
  · exact still (by rw [hx])
  · by_cases hij : i = j
    · subst hij; exact ⟨β, b0, b1, hx, ht⟩
    · exact still (hj i hij)
  · exact still (by rw [hx])

/-- What the leader does when its view is not good. -/
theorem breaking {s T : ℕ} (hW : NoWait r α c T) (hU : SevenStartEnds.Unseen r α c s T l) : Breaking r α c l s T := by
  intro t h1 h2 hl
  have hWt := hW t h2.le
  have h := hU t h1 h2 ⟨hl, ⟨0, D.lead t⟩, fun h' => hWt (SevenMixed.wait_x.1 h')⟩
  rw [SevenMixed.Duo.sees_iff, not_or] at h
  exact rule_zero D.n5 D.odd (D.cells t) (D.lead t) D.step_pos (D.look hl).2.2 h.1 hWt h.2

theorem foll {T t : ℕ} (hW : NoWait r α c T) (ht : t ≤ T) {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c t g).1)
    (hl : r.Looks t g) : tgt r α c (t + 1) g = plc r α c t g ∨
      Moved (palette w.1.col).card (plc r α c t) g (tgt r α c (t + 1) g) := by
  rcases SevenMixed.rule_foll D.n5 (D.cells t) hg (D.look hl).2.2 with ⟨-, h⟩ | ⟨h, hW', -⟩ | ⟨-, h⟩
  · exact .inl h
  · exact absurd ⟨h, hW'⟩ (hW t ht)
  · exact h

/-- A lower bound of the heights of a robot whose *Looks* keep it. -/
theorem keeps {a a₁ : ℕ} {g : Fin w.1.n} {v : ℝ} (h1 : v ≤ (plc r α c a g).2) (h2 : v ≤ (tgt r α c a g).2)
    (hl : ∀ u, a ≤ u → u < a₁ → r.Looks u g → v ≤ (plc r α c u g).2 → v ≤ (tgt r α c (u + 1) g).2) :
    ∀ t, a ≤ t → t ≤ a₁ → v ≤ (plc r α c t g).2 ∧ v ≤ (tgt r α c t g).2 := by
  intro t hat
  induction t, hat using Nat.le_induction with
  | base => exact fun _ => ⟨h1, h2⟩
  | succ t hat ih =>
    intro ht
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hlk, -, e2⟩
    · rw [e1, e2]; exact ⟨le_mix b0 b1 i1 i2, i2⟩
    · rw [e2]; exact ⟨i1, hl t hat (by omega) hlk i1⟩

/-- A lower bound of the target relative to the place, once the robot has looked. -/
theorem drop_run {a t a' : ℕ} {g : Fin w.1.n} {d : ℝ} (hd : 0 ≤ d) (hl : ∀ u, a ≤ u → u < t → r.Looks u g →
      (plc r α c u g).2 - d ≤ (tgt r α c (u + 1) g).2) (h1 : a ≤ a') (h2 : r.Looks a' g) (h3 : a' < t) :
    (plc r α c t g).2 - d ≤ (tgt r α c t g).2 := by
  have : ∀ v, a' < v → v ≤ t → (plc r α c v g).2 - d ≤ (tgt r α c v g).2 := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => intro h; rw [(D.look h2).2.1]; exact hl a' h1 (by omega) h2
    | succ v hv ih =>
      have hv' : a' < v := hv
      intro h
      have i1 := ih (by omega)
      rcases D.one v g with ⟨β, b0, b1, e1, e2⟩ | ⟨hlk, -, e2⟩
      · rw [e1, e2]
        show _ + β * (_ - _) - d ≤ _
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ (tgt r α c v g).2 - (plc r α c v g).2 + d), mul_nonneg b0 hd]
      · rw [e2]; exact hl v (by omega) (by omega) hlk
  exact this t h3 le_rfl

/-- Without a *Look* that moves it a robot stays between its place and its target. -/
theorem still {g : Fin w.1.n} {a t : ℕ} (hat : a ≤ t) (h : ∀ u, a ≤ u → u < t → ¬ Moves r α c u g) :
    (plc r α c t g).2 ∈ Set.uIcc (plc r α c a g).2 (tgt r α c a g).2 ∧
      (tgt r α c t g).2 ∈ Set.uIcc (plc r α c a g).2 (tgt r α c a g).2 := by
  induction t, hat using Nat.le_induction with
  | base => exact ⟨Set.left_mem_uIcc, Set.right_mem_uIcc⟩
  | succ t hat ih =>
    obtain ⟨i1, i2⟩ := ih fun u h1 h2 => h u h1 (by omega)
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2⟩
    · rw [e1, e2]
      exact ⟨mix_mem i1 i2 b0 b1, i2⟩
    · have : tgt r α c (t + 1) g = plc r α c t g := by
        by_contra h'; exact h t hat (by omega) ⟨hl, h'⟩
      rw [this, e2]; exact ⟨i1, i1⟩

/-! ### The leader goes only out and down -/

theorem ahead_run {s T a : ℕ} (hB : Breaking r α c l s T) (hsa : s ≤ a) (ha : r.Looks a l) :
    ∀ t, a < t → t ≤ T → Ahead (plc r α c t l) (tgt r α c t l) := by
  intro t hat
  induction t, hat using Nat.le_induction with
  | base =>
    intro h
    obtain ⟨_, -, -, h⟩ := hB a hsa (by omega) ha
    rw [(D.look ha).2.1]; exact h.ahead D.step_pos
  | succ t hat ih =>
    have hat' : a < t := hat
    intro htT
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2⟩
    · rw [e1, e2]; exact ((ih (by omega)).mix b0 b1).1
    · obtain ⟨_, -, -, h⟩ := hB t (by omega) (by omega) hl
      rw [e2]; exact h.ahead D.step_pos

theorem mono_run {u T : ℕ} (hA : ∀ t, u ≤ t → t ≤ T → Ahead (plc r α c t l) (tgt r α c t l)) {t : ℕ} (hut : u ≤ t) :
    ∀ t', t ≤ t' → t' ≤ T → min (2 / 5) |(plc r α c t l).1| ≤ |(plc r α c t' l).1| ∧ (plc r α c t' l).2 ≤ (plc r α c t l).2 := by
  intro t' ht
  induction t', ht using Nat.le_induction with
  | base => exact fun _ => ⟨min_le_right _ _, le_rfl⟩
  | succ t' ht ih =>
    intro hT
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t' l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2⟩
    · obtain ⟨-, k1, k2⟩ := (hA t' (by omega) (by omega)).mix b0 b1
      rw [e1]; exact ⟨(le_min (min_le_left _ _) i1).trans k1, k2.trans i2⟩
    · rw [e2]; exact ⟨i1, i2⟩

/-! ### When no follower gets a new target any more -/

/-- **A leader `1/3` or more off the middle column stops all followers.** -/
theorem quiet_far {u T : ℕ} (hW : NoWait r α c T) (hA : ∀ t, u ≤ t → t ≤ T → Ahead (plc r α c t l) (tgt r α c t l))
    (h : 1 / 3 ≤ |(plc r α c u l).1|) : Quiet r α c T u := by
  intro t h1 h2 g hg hl
  refine (D.foll hW h2.le hg hl).resolve_right fun h' => (h'.1 0 l (D.lead t)).1 ?_
  unfold Outside
  rw [ite_eq_left rfl]
  exact (le_min (by norm_num) h).trans (D.mono_run hA le_rfl t h1 h2.le).1

/-- **A leader `κ + 1` below one follower stops all followers.** -/
theorem quiet_low {u T : ℕ} (hW : NoWait r α c T) (hA : ∀ t, u ≤ t → t ≤ T → Ahead (plc r α c t l) (tgt r α c t l))
    {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c u g).1)
    (h1 : (plc r α c u l).2 + (palette w.1.col).card + 1 ≤ (plc r α c u g).2)
    (h2 : (plc r α c u l).2 + (palette w.1.col).card + 1 ≤ (tgt r α c u g).2) : Quiet r α c T u := by
  have low : ∀ t, u ≤ t → t ≤ T → (plc r α c t l).2 ≤ (plc r α c u l).2 := fun t h3 h4 => (D.mono_run hA le_rfl t h3 h4).2
  have hk := D.keeps (a₁ := T) h1 h2 fun t h3 h4 hl h => by
    rcases D.foll hW h4.le (D.inner t hg) hl with h' | h'
    · rw [h']; exact h
    · have := (h'.1 0 l (D.lead t)).2 g (D.inner t hg)
      linarith [low t h3 h4.le]
  intro t h3 h4 g' hg' hl
  refine (D.foll hW h4.le hg' hl).resolve_right fun h' => ?_
  have := (h'.1 0 l (D.lead t)).2 g (D.inner t hg)
  linarith [low t h3 h4.le, (hk t h3 h4.le).1]

/-! ### The count of one phase -/

/-- **One phase**: outside the goal `Z` the value `g > 0` of the leader's place falls by at least half a minimum move at each
*Look* that does not aim at the goal; so the phase is not longer than the first value allows. -/
theorem phase {Z : ℝ × ℝ → Prop} {g : ℝ × ℝ → ℝ} {u v k : ℕ} (hE : r.EpochsBetween k u v)
    (hk : 2 * α * g (plc r α c u l) ≤ k * δ)
    (hno : ∀ t, u ≤ t → t ≤ v → ¬ Z (plc r α c t l) ∧ 0 < g (plc r α c t l))
    (hmix : ∀ t, u ≤ t → t ≤ v → ∀ β, 0 ≤ β → β ≤ 1 → g (partWay (plc r α c t l) (tgt r α c t l) β) ≤ g (plc r α c t l))
    (hlk : ∀ t, u ≤ t → t < v → r.Looks t l → Z (tgt r α c (t + 1) l) ∨
      g (tgt r α c (t + 1) l) + δ / α / 2 ≤ g (plc r α c t l)) : False := by
  have hα := (D.stay 0).1
  have hδ := D.pos
  have huv := epochs_le hE
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, ∀ z, F z = if Z z then 0 else 2 * α * g z := ⟨_, fun _ => rfl⟩
  have F1 : ∀ t, u ≤ t → t ≤ v → F (plc r α c t l) = 2 * α * g (plc r α c t l) := fun t h1 h2 => by
    rw [hF, ite_eq_right (hno t h1 h2).1]
  have F0 : ∀ t, u ≤ t → t ≤ v → 0 < F (plc r α c t l) := fun t h1 h2 => by
    rw [F1 t h1 h2]; exact mul_pos (by linarith) (hno t h1 h2).2
  have Fle : ∀ {z t}, u ≤ t → t ≤ v → g z ≤ g (plc r α c t l) → F z ≤ F (plc r α c t l) := by
    intro z t h1 h2 h
    by_cases hZ : Z z
    · rw [hF z, ite_eq_left hZ]; exact (F0 t h1 h2).le
    · rw [hF z, ite_eq_right hZ, F1 t h1 h2]; exact mul_le_mul_of_nonneg_left h (by linarith)
  have key : ∀ t, u ≤ t → t < v → r.Looks t l → F (tgt r α c (t + 1) l) ≤ max 0 (F (plc r α c t l) - δ) := by
    intro t h1 h2 hl
    by_cases hZ : Z (tgt r α c (t + 1) l)
    · rw [hF (tgt r α c (t + 1) l), ite_eq_left hZ]; exact le_max_left _ _
    · rw [hF (tgt r α c (t + 1) l), ite_eq_right hZ, F1 t h1 h2.le]
      have h4 := mul_le_mul_of_nonneg_left ((hlk t h1 h2 hl).resolve_left hZ) (by linarith : 0 ≤ 2 * α)
      have h5 : 2 * α * (δ / α / 2) = δ := by field_simp
      rw [mul_add, h5] at h4
      exact le_max_of_le_right (by linarith)
  have full := SevenOver.epochs_falls (r := r) (i := l) hδ.le (X := fun t => F (plc r α c t l)) (Y := fun t => F (tgt r α c t l)) k hE
    (fun t h1 h2 => by
      show F (tgt r α c (t + 1) l) ≤ F (tgt r α c t l) ∧ F (plc r α c (t + 1) l) ≤ max (F (plc r α c t l)) (F (tgt r α c t l))
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2⟩
      · rw [e2, e1]
        exact ⟨le_rfl, le_max_of_le_left (Fle h1 h2.le (hmix t h1 h2.le β b0 b1))⟩
      · rw [e1, e2]
        exact ⟨(key t h1 h2 hl).trans (max_le (F0 t h1 h2.le).le (by linarith)), le_max_left _ _⟩)
    (fun t h1 h2 => ⟨key t h1 h2, fun hc => congrArg F (show plc r α c (t + 1) l = tgt r α c t l from SevenOver.completes_aims hc)⟩)
  have h1 := (le_max_left _ _).trans full
  have h2 : F (tgt r α c u l) ≤ F (plc r α c u l) := Fle le_rfl huv (by
    have := hmix u le_rfl huv 1 zero_le_one le_rfl
    rwa [way_one] at this)
  have h3 := F0 v huv le_rfl
  rw [max_eq_left h2, F1 u le_rfl huv, max_eq_left (by linarith)] at h1
  linarith

/-! ### From quiet followers to the end -/

/-- **Once no follower gets a new target, the break is complete in time.**  `lo` and `hi` bound the heights. -/
theorem ends_quiet {s u T M : ℕ} {lo hi : ℝ} (hW : NoWait r α c T) (hB : Breaking r α c l s T) (hsu : s ≤ u)
    (hA : ∀ t, u ≤ t → t ≤ T → Ahead (plc r α c t l) (tgt r α c t l)) (hQ : Quiet r α c T u)
    (hh : ∀ t ≤ T, ∀ i, lo ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ hi)
    (hM : (2 * (hi - lo) + 4 * (palette w.1.col).card + 5) * α ≤ M * δ)
    (hE : r.EpochsBetween (1 + (1 + (M + (M + (1 + M))))) u T) : False := by
  have hα := (D.stay 0).1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  obtain ⟨u₁, E1, hE⟩ := epochs_add _ hE
  obtain ⟨u₂, E2, hE⟩ := epochs_add _ hE
  obtain ⟨v₁, E3, hE⟩ := epochs_add _ hE
  obtain ⟨v₂, E4, hE⟩ := epochs_add _ hE
  obtain ⟨u₃, E5, E6⟩ := epochs_add _ hE
  have o1 := epochs_le E1
  have o2 := epochs_le E2
  have o3 := epochs_le E3
  have o4 := epochs_le E4
  have o5 := epochs_le E5
  have o6 := epochs_le E6
  -- the followers rest
  have rest0 : ∀ g, Inner w.1.n (plc r α c u g).1 → ∀ a, u ≤ a → r.Looks a g → ∀ t, a < t → t ≤ T →
      plc r α c t g = plc r α c a g ∧ tgt r α c t g = plc r α c a g := by
    intro g hg a h1 h2 t hat
    induction t, hat using Nat.le_induction with
    | base => exact fun h => ⟨by rw [(D.look h2).2.1], hQ a h1 (by omega) g (D.inner a hg) h2⟩
    | succ t hat ih =>
      have hat' : a < t := hat
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2⟩
      · rw [e1, e2, i1, i2]; unfold partWay; simp
      · rw [hQ t (by omega) (by omega) g (D.inner t hg) hl, e2, i1]; exact ⟨rfl, rfl⟩
  have rest : ∀ g, Inner w.1.n (plc r α c u₁ g).1 → ∀ t, u₁ ≤ t → t ≤ T → plc r α c t g = plc r α c u₁ g := by
    intro g hg t h1 h2
    obtain ⟨a, a1, a2, a3⟩ := looks_in E1 g
    rw [(rest0 g (D.inner u hg) a a1 a3 t (by omega) h2).1, (rest0 g (D.inner u hg) a a1 a3 u₁ a2 (by omega)).1]
  obtain ⟨f, hf⟩ := SevenSpan.inner_ex D.n5 (D.cells u₁)
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun g => Inner w.1.n (plc r α c u₁ g).1)
    (fun g => (plc r α c u₁ g).2) ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩
  replace hg₀ := (Finset.mem_filter.1 hg₀).2
  replace hmin : ∀ g, Inner w.1.n (plc r α c u₁ g).1 → (plc r α c u₁ g₀).2 ≤ (plc r α c u₁ g).2 := fun g hg =>
    hmin g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  have hw₀ := (hh u₁ (by omega) g₀).1
  obtain ⟨b, hb⟩ : ∃ b, b = (plc r α c u₁ g₀).2 := ⟨_, rfl⟩
  rw [← hb] at hmin hw₀
  have goes : ∀ t, u₁ ≤ t → t < T → r.Looks t l →
      Goes (δ / α) (palette w.1.col).card (plc r α c t l) b (tgt r α c (t + 1) l) := by
    intro t h1 h2 hl
    obtain ⟨v, ⟨g, hg, hgv⟩, hv, h⟩ := hB t (by omega) h2 hl
    have k1 := hmin g (D.inner u₁ hg)
    rw [rest g (D.inner u₁ hg) t h1 h2.le] at hgv
    have k2 := hv g₀ (D.inner t hg₀)
    rw [rest g₀ hg₀ t h1 h2.le, ← hb] at k2
    obtain rfl : v = b := le_antisymm k2 (by linarith)
    exact h
  have noW : ∀ t, u₁ ≤ t → t ≤ T → |(plc r α c t l).1| = 2 / 5 → (plc r α c t l).2 ≤ b + 1 / 10 → False := by
    intro t h1 h2 h3 h4
    refine hW t h2 ⟨(plc r α c t l).2, fun β j hj => ?_, fun g hg => ?_⟩
    · obtain ⟨rfl, rfl⟩ := D.third hj
      exact ⟨by rw [offs0]; exact h3, rfl⟩
    · have := hmin g (D.inner u₁ hg)
      rw [rest g (D.inner u₁ hg) t h1 h2]; linarith
  obtain ⟨L, hL⟩ : ∃ L, L = b - 2 * (palette w.1.col).card - 2 := ⟨_, rfl⟩
  by_cases hlow : (plc r α c v₂ l).2 ≤ L
  swap
  · -- the leader is not low yet
    rw [not_le] at hlow
    obtain ⟨a, a1, a2, a3⟩ := looks_in E2 l
    have hy : ∀ t, u₁ ≤ t → t ≤ v₂ → L < (plc r α c t l).2 := fun t h1 h2 =>
      hlow.trans_le (D.mono_run hA (by omega) v₂ h2 (by omega)).2
    have look : ∀ t, u₁ ≤ t → t < v₂ → r.Looks t l → |(plc r α c t l).1| ≤ |(tgt r α c (t + 1) l).1| := by
      intro t h1 h2 hl
      rcases (goes t h1 (by omega) hl).2 with ⟨-, -, -, h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h
      · have := hy t h1 h2.le; linarith
      · rw [h]
    have J : ∀ t, a < t → t ≤ v₂ → |(plc r α c t l).1| ≤ |(tgt r α c t l).1| := by
      intro t hat
      induction t, hat using Nat.le_induction with
      | base => intro h; rw [(D.look a3).2.1]; exact look a a1 (by omega) a3
      | succ t hat ih =>
        have hat' : a < t := hat
        intro h
        rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2⟩
        · rw [e1, e2]
          show |_ + β * (_ - _)| ≤ _
          rw [abs_mix (hA t (by omega) (by omega)).1 b0 b1]
          exact mix_le b0 b1 (ih (by omega)) le_rfl
        · rw [e2]; exact look t (by omega) (by omega) hl
    have mixJ : ∀ t, u₂ ≤ t → t ≤ v₂ → ∀ β, 0 ≤ β → β ≤ 1 →
        |(plc r α c t l).1| ≤ |(partWay (plc r α c t l) (tgt r α c t l) β).1| ∧
          (partWay (plc r α c t l) (tgt r α c t l) β).2 ≤ (plc r α c t l).2 := by
      intro t h1 h2 β b0 b1
      refine ⟨?_, ((hA t (by omega) (by omega)).mix b0 b1).2.2⟩
      show _ ≤ |_ + β * (_ - _)|
      rw [abs_mix (hA t (by omega) (by omega)).1 b0 b1]
      exact le_mix b0 b1 le_rfl (J t (by omega) h2)
    have inc : ∀ t t', u₂ ≤ t → t ≤ t' → t' ≤ v₂ → |(plc r α c t l).1| ≤ |(plc r α c t' l).1| := by
      intro t t' h1 h2
      induction t', h2 using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ t' h2 ih =>
        intro h
        refine (ih (by omega)).trans ?_
        rcases D.one t' l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2⟩
        · rw [e1]; exact (mixJ t' (by omega) (by omega) β b0 b1).1
        · rw [e2]
    have start : ∀ t ≤ T, (plc r α c t l).2 - L ≤ hi - lo + 2 * (palette w.1.col).card + 2 := fun t ht => by
      have := (hh t ht l).2; linarith
    by_cases h5 : 1 / 2 ≤ |(plc r α c v₁ l).1|
    · -- far out: straight down
      refine D.phase (Z := fun z => z.2 ≤ L) (g := fun z => z.2 - L) E4 ?_ (fun t h1 h2 => ?_) (fun t h1 h2 β b0 b1 => ?_) fun t h1 h2 hl => ?_
      · have := mul_le_mul_of_nonneg_left (start v₁ (by omega)) (by linarith : 0 ≤ 2 * α)
        nlinarith
      · have := hy t (by omega) h2
        exact ⟨not_le.2 this, sub_pos.2 this⟩
      · have := (mixJ t (by omega) h2 β b0 b1).2
        linarith
      · have h6 := h5.trans (inc v₁ t o3 h1 h2.le)
        rcases (goes t (by omega) (by omega) hl).2 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h | h⟩
        · linarith
        · have := hy t (by omega) h2.le; linarith
        · exact .inl (by linarith)
        · exact .inr (by linarith)
    · -- inside: out or down
      refine D.phase (Z := fun z => 1 / 2 ≤ |z.1| ∨ z.2 ≤ L) (g := fun z => (1 / 2 - |z.1|) + (z.2 - L)) E3 ?_ (fun t h1 h2 => ?_)
        (fun t h1 h2 β b0 b1 => ?_) fun t h1 h2 hl => ?_
      · have k1 : (1 / 2 - |(plc r α c u₂ l).1|) + ((plc r α c u₂ l).2 - L) ≤ hi - lo + 2 * (palette w.1.col).card + 5 / 2 := by
          linarith [start u₂ (by omega), abs_nonneg (plc r α c u₂ l).1]
        have := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 2 * α)
        nlinarith
      · have h3 := hy t (by omega) (by omega)
        have h4 := (inc t v₁ h1 h2 o4).trans_lt (not_le.1 h5)
        exact ⟨not_or.2 ⟨not_le.2 h4, not_le.2 h3⟩, by linarith⟩
      · have := mixJ t h1 (by omega) β b0 b1
        linarith [this.1, this.2]
      · rcases (goes t (by omega) (by omega) hl).2 with ⟨-, -, h6, -, h | h⟩ | ⟨h, -⟩ | ⟨-, h6, -, h | h⟩
        · exact .inl (.inl h)
        · exact .inr (by linarith)
        · have := hy t (by omega) (by omega); linarith
        · exact .inl (.inr (by linarith))
        · refine .inr ?_
          rw [h6]; linarith
  · -- the leader is low: to `2/5`
    have hy : ∀ t, v₂ ≤ t → t ≤ T → (plc r α c t l).2 ≤ L := fun t h1 h2 =>
      (D.mono_run hA (by omega) t h1 h2).2.trans hlow
    have look : ∀ t, v₂ ≤ t → t < T → r.Looks t l → |(tgt r α c (t + 1) l).1| = 2 / 5 ∨
        (|(plc r α c t l).1| + δ / α ≤ |(tgt r α c (t + 1) l).1| ∧ |(tgt r α c (t + 1) l).1| ≤ 2 / 5) ∨
        (2 / 5 ≤ |(tgt r α c (t + 1) l).1| ∧ |(tgt r α c (t + 1) l).1| + δ / α ≤ |(plc r α c t l).1|) := by
      intro t h1 h2 hl
      have := hy t h1 h2.le
      rcases (goes t (by omega) h2 hl).2 with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
      · linarith
      · exact h
      · linarith
    obtain ⟨a, a1, a2, a3⟩ := looks_in E5 l
    have base : ∀ t, v₂ ≤ t → t < T → r.Looks t l →
        (2 / 5 ≤ |(tgt r α c (t + 1) l).1| ∧ |(tgt r α c (t + 1) l).1| ≤ |(plc r α c t l).1|) ∨
        (|(plc r α c t l).1| ≤ |(tgt r α c (t + 1) l).1| ∧ |(tgt r α c (t + 1) l).1| ≤ 2 / 5) := by
      intro t h1 h2 hl
      rcases look t h1 h2 hl with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h]
        rcases le_total (2 / 5) |(plc r α c t l).1| with h3 | h3
        · exact .inl ⟨le_rfl, h3⟩
        · exact .inr ⟨h3, le_rfl⟩
      · exact .inr ⟨by linarith, h'⟩
      · exact .inl ⟨h, by linarith⟩
    have I : ∀ t, a < t → t ≤ T → (2 / 5 ≤ |(tgt r α c t l).1| ∧ |(tgt r α c t l).1| ≤ |(plc r α c t l).1|) ∨
        (|(plc r α c t l).1| ≤ |(tgt r α c t l).1| ∧ |(tgt r α c t l).1| ≤ 2 / 5) := by
      intro t hat
      induction t, hat using Nat.le_induction with
      | base => intro h; rw [(D.look a3).2.1]; exact base a a1 (by omega) a3
      | succ t hat ih =>
        have hat' : a < t := hat
        intro h
        rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2⟩
        · rw [e1, e2]
          have e3 : |(partWay (plc r α c t l) (tgt r α c t l) β).1| = _ := abs_mix (hA t (by omega) (by omega)).1 b0 b1
          rw [e3]
          rcases ih (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact .inl ⟨h1, le_mix b0 b1 h2 le_rfl⟩
          · exact .inr ⟨mix_le b0 b1 h1 le_rfl, h2⟩
        · rw [e2]; exact base t (by omega) (by omega) hl
    have hwide : |(plc r α c u₃ l).1| ≤ 1 / 2 := by
      have := (D.lead u₃).2
      unfold Wide at this
      rwa [ite_eq_left rfl] at this
    refine D.phase (Z := fun z => |z.1| = 2 / 5) (g := fun z => |(|z.1| - 2 / 5)|) E6 ?_ (fun t h1 h2 => ?_)
      (fun t h1 h2 β b0 b1 => ?_) fun t h1 h2 hl => ?_
    · have k1 : |(|(plc r α c u₃ l).1| - 2 / 5)| ≤ 2 / 5 :=
        abs_le.2 ⟨by linarith [abs_nonneg (plc r α c u₃ l).1], by linarith⟩
      have := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 2 * α)
      have k2 := hh u₃ o6 l
      nlinarith [mul_nonneg hκ hα.le, mul_nonneg (by linarith [k2.1, k2.2] : 0 ≤ hi - lo) hα.le]
    · have h3 : |(plc r α c t l).1| ≠ 2 / 5 := fun h => noW t (by omega) h2 h (by linarith [hy t (by omega) h2])
      exact ⟨h3, abs_pos.2 (sub_ne_zero.2 h3)⟩
    · have e3 : |(partWay (plc r α c t l) (tgt r α c t l) β).1| = _ := abs_mix (hA t (by omega) (by omega)).1 b0 b1
      rw [e3]
      exact gap_mix b0 b1 (I t (by omega) h2)
    · exact (look t (by omega) (by omega) hl).imp_right (gap_look hρ)

/-! ### On the middle column not all followers sink -/

/-- A *Look* that moves a follower while the leader is on the middle column. -/
theorem read {T u : ℕ} (hW : NoWait r α c T) (hu : u ≤ T) (hon : (plc r α c u l).1 = 0) {g : Fin w.1.n}
    (hg : Inner w.1.n (plc r α c 0 g).1) (h : Moves r α c u g) :
    ∃ Ξ a, Rd w.1.col l (plc r α c u) g (tgt r α c (u + 1) g) Ξ a := by
  rcases foll_odd D.n5 D.odd (D.cells u) (D.inner u hg) (D.look h.1).2.2 (hW u hu) h.2 (D.lead u) with ⟨h', -⟩ | ⟨-, h'⟩
  · exact absurd hon h'
  · exact h'

/-- **After a robot `f` has moved with a false colour, no other robot moves.** -/
theorem lone {T a a₁ : ℕ} (hW : NoWait r α c T) (haT : a₁ ≤ T) (hon : ∀ u, a ≤ u → u ≤ a₁ → (plc r α c u l).1 = 0)
    (hq : ∀ u, a ≤ u → u ≤ a₁ → ∀ g, Inner w.1.n (plc r α c 0 g).1 → |(tgt r α c u g).2 - (plc r α c u g).2| ≤ 1 / 4)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c 0 f).1) {t : ℕ} (hat : a ≤ t) (hm : Moves r α c t f) {Ξ : ℝ} {k : Fin w.1.m}
    (R : Rd w.1.col l (plc r α c t) f (tgt r α c (t + 1) f) Ξ k) (hk : k ≠ w.1.col f) {u : ℕ} (htu : t < u) (hu : u < a₁)
    {j : Fin w.1.n} (hj : Inner w.1.n (plc r α c 0 j).1) (hjf : j ≠ f) (hmj : Moves r α c u j) : False := by
  -- the first Look that sees `f` with its true colour
  have hex : ∃ u, t < u ∧ u < a₁ ∧ ∃ j, Inner w.1.n (plc r α c 0 j).1 ∧ Moves r α c u j ∧ ∃ Ξ k,
      Rd w.1.col l (plc r α c u) j (tgt r α c (u + 1) j) Ξ k ∧ (j = f → k = w.1.col f) := by
    obtain ⟨Ξ', k', R'⟩ := D.read hW (by omega) (hon u (by omega) hu.le) hj hmj
    exact ⟨u, htu, hu, j, hj, hmj, Ξ', k', R', fun h => absurd h hjf⟩
  obtain ⟨u₀, ⟨h1, h2, j₀, hj₀, hm₀, Ξ₀, k₀, R₀, hc₀⟩, hmin⟩ : ∃ u₀, (t < u₀ ∧ u₀ < a₁ ∧ ∃ j, Inner w.1.n (plc r α c 0 j).1 ∧
      Moves r α c u₀ j ∧ ∃ Ξ k, Rd w.1.col l (plc r α c u₀) j (tgt r α c (u₀ + 1) j) Ξ k ∧ (j = f → k = w.1.col f)) ∧
      ∀ v, t < v → v < u₀ → ∀ j, Inner w.1.n (plc r α c 0 j).1 → Moves r α c v j → ∀ Ξ k,
        Rd w.1.col l (plc r α c v) j (tgt r α c (v + 1) j) Ξ k → j = f ∧ k ≠ w.1.col f := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun v k1 k2 j' hj' hm' Ξ' k' R' => ?_⟩
    have := Nat.find_min hex k2
    by_contra h
    refine this ⟨k1, k2.trans (Nat.find_spec hex).2.1, j', hj', hm', Ξ', k', R', fun h3 => ?_⟩
    by_contra h4
    exact h ⟨h3, h4⟩
  -- the last Look of `f` before
  obtain ⟨t₁, s1, s2, s3, s4⟩ := (last_move (r := r) (α := α) (c := c) f h1.le).resolve_left fun h => h t le_rfl h1 hm
  obtain ⟨Ξ₁, k₁, R₁, hk₁⟩ : ∃ Ξ₁ k₁, Rd w.1.col l (plc r α c t₁) f (tgt r α c (t₁ + 1) f) Ξ₁ k₁ ∧ k₁ ≠ w.1.col f := by
    rcases s1.eq_or_lt with rfl | s1
    · exact ⟨Ξ, k, R, hk⟩
    · obtain ⟨Ξ₁, k₁, R₁⟩ := D.read hW (by omega) (hon t₁ (by omega) (by omega)) hf s3
      exact ⟨Ξ₁, k₁, R₁, (hmin t₁ s1 s2 f hf s3 Ξ₁ k₁ R₁).2⟩
  -- a third follower
  obtain ⟨p, hp, hpf, hpj⟩ : ∃ p, Inner w.1.n (plc r α c 0 p).1 ∧ p ≠ f ∧ p ≠ j₀ := by
    obtain ⟨g₁, g₂, g₃, g₄, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, -⟩ := four D.n5 D.odd (D.cells 0)
    have n12 : g₁ ≠ g₂ := fun h => by rw [h, b2] at b1; norm_num at b1
    have n13 : g₁ ≠ g₃ := fun h => by rw [h, b3] at b1; norm_num at b1
    have n23 : g₂ ≠ g₃ := fun h => by rw [h, b3] at b2; norm_num at b2
    by_cases h1 : g₁ = f ∨ g₁ = j₀
    · by_cases h2 : g₂ = f ∨ g₂ = j₀
      · refine ⟨g₃, a3, fun h => ?_, fun h => ?_⟩
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact n12 (h1.trans h2.symm)
          · exact n13 (h1.trans h.symm)
          · exact n23 (h2.trans h.symm)
          · exact n12 (h1.trans h2.symm)
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact n12 (h1.trans h2.symm)
          · exact n23 (h2.trans h.symm)
          · exact n13 (h1.trans h.symm)
          · exact n12 (h1.trans h2.symm)
      · exact ⟨g₂, a2, fun h => h2 (.inl h), fun h => h2 (.inr h)⟩
    · exact ⟨g₁, a1, fun h => h1 (.inl h), fun h => h1 (.inr h)⟩
  have p1 := R₁.other p (D.inner t₁ hp) hpf
  have p0 := R₀.other p (D.inner u₀ hp) hpj
  have pm : |(plc r α c u₀ p).2 - (plc r α c t₁ p).2| ≤ 1 / 4 := by
    have := D.still (g := p) (a := t₁) (t := u₀) s2.le fun v v1 v2 hv => by
      rcases s1.trans v1 |>.eq_or_lt with h | h
      · obtain rfl : v = t₁ := by omega
        exact hpf (looks_same hv.1 s3.1)
      · obtain ⟨Ξ', k', R'⟩ := D.read hW (by omega) (hon v (by omega) (by omega)) hp hv
        exact hpf (hmin v h v2 p hp hv Ξ' k' R').1
    exact (uIcc_diff this.1 Set.left_mem_uIcc).trans (hq t₁ (by omega) (by omega) p hp)
  have fm := (D.still (g := f) (a := t₁ + 1) (t := u₀) s2 fun v v1 v2 => s4 v (by omega) v2).1
  rw [(D.look s3.1).2.1] at fm
  have f1 : Ξ₁ - 1 / 4 ≤ (plc r α c u₀ f).2 + rk (palette w.1.col) k₁ + 1 / 2 ∧
      (plc r α c u₀ f).2 + rk (palette w.1.col) k₁ + 1 / 2 ≤ Ξ₁ := by
    have k1 := R₁.own
    have k2 := R₁.goal
    rcases Set.mem_uIcc.1 fm with h | h <;> constructor <;> linarith [h.1, h.2, k1.1, k1.2, k2.1, k2.2]
  have f0 : Ξ₀ - 1 / 4 ≤ (plc r α c u₀ f).2 + rk (palette w.1.col) (w.1.col f) + 1 / 2 ∧
      (plc r α c u₀ f).2 + rk (palette w.1.col) (w.1.col f) + 1 / 2 ≤ Ξ₀ := by
    by_cases h : j₀ = f
    · have := R₀.own
      rwa [hc₀ h, h] at this
    · exact R₀.other f (D.inner u₀ hf) (Ne.symm h)
  have hne : rk (palette w.1.col) k₁ ≠ rk (palette w.1.col) (w.1.col f) := fun h =>
    hk₁ (rk_eq_of_mem R₁.mem (mem_palette w.1.col f) h)
  have hr : (rk (palette w.1.col) k₁ : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) ∨
      (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) k₁ := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact .inl (by exact_mod_cast h)
    · exact .inr (by exact_mod_cast h)
  have pm := abs_le.1 pm
  rcases hr with h | h <;> linarith [p1.1, p1.2, p0.1, p0.2, pm.1, pm.2, f1.1, f1.2, f0.1, f0.2]

/-- **`NoSink` for odd `n`**: while the leader is on the middle column, some follower does not sink at all. -/
theorem sink {T a a₁ : ℕ} (hW : NoWait r α c T) (haT : a₁ ≤ T) (haa : a ≤ a₁)
    (hon : ∀ u, a ≤ u → u ≤ a₁ → (plc r α c u l).1 = 0)
    (hq : ∀ u, a ≤ u → u ≤ a₁ → ∀ g, Inner w.1.n (plc r α c 0 g).1 → |(tgt r α c u g).2 - (plc r α c u g).2| ≤ 1 / 4) {v : ℝ}
    (hv : ∀ g, Inner w.1.n (plc r α c 0 g).1 → v ≤ (plc r α c a g).2 ∧ v ≤ (tgt r α c a g).2) :
    ∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ v ≤ (plc r α c a₁ g).2 ∧ v ≤ (tgt r α c a₁ g).2 := by
  obtain ⟨Key, hKey⟩ : ∃ Key : Fin w.1.n → Prop, ∀ g, Key g ↔ (w.1.col g = w.1.col l ∧
      ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g → |(plc r α c 0 g).1| ≤ |(plc r α c 0 k).1|) := ⟨_, fun _ => Iff.rfl⟩
  -- two followers that are not closest ones of the leader's colour
  obtain ⟨f₁, f₂, hf₁, hf₂, hne, n1, n2⟩ : ∃ f₁ f₂, Inner w.1.n (plc r α c 0 f₁).1 ∧ Inner w.1.n (plc r α c 0 f₂).1 ∧ f₁ ≠ f₂ ∧
      ¬ Key f₁ ∧ ¬ Key f₂ := by
    obtain ⟨g₁, g₂, g₃, g₄, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, a4, b4⟩ := four D.n5 D.odd (D.cells 0)
    have n12 : g₁ ≠ g₂ := fun h => by rw [h, b2] at b1; norm_num at b1
    have n34 : g₃ ≠ g₄ := fun h => by rw [h, b4] at b3; norm_num at b3
    have far : ∀ g, |(plc r α c 0 g).1| = 2 → Key g → ¬ Key g₁ ∧ ¬ Key g₂ := by
      intro g h2 hg
      obtain ⟨c1, c2⟩ := (hKey g).1 hg
      constructor <;> intro h
      · have := c2 g₁ a1 (((hKey _).1 h).1.trans c1.symm)
        rw [h2, b1] at this; norm_num at this
      · have := c2 g₂ a2 (((hKey _).1 h).1.trans c1.symm)
        rw [h2, b2] at this; norm_num at this
    by_cases k3 : Key g₃
    · exact ⟨g₁, g₂, a1, a2, n12, far g₃ (by rw [b3]; norm_num) k3⟩
    · by_cases k4 : Key g₄
      · exact ⟨g₁, g₂, a1, a2, n12, far g₄ (by rw [b4]; norm_num) k4⟩
      · exact ⟨g₃, g₄, a3, a4, n34, k3, k4⟩
  -- a Look with the true colour does not send such a robot down
  have up : ∀ {g u Ξ}, Inner w.1.n (plc r α c 0 g).1 → ¬ Key g →
      Rd w.1.col l (plc r α c u) g (tgt r α c (u + 1) g) Ξ (w.1.col g) → (plc r α c u g).2 ≤ (tgt r α c (u + 1) g).2 := by
    intro g u Ξ hg hk R
    refine (R.down rfl).resolve_right fun h => hk ((hKey g).2 ⟨h.1, fun k hk e => ?_⟩)
    have := h.2 k (D.inner u hk) e
    rwa [D.column u hg, D.column u hk] at this
  have fin : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (∀ u, a ≤ u → u < a₁ → Moves r α c u g → (plc r α c u g).2 ≤ (tgt r α c (u + 1) g).2) →
      ∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ v ≤ (plc r α c a₁ g).2 ∧ v ≤ (tgt r α c a₁ g).2 := fun g hg h =>
    ⟨g, hg, D.keeps (hv g hg).1 (hv g hg).2 (fun u h1 h2 hl h3 => by
      by_cases hm : tgt r α c (u + 1) g = plc r α c u g
      · rw [hm]; exact h3
      · exact h3.trans (h u h1 h2 ⟨hl, hm⟩)) a₁ haa le_rfl⟩
  by_cases hex : ∃ t, a ≤ t ∧ t < a₁ ∧ ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ ¬ Key f ∧ Moves r α c t f ∧ ∃ Ξ k,
      Rd w.1.col l (plc r α c t) f (tgt r α c (t + 1) f) Ξ k ∧ k ≠ w.1.col f
  · obtain ⟨h1, h2, f, hf, -, hm, Ξ, k, R, hk⟩ := Nat.find_spec hex
    have hmin := fun u => Nat.find_min hex (m := u)
    generalize Nat.find hex = t at h1 h2 hm R hmin
    obtain ⟨g, hg, kg, hgf⟩ : ∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ ¬ Key g ∧ g ≠ f := by
      by_cases h : f₁ = f
      · exact ⟨f₂, hf₂, n2, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨f₁, hf₁, n1, h⟩
    refine fin g hg fun u h3 h4 hu => ?_
    rcases Nat.lt_trichotomy u t with h5 | rfl | h5
    · obtain ⟨Ξ', k', R'⟩ := D.read hW (by omega) (hon u h3 h4.le) hg hu
      by_cases h6 : k' = w.1.col g
      · subst h6; exact up hg kg R'
      · exact absurd ⟨h3, h4, g, hg, kg, hu, Ξ', k', R', h6⟩ (hmin u h5)
    · exact absurd (looks_same hu.1 hm.1) hgf
    · exact (D.lone hW haT hon hq hf h1 hm R hk h5 h4 hg hgf hu).elim
  · refine fin f₁ hf₁ fun u h3 h4 hu => ?_
    obtain ⟨Ξ', k', R'⟩ := D.read hW (by omega) (hon u h3 h4.le) hf₁ hu
    by_cases h6 : k' = w.1.col f₁
    · subst h6; exact up hf₁ n1 R'
    · exact absurd ⟨u, h3, h4, f₁, hf₁, n1, hu, Ξ', k', R', h6⟩ hex

/-! ### The whole stretch -/

/-- **A stretch in which the middle leader only breaks has a complete break in time.**  `lo` and `hi` bound the heights. -/
theorem breaks {s T M : ℕ} {lo hi : ℝ} (hW : NoWait r α c T) (hB : Breaking r α c l s T)
    (hh : ∀ t ≤ T, ∀ i, lo ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ hi)
    (hM : (2 * (hi - lo) + 4 * (palette w.1.col).card + 5) * α ≤ M * δ)
    (hE : r.EpochsBetween (1 + (1 + (1 + (M + (M + (1 + (1 + (1 + (M + (M + (1 + M))))))))))) s T) : False := by
  have hα := (D.stay 0).1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  obtain ⟨s₁, E1, hE⟩ := epochs_add _ hE
  obtain ⟨s₂, E2, hE⟩ := epochs_add _ hE
  obtain ⟨s₃, E3, hE⟩ := epochs_add _ hE
  obtain ⟨tA, EA, hE⟩ := epochs_add _ hE
  obtain ⟨tB, EB, hE⟩ := epochs_add _ hE
  obtain ⟨tC, EC, hE⟩ := epochs_add _ hE
  have o1 := epochs_le E1
  have o2 := epochs_le E2
  have o3 := epochs_le E3
  have o4 := epochs_le EA
  have o5 := epochs_le EB
  have o6 := epochs_le EC
  have o7 := epochs_le hE
  obtain ⟨p, p1, p2, p3⟩ := looks_in E1 l
  have hA : ∀ t, s₁ ≤ t → t ≤ T → Ahead (plc r α c t l) (tgt r α c t l) := fun t h1 h2 => D.ahead_run hB p1 p3 t (by omega) h2
  have hNQ : ∀ u, s₁ ≤ u → u ≤ tC → ¬ Quiet r α c T u := fun u h1 h2 hQ =>
    D.ends_quiet hW hB (by omega) (fun t h3 => hA t (by omega)) hQ hh hM (epochs_earlier h2 hE)
  have near : ∀ t, s₁ ≤ t → t ≤ tC → |(plc r α c t l).1| < 1 / 3 := fun t h1 h2 => by
    by_contra h
    exact hNQ t h1 h2 (D.quiet_far hW (fun t' h3 => hA t' (by omega)) (not_lt.1 h))
  have inc : ∀ t t', s₁ ≤ t → t ≤ t' → t' ≤ tC → |(plc r α c t l).1| ≤ |(plc r α c t' l).1| := fun t t' h1 h2 h3 => by
    have := (D.mono_run hA h1 t' h2 (by omega)).1
    rwa [min_eq_right (by linarith [near t h1 (by omega)])] at this
  have drop : ∀ t, s₂ ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 →
      (plc r α c t g).2 - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t g).2 := by
    intro t h1 h2 g hg
    obtain ⟨a, a1, a2, a3⟩ := looks_in E2 g
    refine D.drop_run (a := s₁) (t := t) (by linarith) (fun u h3 h4 hl => ?_) a1 a3 (by omega)
    rcases D.foll hW (by omega) (D.inner u hg) hl with h | h
    · rw [h]; linarith
    · linarith [h.2.1]
  -- a finished move straight down
  have finish : ∀ a, s₂ ≤ a → a < tB → r.Looks a l → ∀ v, (∀ g, Inner w.1.n (plc r α c a g).1 → v ≤ (plc r α c a g).2) →
      (tgt r α c (a + 1) l).1 = (plc r α c a l).1 → (tgt r α c (a + 1) l).2 = v - 2 * (palette w.1.col).card - 2 →
      ((plc r α c a l).1 = 0 → s₃ ≤ a ∧ ∀ u, s₂ ≤ u → u ≤ a → (plc r α c u l).1 = 0) → False := by
    intro a h1 h2 hl v hv z1 z2 h0
    obtain ⟨q, q1, q2, q3⟩ := looks_in EC l
    have hex : ∃ a₁, a < a₁ ∧ r.Looks a₁ l := ⟨q, by omega, q3⟩
    obtain ⟨a₁, ⟨g1, g2⟩, hmin⟩ : ∃ a₁, (a < a₁ ∧ r.Looks a₁ l) ∧ ∀ u, a < u → u < a₁ → ¬ r.Looks u l :=
      ⟨Nat.find hex, Nat.find_spec hex, fun u h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
    have ha₁ : a₁ ≤ q := by
      by_contra h
      exact hmin q (by omega) (by omega) q3
    have way : ∀ u, a < u → u ≤ a₁ → (plc r α c u l).1 = (plc r α c a l).1 ∧ tgt r α c u l = tgt r α c (a + 1) l := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => ⟨by rw [(D.look hl).2.1], rfl⟩
      | succ u hu ih =>
        have hu' : a < u := hu
        intro h1
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one u l with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
        · rw [e1, e2, i2]
          refine ⟨?_, rfl⟩
          show (plc r α c u l).1 + β * ((tgt r α c (a + 1) l).1 - _) = _
          rw [z1, i1]; ring
        · exact absurd hl (hmin u hu' (by omega))
    have way' : ∀ u, a ≤ u → u ≤ a₁ → (plc r α c u l).1 = (plc r α c a l).1 := fun u h1 h2 => by
      rcases h1.eq_or_lt with rfl | h1
      · rfl
      · exact (way u h1 h2).1
    have hend : plc r α c a₁ l = tgt r α c (a + 1) l := (D.look g2).1.symm.trans (way a₁ g1 le_rfl).2
    suffices h : ∃ g, Inner w.1.n (plc r α c a₁ g).1 ∧ v - (palette w.1.col).card - 1 ≤ (plc r α c a₁ g).2 ∧
        v - (palette w.1.col).card - 1 ≤ (tgt r α c a₁ g).2 by
      obtain ⟨g, hg, k1, k2⟩ := h
      exact hNQ a₁ (by omega) (by omega) (D.quiet_low hW (fun t h3 => hA t (by omega)) hg
        (by rw [hend, z2]; linarith) (by rw [hend, z2]; linarith))
    by_cases hon : (plc r α c a l).1 = 0
    · -- on the middle column
      obtain ⟨h3, h4⟩ := h0 hon
      have hon' : ∀ u, s₂ ≤ u → u ≤ a₁ → (plc r α c u l).1 = 0 := fun u h5 h6 => by
        rcases le_total u a with h7 | h7
        · exact h4 u h5 h7
        · rw [way' u h7 h6, hon]
      have hq : ∀ u, a ≤ u → u ≤ a₁ → ∀ g, Inner w.1.n (plc r α c 0 g).1 → |(tgt r α c u g).2 - (plc r α c u g).2| ≤ 1 / 4 := by
        intro u h5 h6 g hg
        obtain ⟨b, b1, b2, b3⟩ := looks_in E3 g
        have lk : ∀ t, s₂ ≤ t → t < a₁ → r.Looks t g → |(tgt r α c (t + 1) g).2 - (plc r α c t g).2| ≤ 1 / 4 := by
          intro t h7 h8 h9
          by_cases hm : tgt r α c (t + 1) g = plc r α c t g
          · rw [hm, sub_self, abs_zero]; norm_num
          · obtain ⟨Ξ, k, R⟩ := D.read hW (by omega) (hon' t h7 h8.le) hg ⟨h9, hm⟩
            rw [abs_le]; constructor <;> linarith [R.own.1, R.own.2, R.goal.1, R.goal.2]
        have : ∀ t, b < t → t ≤ a₁ → |(tgt r α c t g).2 - (plc r α c t g).2| ≤ 1 / 4 := by
          intro t hbt
          induction t, hbt using Nat.le_induction with
          | base => intro h; rw [(D.look b3).2.1]; exact lk b b1 (by omega) b3
          | succ t hbt ih =>
            have hbt' : b < t := hbt
            intro h
            rcases D.one t g with ⟨β, c0, c1, e1, e2⟩ | ⟨h9, -, e2⟩
            · rw [e1, e2]
              have e3 : (tgt r α c t g).2 - (partWay (plc r α c t g) (tgt r α c t g) β).2 =
                  (1 - β) * ((tgt r α c t g).2 - (plc r α c t g).2) := by unfold partWay; simp only; ring
              rw [e3, abs_mul, abs_of_nonneg (by linarith)]
              have := ih (by omega)
              nlinarith [abs_nonneg ((tgt r α c t g).2 - (plc r α c t g).2)]
            · rw [e2]; exact lk t (by omega) (by omega) h9
        exact this u (by omega) h6
      obtain ⟨g, hg, k1, k2⟩ := D.sink hW (by omega) g1.le (fun u h5 h6 => hon' u (by omega) h6) hq (v := v - 1 / 4) fun g hg => by
        have h5 := hv g (D.inner a hg)
        have h6 := abs_le.1 (hq a le_rfl g1.le g hg)
        constructor <;> linarith [h6.1]
      exact ⟨g, D.inner a₁ hg, by linarith, by linarith⟩
    · -- off the middle column only one follower can be signalled
      have key : ∀ g, Inner w.1.n (plc r α c a g).1 →
          (∃ g, Inner w.1.n (plc r α c a₁ g).1 ∧ v - (palette w.1.col).card - 1 ≤ (plc r α c a₁ g).2 ∧
            v - (palette w.1.col).card - 1 ≤ (tgt r α c a₁ g).2) ∨
          ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c a l).1 = (sig w.1.n (palette w.1.col).card 0 Ξ (plc r α c a g).1 k).1 := by
        intro g hg
        by_cases hm : ∃ u, a ≤ u ∧ u < a₁ ∧ Moves r α c u g
        · obtain ⟨u, h3, h4, h5⟩ := hm
          rcases foll_odd D.n5 D.odd (D.cells u) (D.inner u hg) (D.look h5.1).2.2 (hW u (by omega)) h5.2 (D.lead u) with
            ⟨-, Ξ, k, k1, k2, k3⟩ | ⟨h6, -⟩
          · rw [way' u h3 h4.le, D.column u hg] at k3
            exact .inr ⟨Ξ, k, k1, k2, k3⟩
          · rw [way' u h3 h4.le] at h6; exact absurd h6 hon
        · refine .inl ⟨g, D.inner a₁ hg, ?_⟩
          have h3 := hv g hg
          have h4 := drop a h1 (by omega) g hg
          refine D.keeps (a₁ := a₁) (a := a) (by linarith) (by linarith) (fun u k1 k2 hlk h => ?_) a₁ g1.le le_rfl
          by_cases h5 : tgt r α c (u + 1) g = plc r α c u g
          · rw [h5]; exact h
          · exact absurd ⟨u, k1, k2, hlk, h5⟩ hm
      obtain ⟨f, f', -, -, ⟨hf, ef⟩, ⟨hf', ef'⟩, -⟩ := four D.n5 D.odd (D.cells a)
      have hcol : ∀ g, Inner w.1.n (plc r α c a g).1 → OnCol w.1.n (plc r α c a g).1 := fun g hg =>
        ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells a) hg⟩
      have own : ∀ u : ℝ, Own 0 u := fun u => by show 0 ≤ u * 0; rw [mul_zero]
      rcases key f hf with h | ⟨Ξ, k, k1, k2, k3⟩
      · exact h
      rcases key f' hf' with h | ⟨Ξ', k', k1', k2', k3'⟩
      · exact h
      exfalso
      have := SevenMixed.sig_col ((base_odd D.odd).2 rfl) (hcol f hf) (own _) hf.foll (hcol f' hf') (own _) hf'.foll k1 k2 k1' k2'
        (k3.symm.trans k3')
      rw [ef, ef'] at this
      norm_num at this
  -- a window inside is short
  have win : ∀ u v, s₂ ≤ u → v ≤ tB → r.EpochsBetween M u v →
      (∀ t, u ≤ t → t < v → (plc r α c t l).1 = 0 → s₃ ≤ t ∧ ∀ u, s₂ ≤ u → u ≤ t → (plc r α c u l).1 = 0) → False := by
    intro u v h1 h2 hEw h0
    refine D.phase (Z := fun z => 2 / 5 ≤ |z.1|) (g := fun z => (2 / 5 - |z.1|) + (z.2 - lo)) hEw ?_ (fun t h3 h4 => ?_)
      (fun t h3 h4 β b0 b1 => ?_) fun t h3 h4 hl => ?_
    · have o := epochs_le hEw
      have k1 : (2 / 5 - |(plc r α c u l).1|) + ((plc r α c u l).2 - lo) ≤ hi - lo + 2 / 5 := by
        linarith [(hh u (by omega) l).2, abs_nonneg (plc r α c u l).1]
      have := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 2 * α)
      nlinarith [mul_nonneg hκ hα.le]
    · have h5 := near t (by omega) (by omega)
      have h6 := (hh t (by omega) l).1
      exact ⟨not_le.2 (by linarith), by linarith⟩
    · obtain ⟨-, k1, k2⟩ := (hA t (by omega) (by omega)).mix b0 b1
      rw [min_eq_right (by linarith [near t (by omega) (by omega)])] at k1
      linarith
    · obtain ⟨b, -, hb, hG⟩ := hB t (by omega) (by omega) hl
      have h5 := near t (by omega) (by omega)
      rcases hG.2 with ⟨-, -, h6, -, h | h⟩ | ⟨-, h6, h | ⟨h, -⟩ | ⟨h, h'⟩⟩ | ⟨-, h6, -, h | h⟩
      · exact .inl (by linarith)
      · exact .inr (by linarith)
      · exact .inl h.ge
      · exact .inr (by linarith)
      · exact .inl h
      · exact (finish t (by omega) (by omega) hl b hb h6 h (h0 t h3 h4)).elim
      · refine .inr ?_
        rw [h6]; linarith
  by_cases h : (plc r α c tA l).1 = 0
  · refine win s₃ tA (by omega) o5 EA fun t h1 h2 _ => ⟨h1, fun u h3 h4 => ?_⟩
    have := inc u tA (by omega) (by omega) (by omega)
    rw [h, abs_zero] at this
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  · refine win tA tB (by omega) le_rfl EB fun t h1 h2 h3 => absurd ?_ h
    have := inc tA t (by omega) h1 (by omega)
    rw [h3, abs_zero] at this
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))

end Solo

/-- For odd `n` there is no complete break before the start is over. -/
theorem noWait_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {T : ℕ}
    (hO : ∀ u ≤ T, ¬ Over r α c u) : NoWait r α c T := by
  intro t ht hW
  have hex : ∃ t, SevenSpan.Complete r α c t := ⟨t, SevenMixed.wait_x.2 hW⟩
  have h1 : Nat.find hex ≤ T := (Nat.find_min' hex (SevenMixed.wait_x.2 hW)).trans ht
  obtain ⟨V, hV⟩ := SevenManyLooks.trueBreaks_odd hδ hn ho h2 hr hF (fun s hs => Nat.find_min hex hs) (Nat.find_spec hex)
  obtain ⟨e, h0⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  refine hO _ h1 (.inr (.inl fun b l hl => ?_))
  obtain ⟨b', l', hl', h3⟩ := hV.low
  have hbb : b' = b := ((base_odd ho).1 hl'.1).trans ((base_odd ho).1 hl.1).symm
  subst hbb
  obtain rfl := SevenSpan.lead_one hn (fun j => ((SevenReturns.stay_run hr hn h2 h0 _ (Nat.zero_le _)).2 j).1) hl' hl
  obtain ⟨k1, k2, -, -⟩ := hV.lead _ _ hl
  refine ⟨⟨k1, ?_⟩, fun f hf => ?_⟩
  · show offs b' (tgt r α c _ l').1 = 2 / 5
    rw [k2]; exact k1
  · obtain ⟨k3, k4, -⟩ := hV.foll f hf
    constructor
    · show (plc r α c _ l').2 - 1 / 10 ≤ (plc r α c _ f).2
      linarith
    · show (plc r α c _ l').2 - 1 / 10 ≤ (tgt r α c _ f).2
      linarith

/-- **`QuietEnds` for one run with odd `n`**, `C = 267`.  The only hypothesis is `hS`: the bounds of `Span` hold in this run up
to the time `T`. -/
theorem quiet_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hS : ∀ t ≤ T, ∀ i, (⨅ i, w.1.start i 1) - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r t i 1 ∧
      aimAt r t i 1 ≤ (⨆ i, w.1.start i 1) + ((palette w.1.col).card + 1) * α)
    (hE : r.EpochsBetween (267 * SevenStartEnds.size δ w.1) s T) (hU : ∀ l, SevenStartEnds.Unseen r α c s T l) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have hO : ∀ u ≤ T, ¬ Over r α c u := fun u hu h => hno ⟨u, hu, h⟩
  have hW := noWait_of hδ hr hn ho h2 hF hO
  obtain ⟨e, h0⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  have hst := fun t => SevenReturns.stay_run hr hn h2 h0 t (Nat.zero_le _)
  obtain ⟨b, l, hl⟩ := Settle.lead_ex hn (fun j => ((hst 0).2 j).1)
  obtain rfl := (base_odd ho).1 hl.1
  have D : Solo r α c e l := ⟨hδ, hr, hn, h2, ho, hst, fun t => SevenReturns.lead_same hn (hst 0) (hst t) hl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (palette w.1.col).card := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact Nat.cast_nonneg _
  have hα : 0 < α := h0.1
  obtain ⟨N, hN⟩ : ∃ N, N = SevenStartEnds.size δ w.1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have h1 := n_le_epochs hδ w
    rw [hN]
    by_contra h
    have h3 : SevenStartEnds.size δ w.1 = 0 := by omega
    have : epochs δ w.1 = w.1.n * SevenStartEnds.size δ w.1 := rfl
    rw [this, h3, mul_zero] at h1
    omega
  rw [← hN] at hE
  have hbd := height_bounds w
  rw [← hκ] at hS
  have hκα := mul_nonneg hκ0 hα.le
  have hp : ∀ t ≤ T, ∀ i, (⨅ i, w.1.start i 1) - (3 * κ + 3) * α ≤ r.posAt t i 1 ∧
      r.posAt t i 1 ≤ (⨆ i, w.1.start i 1) + (κ + 1) * α := fun t ht =>
    band hδ hr (fun i => ⟨by nlinarith [(hbd i).1], by nlinarith [(hbd i).2]⟩) t fun u hu => hS u (by omega)
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = ((⨅ i, w.1.start i 1) - (3 * κ + 3) * α) / α := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = ((⨆ i, w.1.start i 1) + (κ + 1) * α) / α := ⟨_, rfl⟩
  have hht : ∀ t ≤ T, ∀ i, lo ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ hi := fun t ht i => by
    have e1 : (plc r α c t i).2 = (r.posAt t i 1) / α := by
      show (r.posAt t i 1 - 0) / α = _; rw [sub_zero]
    rw [e1, hlo, hhi]
    exact ⟨div_le_div_of_nonneg_right (hp t ht i).1 hα.le, div_le_div_of_nonneg_right (hp t ht i).2 hα.le⟩
  refine D.breaks (M := 52 * N) hW (D.breaking hW (hU l)) hht ?_ (epochs_fewer hE (by omega))
  have e1 : (hi - lo) * α = height w.1 + (4 * κ + 4) * α := by
    have e2 : height w.1 = (⨆ i, w.1.start i 1) - ⨅ i, w.1.start i 1 := rfl
    rw [hlo, hhi, e2]; field_simp; ring
  have hF₀ : IsFrame w.1.n α c (Finset.univ.image (r.posAt 0)) := by rw [start_at hr]; exact hF
  have hb := spacing_budget (κ := (palette w.1.col).card) hα hn (two_colours_le w)
    (spacing δ hδ w r hr hn h2 α c 0 (fun u hu => absurd hu (Nat.not_lt_zero u)) hF₀)
  rw [← hκ] at hb ⊢
  have hH := height_nonneg w
  have c1 := Nat.le_ceil (height w.1 / δ)
  have c2 := Nat.le_ceil (width w.1 / δ)
  rw [div_le_iff₀ hδ] at c1 c2
  have e3 : ((52 * N : ℕ) : ℝ) = 52 * (⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊) := by
    rw [hN]; unfold SevenStartEnds.size; push_cast; ring
  have c3 : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ * δ := by positivity
  rw [e3]
  nlinarith

end runs

/-- **`Span` for odd `n`**, STATED ONLY, OPEN: word by word `Span`, for the worlds with odd `n`.  (`Span` itself is false: the run
of `SevenLowLooks.not_span` has `n = 6`.) -/
def SpanOdd : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
  ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → ∀ i,
    lo - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ hi + ((palette w.1.col).card + 1) * α

/-- `SevenStartEnds.QuietEnds`, word by word, for the worlds with odd `n`. -/
def QuietEndsOdd : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    (∀ l, SevenStartEnds.Unseen r α c s T l) → ∃ u ≤ T, Over r α c u

/-- **`QuietEnds` for odd `n` from `Span` for odd `n`**, with `C = 267`. -/
theorem quietEnds_odd (hS : SpanOdd) : QuietEndsOdd :=
  ⟨267, fun δ hδ w hn ho h2 r hr α c hF s T hE hU => by
    by_contra hno
    exact hno (quiet_run hδ hr hn ho h2 hF (fun t ht => hS δ hδ w hn ho h2 r hr α c hF _ _ (height_bounds w) t
      fun u hu h => hno ⟨u, by omega, .inl h⟩) hE hU)⟩

/-- **`QuietEnds` from its case of even `n`**, given `Span` for odd `n`. -/
theorem quietEnds_of (hS : SpanOdd) (hE : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
      (∀ l, SevenStartEnds.Unseen r α c s T l) → ∃ u ≤ T, Over r α c u) : SevenStartEnds.QuietEnds := by
  obtain ⟨C₁, h1⟩ := quietEnds_odd hS
  obtain ⟨C₂, h2⟩ := hE
  refine ⟨C₁ + C₂, fun δ hδ w hn hc r hr α c hF s T hE hU => ?_⟩
  by_cases ho : Odd w.1.n
  · exact h1 δ hδ w hn ho hc r hr α c hF s T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega))) hU
  · exact h2 δ hδ w hn ho hc r hr α c hF s T (epochs_fewer hE (Nat.mul_le_mul_right _ (by omega))) hU

end SevenQuiet

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
