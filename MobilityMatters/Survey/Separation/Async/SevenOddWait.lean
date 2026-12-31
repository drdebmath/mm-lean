module

public import MobilityMatters.Survey.Separation.Async.SevenOddCalm

/-!
# Seventh revision, seven robots, two colours: after an entry rule W does not lower the follower that waits

`SevenOddCalm.first_low` leaves two cases for the first *Look* that gives the waiting follower `f` a target more than `1/10` under the height `R` of the entry: rule W with the leader `2/5` out and lower than `R`, or a signal.  `SevenOddCalm.uncalled`
has the first case as a hypothesis.  This file settles the first case: **when it occurs, the start is over**, at that time or before.  **The epoch bound is not proved, and `SevenOddLeft.LooseTwo` stays open.**

**Results** (`n = 7`, exactly two colours, after an `Entry` at the time `s`, as long as `f` is at most `1/10` lower than at the entry).

* `wait_over`, `wait_high`: a complete break with the leader lower than `R` is settled, so the start is `Over`, near `R`.  As long as the start is not over, the leader is at every complete break at least as high as at the entry, and rule W gives
  no target more than `1/10` under `R`.
* `first_signal`: so the first target of `f` more than `1/10` under `R` is a **signal**, under a level `L ≥ R - 1/10` for which all other followers are good.  The target is not below the right row of `f` for `L`, except when `f` has rank `1` and the
  signal is for rank `2`.
* `first_served`: if `f` has rank `2` this exception does not occur.  `twins`: a follower of rank `2` can be taken as `f` if there is another one of rank `2`.
* `uncalled_high`, `two_high`: `uncalled` without the hypothesis on rule W; two followers beside `f` stay at or above their rows for the height of `f`, places and targets, as long as `f` waits and the start is not over.
* `out_over`: a bound in epochs for one kind of state.  If the leader rests off the middle column, not exactly `2/5` out, not above `R - 1/2` and more than `1/3` from `(0, R - 1/2)`, and two followers have places and targets not below `R - 1/2`,
  then within `61` times `epochs` the start is over or all robots rest, near `R`, with any other old targets.  The conclusion is `Soon` from the time `s` of the entry, so this moment may be before the time at which the leader rests.

**Why.**  The leader comes to a place exactly `2/5` out and lower than `R` in two ways only (`Stage`).

* It goes sideways out to `1/2` because a follower `j` is more than `3/4` below it.  Then `j` is more than `1/2` under `R`, and `j` does not rise: a last signal needs a level at least `9/10` above `R`, and with two colours its reader is then at most
  `1/2` under `R` (`no_rise`).  So `j` stays more than `1/10` below the leader, and rule W does not act.
* It goes sideways to `2/5` because all followers are at least `6` above it.  Then it rests there, and no old target of a follower is more than `13/5` under `R` (`Pre.floor`): the break is settled.

Homecoming passes `2/5` only at the height `V + 1/10 ≥ R`, where `V` is the height of all followers.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.
The statements, the states and the numbers here are ours and are not in the paper.

## Status

`Run` is: `0 < δ`, admitted run, `n = 7`, two colours or more, `palette` of size `2`, an `Entry` at `s`, `l` leads the middle column at `s`, `f ≠ l`.  `Near f` is: at all times from `s` to the last time of the statement `f` is at most `1/10` lower than
at `s`.  `Open` is: the start is not `Over` at any of these times.  `Fix` is the hypothesis on places of `SevenOddHeld`, `Inv` the invariant of `SevenOddCalm`.

| statement | status | hypotheses |
|---|---|---|
| `no_rise`, `not_up` | PROVED | `Inv`, `Fix`, two colours, `f` at most `1/10` under `R`; for `no_rise` the leader on the middle column and a last signal for `i`; for `not_up` `i` more than `1/2` under `R` |
| `Pre.move` | PROVED | `Pre`, one move |
| `lead_floor`, `lead_stage`, `Pre.look` | PROVED | one *Look*; `Fix`, two colours, `f` at most `1/10` under `R`, the bounds or the state `Pre` before the *Look*; `Inv` (`lead_stage`: only `f` not above `R`); for `lead_stage` and `Pre.look` also: no complete break with the leader under `R` |
| `Pre.settled` | PROVED | `Pre`, `Fix`, a complete break with the leader under `R` |
| `entry_pre` | PROVED | odd `n ≥ 5`, `Entry`, `l` leads |
| `pre_run` | PROVED | `Run`, `Near f`, no complete break with the leader under `R` before |
| `near_row` | PROVED | `0 < α`, two colours, the bounds on heights |
| `wait_over` | PROVED | `Run`, `Near f`, a complete break with the leader under `R` |
| `wait_high` | PROVED | `Run`, `Near f`, `Open`, a complete break |
| `first_signal` | PROVED | `Run`, `Near f`, `Open`, `f` not `Alone`, `f` *Looks* and gets a target more than `1/10` under `R` |
| `first_served` | PROVED | the same, and `f` has rank `2` |
| `twins` | PROVED | two different followers of rank `2` |
| `uncalled_high` | PROVED | `Run`, `Near f`, `Open`, `f` not `Alone`, `g` is not `l` or `f`, `g` has no `Low` |
| `two_high` | PROVED | `Run`, `Near f`, `Open`, `f` not `Alone` |
| `out_over` | PROVED | `Run`, `Near f` up to `p`; at `p` the state described above; `61` times `epochs` epochs from `p`; the conclusion is `Soon` from `s`, not from `p` |
| that `f` is served in time after its first signal | OPEN | |
| the epoch bound from `two_high` | OPEN, not stated | |
| `SevenOddLeft.LooseTwo` | OPEN | |

"The start is over" is said of the time of the complete break or of an earlier time.  `wait_over` does not say that rule W with a lower leader never occurs: it occurs in every break that is completed from below.

**No search was run for this file.**  The brief asks for a look at recorded runs before the proof; the proof covers every run, so this was left out.

## Open

1. **After the first signal of `f`.**  `first_served` says where the target is, not that `f` is on its right row in time, or that it is not called again.  The signal can be for rank `1` while `f` has rank `2`; then the target is above the right row.
2. **The exception of `first_signal`**, a follower of rank `1` with a signal for rank `2`.  It is not excluded, and it should not be expected to be: in the run of `SevenOddEntry` (steps 2 and 7 in its docstring) followers of rank `1` with a partner
   get such targets after an entry.  If at most one follower has rank `2`, `first_served` gives nothing.
3. **The epoch bound**: from `two_high` to the end of the run (`Closed`, over, or at rest) within a constant times `epochs`.  `out_over` treats a leader out of reach while two followers are at most `1/2` under `R`.  Left are the runs in which the leader
   comes back to the signal points again and again, or in which fewer than two followers are that high.
4. `f` `Alone`; `n = 5`; three colours or more.

Import closure: 132 files of `MobilityMatters`, this one included (`SevenOddCalm` has 131).
-/

@[expose] public section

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

namespace SevenOddWait

open SevenSpan (Look plc tgt)
open SevenSpanOdd (offs_mid foll_iff)
open SevenSpanMid (rr row_eq rr_one Gd Mv LastSig Pat)
open SevenMixed (Turn)
open SevenOddHeld (Fix lead_see event)
open SevenOddFresh (two_or)
open SevenOddPrice (Raised Low foll_low way_end gd_le)
open SevenOddCalm (Inv Alone wait_look)

section grid

variable {n m k : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l f i : Fin n} {z : ℝ × ℝ} {R ρ M : ℝ}

/-- **Only a follower at most `1/2` under `R` reads a last signal**, while `f` is at most `1/10` under `R`. -/
theorem no_rise (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (x0 : (x l).1 = 0) (hi : i ≠ l) (S : LastSig col x l i z M k) : R - 1 / 2 ≤ (x i).2 := by
  obtain ⟨-, U⟩ := I.level hκ hf h0 hi S
  by_contra h
  push Not at h
  have hif : f ≠ i := fun h' => by rw [← h'] at h; linarith
  obtain ⟨p1, p2⟩ := S.pat.1 f ⟨hf, hif⟩
  have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ S.k2
  have o1 := S.own.1
  have tf := (I.top f hf).1
  rcases two_or hκ f with hr | hr <;> rw [hr] at p1 p2 <;> push_cast at p1 p2
  · obtain ⟨b, hb, rb⟩ : ∃ b, b ≠ l ∧ rr col b = 2 := by
      obtain ⟨p, q, hp, hq, hne⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
      rcases two_or hκ p with h | h
      · exact ⟨q, hq, (two_or hκ q).resolve_left fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨p, hp, h⟩
    have h1 := U.high x0 hb (fun h => by rw [h, hr] at rb; omega) rb
    have hbi : b ≠ i := fun h' => by rw [h'] at h1; linarith
    have h3 := (S.pat.1 b ⟨hb, hbi⟩).2
    rw [rb] at h3; push_cast at h3
    linarith
  · linarith

/-- A follower more than `1/2` under `R` is not `Raised`. -/
theorem not_up (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hi : i ≠ l) (h : (x i).2 < R - 1 / 2) : ¬ Raised col x l i := fun ⟨x0, _, _, _, S, _⟩ =>
  absurd (no_rise I C hκ hf h0 x0 hi S) (not_le.2 h)

/-- **Where the leader is on its way**, as far as rule W is concerned; `y l` is its target.  In this order: not under `R`; at most `2/5` out, and `2/5` out only when not under `R`; on one height, with a follower more than `1/10`
under it that does not rise; on one height at least `6` under `R`, with a target exactly `2/5` out; or more than `2/5` out, on one side. -/
def Stage (x y : Fin n → ℝ × ℝ) (l : Fin n) (R : ℝ) : Prop :=
  (R ≤ (x l).2 ∧ R ≤ (y l).2) ∨
  ((|(x l).1| ≤ 2 / 5 ∧ |(y l).1| ≤ 2 / 5) ∧ (|(x l).1| = 2 / 5 → R ≤ (x l).2) ∧ (|(y l).1| = 2 / 5 → R ≤ (y l).2)) ∨
  ((y l).2 = (x l).2 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 1 / 10 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 < R - 1 / 2) ∨
  ((y l).2 = (x l).2 ∧ |(y l).1| = 2 / 5 ∧ (x l).2 ≤ R - 6) ∨
  (2 / 5 < |(x l).1| ∧ 2 / 5 < |(y l).1| ∧ 0 < (x l).1 * (y l).1)

/-- **The state while no complete break is under `R`**: a follower with a target above its place is at most `1/2` under `R`; bounds on all heights; and the stage of the leader. -/
structure Pre (x y : Fin n → ℝ × ℝ) (l : Fin n) (R : ℝ) : Prop where
  up : ∀ j, j ≠ l → (y j).2 ≤ (x j).2 ∨ R - 1 / 2 ≤ (x j).2
  floor : ∀ j, j ≠ l → R - 13 / 5 ≤ (x j).2 ∧ R - 13 / 5 ≤ (y j).2
  deep : R - 43 / 5 ≤ (x l).2 ∧ R - 43 / 5 ≤ (y l).2
  stage : Stage x y l R

theorem Pre.move (P : Pre x y l R) (hm : Mv x y x') : Pre x' y l R := by
  refine ⟨fun j hj => ?_, fun j hj => ⟨hm.ge (P.floor j hj).1 (P.floor j hj).2, (P.floor j hj).2⟩, ⟨hm.ge P.deep.1 P.deep.2, P.deep.2⟩, ?_⟩
  · rcases P.up j hj with h | h
    · exact .inl (hm.ge h le_rfl)
    · rcases le_total (y j).2 (x j).2 with h' | h'
      · exact .inl (hm.ge h' le_rfl)
      · exact .inr (hm.ge h (h.trans h'))
  obtain ⟨β, b0, b1, hx⟩ := hm l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hx]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hx]; rfl
  rcases P.stage with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨h1, j, hj, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact .inl ⟨hm.ge h1 h2, h2⟩
  · have ha : |(x' l).1| ≤ |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact SevenOddHeld.abs_mix b0 b1
    have a1 := mul_nonneg b0 (sub_nonneg.2 h2)
    have a2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)
    refine .inr (.inl ⟨⟨by linarith, h2⟩, fun h => ?_, h4⟩)
    rw [h] at ha
    have a3 : β * (2 / 5 - |(y l).1|) = 0 := by linarith
    have a4 : (1 - β) * (2 / 5 - |(x l).1|) = 0 := by linarith
    rcases mul_eq_zero.1 a3 with h5 | h5
    · rw [h5] at a4 e2
      rw [e2, zero_mul, add_zero]
      exact h3 (by linarith)
    · have h6 := h4 (by linarith)
      rcases mul_eq_zero.1 a4 with h7 | h7
      · have : β = 1 := by linarith
        rw [e2, this]; linarith
      · exact hm.ge (h3 (by linarith)) h6
  · have e3 : (x' l).2 = (x l).2 := by rw [e2, h1]; ring
    have h5 : (x' j).2 ≤ (x j).2 := hm.le le_rfl h3
    exact .inr (.inr (.inl ⟨h1.trans e3.symm, j, hj, by rw [e3]; linarith, hm.ge h3 le_rfl, by linarith⟩))
  · have e3 : (x' l).2 = (x l).2 := by rw [e2, h1]; ring
    exact .inr (.inr (.inr (.inl ⟨h1.trans e3.symm, h2, by rw [e3]; exact h3⟩)))
  · obtain ⟨g1, g2⟩ := SevenSpanOdd.mix_abs h3 b0 b1
    rw [← e1] at g1 g2
    refine .inr (.inr (.inr (.inr ⟨?_, h2, g2⟩)))
    rw [g1]
    rcases b0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h1).le]

/-- **The leader does not go more than `6` under all followers**: a bound on its new target. -/
theorem lead_floor (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (fl : ∀ j, j ≠ l → R - 13 / 5 ≤ (x j).2) (hd : R - 43 / 5 ≤ (x l).2) (hT : Turn col x l ρ z) : R - 43 / 5 ≤ z.2 := by
  have between : ∀ {t : ℝ × ℝ} {β : ℝ}, 0 ≤ β → β ≤ 1 → R - 43 / 5 ≤ t.2 → z = partWay (x l) t β → R - 43 / 5 ≤ z.2 := fun {t β} b0 b1 h hz => by
    have : z.2 = (x l).2 + β * (t.2 - (x l).2) := by rw [hz]; rfl
    rw [this]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hd)]
  have r1 := rr_one col f
  obtain ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, hz, hh⟩ := id hT
  have hA := SevenSpan.pts_iff hQ
  by_cases hH : ∃ H, HomeAt n (pts Q (x l).1) H
  · rcases hs with ⟨-, H, hH', ⟨hu, -⟩ | ⟨-, b', -, -, hs⟩⟩ | ⟨hno, -⟩
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · have h1 := ((SevenSpan.home_iff hA).1 hH').1 f (C.inn hf)
      exact between b0 b1 (by rw [hs]; simp only; linarith) hz
    · exact absurd hH hno
  by_cases hW : ∃ h, WaitAt n (pts Q (x l).1) h
  · rcases hs with ⟨h, -⟩ | ⟨-, ⟨-, h, -, ⟨hu, -⟩ | ⟨-, hs⟩⟩ | ⟨hno, -⟩⟩
    · exact absurd h hH
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · exact between b0 b1 (by rw [hs]; simp only; linarith) hz
    · exact absurd hW hno
  have hW' : ¬ ∃ h, WaitAt n (Finset.univ.image x) h := fun ⟨h, hw⟩ => hW ⟨h - (x l).2, by
    obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw
    exact (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW' hT with ⟨hne, V, h1, h2, h3⟩ | h | ⟨-, h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ, hg, β, b0, b1, h⟩⟩⟩
  · refine absurd ⟨V - (x l).2, (SevenSpan.home_iff hA).2 ⟨fun j hj => by rw [h1 j ((foll_iff C.ho C.hn C.hc C.hl).1 hj)], fun b j hb => ?_, 0, l, C.hl, hne⟩⟩ hH
    obtain ⟨h4, h5⟩ := C.ld hb
    rw [h4, h5, offs_mid]
    exact ⟨⟨abs_nonneg _, h2⟩, by linarith⟩
  · have := h.ge (R - 13 / 5) fl
    rw [hκ] at this; push_cast at this
    linarith [this (by linarith)]
  · rw [h]; exact hd
  · by_cases x0 : (x l).1 = 0
    · exact absurd hP (I.no_pat C hκ hf h0 x0 M)
    · obtain ⟨β, b0, b1, h⟩ := h x0
      exact between b0 b1 (by simp only; linarith [(hP.1 f hf).2]) h
  · have hΞ := gd_le (hg f hf)
    rcases h with ⟨-, -, q, hq, h⟩ | ⟨-, q, hq, -, -, -, h⟩ | ⟨-, h⟩
    · linarith [(C.ray hq b0 b1 h).2.1]
    · exact between b0 b1 (by linarith [(C.ray (p := signalFor col x 0 Ξ q) hq zero_le_one le_rfl way_end.symm).2.1]) h
    · exact between b0 b1 (by simp only; linarith) h

/-- **The stage after a *Look* of the leader.** -/
theorem lead_stage (P : Pre x y l R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2) (hF : (x f).2 ≤ R)
    (hyl : y l = x l) (hN : (∃ h, WaitAt n (Finset.univ.image x) h) → R ≤ (x l).2) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l ρ (y' l)) : Stage x y' l R := by
  obtain ⟨z, hz⟩ : ∃ z, z = y' l := ⟨_, rfl⟩
  have same : z = x l → Stage x y' l R := fun h => by
    have : y' = y := funext fun j => by
      by_cases hj : j = l
      · rw [hj, ← hz, h, hyl]
      · exact hy j hj
    rw [this]; exact P.stage
  rw [← hz] at hT
  have hNl : ∀ {j}, Inner n (x j).1 → j ≠ l := fun hj => (foll_iff C.ho C.hn C.hc C.hl).1 hj
  -- a follower lower than the leader by more than `3/4`
  have drop : ∀ g, g ≠ l → (x g).2 + 3 / 4 < (x l).2 → z.2 = (x l).2 → Stage x y' l R := fun g hg h1 h2 => by
    by_cases h3 : R ≤ (x l).2
    · exact .inl ⟨h3, by rw [← hz, h2]; exact h3⟩
    push Not at h3
    exact .inr (.inr (.inl ⟨by rw [← hz, h2], g, hg, by linarith, by rw [hy g hg]; exact (P.up g hg).resolve_right (by linarith), by linarith⟩))
  by_cases hW : ∃ h, WaitAt n (Finset.univ.image x) h
  · -- a complete break, not under `R`
    have hR := hN hW
    obtain ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, hz', hh⟩ := hT
    have hA := SevenSpan.pts_iff hQ
    have w1 : |(x l).1| = 2 / 5 := by
      obtain ⟨h, hw⟩ := hW
      have := (((SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw).1 0 l C.hl).1
      rwa [offs_mid] at this
    rcases hs with ⟨-, H, hH', ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩⟩ | ⟨-, ⟨-, h, -, ⟨hu, -⟩ | ⟨-, hs⟩⟩ | ⟨hno, -⟩⟩
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · obtain rfl := (base_odd C.ho).1 hb'
      have e1 : z.1 = (1 - β) * (x l).1 := by rw [hz', hs]; unfold partWay; simp only; ring
      have e2 : |z.1| = (1 - β) * (2 / 5) := by rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1), w1]
      refine .inr (.inl ⟨⟨w1.le, by rw [← hz, e2]; linarith⟩, fun _ => hR, fun h => ?_⟩)
      rw [← hz, e2] at h
      have : β = 0 := by linarith
      rw [← hz, hz', this]; unfold partWay; simp only; linarith
    · exact absurd C.hl (SevenSpan.not_lead hu)
    · exact same (by rw [hz', hs]; exact SevenSpan.way_self (x l) β)
    · obtain ⟨h, hW⟩ := hW
      obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
      exact absurd ⟨h - (x l).2, (SevenSpan.wait_iff hA).2 ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hno
  have hL : SevenTrueBreaks.Sees col x l z := by
    obtain ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, hz', -⟩ := hT
    exact ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, hz'⟩
  rcases SevenTrueBreaks.lead_look C.hn C.hc C.hl hL hW with ⟨H, h1, h2, s, s0, s1, h3, h4⟩ | ⟨h1, h2⟩ | ⟨w, ⟨g, g1, g2⟩, hw, t, β, b0, b1, hz', hsd, hG⟩
  · obtain ⟨⟨-, a1⟩, a2⟩ := h2 0 l C.hl
    rw [offs_mid] at a1 a2 h4
    have hH := h1 f (C.inn hf)
    have e1 : |z.1| = s * |(x l).1| := by rw [h3, zero_add, sub_zero, abs_mul, abs_of_nonneg s0]
    refine .inr (.inl ⟨⟨a1, by rw [← hz, e1]; nlinarith [abs_nonneg (x l).1]⟩, fun h => by rw [h] at a2; linarith, fun h => ?_⟩)
    rw [← hz] at h ⊢
    rw [e1] at h
    rw [h4]
    have : s * |(x l).1| / 4 = 1 / 10 := by rw [h]; norm_num
    linarith
  · have a1 := h1 0 l C.hl
    unfold Near at a1
    rw [sub_zero] at a1 h2
    refine .inr (.inl ⟨⟨by linarith, by rw [← hz]; linarith⟩, fun h => by linarith, fun h => ?_⟩)
    rw [← hz] at h; linarith
  have hgl := hNl g1
  have hwf := hw f (C.inn hf)
  have e2 : z.2 = (x l).2 + β * (t.2 - (x l).2) := by rw [hz']; rfl
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz']; rfl
  have hsd := hsd rfl
  unfold SevenTrueBreaks.Goes at hG
  simp only [offs_mid] at hG
  rcases hG with ⟨a, ⟨b', l', hb', hl', -⟩ | ht | ⟨c1, -, c3⟩⟩ | ⟨a, ⟨c1, c2, c3⟩ | ⟨-, c1, -, c3⟩ | ⟨c1, -⟩⟩
  · exact absurd (C.ld hl').1 hb'
  · refine same ?_
    rw [hz', ht]; unfold partWay; exact Prod.ext (by simp only; ring) (by simp only; ring)
  · -- from `2/5` further out
    have e3 : z.2 = (x l).2 := by rw [e2, c3]; ring
    by_cases h3 : R ≤ (x l).2
    · exact .inl ⟨h3, by rw [← hz, e3]; exact h3⟩
    rcases P.stage with ⟨p1, -⟩ | ⟨-, p1, -⟩ | ⟨-, j, hj, p2, p3, p4⟩ | ⟨-, -, p1⟩ | ⟨p1, -⟩
    · exact absurd p1 h3
    · exact absurd (p1 a) h3
    · exact .inr (.inr (.inl ⟨by rw [← hz, e3], j, hj, p2, by rw [hy j hj]; exact p3, p4⟩))
    · have := (P.floor g hgl).1
      linarith
    · linarith
  · -- sideways to `2/5`, deep
    have e3 : z.2 = (x l).2 := by rw [e2, c3]; ring
    have dp : (x l).2 ≤ R - 6 := by rw [hκ] at c1; push_cast at c1; linarith
    by_cases h5 : |z.1| = 2 / 5
    · exact .inr (.inr (.inr (.inl ⟨by rw [← hz, e3], by rw [← hz]; exact h5, dp⟩)))
    rcases lt_or_gt_of_ne a with h | h
    · have ha : |z.1| ≤ |(x l).1| + β * (|t.1| - |(x l).1|) := by rw [e1]; exact SevenOddHeld.abs_mix b0 b1
      have hle : |z.1| ≤ 2 / 5 := by rw [c2] at ha; nlinarith
      exact .inr (.inl ⟨⟨h.le, by rw [← hz]; exact hle⟩, fun h' => absurd h' a, fun h' => absurd (by rw [hz]; exact h') h5⟩)
    · have x1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at h; norm_num at h
      have t1 : t.1 ≠ 0 := fun h' => by rw [h', abs_zero] at c2; norm_num at c2
      obtain ⟨g3, g4⟩ := SevenSpanOdd.mix_abs (lt_of_le_of_ne hsd (mul_ne_zero x1 t1).symm) b0 b1
      rw [← e1] at g3 g4
      have hge : 2 / 5 ≤ |z.1| := by rw [g3, c2]; nlinarith
      refine .inr (.inr (.inr (.inr ⟨h, by rw [← hz]; exact lt_of_le_of_ne hge (Ne.symm h5), ?_⟩)))
      rw [← hz]
      have h8 : 0 < (x l).1 * t.1 := lt_of_le_of_ne hsd (mul_ne_zero x1 t1).symm
      have h9 : 0 < ((x l).1 * z.1) * t.1 ^ 2 := by nlinarith [mul_pos h8 g4]
      exact pos_of_mul_pos_left h9 (sq_nonneg _)
  · exact drop g hgl (by rw [g2]; exact c1) (by rw [e2, c3]; ring)
  · -- straight down
    have e3 : z.1 = (x l).1 := by rw [e1, c1]; ring
    rcases lt_or_gt_of_ne a with h | h
    · exact .inr (.inl ⟨⟨h.le, by rw [← hz, e3]; exact h.le⟩, fun h' => absurd h' a, fun h' => absurd (by rw [← hz, e3] at h'; exact h') a⟩)
    · have x1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at h; norm_num at h
      exact .inr (.inr (.inr (.inr ⟨h, by rw [← hz, e3]; exact h, by rw [← hz, e3]; exact mul_self_pos.2 x1⟩)))

/-- **A *Look* keeps the state**, unless the break is complete under `R`. -/
theorem Pre.look (P : Pre x y l R) (I : Inv col x y l f R) (C : Fix col x y e l) (hκ : (palette col).card = 2) (hf : f ≠ l) (h0 : R - 1 / 10 ≤ (x f).2)
    (hN : (∃ h, WaitAt n (Finset.univ.image x) h) → R ≤ (x l).2) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hT : Turn col x i ρ (y' i)) : Pre x y' l R := by
  by_cases hi : i = l
  · subst hi
    refine ⟨fun j hj => by rw [hy j hj]; exact P.up j hj, fun j hj => by rw [hy j hj]; exact P.floor j hj,
      ⟨P.deep.1, lead_floor I C hκ hf h0 (fun j hj => (P.floor j hj).1) P.deep.1 hT⟩, lead_stage P C hκ hf h0 (I.top f hf).1 hyi hN hy hT⟩
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have yl : y' l = y l := hy l fun h => hi h.symm
  have low : (x i).2 < R - 1 / 2 → (y' i).2 ≤ (x i).2 := fun h => foll_low C hi (not_up I C hκ hf h0 hi h) hL
  refine ⟨fun j hj => ?_, fun j hj => ⟨(P.floor j hj).1, ?_⟩, by rw [yl]; exact P.deep, ?_⟩
  · by_cases hj' : j = i
    · subst hj'; exact (lt_or_ge (x j).2 (R - 1 / 2)).imp low id
    · rw [hy j hj']; exact P.up j hj
  · by_cases hj' : j = i
    swap
    · rw [hy j hj']; exact (P.floor j hj).2
    subst hj'
    by_cases hw : ∃ h, WaitAt n (Finset.univ.image x) h
    · linarith [(wait_look C hw hj hL).2.2, hN hw]
    by_cases x0 : (x l).1 = 0
    · rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl x0 hj hw hL with h | ⟨M, k, S⟩
      · rw [h]; exact (P.floor j hj).1
      · have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ S.k2
        linarith [(I.level hκ hf h0 hj S).1, S.new.1]
    · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl x0 hj hw hL with h | ⟨Ξ, k, -, k2, -, h3, -, h4, -, h5, -⟩
      · rw [h]; exact (P.floor j hj).1
      · have k2 : (k : ℝ) ≤ 2 := by exact_mod_cast hκ ▸ k2
        have hΞ : (x f).2 ≤ Ξ := by
          by_cases h : f = j
          · rw [h]; exact h4
          · exact gd_le (h3 f hf h)
        unfold row at h5
        linarith
  · rcases P.stage with h | h | ⟨h1, j, hj, h2, h3, h4⟩ | h | h
    · exact .inl (by rw [yl]; exact h)
    · exact .inr (.inl (by rw [yl]; exact h))
    · refine .inr (.inr (.inl ⟨by rw [yl]; exact h1, j, hj, h2, ?_, h4⟩))
      by_cases hj' : j = i
      · subst hj'; exact low h4
      · rw [hy j hj']; exact h3
    · exact .inr (.inr (.inr (.inl (by rw [yl]; exact h))))
    · exact .inr (.inr (.inr (.inr (by rw [yl]; exact h))))

/-- **A complete break under `R` is settled.** -/
theorem Pre.settled (P : Pre x y l R) (C : Fix col x y e l) (hW : ∃ h, WaitAt n (Finset.univ.image x) h) (hR : (x l).2 < R) : Settled x y := by
  obtain ⟨h, hw⟩ := hW
  obtain ⟨w1, w2⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hw
  obtain ⟨w1, w3⟩ := w1 0 l C.hl
  rw [offs_mid] at w1
  intro b l' hl'
  obtain ⟨rfl, rfl⟩ := C.ld hl'
  rcases P.stage with ⟨p1, -⟩ | ⟨-, p1, -⟩ | ⟨-, j, hj, p1, -⟩ | ⟨-, p1, p2⟩ | ⟨p1, -⟩
  · linarith
  · linarith [p1 w1]
  · linarith [w2 j (C.inn hj)]
  · refine ⟨⟨by rw [offs_mid]; exact w1, by rw [offs_mid]; exact p1⟩, fun g hg => ?_⟩
    have := P.floor g ((foll_iff C.ho C.hn C.hc C.hl).1 hg)
    constructor <;> linarith
  · linarith

end grid

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {l f : Fin w.1.n} {s t v T : ℕ}

open SevenOddEnter (Entry entry_shape Soon)
open SevenOddPrice (entry_fix)

/-- The state holds at an entry. -/
theorem entry_pre (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) :
    Pre (plc r α c s) (tgt r α c s) l (plc r α c s f).2 := by
  obtain ⟨h1, h3, h4, -⟩ := entry_shape ho hn hE.framed hE.row hl
  have e1 : ∀ i j, (plc r α c s i).2 = (plc r α c s j).2 := fun i j => by
    show (r.posAt s i 1 - 0) / α = (r.posAt s j 1 - 0) / α
    rw [h1 i j]
  have e2 : ∀ j, j ≠ l → tgt r α c s j = plc r α c s j := fun j hj => by unfold tgt plc shape; rw [(h3 j hj).1]
  have e3 : (tgt r α c s l).2 = (plc r α c s l).2 := by
    show (aimAt r s l 1 - 0) / α = (r.posAt s l 1 - 0) / α
    rw [h4]
  refine ⟨fun j hj => .inl (by rw [e2 j hj]), fun j hj => by rw [e2 j hj, e1 j f]; constructor <;> linarith, by rw [e3, e1 l f]; constructor <;> linarith, .inl ?_⟩
  rw [e3, e1 l f]; exact ⟨le_rfl, le_rfl⟩

/-- **The state along the run**, as long as `f` is at most `1/10` lower than at the entry and no complete break is under the height of the entry. -/
theorem pre_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (st : s ≤ t) :
    (∀ v, s ≤ v → v < t → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) →
    (∀ v, s ≤ v → v < t → (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h) → (plc r α c s f).2 ≤ (plc r α c v l).2) →
    Pre (plc r α c t) (tgt r α c t) l (plc r α c s f).2 := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  induction t, st using Nat.le_induction with
  | base => exact fun _ _ => entry_pre ho hn hE hl
  | succ t st ih =>
    intro hB hN
    have P := ih (fun v v1 v2 => hB v v1 (by omega)) fun v v1 v2 => hN v v1 (by omega)
    have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf st fun v v1 v2 => hB v v1 (by omega)
    have h0 := hB t st (by omega)
    obtain ⟨hS, F⟩ := C t st
    rcases event hδ hr hn h2 hS with ⟨e1, hm⟩ | ⟨i, h1, h3, h4, hT⟩
    · rw [e1]; exact P.move hm
    · rw [h3]
      exact P.look I F hκ hf (by linarith) (hN t st (by omega)) h1 h4 hT

/-- All places and targets are near the height of the entry, if they are at most `9` under it and `1/10` above it. -/
theorem near_row {u : ℕ} {R : ℝ} (hα : 0 < α) (hκ : (palette w.1.col).card = 2)
    (h : ∀ i, (R - 9 ≤ (plc r α c u i).2 ∧ (plc r α c u i).2 ≤ R + 1 / 10) ∧ R - 9 ≤ (tgt r α c u i).2 ∧ (tgt r α c u i).2 ≤ R + 1 / 10) :
    SevenOddEnter.NearRow r α (R * α) u := by
  refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := h i
  rw [hκ]; push_cast
  constructor <;> rw [abs_le] <;> constructor
  · show _ ≤ (plc r α c u i).2 - R; linarith
  · show (plc r α c u i).2 - R ≤ _; linarith
  · show _ ≤ (tgt r α c u i).2 - R; linarith
  · show (tgt r α c u i).2 - R ≤ _; linarith

/-- **Rule W with the leader lower than at the entry: the start is over**, at that time or before, near the height of the entry. -/
theorem wait_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (sv : s ≤ v)
    (hB : ∀ u, s ≤ u → u ≤ v → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10)
    (hW : ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h) (hlow : (plc r α c v l).2 < (plc r α c s f).2) :
    ∃ u, s ≤ u ∧ u ≤ v ∧ Over r α c u ∧ SevenOddEnter.NearRow r α ((plc r α c s f).2 * α) u := by
  have hex : ∃ u, s ≤ u ∧ (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u)) h) ∧ (plc r α c u l).2 < (plc r α c s f).2 := ⟨v, sv, hW, hlow⟩
  obtain ⟨u, ⟨u1, u2, u3⟩, hmin⟩ : ∃ u, (s ≤ u ∧ (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u)) h) ∧ (plc r α c u l).2 < (plc r α c s f).2) ∧
      ∀ u', u' < u → ¬ (s ≤ u' ∧ (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u')) h) ∧ (plc r α c u' l).2 < (plc r α c s f).2) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun u' h => Nat.find_min hex h⟩
  have uv : u ≤ v := by
    by_contra h
    exact hmin v (by omega) ⟨sv, hW, hlow⟩
  obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
  have hBu := fun v' (v1 : s ≤ v') (v2 : v' < u) => hB v' v1 (by omega)
  have P := pre_run hδ hr h7 h2 hκ hE hl hf u1 hBu fun v' v1 v2 hw => not_lt.1 fun h => hmin v' v2 ⟨v1, hw, h⟩
  have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf u1 hBu
  refine ⟨u, u1, uv, .inr (.inl (P.settled (C u u1).2 u2 u3)), near_row (c := c) hE.framed.1 hκ fun i => ?_⟩
  by_cases hi : i = l
  · subst hi
    exact ⟨⟨by linarith [P.deep.1], I.lead.1⟩, by linarith [P.deep.2], I.lead.2⟩
  · obtain ⟨a1, a2⟩ := P.floor i hi
    obtain ⟨a3, a4⟩ := I.top i hi
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- **As long as the start is not over, rule W makes nobody lower than `1/10` under the height of the entry**: at every complete break the leader is not lower than at the entry. -/
theorem wait_high (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (sv : s ≤ v)
    (hB : ∀ u, s ≤ u → u ≤ v → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ v → ¬ Over r α c u)
    (hW : ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h) : (plc r α c s f).2 ≤ (plc r α c v l).2 := by
  by_contra h
  obtain ⟨u, u1, u2, u3, -⟩ := wait_over hδ hr h7 h2 hκ hE hl hf sv hB hW (not_le.1 h)
  exact hO u u1 u2 u3

/-- **The first target of `f` more than `1/10` under the height of the entry is a signal**, as long as the start is not over: the leader is on a signal point of `f` for a rank `k` under a level `L` that is at most `1/10` under this
height, and all other followers are good for `L`.  The target is not below the right row of `f` for `L`, except when the signal is for rank `2` and `f` has rank `1`. -/
theorem first_signal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (sv : s ≤ v)
    (hB : ∀ u, s ≤ u → u ≤ v → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ v → ¬ Over r α c u) (hL : r.Looks v f)
    (hz : (tgt r α c (v + 1) f).2 < (plc r α c s f).2 - 1 / 10) :
    ∃ L k, 1 ≤ k ∧ k ≤ 2 ∧ plc r α c v l = sig w.1.n (palette w.1.col).card 0 L (plc r α c v f).1 k ∧
      (∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c v) L j) ∧ (plc r α c s f).2 - 1 / 10 ≤ L ∧ (plc r α c v f).2 ≤ L ∧
      (rowOf w.1.col L f ≤ (tgt r α c (v + 1) f).2 ∨ (k = 2 ∧ rr w.1.col f = 1 ∧ row L 2 ≤ (tgt r α c (v + 1) f).2)) := by
  rcases SevenOddCalm.first_low hδ hr h7 h2 hκ hE hl hf ha sv hB hL hz with ⟨h1, h3, h4⟩ | ⟨L, k, k1, k2, h1, h3, h4, h5⟩
  · exfalso
    obtain ⟨e, C⟩ := entry_fix hr (by rw [h7]; decide) (by omega) h2 hE hl
    have F := (C v sv).2
    refine absurd (wait_high hδ hr h7 h2 hκ hE hl hf sv hB hO ⟨(plc r α c v l).2, (SevenSpan.wait_iff (SevenSpan.image_iff _)).2 ⟨fun b j hj => ?_, fun j hj => ?_⟩⟩) (not_le.2 h3)
    · obtain ⟨rfl, rfl⟩ := F.ld hj
      rw [offs_mid]; exact ⟨h1, sub_zero _⟩
    · rw [sub_zero]; exact h4 j ((foll_iff F.ho F.hn F.hc F.hl).1 hj)
  · refine ⟨L, k, k1, k2, h1, h3, by linarith [hB v sv le_rfl], h5, ?_⟩
    have hk : k = 1 ∨ k = 2 := by omega
    rw [row_eq]
    unfold row at h4 ⊢
    rcases two_or hκ f with hr' | hr' <;> rcases hk with rfl | rfl <;> rw [hr'] <;> push_cast at h4 ⊢
    · exact .inl (by linarith)
    · exact .inr ⟨trivial, trivial, h4⟩
    · exact .inl (by linarith)
    · exact .inl (by linarith)

/-- **For a follower of rank `2` with a partner of its colour the first low target is not below its right row.** -/
theorem first_served (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (hk : rr w.1.col f = 2) (sv : s ≤ v)
    (hB : ∀ u, s ≤ u → u ≤ v → (plc r α c s f).2 ≤ (plc r α c u f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ v → ¬ Over r α c u) (hL : r.Looks v f)
    (hz : (tgt r α c (v + 1) f).2 < (plc r α c s f).2 - 1 / 10) :
    ∃ L k, 1 ≤ k ∧ k ≤ 2 ∧ plc r α c v l = sig w.1.n (palette w.1.col).card 0 L (plc r α c v f).1 k ∧
      (∀ j, j ≠ l → j ≠ f → Gd w.1.col (plc r α c v) L j) ∧ (plc r α c s f).2 - 1 / 10 ≤ L ∧ (plc r α c v f).2 ≤ L ∧ rowOf w.1.col L f ≤ (tgt r α c (v + 1) f).2 := by
  obtain ⟨L, k, a1, a2, a3, a4, a5, a6, a7⟩ := first_signal hδ hr h7 h2 hκ hE hl hf ha sv hB hO hL hz
  exact ⟨L, k, a1, a2, a3, a4, a5, a6, a7.resolve_right fun h => by omega⟩

/-- Two followers of rank `2`: then both can take the part of `f` in `first_served`. -/
theorem twins {n m : ℕ} {col : Fin n → Fin m} {l f g : Fin n} (hg : g ≠ l) (hfg : g ≠ f) (h : rr col f = 2) (h' : rr col g = 2) : ¬ Alone col l f :=
  fun ha => ha g hg hfg (SevenSpanMid.rr_col (h'.trans h.symm))

/-- **`SevenOddCalm.uncalled` without its hypothesis on rule W**, as long as the start is not over: a follower without `Low` stays at or above its row for the height of `f`, places and targets. -/
theorem uncalled_high (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f)
    (hB : ∀ v, s ≤ v → v ≤ T → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ T → ¬ Over r α c u) {g : Fin w.1.n} (hg : g ≠ l) (hgf : g ≠ f)
    (hno : ∀ t, s ≤ t → t ≤ T → ¬ Low r α c l f g t) (st : s ≤ t) (tT : t ≤ T) :
    rowOf w.1.col (plc r α c t f).2 g ≤ (plc r α c t g).2 ∧ rowOf w.1.col (plc r α c t f).2 g ≤ (tgt r α c t g).2 :=
  SevenOddCalm.uncalled hδ hr h7 h2 hκ hE hl hf ha hB hg hgf hno
    (fun v v1 v2 _ hW => wait_high hδ hr h7 h2 hκ hE hl hf v1 (fun u u1 u2 => hB u u1 (by omega)) (fun u u1 u2 => hO u u1 (by omega)) hW) st tT

/-- **Two followers beside `f` stay at or above their rows for the height of `f`**, places and targets, as long as `f` waits and the start is not over. -/
theorem two_high (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) (ha : ¬ Alone w.1.col l f) (sT : s ≤ T)
    (hB : ∀ v, s ≤ v → v ≤ T → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) (hO : ∀ u, s ≤ u → u ≤ T → ¬ Over r α c u) :
    ∃ g h, g ≠ h ∧ g ≠ l ∧ h ≠ l ∧ g ≠ f ∧ h ≠ f ∧ ∀ j, j = g ∨ j = h → ∀ t, s ≤ t → t ≤ T →
      rowOf w.1.col (plc r α c t f).2 j ≤ (plc r α c t j).2 ∧ rowOf w.1.col (plc r α c t f).2 j ≤ (tgt r α c t j).2 := by
  obtain ⟨-, g, h, a1, a2, a3, a4, a5, a6⟩ := SevenOddCalm.calm_few hδ hr h7 h2 hκ hE hl hf ha sT hB
  refine ⟨g, h, a1, a2, a3, a4, a5, ?_⟩
  rintro j (rfl | rfl) t t1 t2
  · exact uncalled_high hδ hr h7 h2 hκ hE hl hf ha hB hO a2 a4 (fun t t1 t2 => (a6 t t1 t2).1) t1 t2
  · exact uncalled_high hδ hr h7 h2 hκ hE hl hf ha hB hO a3 a5 (fun t t1 t2 => (a6 t t1 t2).2) t1 t2

/-- **A leader out of reach does not come back: within `61` times `epochs` the start is over or all robots rest**, near the height `R` of the entry (`Soon`, counted from the time `s` of the
entry, so this moment may be before `p`).  At the time `p` the leader rests, not on the middle column and not exactly `2/5` out, not above
`ρ = R - 1/2` and more than `1/3` from `(0, ρ)`, and two followers have places and targets not below `ρ`.  Any other old targets are allowed, and nothing is assumed after `p`. -/
theorem out_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hκ : (palette w.1.col).card = 2)
    (hE : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hf : f ≠ l) {p : ℕ} (sp : s ≤ p)
    (hB : ∀ v, s ≤ v → v ≤ p → (plc r α c s f).2 ≤ (plc r α c v f).2 + 1 / 10) (rest : tgt r α c p l = plc r α c p l)
    (x0 : (plc r α c p l).1 ≠ 0) (x25 : |(plc r α c p l).1| ≠ 2 / 5) {ρ : ℝ} (hρ : ρ = (plc r α c s f).2 - 1 / 2) (hle : (plc r α c p l).2 ≤ ρ)
    (hfar : 1 / 9 < (plc r α c p l).1 ^ 2 + ((plc r α c p l).2 - ρ) ^ 2) {g h : Fin w.1.n} (hgh : g ≠ h) (hg : g ≠ l) (hh : h ≠ l)
    (g1 : ρ ≤ (plc r α c p g).2 ∧ ρ ≤ (tgt r α c p g).2) (g2 : ρ ≤ (plc r α c p h).2 ∧ ρ ≤ (tgt r α c p h).2) (hT : r.EpochsBetween (61 * epochs δ w.1) p T) :
    Soon r α c ((plc r α c s f).2 * α) s T := by
  have ho : Odd w.1.n := by rw [h7]; decide
  have hn : 5 ≤ w.1.n := by omega
  have hα := hE.framed.1
  have pT := epochs_le hT
  by_cases hN : ∀ v, s ≤ v → v < p → (∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c v)) h) → (plc r α c s f).2 ≤ (plc r α c v l).2
  swap
  · push Not at hN
    obtain ⟨v, v1, v2, hW, hlow⟩ := hN
    obtain ⟨u, u1, u2, u3, u4⟩ := wait_over hδ hr h7 h2 hκ hE hl hf v1 (fun u a b => hB u a (by omega)) hW hlow
    exact ⟨u, u1, by omega, .inl u3, u4⟩
  obtain ⟨e, C⟩ := entry_fix hr ho hn h2 hE hl
  have F := (C p sp).2
  have hBp := fun v (v1 : s ≤ v) (v2 : v < p) => hB v v1 v2.le
  have P := pre_run hδ hr h7 h2 hκ hE hl hf sp hBp hN
  have I := SevenOddCalm.inv_run hδ hr h7 h2 hκ hE hl hf sp hBp
  set R := (plc r α c s f).2 with hR
  have dp := P.deep.1
  have F0 : SevenRowRest.Far (palette w.1.col).card (plc r α c p) (tgt r α c p) ρ R := by
    refine ⟨fun l' hl' => ?_, ⟨g, h, hgh, ⟨F.inn hg, g1⟩, F.inn hh, g2⟩, fun j hj => ?_⟩
    · obtain rfl := (F.ld hl').2
      refine ⟨⟨x0, hle, hfar⟩, ?_, .inl ⟨by rw [rest], x25, by rw [rest]⟩⟩
      rw [rest, hκ]; push_cast
      constructor <;> linarith
    · have hj := (foll_iff F.ho F.hn F.hc F.hl).1 hj
      refine ⟨I.top j hj, ?_⟩
      rw [hκ]; push_cast
      by_cases h : (tgt r α c p j).2 ≤ (plc r α c p j).2
      · exact .inr ⟨h, by linarith [(P.floor j hj).2]⟩
      · have h1 := (P.up j hj).resolve_left h
        exact .inl ⟨by linarith, by linarith⟩
  obtain ⟨hE1, hNb⟩ := SevenRowRest.budget hδ hα hn hE.size
  obtain ⟨u, u1, u2, hS, hF⟩ := SevenRowRest.far_ends hδ hr ho hn h2 (C p sp).1.framed (by linarith) F0 hNb (epochs_fewer hT (by omega))
  have Fu := (C u (by omega)).2
  refine ⟨u, by omega, u2, .inl (.inr (.inl hS)), near_row (c := c) hα hκ fun i => ?_⟩
  by_cases hi : i = l
  · subst hi
    obtain ⟨⟨-, b1, -⟩, ⟨b2, b3⟩, hM⟩ := hF.lead i Fu.hl
    have b4 := SevenRow.mode_le hM
    rw [hκ] at b2 b3; push_cast at b2 b3
    exact ⟨⟨by show _ ≤ (placesAt r α c u i).2; linarith, by show (placesAt r α c u i).2 ≤ _; linarith⟩,
      by show _ ≤ (aimsAt r α c u i).2; linarith, by show (aimsAt r α c u i).2 ≤ _; linarith⟩
  · obtain ⟨b1, b2⟩ := hF.floor (Fu.inn hi)
    obtain ⟨⟨b3, b4⟩, -⟩ := hF.foll i (Fu.inn hi)
    rw [hκ] at b1 b2; push_cast at b1 b2
    exact ⟨⟨by show _ ≤ (placesAt r α c u i).2; linarith, by show (placesAt r α c u i).2 ≤ _; linarith⟩,
      by show _ ≤ (aimsAt r α c u i).2; linarith, by show (aimsAt r α c u i).2 ≤ _; linarith⟩

end runs

end SevenOddWait

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
