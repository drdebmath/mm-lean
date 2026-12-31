module

public import MobilityMatters.Survey.Separation.Async.SevenOddLevel

/-!
# Seventh revision, nine robots, two colours: every run after an `Entry` ends in time

Hub task 7604, after tasks 7594 and 7599 (`SevenOddStopped.lean`, `SevenOddLevel.lean`), which were generalised in place for it.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and
proof, pp. 186-189 (the signals p. 187, the last signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  The account, the states and the numbers are ours.  No survey row is booked.

**Results.**  Two colours, a leader `l` of any rank, every team, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near some height.

* `two_nine`: **the statement of `SevenOddLeft.LooseTwo` for `n = 9`**, with the constant `3924` and without its last four hypotheses.  `two_nine_seven` is the same with one constant for `n = 7` and `n = 9`.
* `two_nine_first`: **for every odd `n ≥ 5`**, within `108 * n * epochs` epochs after `Held` the run ends, or it comes to a first `LastPhase`, and there it is in a state `TwoNineLeft`.  This factor **depends on `n`**.

**What is left** (`TwoNineLeft`).  The leader is on the middle column.  There is a level `V` in `[ρ - 1/10, ρ]`, `ρ` the row, and a set `P` of followers whose wrong calls cost at most `ρ - V` together.  Every follower outside `P` has a target at `ρ - 1/10` or higher, or rests on its row for `V`;
whichever follower is left out, there is another one of this kind.  All followers but one show a pattern of last signals.  For `n ≤ 9` the set `P` has at most one element, next to the middle column.

**What this does not say.**  `LooseTwo` is **not proved for odd `n ≥ 11`**.  It asks for one constant for all odd `n ≥ 5`.  For `n = 5` it is settled by `SevenOddTwoFive.five_two` (constant `2412`), and one constant for `n = 5, 7, 9` is `SevenOddTwoFive.five_seven_nine` (`3924`).  For odd `n ≥ 11` the way on from `TwoNineLeft` is open, and no run is given that comes to such a state there.  A run that ends has come to `Over` or to rest once; what follows is not said here.
The constants are not sharp.

## Why nine, and where eleven differs

A follower `d` columns from the middle that is called for the wrong rank costs at least `(sin (2dτ) - sin ((2d-1)τ)) / 3`, `τ = π / (2n)`.  Rule W leaves `1/10` for all calls together.  For `n ≤ 9` two such calls cost more if one of them is next to the middle column and the other at most two columns from it (`SevenOddStopped.stopped_near`), so at most one follower is paid.  Then at a `LastPhase` at least
three followers besides the missing one rest on their rows or have old targets, if `n ≥ 7`, and this fixes the level.  From there `SevenOddStopped.stopped_ends` and `SevenOddLevel.level_ends` apply.

For `n = 11` the least prices next to the middle column and in the second column are about `.0465` and `.0417` (computed by hand, not proved), so two followers can be paid.  The account still holds: all followers together cost so much that at least one is neither paid nor called, whichever is left out (`SevenOddStopped.stop_dear`),
and a leader that comes home from a signal point during a call pays for the call by the way down (`SevenOddCount.homecoming_pays`).  But `StopLow` and `StopUp` have at most one follower below its row besides `i`, and here there can be several.

For `n = 5` one paid follower and the missing one leave only two others, which do not fix the level of the pattern.  `SevenOddExact.held_five` leaves open the case in which the leader and the follower with the wrong call have different colours; `two_nine_first` covers it up to the first `LastPhase`.

## Status

`Run`: `0 < δ`, an admitted run, two different colours, `palette` of size `2`, an `Entry` at `s`, `Held` at `t₁` for the leader `l` and the row `ρ`.

| statement | status | hypotheses |
|---|---|---|
| `two_nine_of` | PROVED | `StopAcc`, `Fix`, two colours, `LastPhase` |
| `two_nine_first` | PROVED | `Run`, `n ≥ 5` odd, `108 * n * epochs` epochs; **alternative in the conclusion**: a first `LastPhase` with `TwoNineLeft` |
| `two_nine_time` | PROVED | `0 < δ`, `0 < α`, `7 ≤ n ≤ 9`, the size of the start |
| `two_nine_seven` | PROVED | `Run`, `n` odd, `7 ≤ n ≤ 9`, `3924 * epochs` epochs |
| `two_nine` | PROVED | `Run`, `n = 9`, `3924 * epochs` epochs |
| the end after `TwoNineLeft` for odd `n ≥ 11` | OPEN | |
| `SevenOddLeft.LooseTwo` for odd `n ≥ 11` | OPEN | |
| `SevenOddLeft.LooseTwo` for `n = 5, 7, 9` | PROVED in `SevenOddTwoFive.lean` (`five_two`, `five_seven_nine`) | |

**No search was run for this file.**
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

namespace SevenOddTwoNine

open SevenSpan (plc tgt)
open SevenSpanMid (Pat)
open SevenOddHeld (Fix Dn)
open SevenOddSink (wt)
open SevenOddEnter (Entry Soon Held)
open SevenOddWrongCalls (LastPhase)
open SevenOddStopped (StopAcc StopNear stoppedTime)
open SevenOddLevel (levTime)

/-- **The states that the account leaves at the first `LastPhase`**, for the row `ρ`: the leader is on the middle column, the level is `V`, and the followers in `P` are paid. -/
structure TwoNineLeft {n m : ℕ} (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ V : ℝ) (P : Finset (Fin n)) : Prop where
  mid : (x l).1 = 0
  pat : ∃ i M, Pat col x (fun j => j ≠ l ∧ j ≠ i) M
  lv : ρ - 1 / 10 ≤ V ∧ V ≤ ρ
  pay : ∑ j ∈ P, wt n (palette col).card e j ≤ ρ - V
  nl : l ∉ P
  few : n ≤ 9 → P.card ≤ 1 ∧ ∀ j ∈ P, StopNear e j
  fo : ∀ j, j ≠ l → V - 5 / 2 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ V
  gd : ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2 ∨ Dn col x y V j
  some : ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ j ∉ P
  ld : (x l).2 ≤ ρ ∧ (y l).2 ≤ ρ ∧ ((V - 1 / 3 ≤ (x l).2 ∧ V - 1 / 3 ≤ (y l).2) ∨ ∀ j, j ≠ l → j ∉ P → ρ - 1 / 10 ≤ (y j).2)

/-- **The account at a `LastPhase`**: no call is pending there, since the leader is on the middle column. -/
theorem two_nine_of {n m : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l q : Fin n} {ρ V : ℝ} {k : ℕ} {P : Finset (Fin n)} (I : StopAcc col x y e l ρ V P q k) (C : Fix col x y e l) (c2 : (palette col).card = 2)
    (hL : LastPhase col x l) : TwoNineLeft col x y e l ρ V P := by
  obtain ⟨h0, hP⟩ := hL
  have ql : q = l := by
    rcases I.ld with ⟨h, -⟩ | ⟨-, -, -, ⟨p, -, hF⟩, -⟩
    · exact h
    · have := hF.1; rw [h0, mul_zero] at this; exact absurd this (lt_irrefl _)
  subst ql
  refine ⟨h0, hP, ⟨I.lv, I.top C⟩, by linarith [I.pay], I.nl, fun h9 => ⟨I.nr h9, I.no h9⟩, I.fo, fun j j1 j2 => I.gd j j1 j1 j2, fun i => ?_, I.xl.1, I.xl.2, ?_⟩
  · obtain ⟨j, j1, j2, -, j3⟩ := I.pin C c2 i
    exact ⟨j, j1, j2, j3⟩
  · exact (I.hh (by rw [h0, abs_zero]; norm_num)).imp_right fun h j j1 j2 => h j j1 j1 j2

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₁ T : ℕ}

/-- **Every odd `n ≥ 5`, two colours, any team**: from `Held` the run ends, or it comes to its first `LastPhase` after a time `t₀` with `Dropped`, in a state `TwoNineLeft`.  The number of epochs is `108 * n` times `epochs`, so this factor depends on `n`. -/
theorem two_nine_first (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (c2 : (palette w.1.col).card = 2)
    (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) (hE : r.EpochsBetween (108 * w.1.n * epochs δ w.1) t₁ T) :
    Soon r α c (ρ * α) s T ∨ ∃ t₀ u, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ SevenRowRest.Dropped r α c ρ t₀ ∧ t₀ ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧
      ∃ e V P, Fix w.1.col (plc r α c u) (tgt r α c u) e l ∧ TwoNineLeft w.1.col (plc r α c u) (tgt r α c u) e l ρ V P := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  have hT := epochs_earlier h3 (epochs_fewer hE (SevenOddCount.steps_le hδ hEn.framed.1 hn hEn.size))
  rcases SevenOddStopped.stopped_last hδ hr ho hn h2 c2 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) hT with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h4, hL, e, C, V, P, q, k, I⟩
  · exact .inl ⟨u, h1.trans u1, u2, h⟩
  · exact .inr ⟨t₀, u, h1, h3, hD, u1, u2, h4, e, V, P, C, two_nine_of I C c2 hL⟩

/-- The number of epochs in the size of the start, for seven and nine robots. -/
theorem two_nine_time (hδ : 0 < δ) (hα : 0 < α) (h7 : 7 ≤ w.1.n) (h9 : w.1.n ≤ 9) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    stoppedTime w.1.n (δ / α) + levTime w.1.n (δ / α) ≤ 3924 * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h1 := SevenOddCount.steps_le (w := w) hδ hα (by omega) hsp
  have h2 := SevenOddEqual.time_le (w := w) hδ hα (by omega) hsp
  have h3 : 108 * w.1.n * epochs δ w.1 ≤ 972 * epochs δ w.1 := Nat.mul_le_mul_right _ (by omega)
  have h4 : 9 ≤ SevenOddEqual.time w.1.n (δ / α) := by unfold SevenOddEqual.time SevenOddEqual.Nn; omega
  have h5 : 5 * (⌊5 / min (δ / α) 1⌋₊ + 1) + 1 ≤ SevenOddReach.steps w.1.n (δ / α) := by
    generalize δ / α = d at hd
    have a1 : ⌊5 / min d 1⌋₊ ≤ ⌊24 / d⌋₊ + 5 := by
      rcases le_total d 1 with h | h
      · rw [min_eq_left h]
        exact (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hd.le)).trans (Nat.le_add_right _ _)
      · rw [min_eq_right h, div_one, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]; exact Nat.le_add_left _ _
    have a2 : ⌊24 / d⌋₊ ≤ ⌊4 * ((w.1.n - 1 : ℕ) : ℝ) / d⌋₊ := by
      have : (6 : ℝ) ≤ ((w.1.n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ w.1.n - 1 by omega)
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hd.le)
    have a3 : 39 * (⌊4 * ((w.1.n - 1 : ℕ) : ℝ) / d⌋₊ + 1) ≤ SevenOddReach.steps w.1.n d := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold stoppedTime levTime
  omega

end run

/-- **`SevenOddLeft.LooseTwo` for seven and nine robots with one constant**, for every team, without its last four hypotheses. -/
theorem two_nine_seven : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → w.1.n ≤ 9 → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T :=
  ⟨3924, fun _ hδ _ h7 h9 ho h2 c2 _ hr _ _ _ _ _ _ hEn hH _ hT => SevenOddLevel.level_held hδ hr ho h7 h9 h2 c2 hEn hH (epochs_fewer hT (two_nine_time hδ hEn.framed.1 h7 h9 hEn.size))⟩

/-- **`SevenOddLeft.LooseTwo` for nine robots**, for every team and a leader of any rank, without its last four hypotheses. -/
theorem two_nine : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 9 → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = 2 →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T := by
  obtain ⟨K, h⟩ := two_nine_seven
  exact ⟨K, fun δ hδ w h9 => h δ hδ w (by omega) h9.le (by rw [h9]; decide)⟩

end SevenOddTwoNine

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
