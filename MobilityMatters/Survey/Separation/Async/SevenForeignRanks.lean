module

public import MobilityMatters.Survey.Separation.Async.SevenEarlySignals
public import MobilityMatters.Survey.Separation.Async.SevenOwnRank

@[expose] public section

/-!
# Seventh revision for `separation/async`: there is no first foreign rank while signals are held.  Even `n ≥ 8`, all readers

Hub task 7272, which continues 7262 (`Async/SevenEarlySignals.lean`) and 7260 (`Async/SevenStillSignals.lean`).  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189;
the signals and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised
program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  The paper
has no statement of this form; all statements below are ours.  No survey row is booked.

**Proved, item (1) of the task: a stretch with held signals has no FIRST foreign rank** (`no_first_foreign`).  If all signals are held and
every last signal before the time `u` is read under the own rank of its reader, and the stretch has `37` epochs before `u`, then a last
signal at `u` is read under the own rank too.  This holds for every reader, closest follower or not, and for any number of colours.
**`LateOwn` is NEITHER PROVED NOR REFUTED; it stays OPEN.**

| source | Lean (`SevenForeignRanks.`) | status |
|---|---|---|
| ours: two followers are `Mute`, that is, call no leader | `two_mute` | PROVED (one state, even `n ≥ 8`) |
| ours: in a last signal every mute follower except the reader is exactly on its row | `mute_look` | PROVED (CONDITIONAL, one *Look*: no waiting view, no homecoming, all leaders on their base columns) |
| ours: a leader on its base column that sees a service with its half not served goes out | `goes_out` | PROVED (one *Look*) |
| ours: after `28` epochs without a last signal the own rank is read | `own_after_silence` | PROVED (CONDITIONAL: `Field`, `AllHeld`; nothing on ranks) |
| ours: the chase of two mute followers | `Chase.reached`, `Chase.kept`, `Chase.from_rest` | PROVED (numbers only, from the structure `Chase`) |
| ours: held signals and own ranks give a `Chase` from a last signal on | `chase_of` | PROVED (CONDITIONAL: `Still`, leaders on their base columns) |
| ours, item (1) of the task: no first foreign rank | `no_first_foreign` | PROVED (CONDITIONAL: `Field`, `AllHeld`, own ranks before, `37` epochs) |
| ours: own ranks for `37` epochs are own ranks for ever | `own_from_window` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| ours, item (2) in part: a foreign rank needs a signal let go or another foreign rank in the `37` epochs before it | `foreign_needs` | PROVED (CONDITIONAL: `Field`); it does not say which of the two, nor which signal |
| ours: a late foreign rank needs another one in the `37` epochs before it | `foreign_again` | PROVED (CONDITIONAL: `LateHeld`, open) |
| ours: late in a stretch there is one window of `37` epochs without a foreign rank | `LateWindow` | **OPEN**, STATED ONLY |
| ours, item (3) in part: `LateOwn` is `LateWindow` | `lateOwn_iff_window` | PROVED (CONDITIONAL: `LateHeld`, open); an implication between open statements |
| ours: the conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8` | `over_of_window` | PROVED (CONDITIONAL: `LateHeld`, `LateWindow`, both open) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it in every stretch of the open statements.  `AllHeld`
(`SevenHeldService.lean`): every signal is right and is held until it is obeyed.  `OwnRank` (`SevenLateClear.lean`): the last signal is read
under the rank of the reader's colour.  `LateHeld` and `LateOwn` say this from `C` epochs on; both are open.

## Why

The level of a follower is its height plus its rank plus `1/2`; on its row under `Ξ` it has the level `Ξ`.  Who reads the rank `k` under `Ξ`
is within `1/4` of the row of rank `k`, so with another rank than its own its level is `3/4` or more away from `Ξ` (`own_near`).

1. **Mute followers.**  Only the closest follower of the colour of a leader may stand off its row in a reading.  So at most two followers
   call, one for each leader, and at least two are mute.  A mute follower that does not read is exactly on `Ξ`.  A mute reader with its
   own rank goes towards `Ξ` and not beyond it (`mute_look`).
2. **The chase.**  By `Still.stays` (task 7260) only last signals move followers after a late last signal.  Two mute followers read each other.
   After one epoch each has its target within `1/4` of its place (`Chase.pends`).  When both have looked again, places and targets lean
   to each other (`lean_step`, `settled_step`), and the next last signal puts all four numbers in one interval of length `1/4`
   (`tight_last`).  This is kept for ever (`tight_step`).  All other followers are then drawn within `1/4` of this interval (`kept`).
   So a reader is at most `1/2` from `Ξ`, less than `3/4`.
3. **Epochs without a last signal.**  If one of the epochs used in 2 has no last signal, then everybody rests at the next one, and 2 holds at
   once (`from_rest`).  If no last signal comes at all before `u`, use `own_after_silence`: after a view of a final phase nobody moves, and all
   levels are within `1/4` of one level.  Without such a view both halves are in one service (`SevenSeenService.Sys.ends`).  With both leaders on
   their base columns all followers are on `X` or on their rows, and the only foreign reading left is that all are still on `X`.  But then a
   leader has looked twice and is off its base column (`busy_out`).

**What this is worth.**  Foreign ranks and signals let go cannot come out of nothing: late in a stretch each needs a cause less than a
fixed number of epochs before.  It does not exclude that foreign ranks follow one another for ever.

## What is left (a flat list)

1. `LateWindow`: a chain of foreign ranks, each within `37` epochs of the last one, ends.  By `own_after_silence` such a chain has no `28` epochs
   without a last signal, if signals are held.
2. Item (2) in full: which signal that was let go comes before a foreign reading.  `foreign_needs` gives only the number of epochs.
3. `LateHeld`, which follows from `LateRight` and `LateRank` (`SevenLateClear.lateHeld_of_rank`).  `LateRight` alone is not enough for
   anything in this file.
4. The numbers `28` and `37` are what the proof gives; they are not claimed to be least.

## Search: evidence, not a proof

Run and posted before the proof: the program of task 7262 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with new
seeds and a count of the foreign last signals that move the reader, by the epoch of the stretch and by what came before.  22 CPU-minutes.

* **Idle starts** (time 0 of a run): `(n, colours) = (8, 2)`: 480760 last signals, 525 foreign; `(8, 3)`: 220569, 33 foreign; `(10, 2)`: 159407, 41
  foreign; `(8, 2)` with a leader away from its base column: 246999, none foreign.
* **Planted old targets** (no run from a frame is claimed for them), all `(8, 2)`: 238289, 15 foreign; deep targets 325672, 55 foreign; one robot
  alone in its colour 149460, 303 foreign.
* All 972 foreign readings are in the first epoch of the stretch, none later (the runs cover the epochs 0 to 13, fewer than the `37` of the theorem).  One of them, planted, comes after a signal let go.
* Control: for `n = 6` the program finds the homecoming of task 7160.

**Limits**: random walks with directed stops at special heights, `n = 8` and `10`, at most three colours.  An absence is no proof.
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

namespace SevenForeignRanks

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same Moves)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (LateRight half_three)
open SevenHeldSignals (Field Gives HeldUntil LateHeld field_of sigA_ne)
open SevenHeldService (AllHeld way_on still foll_at abs_at rest_or event_clear final_clear final_then_none below_ge point_off half_or
  tgt_col inner_of)
open SevenLateClear (LastReads OwnRank)
open SevenStillSignals (Still lv LateOwn)
open SevenOwnRank (own_look same_far two_left)
open SevenEarlySignals (LetGo Foreign letGo_iff)

/-! ## The chase: numbers only -/

section chase

variable {ι : Type*} {p a : ℕ → ι → ℝ} {look sig : ℕ → ι → Prop} {fol : ι → Prop} {x y i g : ι} {s u k : ℕ} {A : ℝ}

/-- **Places `p` and targets `a` while every move of a follower is a last signal with its own rank**, as levels.  `x` and `y` are two
followers that call no leader.  A follower goes on towards its target, or looks and stays, or obeys a last signal under some `Ξ`: then
`x` and `y` are exactly on `Ξ` unless they read, all followers and the new target are within `1/4` of `Ξ`, and if `x` or `y` reads,
its new target is between its place and `Ξ`. -/
structure Chase (p a : ℕ → ι → ℝ) (look sig : ℕ → ι → Prop) (fol : ι → Prop) (x y : ι) (s u : ℕ) : Prop where
  fx : fol x
  fy : fol y
  ne : x ≠ y
  one : ∀ k i j, look k i → look k j → i = j
  step : ∀ k, s ≤ k → k < u → ∀ g, fol g →
    (¬ look k g ∧ a (k + 1) g = a k g ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (k + 1) g = p k g + β * (a k g - p k g)) ∨
    (look k g ∧ p (k + 1) g = p k g ∧ (a (k + 1) g = p k g ∨ sig k g))
  last : ∀ k, s ≤ k → k < u → ∀ i, sig k i → look k i ∧ fol i ∧ ∃ Ξ, (x ≠ i → p k x = Ξ) ∧ (y ≠ i → p k y = Ξ) ∧
    (∀ g, fol g → |p k g - Ξ| ≤ 1 / 4) ∧ |a (k + 1) i - Ξ| ≤ 1 / 4 ∧
    (x = i ∨ y = i → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ a (k + 1) i = p k i + β * (Ξ - p k i))

/-- A point of a segment. -/
theorem mid {v z β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (v ≤ v + β * (z - v) ∧ v + β * (z - v) ≤ z) ∨ (z ≤ v + β * (z - v) ∧ v + β * (z - v) ≤ v) := by
  rcases le_total v z with h | h
  · left; constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · right; constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]

/-- What an event at the time `k` does to one of the two robots `x`, `y`, here `v`; `o` is the other one. -/
def Does (p a : ℕ → ι → ℝ) (look : ℕ → ι → Prop) (k : ℕ) (v o : ι) : Prop :=
  (¬ look k v ∧ a (k + 1) v = a k v ∧ ((p k v ≤ p (k + 1) v ∧ p (k + 1) v ≤ a k v) ∨ (a k v ≤ p (k + 1) v ∧ p (k + 1) v ≤ p k v))) ∨
  (look k v ∧ p (k + 1) v = p k v ∧ a (k + 1) v = p k v) ∨
  (look k v ∧ p (k + 1) v = p k v ∧ p k v - p k o ≤ 1 / 4 ∧ p k o - p k v ≤ 1 / 4 ∧
    ((p k v ≤ a (k + 1) v ∧ a (k + 1) v ≤ p k o) ∨ (p k o ≤ a (k + 1) v ∧ a (k + 1) v ≤ p k v)))

/-- The target of `v` is within `1/4` of its place. -/
theorem Does.pend {v o : ι}
    (h : Does p a look k v o) (hv : look k v ∨ (a k v - p k v ≤ 1 / 4 ∧ p k v - a k v ≤ 1 / 4)) :
    a (k + 1) v - p (k + 1) v ≤ 1 / 4 ∧ p (k + 1) v - a (k + 1) v ≤ 1 / 4 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have hv := hv.resolve_left h1
    rcases h3 with h3 | h3 <;> constructor <;> linarith
  · constructor <;> linarith
  · rcases h5 with h5 | h5 <;> constructor <;> linarith

namespace Chase

variable (C : Chase p a look sig fol x y s u)

include C

theorem mono {s' : ℕ} (h : s ≤ s') : Chase p a look sig fol x y s' u :=
  ⟨C.fx, C.fy, C.ne, C.one, fun k h1 => C.step k (h.trans h1), fun k h1 => C.last k (h.trans h1)⟩

theorem does_x (h1 : s ≤ k) (h2 : k < u) : Does p a look k x y := by
  rcases C.step k h1 h2 x C.fx with ⟨a1, a2, β, b0, b1, a3⟩ | ⟨a1, a2, a3 | a3⟩
  · refine .inl ⟨a1, a2, ?_⟩
    rw [a3]; exact mid b0 b1
  · exact .inr (.inl ⟨a1, a2, a3⟩)
  · obtain ⟨-, -, Ξ, -, c2, c3, -, c5⟩ := C.last k h1 h2 x a3
    obtain ⟨β, b0, b1, c5⟩ := c5 (.inl rfl)
    have c3 := abs_le.1 (c3 x C.fx)
    rw [← c2 C.ne.symm] at c3 c5
    refine .inr (.inr ⟨a1, a2, by linarith, by linarith, ?_⟩)
    rw [c5]; exact mid b0 b1

theorem does_y (h1 : s ≤ k) (h2 : k < u) : Does p a look k y x := by
  rcases C.step k h1 h2 y C.fy with ⟨a1, a2, β, b0, b1, a3⟩ | ⟨a1, a2, a3 | a3⟩
  · refine .inl ⟨a1, a2, ?_⟩
    rw [a3]; exact mid b0 b1
  · exact .inr (.inl ⟨a1, a2, a3⟩)
  · obtain ⟨-, -, Ξ, c2, -, c3, -, c5⟩ := C.last k h1 h2 y a3
    obtain ⟨β, b0, b1, c5⟩ := c5 (.inr rfl)
    have c3 := abs_le.1 (c3 y C.fy)
    rw [← c2 C.ne] at c3 c5
    refine .inr (.inr ⟨a1, a2, by linarith, by linarith, ?_⟩)
    rw [c5]; exact mid b0 b1

set_option linter.unusedSectionVars false in
/-- An invariant. -/
theorem run {P : ℕ → Prop} {t : ℕ} (_hs : s ≤ t) (h0 : P t) (h1 : ∀ k, t ≤ k → k < u → P k → P (k + 1)) :
    ∀ k, t ≤ k → k ≤ u → P k := by
  intro k h
  induction k, h using Nat.le_induction with
  | base => exact fun _ => h0
  | succ k h ih => exact fun h2 => h1 k h h2 (ih (by omega))

/-- **After an epoch the targets of `x` and `y` are within `1/4` of the places.** -/
theorem pends {m : ℕ} (hx : ∃ k, s ≤ k ∧ k < m ∧ look k x) (hy : ∃ k, s ≤ k ∧ k < m ∧ look k y) : ∀ k, m ≤ k → k ≤ u →
    (a k x - p k x ≤ 1 / 4 ∧ p k x - a k x ≤ 1 / 4) ∧ (a k y - p k y ≤ 1 / 4 ∧ p k y - a k y ≤ 1 / 4) := by
  obtain ⟨v, v1, v2, v3⟩ := hx
  obtain ⟨w, w1, w2, w3⟩ := hy
  intro k h1 h2
  exact ⟨C.run (P := fun k => a k x - p k x ≤ 1 / 4 ∧ p k x - a k x ≤ 1 / 4) (show s ≤ v + 1 by omega)
      ((C.does_x v1 (by omega)).pend (.inl v3)) (fun j j1 j2 h => (C.does_x (by omega) j2).pend (.inr h)) k (by omega) h2,
    C.run (P := fun k => a k y - p k y ≤ 1 / 4 ∧ p k y - a k y ≤ 1 / 4) (show s ≤ w + 1 by omega)
      ((C.does_y w1 (by omega)).pend (.inl w3)) (fun j j1 j2 h => (C.does_y (by omega) j2).pend (.inr h)) k (by omega) h2⟩

end Chase

/-- Places and targets of `x` and `y` are in one interval of length `1/4`. -/
def Tight (p a : ℕ → ι → ℝ) (x y : ι) (A : ℝ) (k : ℕ) : Prop :=
  (A ≤ p k x ∧ p k x ≤ A + 1 / 4) ∧ (A ≤ a k x ∧ a k x ≤ A + 1 / 4) ∧ (A ≤ p k y ∧ p k y ≤ A + 1 / 4) ∧ (A ≤ a k y ∧ a k y ≤ A + 1 / 4)

/-- `x` is on its way up, and `y` is not far below the target of `x`; or the same downwards. -/
def Leaning (p a : ℕ → ι → ℝ) (x y : ι) (k : ℕ) : Prop :=
  (p k x ≤ a k x ∧ a k x - p k x ≤ 1 / 4 ∧ a k x - p k y ≤ 1 / 4 ∧ a k x - a k y ≤ 1 / 4) ∨
  (a k x ≤ p k x ∧ p k x - a k x ≤ 1 / 4 ∧ p k y - a k x ≤ 1 / 4 ∧ a k y - a k x ≤ 1 / 4)

/-- Four numbers with small differences are in one interval of length `1/4`. -/
theorem tight_of {v v' w w' : ℝ} (h1 : |v - v'| ≤ 1 / 4) (h2 : |v - w| ≤ 1 / 4) (h3 : |v - w'| ≤ 1 / 4) (h4 : |v' - w| ≤ 1 / 4)
    (h5 : |v' - w'| ≤ 1 / 4) (h6 : |w - w'| ≤ 1 / 4) :
    ∃ A, (A ≤ v ∧ v ≤ A + 1 / 4) ∧ (A ≤ v' ∧ v' ≤ A + 1 / 4) ∧ (A ≤ w ∧ w ≤ A + 1 / 4) ∧ (A ≤ w' ∧ w' ≤ A + 1 / 4) := by
  rw [abs_le] at h1 h2 h3 h4 h5 h6
  have m1 := min_le_left (min v v') (min w w')
  have m2 := min_le_right (min v v') (min w w')
  have m3 := min_le_left v v'
  have m4 := min_le_right v v'
  have m5 := min_le_left w w'
  have m6 := min_le_right w w'
  refine ⟨min (min v v') (min w w'), ?_⟩
  rcases min_choice (min v v') (min w w') with h | h <;> rcases min_choice v v' with h' | h' <;> rcases min_choice w w' with h'' | h'' <;>
    refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩ <;> rw [h] <;> first | (rw [h']; linarith) | (rw [h'']; linarith)

namespace Chase

variable (C : Chase p a look sig fol x y s u)

include C

theorem not_both (hx : look k x) (hy : look k y) : False := C.ne (C.one k x y hx hy)

/-- `Tight` is kept. -/
theorem tight_step (h1 : s ≤ k) (h2 : k < u) (h : Tight p a x y A k) : Tight p a x y A (k + 1) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := h
  have X : (A ≤ p (k + 1) x ∧ p (k + 1) x ≤ A + 1 / 4) ∧ (A ≤ a (k + 1) x ∧ a (k + 1) x ≤ A + 1 / 4) := by
    rcases C.does_x h1 h2 with ⟨-, c2, c3 | c3⟩ | ⟨-, c2, c3⟩ | ⟨-, c2, -, -, c3 | c3⟩ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have Y : (A ≤ p (k + 1) y ∧ p (k + 1) y ≤ A + 1 / 4) ∧ (A ≤ a (k + 1) y ∧ a (k + 1) y ≤ A + 1 / 4) := by
    rcases C.does_y h1 h2 with ⟨-, c2, c3 | c3⟩ | ⟨-, c2, c3⟩ | ⟨-, c2, -, -, c3 | c3⟩ <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  exact ⟨X.1, X.2, Y.1, Y.2⟩

/-- **Once `x` has looked**, it is at rest, or the state is `Leaning` or `Tight`. -/
theorem lean_step (h1 : s ≤ k) (h2 : k < u) (hy : a k y - p k y ≤ 1 / 4 ∧ p k y - a k y ≤ 1 / 4)
    (h : look k x ∨ (∃ A, Tight p a x y A k) ∨ Leaning p a x y k ∨ a k x = p k x) :
    (∃ A, Tight p a x y A (k + 1)) ∨ Leaning p a x y (k + 1) ∨ a (k + 1) x = p (k + 1) x := by
  obtain ⟨y1, y2⟩ := hy
  rcases C.does_x h1 h2 with ⟨c1, c2, c3⟩ | ⟨-, c2, c3⟩ | ⟨c1, c2, c3, c4, c5⟩
  · rcases h.resolve_left c1 with ⟨A, h⟩ | h | h
    · exact .inl ⟨A, C.tight_step h1 h2 h⟩
    · rcases C.does_y h1 h2 with ⟨-, d2, d3⟩ | ⟨-, d2, d3⟩ | ⟨-, d2, d3, d4, d5⟩
      · right; left
        rcases h with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · left; rcases c3 with c3 | c3 <;> rcases d3 with d3 | d3 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · right; rcases c3 with c3 | c3 <;> rcases d3 with d3 | d3 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · right; left
        rcases h with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · left; rcases c3 with c3 | c3 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
        · right; rcases c3 with c3 | c3 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · left
        refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> rcases h with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;>
          rcases c3 with c3 | c3 <;> rcases d5 with d5 | d5 <;> constructor <;> linarith
    · right; right; rcases c3 with c3 | c3 <;> linarith
  · right; right; linarith
  · right; left
    rcases C.does_y h1 h2 with ⟨-, d2, d3⟩ | ⟨d1, -⟩ | ⟨d1, -⟩
    · rcases c5 with c5 | c5
      · left; rcases d3 with d3 | d3 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · right; rcases d3 with d3 | d3 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · exact (C.not_both c1 d1).elim
    · exact (C.not_both c1 d1).elim

/-- **Once `y` has looked too**, the state is `Tight`, or `y` rests and `x` rests or is `Leaning`. -/
def Settled (p a : ℕ → ι → ℝ) (x y : ι) (k : ℕ) : Prop :=
  (∃ A, Tight p a x y A k) ∨ (a k y = p k y ∧ (Leaning p a x y k ∨ a k x = p k x))

omit C in
theorem tight_rest (h : a k y = p k y) (h' : |p k x - p k y| ≤ 1 / 4) (h2 : |a k x - p k x| ≤ 1 / 4) (h3 : |a k x - p k y| ≤ 1 / 4) :
    ∃ A, Tight p a x y A k := by
  have : |p k y - a k y| ≤ 1 / 4 := by rw [h, sub_self, abs_zero]; norm_num
  exact tight_of (by rwa [abs_sub_comm]) h' (by rwa [h]) h3 (by rwa [h]) this

theorem settled_step (h1 : s ≤ k) (h2 : k < u) (hy : a k y - p k y ≤ 1 / 4 ∧ p k y - a k y ≤ 1 / 4)
    (h : Settled p a x y k ∨ (look k y ∧ ((∃ A, Tight p a x y A k) ∨ Leaning p a x y k ∨ a k x = p k x))) : Settled p a x y (k + 1) := by
  have hz : (∃ A, Tight p a x y A k) ∨ Leaning p a x y k ∨ a k x = p k x := by
    rcases h with (h | h) | h
    · exact .inl h
    · exact .inr h.2
    · exact h.2
  rcases C.lean_step h1 h2 hy (.inr hz) with h' | h'
  · exact .inl h'
  rcases C.does_y h1 h2 with ⟨c1, c2, c3⟩ | ⟨-, c2, c3⟩ | ⟨c1, c2, c3, c4, c5⟩
  · rcases h.resolve_right fun h => c1 h.1 with ⟨A, h⟩ | ⟨h, -⟩
    · exact .inl ⟨A, C.tight_step h1 h2 h⟩
    · refine .inr ⟨?_, h'⟩
      rcases c3 with c3 | c3 <;> linarith
  · exact .inr ⟨by linarith, h'⟩
  · -- `y` obeys: `x` does not look
    left
    rcases C.does_x h1 h2 with ⟨-, d2, d3⟩ | ⟨d1, -⟩ | ⟨d1, -⟩
    · rcases hz with ⟨A, h⟩ | h | h
      · exact ⟨A, C.tight_step h1 h2 h⟩
      · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> rcases h with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;>
          rcases d3 with d3 | d3 <;> rcases c5 with c5 | c5 <;> constructor <;> linarith
      · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;>
          rcases d3 with d3 | d3 <;> rcases c5 with c5 | c5 <;> constructor <;> linarith
    · exact (C.not_both d1 c1).elim
    · exact (C.not_both d1 c1).elim

/-- **A last signal makes a `Settled` state `Tight`.** -/
theorem tight_last (h1 : s ≤ k) (h2 : k < u) (hx : a k x - p k x ≤ 1 / 4 ∧ p k x - a k x ≤ 1 / 4)
    (h : Settled p a x y k) (hs : sig k i) : ∃ A, Tight p a x y A (k + 1) := by
  rcases h with ⟨A, h⟩ | ⟨h, h'⟩
  · exact ⟨A, C.tight_step h1 h2 h⟩
  obtain ⟨l1, l2, Ξ, l3, l4, l5, l6, l7⟩ := C.last k h1 h2 i hs
  obtain ⟨x1, x2⟩ := hx
  by_cases hyi : y = i
  · subst hyi
    rcases C.settled_step h1 h2 (by constructor <;> linarith) (.inr ⟨l1, .inr h'⟩) with h'' | ⟨e1, e2⟩
    · exact h''
    · have c := abs_le.1 (l5 y C.fy)
      rw [← l3 C.ne] at c
      have c1 : p (k + 1) y = p k y := by
        rcases C.does_y h1 h2 with ⟨d, -⟩ | ⟨-, d, -⟩ | ⟨-, d, -⟩
        · exact absurd l1 d
        · exact d
        · exact d
      rcases C.does_x h1 h2 with ⟨-, d2, d3⟩ | ⟨d1, -⟩ | ⟨d1, -⟩
      · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> rcases h' with (⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3, f4⟩) | f1 <;>
          rcases d3 with d3 | d3 <;> constructor <;> linarith
      · exact (C.not_both d1 l1).elim
      · exact (C.not_both d1 l1).elim
  · have hy := l4 hyi
    have y0 : p (k + 1) y = p k y ∧ a (k + 1) y = p k y := by
      rcases C.does_y h1 h2 with ⟨-, d2, d3⟩ | ⟨d1, -⟩ | ⟨d1, -⟩
      · constructor
        · rcases d3 with d3 | d3 <;> linarith
        · rw [d2, h]
      · exact absurd (C.one k _ _ d1 l1) hyi
      · exact absurd (C.one k _ _ d1 l1) hyi
    have c := abs_le.1 (l5 x C.fx)
    rw [← hy] at c
    rcases C.does_x h1 h2 with ⟨-, d2, d3⟩ | ⟨-, d2, d3⟩ | ⟨-, d2, d3, d4, d5⟩
    · by_cases hxi : x = i
      · subst hxi
        rcases C.does_x h1 h2 with ⟨d, -⟩ | ⟨-, d2, d3⟩ | ⟨-, d2, d3, d4, d5⟩
        · exact absurd l1 d
        · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
        · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> rcases d5 with d5 | d5 <;> constructor <;> linarith
      · have hx := (l3 hxi).trans hy.symm
        refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> rcases d3 with d3 | d3 <;> constructor <;> linarith
    · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> constructor <;> linarith
    · refine tight_of ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [abs_le] <;> rcases d5 with d5 | d5 <;> constructor <;> linarith

/-- The follower `g` rests or has a target near the interval. -/
def Drawn (p a : ℕ → ι → ℝ) (A : ℝ) (k : ℕ) (g : ι) : Prop := a k g = p k g ∨ (A - 1 / 4 ≤ a k g ∧ a k g ≤ A + 1 / 2)

/-- The level read in a last signal is in the interval of `x` and `y`. -/
theorem level_in (h1 : s ≤ k) (h2 : k < u) (h : Tight p a x y A k) (hs : sig k i) : look k i ∧ fol i ∧ ∃ Ξ, A ≤ Ξ ∧ Ξ ≤ A + 1 / 4 ∧
    (∀ g, fol g → |p k g - Ξ| ≤ 1 / 4) ∧ |a (k + 1) i - Ξ| ≤ 1 / 4 := by
  obtain ⟨l1, l2, Ξ, l3, l4, l5, l6, -⟩ := C.last k h1 h2 i hs
  refine ⟨l1, l2, Ξ, ?_, ?_, l5, l6⟩
  all_goals
    by_cases hx : x = i
    · rw [← l4 fun hy => C.ne (hx.trans hy.symm)]; first | exact h.2.2.1.1 | exact h.2.2.1.2
    · rw [← l3 hx]; first | exact h.1.1 | exact h.1.2

theorem drawn_step (h1 : s ≤ k) (h2 : k < u) (h : Tight p a x y A k) (hg : fol g) (hd : look k g ∨ Drawn p a A k g) :
    Drawn p a A (k + 1) g := by
  rcases C.step k h1 h2 g hg with ⟨a1, a2, β, b0, b1, a3⟩ | ⟨a1, a2, a3 | a3⟩
  · rcases hd.resolve_left a1 with hd | hd
    · left; rw [a2, a3, hd]; ring
    · right; rwa [a2]
  · left; rw [a2, a3]
  · obtain ⟨-, -, Ξ, c1, c2, -, c3⟩ := C.level_in h1 h2 h a3
    rw [abs_le] at c3
    right; constructor <;> linarith

/-- **The good state**: from a last signal on at which `x`, `y` are `Tight` and every follower is `Drawn`, all followers stay within
the interval enlarged by `1/4`. -/
theorem kept {t : ℕ} (h1 : s ≤ t) (h2 : t < u) (hs : sig t i) (hJ : Tight p a x y A t) (hD : ∀ g, fol g → Drawn p a A t g) :
    ∀ k, t ≤ k → k ≤ u → Tight p a x y A k ∧ ∀ g, fol g → (A - 1 / 4 ≤ p k g ∧ p k g ≤ A + 1 / 2) ∧
      (A - 1 / 4 ≤ a k g ∧ a k g ≤ A + 1 / 2) := by
  obtain ⟨-, -, Ξ, c1, c2, c3, -⟩ := C.level_in h1 h2 hJ hs
  refine C.run h1 ⟨hJ, fun g hg => ?_⟩ fun k k1 k2 ⟨K1, K2⟩ => ⟨C.tight_step (by omega) k2 K1, fun g hg => ?_⟩
  · have := abs_le.1 (c3 g hg)
    have hp : A - 1 / 4 ≤ p t g ∧ p t g ≤ A + 1 / 2 := by constructor <;> linarith
    refine ⟨hp, ?_⟩
    rcases hD g hg with h | h
    · rwa [h]
    · exact h
  · obtain ⟨⟨e1, e2⟩, e3, e4⟩ := K2 g hg
    rcases C.step k (by omega) k2 g hg with ⟨a1, a2, β, b0, b1, a3⟩ | ⟨a1, a2, a3 | a3⟩
    · rw [a2, a3]
      refine ⟨?_, e3, e4⟩
      rcases mid (v := p k g) (z := a k g) b0 b1 with h | h <;> constructor <;> linarith
    · rw [a2, a3]; exact ⟨⟨e1, e2⟩, e1, e2⟩
    · obtain ⟨-, -, Ξ, c1, c2, -, c3⟩ := C.level_in (by omega) k2 K1 a3
      rw [abs_le] at c3
      rw [a2]
      refine ⟨⟨e1, e2⟩, ?_, ?_⟩ <;> linarith

/-- **From rest**: a last signal that finds every follower at rest starts the good state. -/
theorem from_rest {t : ℕ} (h1 : s ≤ t) (h2 : t < u) (hs : sig t i) (hr : ∀ g, fol g → a t g = p t g) :
    ∃ A, ∀ k, t ≤ k → k ≤ u → Tight p a x y A k ∧ ∀ g, fol g → (A - 1 / 4 ≤ p k g ∧ p k g ≤ A + 1 / 2) ∧
      (A - 1 / 4 ≤ a k g ∧ a k g ≤ A + 1 / 2) := by
  obtain ⟨l1, l2, Ξ, l3, l4, l5, -⟩ := C.last t h1 h2 i hs
  have hxy : |p t x - p t y| ≤ 1 / 4 := by
    by_cases hx : x = i
    · rw [l4 fun hy => C.ne (hx.trans hy.symm)]; exact l5 x C.fx
    · rw [l3 hx, abs_sub_comm]; exact l5 y C.fy
  obtain ⟨A, hA⟩ := tight_rest (hr y C.fy) hxy (by rw [hr x C.fx, sub_self, abs_zero]; norm_num) (by rw [hr x C.fx]; exact hxy)
  exact ⟨A, C.kept h1 h2 hs hA fun g hg => .inl (hr g hg)⟩

/-- **After some epochs with last signals the good state is reached**: three epochs, a last signal, an epoch, a last signal. -/
theorem reached {m₁ m₂ m₃ m₄ m₅ v v' : ℕ} (hE : ∀ g, fol g → (∃ k, s ≤ k ∧ k < m₁ ∧ look k g) ∧ (∃ k, m₁ ≤ k ∧ k < m₂ ∧ look k g) ∧
      (∃ k, m₂ ≤ k ∧ k < m₃ ∧ look k g) ∧ ∃ k, m₄ ≤ k ∧ k < m₅ ∧ look k g)
    (h1 : m₃ ≤ v) (h2 : v < m₄) (hv : sig v i) (h3 : m₅ ≤ v') (h4 : v' < u) {i' : ι} (hv' : sig v' i') :
    ∃ A, ∀ k, v' ≤ k → k ≤ u → Tight p a x y A k ∧ ∀ g, fol g → (A - 1 / 4 ≤ p k g ∧ p k g ≤ A + 1 / 2) ∧
      (A - 1 / 4 ≤ a k g ∧ a k g ≤ A + 1 / 2) := by
  obtain ⟨ex, ⟨w, w1, w2, w3⟩, -, z, z1, z2, -⟩ := hE x C.fx
  obtain ⟨ey, -, ⟨w', w1', w2', w3'⟩, -⟩ := hE y C.fy
  obtain ⟨q, q1, q2, -⟩ := id ex
  have P := C.pends ex ey
  have Z := C.run (P := fun k => (∃ A, Tight p a x y A k) ∨ Leaning p a x y k ∨ a k x = p k x) (show s ≤ w + 1 by omega)
    (C.lean_step (by omega) (by omega) (P w w1 (by omega)).2 (.inl w3))
    fun k k1 k2 h => C.lean_step (by omega) k2 (P k (by omega) (by omega)).2 (.inr h)
  have Y := C.run (P := fun k => Settled p a x y k) (show s ≤ w' + 1 by omega)
    (C.settled_step (by omega) (by omega) (P w' (by omega) (by omega)).2 (.inr ⟨w3', Z w' (by omega) (by omega)⟩))
    fun k k1 k2 h => C.settled_step (by omega) k2 (P k (by omega) (by omega)).2 (.inl h)
  obtain ⟨A, J⟩ := C.tight_last (by omega) (by omega) (P v (by omega) (by omega)).1 (Y v (by omega) (by omega)) hv
  have J := C.run (P := fun k => Tight p a x y A k) (show s ≤ v + 1 by omega) J fun k k1 k2 h => C.tight_step (by omega) k2 h
  refine ⟨A, C.kept (by omega) h4 hv' (J v' (by omega) (by omega)) fun g hg => ?_⟩
  obtain ⟨-, -, -, o, o1, o2, o3⟩ := hE g hg
  exact C.run (P := fun k => Drawn p a A k g) (show s ≤ o + 1 by omega)
    (C.drawn_step (by omega) (by omega) (J o (by omega) (by omega)) hg (.inl o3))
    (fun k k1 k2 h => C.drawn_step (by omega) k2 (J k (by omega) (by omega)) hg (.inr h)) v' (by omega) (by omega)

end Chase

end chase

/-! ## One *Look*: what a last signal says about the followers that call no leader -/

section look

variable {n m : ℕ} {x x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ Ξ : ℝ} {z : ℝ × ℝ}

/-- **`q` can call the leader of the base `b`**: it has the colour of this leader, and no follower of this colour is closer to it. -/
def CallsAt (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (q : Fin n) (b : ℝ) : Prop :=
  ∃ p, Leads x b p ∧ col q = col p ∧ ∀ j, Foll n (x j).1 → col j = col q → |(x q).1 - b| ≤ |(x j).1 - b|

/-- **A mute follower**: it calls no leader, of its own half or of the other one. -/
def Mute (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (q : Fin n) : Prop := Foll n (x q).1 ∧ ∀ b, ¬ CallsAt col x q b

/-- Who is mute at one time is mute at any other time. -/
theorem Mute.at (h : Team x col e) (h' : Team x' col e) {q : Fin n} (M : Mute col x q) : Mute col x' q := by
  have hf := (h.same_foll h').2 M.1
  refine ⟨hf, fun b ⟨p, h1, h2, h3⟩ => M.2 b ⟨p, (h'.same_lead h).2 h1, h2, fun j f1 f2 => ?_⟩⟩
  have f1' := (h.same_foll h').2 f1
  have := h3 j f1' f2
  rwa [h.same_abs h' M.1, h.same_abs h' f1] at this

/-- **Two followers are mute**, even `n ≥ 8`: only one follower calls a given leader, and each half has three followers. -/
theorem two_mute (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) : ∃ q q', q ≠ q' ∧ Mute col x q ∧ Mute col x q' := by
  have one : ∀ {b}, Base n b → ∀ {j j'}, Foll n (x j).1 → Foll n (x j').1 → CallsAt col x j b → CallsAt col x j' b → j = j' := by
    intro b hb j j' hj hj' ⟨p, p1, p2, p3⟩ ⟨p', q1, q2, q3⟩
    obtain rfl := h.lead_one p1 q1
    exact same_far h hn hb hj hj' (le_antisymm (p3 j' hj' (q2.trans p2.symm)) (q3 j hj (p2.trans q2.symm)))
  have b1 : Base n (half n) := (base_even hn).2 (.inl rfl)
  have b2 : Base n (-half n) := (base_even hn).2 (.inr rfl)
  have c1 := half_three h hn h8 b1
  have c2 := half_three h hn h8 b2
  have hpos : 0 < half n := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast h8
    unfold half; linarith
  -- a half without callers of the base `γ'` has two mute followers
  have main : ∀ β γ γ', Base n γ → (∀ b, Base n b → b = γ ∨ b = γ') → 3 ≤ (halfOf x β).card →
      (∀ j, j ∈ halfOf x β → ¬ CallsAt col x j γ') → ∃ q q', q ≠ q' ∧ Mute col x q ∧ Mute col x q' := by
    intro β γ γ' hγ all c hno
    obtain ⟨j, hj, j', hj', hne, p1, p2⟩ := two_left c (P := fun j => CallsAt col x j γ) fun j hj j' hj' =>
      one hγ (mem_half.1 hj).1 (mem_half.1 hj').1
    have mu : ∀ j ∈ halfOf x β, ¬ CallsAt col x j γ → Mute col x j := fun j hj hc => ⟨(mem_half.1 hj).1, fun b hb => by
      obtain ⟨p, hp, -⟩ := id hb
      rcases all b hp.1 with rfl | rfl
      · exact hc hb
      · exact hno j hj hb⟩
    exact ⟨j, j', hne, mu j hj p1, mu j' hj' p2⟩
  have all : ∀ b, Base n b → b = half n ∨ b = -half n := fun b hb => (base_even hn).1 hb
  by_cases hx : ∃ j ∈ halfOf x (half n), CallsAt col x j (-half n)
  · obtain ⟨j, hj, hc⟩ := hx
    refine main (-half n) (half n) (-half n) b1 all c2 fun j' hj' hc' => ?_
    obtain ⟨f1, f2⟩ := mem_half.1 hj
    obtain ⟨g1, g2⟩ := mem_half.1 hj'
    obtain rfl := one b2 f1 g1 hc hc'
    linarith [own_unique b1 b2 (h.onCol f1) f2 g2]
  · push Not at hx
    exact main (half n) (half n) (-half n) b1 all c1 hx

/-- **What a last signal of `i` says**, read under `Ξ` with the rank `k`: `LastReads`; every mute follower except `i` is exactly on its
row under `Ξ`; and if `i` is mute and `k` is its own rank, then its new target is between its place and its row. -/
theorem mute_look (h : Team x col e) (hn : ¬ Odd n) (hld : ∀ b, Base n b → ∃ p, Leads x b p)
    (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β) :
    ∃ Ξ k, LastReads col x i z Ξ k ∧ (∀ q, q ≠ i → Mute col x q → (x q).2 = Ξ - below col q) ∧
      (k = rk (palette col) (col i) → Mute col x i → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (Ξ - below col i - (x i).2)) := by
  obtain ⟨Q, k, Ξ, β, t, hQ, hk, hR, hLg, hRep, stay, b0, b1, ez⟩ := own_look h hn hW hH hi hT hz hon
  have hu : ∀ b, Base n b → ¬ Wide (x i).1 b := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  obtain ⟨v, hv⟩ : ∃ v, v = (x i).2 := ⟨_, rfl⟩
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := fun {g} hg => by
    rw [hv]; exact Finset.mem_insert_of_mem (hQ.mem hg)
  have self : ((((x i).1, 0) : ℝ × ℝ), k) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := Finset.mem_insert_self _ _
  have offg : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = (x g).2 - (Ξ + v - below col g) := fun g => by
    unfold off row below; simp only; ring
  have offi : off (palette col) Ξ ((((x i).1, 0) : ℝ × ℝ), k) = -row Ξ (rk (palette col) k) := by unfold off; simp only; ring
  have ho := (hR.1.1.2.1 _ self hi).1
  rw [offi, abs_neg] at ho
  have hue : rk (palette col) k = rk (palette col) (col i) → k = col i := fun h => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd h (rk_lt (mem_palette col i) h').ne
    · exact absurd h (rk_lt hk h').ne'
  have base : ∀ θ : ℝ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → t.2 = row Ξ (rk (palette col) k) + θ → (θ < 0 → ∀ β p, Leads x β p →
      (x p).2 = Ξ + v ∨ ∃ j : ℕ, 1 ≤ j ∧ (x p).2 = row (Ξ + v) j) → LastReads col x i z (Ξ + v) (rk (palette col) k) := by
    intro θ t1 t2 ht hset
    have b1' := sub_nonneg.2 b1
    have up : ∀ j : ℕ, row (Ξ + v) j = row Ξ j + v := fun j => by unfold row; ring
    have ho := abs_le.1 ho
    refine ⟨rk_pos hk, fun g hg hgi => ?_, ?_, ?_, fun h1 h2 => hset ?_⟩
    · have := (hR.1.1.2.1 _ (mem hgi) hg).1
      rw [offg] at this
      rwa [row_at]
    · rw [up, ← hv, abs_le]; constructor <;> linarith [ho.1, ho.2]
    · rw [up, ez, ht, ← hv, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left t1 b0, mul_le_mul_of_nonneg_left t2 b0,
        mul_nonneg b1' (sub_nonneg.2 ho.1), mul_nonneg b1' (sub_nonneg.2 ho.2)]
    · rw [up] at h1 h2
      rw [ez, ht] at h1
      by_contra hcon
      nlinarith [mul_nonneg b0 (not_lt.1 hcon), mul_nonneg b1' (show 0 ≤ -row Ξ (rk (palette col) k) by linarith)]
  -- a mute follower of a colour that may be off is on its row
  have call : ∀ q, q ≠ i → Mute col x q → col q = k → (x q).2 = Ξ + v - below col q := by
    intro q hqi M hqk
    by_contra hne
    obtain ⟨b, hC⟩ := (hR.1.1.2.1 _ (mem hqi) M.1).2 (by rw [offg]; exact sub_ne_zero.2 hne)
    obtain ⟨p, hp⟩ := hld b hC.1
    have hpi : p ≠ i := fun e' => hu b hp.1 (e' ▸ hp.2)
    refine M.2 b ⟨p, hp, (hLg _ (mem hqi) M.1 b hC _ (mem hpi) (h.lead_near hp)).symm, fun j f1 f2 => ?_⟩
    by_cases hj : j = i
    · rw [hj]; exact hC.2.1 _ self hi hqk.symm
    · exact hC.2.1 _ (mem hj) f1 f2
  -- the reader with its own colour, if it has a reason to call
  have needs : ∀ {b}, Needs n (palette col) (insert ((((x i).1, 0) : ℝ × ℝ), k) Q) Ξ (x i).1 k b →
      rk (palette col) k = rk (palette col) (col i) → ¬ Mute col x i := by
    intro b hN hke M
    have hke := hue hke
    obtain ⟨l₀, hl₀, l1, l2, -⟩ := hN.2.2
    obtain ⟨p, hp⟩ := hld b hN.1
    have hp' : col p = k := by
      rcases Finset.mem_insert.1 hl₀ with rfl | hq
      · simp only at l1
        exact absurd (l1 ▸ hi) (fun hf => hf b hN.1 (by unfold Near; simp))
      · obtain ⟨p', -, rfl⟩ := (hQ _).1 hq
        simp only at l2
        have hw : Leads x b p' := ⟨hN.1, wide_of_near (by unfold Near; rw [show (x p').1 = b from l1]; simp)⟩
        rw [h.lead_one hp hw]; exact l2
    refine M.2 b ⟨p, hp, hke.symm.trans hp'.symm, fun j' f1 f2 => ?_⟩
    by_cases hj : j' = i
    · rw [hj]
    · exact hN.2.1 _ (mem hj) f1 (f2.trans hke.symm)
  have goal : LastReads col x i z (Ξ + v) (rk (palette col) k) → (∀ g, Foll n (x g).1 → g ≠ i → col g ≠ k →
      off (palette col) Ξ (((x g).1, (x g).2 - v), col g) = 0) →
      (rk (palette col) k = rk (palette col) (col i) → Mute col x i → t.2 = row Ξ (rk (palette col) k)) →
      ∃ Ξ k, LastReads col x i z Ξ k ∧ (∀ q, q ≠ i → Mute col x q → (x q).2 = Ξ - below col q) ∧
      (k = rk (palette col) (col i) → Mute col x i → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (Ξ - below col i - (x i).2)) := by
    intro L hex ht
    refine ⟨Ξ + v, rk (palette col) k, L, fun q hqi M => ?_, fun hke M => ⟨β, b0, b1, ?_⟩⟩
    · by_cases hq : col q = k
      · exact call q hqi M hq
      · have := hex q M.1 hqi hq
        rw [offg] at this; linarith
    · rw [ez, ht hke M, hke, ← hv]; unfold row below; ring
  have hRep := id hRep
  unfold Reply at hRep
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨⟨⟨b, hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ht stay
  · refine goal (base (-(1 / 4)) le_rfl (by norm_num) (by rw [ht]; ring) fun _ β' p hp => ?_)
      (fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne)) fun hke M => absurd M (needs hN hke)
    have hpi : p ≠ i := fun e' => hu β' hp.1 (e' ▸ hp.2)
    rcases (hSt.1 β' hp.1 _ (mem hpi) (h.lead_near hp)).2 with h1 | ⟨j, j1, -, h1⟩
    · exact .inl (by simp only at h1; linarith)
    · refine .inr ⟨j, j1, ?_⟩
      simp only at h1
      unfold row at h1 ⊢
      linarith
  · exact goal (base (1 / 4) (by norm_num) le_rfl (by rw [ht]) fun h => absurd h (by norm_num))
      (fun g hg hgi hne => sub_eq_zero.2 (hSt.2 _ (mem hgi) hg hne)) fun hke M => absurd M (needs hN hke)
  · exact absurd ht stay
  · refine goal (base 0 (by norm_num) (by norm_num) (by rw [ht, add_zero]) fun h => absurd h (lt_irrefl _)) (fun g hg hgi hne => ?_)
      fun _ _ => by rw [ht]
    by_contra hx
    refine hne (hR.1.2 _ (mem hgi) _ self hg hi hx fun h0 => stay ?_)
    rw [offi] at h0
    rw [ht, show row Ξ (rk (palette col) k) = 0 by linarith]

/-- **A leader on its base column that sees a service in which no follower of its half is served goes out**: its new target is off the base
column, by the least move. -/
theorem goes_out {p : Fin n} {a : Fin m} {b : ℝ} (h : Team x col e) (hp : Leads x b p) (hρ : 0 < ρ)
    (hT : SevenMixed.Turn col x p ρ z)
    (hI : InService n (palette col) (seenBy col x p a) Ξ) (hx : (x p).1 = b) (hall : ∀ f, Foll n (x f).1 → Own b (x f).1 → (x f).2 = Ξ) :
    z.1 ≠ b := by
  obtain ⟨S, O⟩ := serve_of h hp hI
  have hC : Service.InOrder col x x Ξ := ⟨.inl ⟨S, O⟩, serve_notLow h S⟩
  obtain ⟨Q, σ, β, s, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hTl := Service.team_shift h (x p).2
  have hv0 : (lower (x p).2 x p).2 = 0 := sub_self _
  have hs6 := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hs3 := (Service.look_same hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs6
  have hu : Service.UnitDest col x p (s.1, s.2 + (x p).2) := ⟨Q, σ, s, hσ, hQ, hs3, rfl⟩
  have offr : ∀ f, Foll n (x f).1 → Own b (x f).1 → Service.OffRow col x Ξ f := fun f hf ho => ⟨hf, by
    rw [hall f hf ho, row_at]; have := below_ge col f; intro h; linarith⟩
  obtain ⟨f₀, hf₀, ho₀, -⟩ := h.served_ne hp.1 p
  rcases Service.serve_dest_lead h S ⟨f₀, offr f₀ hf₀ ho₀⟩ hp hu with ⟨-, ⟨g, hg, hgo, -, -, hx'⟩ | hno⟩ |
    ⟨f, hf, ho, a, a0, a1, hx', ⟨e1, -⟩ | ⟨-, -, hrow⟩⟩
  · exact absurd (by rw [← hx']; exact hx) (point_off (Ξ := Ξ) h hp.1 hg hgo)
  · exact absurd ho₀ (hno f₀ (offr f₀ hf₀ ho₀))
  · have hne := point_off (Ξ := Ξ) h hp.1 hf ho
    intro hzb
    rw [hz, e1] at hzb
    unfold partWay at hzb
    simp only [hx] at hzb
    have h3 : β * ((signalFor col x b Ξ f).1 - b) = 0 := by linarith
    have hβ : β = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
    rcases hd with hd | hd
    · linarith
    · have e2 : z = x p := by rw [hz, hβ]; unfold partWay; simp
      rw [e2] at hd
      unfold Service.sqDist at hd
      nlinarith [pow_pos hρ 2]
  · exact absurd hrow (offr f hf ho).2

end look

/-! ## A last signal in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- The level of the target of `g` at the time `k`. -/
def la (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k : ℕ) (g : Fin w.1.n) : ℝ := (tgt r α c k g).2 + below w.1.col g

section field

variable (F : Field r α c e b b' l l' s T)

include F

/-- `mute_look` at a time of a run, in levels. -/
theorem reads {u : ℕ} {i : Fin w.1.n} (h1 : s ≤ u) (h2 : u ≤ T) (L : LastSignal r α c u i) :
    ∃ Ξ k, LastReads w.1.col (plc r α c u) i (tgt r α c (u + 1) i) Ξ k ∧
      (∀ q, q ≠ i → Mute w.1.col (plc r α c u) q → lv r α c u q = Ξ) ∧
      (k = rk (palette w.1.col) (w.1.col i) → Mute w.1.col (plc r α c u) i →
        ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ la r α c (u + 1) i = lv r α c u i + β * (Ξ - lv r α c u i)) := by
  obtain ⟨-, -, hT⟩ := F.duo.look L.2.1.1
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  obtain ⟨Ξ, k, R, h3, h4⟩ := mute_look (F.team h1 h2) F.duo.even (fun β hβ => by
    have hb := (F.duo.lead u).1
    have hb' := (F.duo.lead' u).1
    have hne := F.duo.ne
    rw [base_even F.duo.even] at hb hb' hβ
    by_cases h : β = b
    · exact ⟨l, h ▸ F.duo.lead u⟩
    · have : β = b' := by
        rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rcases hβ with hβ | hβ <;>
          first | exact absurd (hb.trans hb'.symm) hne | exact absurd (hβ.trans hb.symm) h | exact hβ.trans hb'.symm
      exact ⟨l', this ▸ F.duo.lead' u⟩) q1 q2 L.1 hT L.2.1.2 L.2.2
  refine ⟨Ξ, k, R, fun q hq M => ?_, fun hk M => ?_⟩
  · unfold lv; rw [h3 q hq M]; ring
  · obtain ⟨β, b0, b1, h5⟩ := h4 hk M
    refine ⟨β, b0, b1, ?_⟩
    unfold la lv; rw [h5]; ring

omit F in
/-- **A reader near the level that it reads reads its own rank.** -/
theorem own_near {u : ℕ} {i : Fin w.1.n} {Ξ : ℝ} {k : ℕ} (R : LastReads w.1.col (plc r α c u) i (tgt r α c (u + 1) i) Ξ k)
    (h : |lv r α c u i - Ξ| ≤ 1 / 2) : OwnRank r α c u i := by
  have h1 := abs_le.1 R.own
  have h := abs_le.1 h
  unfold lv below at h
  unfold row at h1
  have e1 : k < rk (palette w.1.col) (w.1.col i) + 1 := by
    have : (k : ℝ) < rk (palette w.1.col) (w.1.col i) + 1 := by linarith
    exact_mod_cast this
  have e2 : rk (palette w.1.col) (w.1.col i) < k + 1 := by
    have : ((rk (palette w.1.col) (w.1.col i) : ℕ) : ℝ) < k + 1 := by linarith
    exact_mod_cast this
  obtain rfl : k = rk (palette w.1.col) (w.1.col i) := by omega
  exact ⟨Ξ, R⟩

/-- **A last signal with the own rank**, in levels. -/
theorem reads_own {u : ℕ} {i q : Fin w.1.n} (h1 : s ≤ u) (h2 : u ≤ T) (L : LastSignal r α c u i) (O : OwnRank r α c u i)
    (hq : q ≠ i) (M : Mute w.1.col (plc r α c u) q) :
    ∃ Ξ, (∀ q, q ≠ i → Mute w.1.col (plc r α c u) q → lv r α c u q = Ξ) ∧
      (∀ g, Foll w.1.n (plc r α c u g).1 → |lv r α c u g - Ξ| ≤ 1 / 4) ∧ |la r α c (u + 1) i - Ξ| ≤ 1 / 4 ∧
      (Mute w.1.col (plc r α c u) i → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ la r α c (u + 1) i = lv r α c u i + β * (Ξ - lv r α c u i)) := by
  obtain ⟨Ξ, k, R, h3, h4⟩ := reads F h1 h2 L
  obtain ⟨Ξ', R'⟩ := O
  have hk : k = rk (palette w.1.col) (w.1.col i) := by
    have a1 := R'.near q M.1 hq
    have a2 := h3 q hq M
    have a3 := abs_le.1 R'.own
    have a4 := abs_le.1 R.own
    rw [row_at, abs_le] at a1
    unfold lv at a2
    unfold row at a3 a4
    have e1 : k < rk (palette w.1.col) (w.1.col i) + 1 := by
      have : (k : ℝ) < rk (palette w.1.col) (w.1.col i) + 1 := by linarith
      exact_mod_cast this
    have e2 : rk (palette w.1.col) (w.1.col i) < k + 1 := by
      have : ((rk (palette w.1.col) (w.1.col i) : ℕ) : ℝ) < k + 1 := by linarith
      exact_mod_cast this
    omega
  refine ⟨Ξ, h3, fun g hg => ?_, ?_, h4 hk⟩
  · by_cases hgi : g = i
    · subst hgi
      have := R.own
      rw [hk] at this
      unfold lv below
      unfold row at this
      convert this using 2; ring
    · have := R.near g hg hgi
      rw [row_at] at this
      unfold lv
      convert this using 2; ring
  · have := R.aim
    rw [hk] at this
    unfold la below
    unfold row at this
    convert this using 2; ring

/-- Two mute followers for the whole stretch. -/
theorem mutes (hsT : s ≤ T) : ∃ q q', q ≠ q' ∧ ∀ k, s ≤ k → k ≤ T → Mute w.1.col (plc r α c k) q ∧ Mute w.1.col (plc r α c k) q' := by
  obtain ⟨q, q', hne, M, M'⟩ := two_mute (F.team le_rfl hsT) F.duo.even F.n8
  exact ⟨q, q', hne, fun k h1 h2 => ⟨M.at (F.team le_rfl hsT) (F.team h1 h2), M'.at (F.team le_rfl hsT) (F.team h1 h2)⟩⟩

end field

/-! ## A stretch without last signals -/

/-- Both places of a leader on one ray, and it does not go home while nobody of its half is served. -/
theorem on_ray {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h z : Fin N → ℝ} {p v p' v' X : ℝ} (I : InHalf H a d ρ κ h z p v p' v' X)
    (hρ : ∀ g ∈ H, 0 < ρ g) (ha : ∀ g ∈ H, a g ≠ 0) (hX : ∀ g ∈ H, h g = X) :
    ∃ A σ σ' : ℝ, A ≠ 0 ∧ 0 ≤ σ ∧ σ ≤ σ' ∧ p = σ * A ∧ p' = σ' * A := by
  obtain ⟨-, g, hg, σ, σ', s0, -, -, -, e1, e2, -, c2, -⟩ := I
  refine ⟨a g, σ, σ', ha g hg, s0, ?_, e1.1, e2.1⟩
  by_contra hlt
  have := c2 (not_le.1 hlt)
  rw [hX g hg] at this
  linarith [hρ g hg]

/-- With the leader on its base column everybody of its half rests on the level or on its row. -/
theorem on_base {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h z : Fin N → ℝ} {p v p' v' X : ℝ} (I : InHalf H a d ρ κ h z p v p' v' X)
    (ha : ∀ g ∈ H, a g ≠ 0) (hp : p = 0) : ∀ g ∈ H, h g = X ∨ h g = X - ρ g := by
  intro g hg
  rcases I.1 g hg with h | h
  · exact h.2
  · have := h.2.2.2.1.1
    rw [hp, one_mul] at this
    exact absurd this.symm (ha g hg)

/-- **In a stretch with services only a leader whose half is not served is off its base column** after two *Look*s: if all followers
of its half are on the level at the end, it is not on its base column there. -/
theorem busy_out {u m m' m'' : ℕ} (B : Busy r α c e b b' l l' s u) {X : ℝ} (E : r.EpochsBetween 24 s m) (E₁ : r.Epoch m m')
    (E₂ : r.Epoch m' m'') (hu : m'' ≤ u)
    (I : ∀ t, m ≤ t → t ≤ u → InHalf (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
      (below w.1.col) (far (plc r α c s) b) (fun g => (plc r α c t g).2) (fun g => (tgt r α c t g).2)
      ((plc r α c t l).1 - b) (plc r α c t l).2 ((tgt r α c t l).1 - b) (tgt r α c t l).2 X)
    (hX : ∀ g ∈ halfOf (plc r α c s) b, (plc r α c u g).2 = X) : (plc r α c u l).1 ≠ b := by
  have D := B.duo
  have a0 := epochs_le E
  have a1 := E₁.1
  have a2 := E₂.1
  have hsT : s ≤ u := by omega
  have S := B.sys hsT
  have h₀ := B.team le_rfl hsT
  have hA : ∀ g ∈ halfOf (plc r α c s) b, sigA w.1.col (plc r α c s) b g ≠ 0 := fun g hg =>
    sigA_ne h₀ (D.lead s).1 (mem_half.1 hg).1 (mem_half.1 hg).2
  have hρ : ∀ g ∈ halfOf (plc r α c s) b, 0 < below w.1.col g := fun g _ => by linarith [below_ge w.1.col g]
  -- the followers of the half are on the level all the time
  have hd : ∀ t, m ≤ t → t ≤ u → ∀ g ∈ halfOf (plc r α c s) b, (tgt r α c t g).2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ X :=
    fun t t1 t2 g hg => by
      have hr := hρ g hg
      rcases (I t t1 t2).1 g hg with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3, -⟩
      · exact ⟨h1.le, h2.le⟩
      · exact ⟨h1.le, by linarith⟩
      · exact ⟨h2, h3⟩
  have low : ∀ t, m ≤ t → ∀ k, t ≤ k → k ≤ u → ∀ g ∈ halfOf (plc r α c s) b, (plc r α c k g).2 ≤ (plc r α c t g).2 := by
    intro t t1 k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ g _ => le_rfl
    | succ k hk ih =>
      intro k2 g hg
      exact (S.low (show s ≤ k by omega) (by omega) (fun g hg => (hd k (by omega) (by omega) g hg).1) g hg).trans (ih (by omega) g hg)
  have flat : ∀ t, m ≤ t → t ≤ u → ∀ g ∈ halfOf (plc r α c s) b, (plc r α c t g).2 = X := fun t t1 t2 g hg =>
    le_antisymm (hd t t1 t2 g hg).2 (by rw [← hX g hg]; exact low t t1 u t2 le_rfl g hg)
  have ray := fun t (t1 : m ≤ t) (t2 : t ≤ u) => on_ray (I t t1 t2) hρ hA (flat t t1 t2)
  -- a place off the column has a target off the column
  have aim : ∀ t, m ≤ t → t ≤ u → (plc r α c t l).1 ≠ b → (tgt r α c t l).1 ≠ b := by
    intro t t1 t2 hne h0
    obtain ⟨A, σ, σ', hA', s0, s1, e1, e2⟩ := ray t t1 t2
    rw [h0, sub_self] at e2
    have : σ' = 0 := (mul_eq_zero.1 e2.symm).resolve_right hA'
    have : σ = 0 := by linarith
    rw [this, zero_mul] at e1
    exact hne (by linarith)
  -- the first *Look*
  obtain ⟨v, v1, v2, hv⟩ := Sys.look_in E₁ l
  obtain ⟨v', w1, w2, hv'⟩ := Sys.look_in E₂ l
  have first : (tgt r α c (v + 1) l).1 ≠ b := by
    obtain ⟨-, x2, hT⟩ := D.look hv
    by_cases hx : (plc r α c v l).1 = b
    · have h := B.team (show s ≤ v by omega) (show v ≤ u by omega)
      obtain ⟨⟨a, Ξ, hI⟩, -⟩ := B.view v (by omega) (by omega) b l (D.lead v) hv
      have eX : Ξ = X := by
        obtain ⟨S', O⟩ := serve_of h (D.lead v) hI
        obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead v) S' O fun _ _ => rfl
        exact (I v v1 (by omega)).reading S.geo V1 ⟨g, hg, σ, s0, s1, e1⟩
      subst eX
      exact goes_out h (D.lead v) D.step_pos hT hI hx fun f hf ho =>
        flat v v1 (by omega) f ((same_half (b := b) h₀ h).2 ⟨hf, ho⟩)
    · exact aim (v + 1) (by omega) (by omega) (by rw [x2]; exact hx)
  -- the target stays off the column
  have target : ∀ k, v + 1 ≤ k → k ≤ u → (tgt r α c k l).1 ≠ b := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => first
    | succ k hk ih =>
      intro k2
      have ih := ih (by omega)
      rcases D.one k l with ⟨β, -, -, -, x2⟩ | ⟨-, x1, x2, -⟩
      · rw [x2]; exact ih
      · exact aim (k + 1) (by omega) k2 (by rw [x2, ← x1]; exact ih)
  -- from the second *Look* on the place is off it
  have place : ∀ k, v' ≤ k → k ≤ u → (plc r α c k l).1 ≠ b := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro k2
      rw [← (D.look hv').1]; exact target v' (by omega) k2
    | succ k hk ih =>
      intro k2
      have ih := ih (by omega)
      rcases D.one k l with ⟨β, b0, b1, x1, -⟩ | ⟨-, -, x2, -⟩
      · obtain ⟨A, σ, σ', hA', s0, s1, e1, e2⟩ := ray k (by omega) (by omega)
        intro h0
        rw [x1] at h0
        unfold partWay at h0
        simp only at h0
        have h3 : (σ + β * (σ' - σ)) * A = 0 := by linear_combination h0 - (1 - β) * e1 - β * e2
        have h3 := (mul_eq_zero.1 h3).resolve_right hA'
        have : σ = 0 := by linarith [mul_nonneg b0 (sub_nonneg.2 s1)]
        rw [this, zero_mul] at e1
        exact ih (by linarith)
      · rw [x2]; exact ih
  exact place u (by omega) le_rfl

/-- Two whole numbers less than `1` apart. -/
theorem whole {j k : ℕ} (h1 : (j : ℝ) < k + 1) (h2 : (k : ℝ) < j + 1) : j = k := by
  have h1 : j < k + 1 := by exact_mod_cast h1
  have h2 : k < j + 1 := by exact_mod_cast h2
  omega

/-- **After silence the own rank is read**, even `n ≥ 8`: all signals are held, no last signal is obeyed for `28` epochs, then one is
obeyed at the time `u`.  Its reader reads its own rank.  Nothing is assumed on ranks. -/
theorem own_after_silence {u : ℕ} {i : Fin w.1.n} (F : Field r α c e b b' l l' s u) (H : AllHeld r α c s u)
    (E : r.EpochsBetween 28 s u) (hL : ∀ k, s ≤ k → k < u → ∀ g, ¬ LastSignal r α c k g) (L : LastSignal r α c u i) :
    OwnRank r α c u i := by
  obtain ⟨m₀, E₀, E⟩ := Sys.split_epoch E
  obtain ⟨m₁, E₁, E, -⟩ := Sys.split_epoch E.1
  obtain ⟨m₂, E₂, E⟩ := epochs_add 24 (b := 2) E
  obtain ⟨m₃, E₃, E, -⟩ := Sys.split_epoch E
  obtain ⟨m₄, E₄, -, hu⟩ := Sys.split_epoch E
  have a0 := E₀.1
  have a1 := E₁.1
  have a2 := epochs_le E₂
  have a3 := E₃.1
  have a4 := E₄.1
  have D := F.duo
  have hsu : s ≤ u := by omega
  obtain ⟨q, q', hqq, M⟩ := mutes F hsu
  obtain ⟨Ξ, k, R, hM, -⟩ := reads F hsu le_rfl L
  obtain ⟨g, hgi, Mg⟩ : ∃ g, g ≠ i ∧ Mute w.1.col (plc r α c u) g := by
    by_cases h : q = i
    · exact ⟨q', fun h' => hqq (h.trans h'.symm), (M u hsu le_rfl).2⟩
    · exact ⟨q, h, (M u hsu le_rfl).1⟩
  have hg := hM g hgi Mg
  by_cases hev : ∃ k, m₁ ≤ k ∧ k < u ∧ ∃ β p, Leads (plc r α c k) β p ∧ r.Looks k p ∧ SeesFinal r α c k p
  · -- a final phase was seen: nobody moves after it
    obtain ⟨k, k1, k2, β, p, hp, -, hS⟩ := hev
    have none := final_then_none F H E₀ E₁ k1 hL hp hS
    obtain ⟨a, -, X, hF⟩ := id hS
    have ht := F.team (show s ≤ k by omega) k2.le
    have near : ∀ f, Foll w.1.n (plc r α c u f).1 → |lv r α c u f - X| ≤ 1 / 4 := by
      intro f hf
      have hf' := foll_at F hsu le_rfl (show s ≤ k by omega) k2.le hf
      have rest : tgt r α c k f = plc r α c k f := by
        rcases rest_or F E₀ (show m₀ ≤ k by omega) f with h | h | ⟨j, j1, j2, j3, -⟩
        · exact h
        · exact absurd h (final_clear F H (by omega) k2.le hp hS hf')
        · exact absurd j3 (hL j j1 (by omega) f)
      have e1 := (still D k2.le rest fun j j1 j2 => none j j1 j2 f (foll_at F (by omega) k2.le (by omega) (by omega) hf')).1
      have := SevenSeenInside.final_near hF (inner_of F (by omega) k2.le hf') fun e' => ht.not_foll hp (e' ▸ hf')
      unfold lv
      rw [e1]
      unfold SevenSeenInside.lev at this
      unfold below
      rwa [← add_assoc]
    refine own_near R ?_
    have c1 := abs_le.1 (near i L.1)
    have c2 := abs_le.1 (near g Mg.1)
    rw [abs_le]; constructor <;> linarith
  -- services only
  push Not at hev
  have B : Busy r α c e b b' l l' m₁ u := by
    refine ⟨D, by have := F.n8; omega, fun t c1 c2 => F.near t (by omega) c2, fun t c1 c2 => F.quiet t (by omega) c2,
      fun t c1 c2 β p hp hl => ?_, fun t c1 c2 => hL t (by omega) c2⟩
    have hnf := hev t c1 c2 β p hp hl
    exact ⟨(F.view t (by omega) c2 β p hp hl).resolve_right hnf, hnf⟩
  have hsT : m₁ ≤ u := by omega
  obtain ⟨X, hX⟩ := (B.sys hsT).ends (show m₂ ≤ u by omega) E₂
  obtain ⟨X', hX'⟩ := (B.symm.sys hsT).ends (show m₂ ≤ u by omega) E₂
  have h₀ := B.team le_rfl hsT
  have eX : X = X' := by
    obtain ⟨t, t1, t2, hl⟩ := Sys.look_in E₃ l
    have h := B.team (show m₁ ≤ t by omega) (show t ≤ u by omega)
    obtain ⟨⟨a, Y, hI⟩, -⟩ := B.view t (by omega) (by omega) b l (D.lead t) hl
    obtain ⟨S, O⟩ := serve_of h (D.lead t) hI
    have e1 : Y = X := by
      obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead t) S O fun _ _ => rfl
      exact (hX t t1 (by omega)).reading (B.sys hsT).geo V1 ⟨g, hg, σ, s0, s1, e1⟩
    have e2 : Y = X' := by
      obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead' t) S O fun _ _ => rfl
      exact (hX' t t1 (by omega)).reading (B.symm.sys hsT).geo V1 ⟨g, hg, σ, s0, s1, e1⟩
    exact e1.symm.trans e2
  subst eX
  have h := B.team hsT le_rfl
  have all : ∀ f, Foll w.1.n (plc r α c u f).1 → (plc r α c u f).2 = X ∨ (plc r α c u f).2 = X - below w.1.col f := by
    intro f hf
    rcases half_or F (t := u) (plc r α c u f).1 with ho | ho
    · exact on_base (hX u (by omega) le_rfl) (fun g hg => sigA_ne h₀ (D.lead m₁).1 (mem_half.1 hg).1 (mem_half.1 hg).2)
        (sub_eq_zero.2 (L.2.2 b l (D.lead u))) f ((same_half (b := b) h₀ h).2 ⟨hf, ho⟩)
    · exact on_base (hX' u (by omega) le_rfl) (fun g hg => sigA_ne h₀ (D.lead' m₁).1 (mem_half.1 hg).1 (mem_half.1 hg).2)
        (sub_eq_zero.2 (L.2.2 b' l' (D.lead' u))) f ((same_half (b := b') h₀ h).2 ⟨hf, ho⟩)
  have near : ∀ f, Foll w.1.n (plc r α c u f).1 → f ≠ i → -(1 / 4) ≤ lv r α c u f - Ξ ∧ lv r α c u f - Ξ ≤ 1 / 4 := fun f hf hfi => by
    have := abs_le.1 (R.near f hf hfi)
    rw [row_at] at this
    unfold lv; constructor <;> linarith
  have own := abs_le.1 R.own
  unfold row at own
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast R.k1
  by_contra hno
  rcases all g Mg.1 with hgX | hgX
  swap
  · -- the others are on their rows
    have e1 : Ξ = X := by rw [← hg]; unfold lv; rw [hgX]; ring
    rcases all i L.1 with h | h
    · linarith
    · refine hno (own_near R ?_)
      unfold lv; rw [h, e1]; norm_num
  · -- the others are on the level
    have e1 : Ξ = X + below w.1.col g := by rw [← hg]; unfold lv; rw [hgX]
    have up : ∀ f, Foll w.1.n (plc r α c u f).1 → (plc r α c u f).2 = X := by
      intro f hf
      refine (all f hf).resolve_right fun hr => ?_
      by_cases hfi : f = i
      · subst hfi
        rw [hr, e1] at own
        unfold below at own
        -- the ranks would differ by a half
        have c2 : (((2 * k : ℕ)) : ℝ) < ((2 * rk (palette w.1.col) (w.1.col g) + 2 * rk (palette w.1.col) (w.1.col f) + 1 : ℕ) : ℝ) + 1 := by
          push_cast; linarith
        have c3 : ((2 * rk (palette w.1.col) (w.1.col g) + 2 * rk (palette w.1.col) (w.1.col f) + 1 : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) + 1 := by
          push_cast; linarith
        have := whole c2 c3
        omega
      · have := (near f hf hfi).1
        unfold lv at this
        rw [hr, e1] at this
        linarith [below_ge w.1.col g]
    refine busy_out B E₂ E₃ E₄ hu hX (fun f hf => up f ((same_half (b := b) h₀ h).1 hf).1) (L.2.2 b l (D.lead u))

/-! ## The first foreign rank -/

/-- **From a last signal on, a stretch with held signals and own ranks is a `Chase`.** -/
theorem chase_of {t u : ℕ} (S : Still r α c e b b' l l' s u) (hst : s ≤ t) (htu : t ≤ u) {q q' : Fin w.1.n} (hqq : q ≠ q')
    (M : ∀ k, s ≤ k → k ≤ u → Mute w.1.col (plc r α c k) q ∧ Mute w.1.col (plc r α c k) q')
    (hB : ∀ k, t ≤ k → k ≤ u → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β) :
    Chase (lv r α c) (la r α c) r.Looks (LastSignal r α c) (fun g => Foll w.1.n (plc r α c s g).1) q q' t u := by
  have F := S.field
  have D := F.duo
  have hsu : s ≤ u := hst.trans htu
  refine ⟨(M s le_rfl hsu).1.1, (M s le_rfl hsu).2.1, hqq, fun k i j => looks_same, fun k k1 k2 g hg => ?_, fun k k1 k2 i L => ?_⟩
  · have hg' := foll_at F le_rfl hsu (show s ≤ k by omega) k2.le hg
    by_cases hl : r.Looks k g
    · right
      obtain ⟨-, x2, -⟩ := D.look hl
      refine ⟨hl, by unfold lv; rw [x2], ?_⟩
      by_cases hM : tgt r α c (k + 1) g = plc r α c k g
      · left; unfold la lv; rw [hM]
      · exact .inr ⟨hg', ⟨hl, hM⟩, hB k k1 k2.le⟩
    · left
      obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k g).resolve_right fun h => hl h.1
      refine ⟨hl, by unfold la; rw [x2], β, b0, b1, ?_⟩
      unfold lv la; rw [x1]; unfold partWay; simp only; ring
  · have hk : s ≤ k := by omega
    obtain ⟨m1, m2⟩ := M k hk k2.le
    obtain ⟨g, hg, Mg⟩ : ∃ g, g ≠ i ∧ Mute w.1.col (plc r α c k) g := by
      by_cases h : q = i
      · exact ⟨q', fun h' => hqq (h.trans h'.symm), m2⟩
      · exact ⟨q, h, m1⟩
    obtain ⟨Ξ, h1, h2, h3, h4⟩ := reads_own F hk k2.le L (S.rank k i hk k2 L) hg Mg
    refine ⟨L.2.1.1, foll_at F hk k2.le le_rfl hsu L.1, Ξ, fun h => h1 q h m1, fun h => h1 q' h m2,
      fun g hg => h2 g (foll_at F le_rfl hsu hk k2.le hg), h3, fun h => h4 ?_⟩
    rcases h with rfl | rfl
    · exact m1
    · exact m2

/-- **There is no first foreign rank**, even `n ≥ 8`, any reader, any number of colours: all signals of a stretch are held, and every
last signal before the time `u` is read under the own rank.  If the stretch has `37` epochs before `u`, then a last signal at `u` is
read under the own rank too. -/
theorem no_first_foreign {u : ℕ} {i : Fin w.1.n} (F : Field r α c e b b' l l' s u) (H : AllHeld r α c s u)
    (hR : ∀ k g, s ≤ k → k < u → LastSignal r α c k g → OwnRank r α c k g)
    (E : r.EpochsBetween 37 s u) (L : LastSignal r α c u i) : OwnRank r α c u i := by
  have S : Still r α c e b b' l l' s u := ⟨F, H, hR⟩
  have hsu := epochs_le E
  by_contra hno
  obtain ⟨q, q', hqq, M⟩ := mutes F hsu
  -- the good state excludes the reading at the time `u`
  have fin : ∀ A, Tight (lv r α c) (la r α c) q q' A u → (∀ g, Foll w.1.n (plc r α c s g).1 →
      (A - 1 / 4 ≤ lv r α c u g ∧ lv r α c u g ≤ A + 1 / 2) ∧ (A - 1 / 4 ≤ la r α c u g ∧ la r α c u g ≤ A + 1 / 2)) → False := by
    intro A J G
    obtain ⟨Ξ, k, R, h1, -⟩ := reads F hsu le_rfl L
    obtain ⟨m1, m2⟩ := M u hsu le_rfl
    obtain ⟨⟨c1, c2⟩, -⟩ := G i (foll_at F hsu le_rfl le_rfl hsu L.1)
    have hΞ : A ≤ Ξ ∧ Ξ ≤ A + 1 / 4 := by
      by_cases h : q = i
      · rw [← h1 q' (fun h' => hqq (h.trans h'.symm)) m2]; exact J.2.2.1
      · rw [← h1 q h m1]; exact J.1
    refine hno (own_near R ?_)
    rw [abs_le]; constructor <;> linarith [hΞ.1, hΞ.2]
  -- `28` epochs before `u` have a last signal
  have ex : ∀ a, s ≤ a → r.EpochsBetween 28 a u → ∃ v, a ≤ v ∧ v < u ∧ ∃ g, LastSignal r α c v g := by
    intro a ha hE
    by_contra hx
    push Not at hx
    exact hno (own_after_silence (F.mono ha le_rfl) (H.mono ha le_rfl) hE hx L)
  obtain ⟨m₀, E₀, E⟩ := Sys.split_epoch E
  obtain ⟨m₁, E₁, E⟩ := Sys.split_epoch E.1
  obtain ⟨c₀, E₂, E⟩ := Sys.split_epoch E.1
  have x0 := E₀.1
  have x1 := E₁.1
  have x2 := E₂.1
  have base : ∀ {t j}, c₀ ≤ t → t < u → LastSignal r α c t j →
      ∀ k, t ≤ k → k ≤ u → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := fun h1 h2 L' => S.stays E₀ E₁ E₂ h1 h2 L'
  -- every epoch has a last signal
  have each : ∀ a a', c₀ ≤ a → r.Epoch a a' → r.EpochsBetween 28 a' u → ∃ v, a ≤ v ∧ v < a' ∧ ∃ g, LastSignal r α c v g := by
    intro a a' ha hE hE'
    by_contra hx
    push Not at hx
    have hex := ex a' (by have := hE.1; omega) hE'
    obtain ⟨v1, v2, g, hv⟩ := Nat.find_spec hex
    have mn := fun k => Nat.find_min (H := hex) (m := k)
    obtain ⟨v, hv'⟩ : ∃ v, v = Nat.find hex := ⟨_, rfl⟩
    rw [← hv'] at v1 v2 hv mn
    have aa := hE.1
    have C := chase_of S (show s ≤ v by omega) v2.le hqq M (base (by omega) v2 hv)
    obtain ⟨A, hA⟩ := C.from_rest le_rfl v2 hv fun f hf => by
      have hf' := foll_at F le_rfl hsu (show s ≤ v by omega) v2.le hf
      rcases event_clear (F.mono (show s ≤ a by omega) le_rfl) (H.mono (show s ≤ a by omega) le_rfl) hE v1 v2.le (.inr ⟨g, hv⟩) hf' with
        h | ⟨j, j1, j2, j3, -⟩
      · unfold la lv; rw [h]
      · exfalso
        by_cases hj : j < a'
        · exact hx j j1 hj f j3
        · exact mn j j2 ⟨by omega, by omega, f, j3⟩
    obtain ⟨J, G⟩ := hA u v2.le le_rfl
    exact fin A J G
  obtain ⟨c₁, E₃, E⟩ := Sys.split_epoch E.1
  have n1 := E
  obtain ⟨c₂, E₄, E⟩ := Sys.split_epoch E.1
  obtain ⟨c₃, E₅, E⟩ := Sys.split_epoch E.1
  obtain ⟨c₄, E₆, E⟩ := Sys.split_epoch E.1
  obtain ⟨c₅, E₇, E⟩ := Sys.split_epoch E.1
  have n5 := E
  obtain ⟨c₆, E₈, E⟩ := Sys.split_epoch E.1
  have x3 := E₃.1
  have x4 := E₄.1
  have x5 := E₅.1
  have x6 := E₆.1
  have x7 := E₇.1
  have x8 := E₈.1
  have xu := E.2
  obtain ⟨t, t1, t2, g, ht⟩ := each c₀ c₁ le_rfl E₃ (epochs_fewer n1.1 (by omega))
  obtain ⟨v, v1, v2, g₁, hv⟩ := each c₄ c₅ (by omega) E₇ (epochs_fewer n5.1 (by omega))
  obtain ⟨v', v1', v2', g₂, hv'⟩ := ex c₆ (by omega) E.1
  have C := chase_of S (show s ≤ t by omega) (by omega) hqq M (base t1 (by omega) ht)
  obtain ⟨A, hA⟩ := C.reached (m₁ := c₂) (m₂ := c₃) (m₃ := c₄) (m₄ := c₅) (m₅ := c₆) (fun f _ => by
    obtain ⟨j, j1, j2, j3⟩ := Sys.look_in E₄ f
    exact ⟨⟨j, by omega, j2, j3⟩, Sys.look_in E₅ f, Sys.look_in E₆ f, Sys.look_in E₈ f⟩) v1 v2 hv v1' v2' hv'
  obtain ⟨J, G⟩ := hA u v2'.le le_rfl
  exact fin A J G

/-- **Own ranks for `37` epochs are own ranks for ever**, as long as signals are held. -/
theorem own_from_window {m : ℕ} (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E : r.EpochsBetween 37 s m)
    (hR : ∀ k g, s ≤ k → k < m → k < T → LastSignal r α c k g → OwnRank r α c k g) :
    ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro g h1 h2 L
    by_cases hu : u < m
    · exact hR u g h1 hu h2 L
    · exact no_first_foreign (F.mono le_rfl h2.le) (H.mono le_rfl h2.le) (fun k g' k1 k2 => ih k k2 g' k1 (k2.trans h2))
        (epochs_later E (not_lt.1 hu)) L

/-- **What comes before a foreign reading**, `Field` only: in any window of `37` epochs before it a signal was let go, or another
foreign rank was read. -/
theorem foreign_needs {u : ℕ} {i : Fin w.1.n} (F : Field r α c e b b' l l' s u) (E : r.EpochsBetween 37 s u)
    (L : LastSignal r α c u i) (hF : ¬ OwnRank r α c u i) : LetGo r α c s u ∨ Foreign r α c s u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have H : AllHeld r α c s u := by
    by_contra h; exact h1 (letGo_iff.2 h)
  refine hF (no_first_foreign F H (fun k g k1 k2 L' => ?_) E L)
  by_contra h
  exact h2 ⟨k, g, k1, k2, L', h⟩

end runs

/-! ## Runs from a frame -/

section late

/-- **A foreign rank late in a run needs another one in the `37` epochs before it**, if signals are held late (`LateHeld`, open). -/
theorem foreign_again (hH : LateHeld) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ a u i, m ≤ a → r.EpochsBetween 37 a u → u ≤ T → LastSignal r α c u i → ¬ OwnRank r α c u i →
      ∃ v g, a ≤ v ∧ v < u ∧ LastSignal r α c v g ∧ ¬ OwnRank r α c v g := by
  obtain ⟨C, hH⟩ := hH
  refine ⟨C, fun δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp a u i ha hE' hu L hno => ?_⟩
  have sm := epochs_le hE
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have H : AllHeld r α c m T := hH δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp
  by_contra hcon
  push Not at hcon
  exact hno (no_first_foreign (F.mono (sm.trans ha) hu) (H.mono ha hu) hcon hE' L)

/-- **`37` epochs in a row without a foreign rank, once, late in every long stretch**: STATED, OPEN.  From `C` epochs on there is, within
`C'` more epochs, a window of `37` epochs in which every last signal is read under the own rank. -/
def LateWindow : Prop := ∀ C : ℕ, ∃ C' : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m m' T, r.EpochsBetween C s m → r.EpochsBetween C' m m' → m' ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∃ a a', m ≤ a ∧ r.EpochsBetween 37 a a' ∧ a' ≤ m' ∧ ∀ u g, a ≤ u → u < a' → LastSignal r α c u g → OwnRank r α c u g

/-- `LateOwn` gives `LateWindow`. -/
theorem lateWindow_of_own (hO : LateOwn) : LateWindow := by
  obtain ⟨C₁, hO⟩ := hO
  refine fun C => ⟨C₁ + 37, fun δ hδ w hn ho h2 r hr α c hF s m m' T hE hE' hm hyp => ?_⟩
  obtain ⟨a, E₁, E₂⟩ := epochs_add C₁ hE'
  have x1 := epochs_le hE
  have x2 := epochs_le E₁
  have x3 := epochs_le E₂
  exact ⟨a, m', x2, E₂, le_rfl, fun u g u1 u2 L => hO δ hδ w hn ho h2 r hr α c hF m a T E₁ (by omega)
    ⟨fun l t h => hyp.1 l t (by omega), fun t h => hyp.2 t (by omega)⟩ u g u1 (by omega) L⟩

/-- **`LateOwn` from `LateHeld` and `LateWindow`**, both open. -/
theorem lateOwn_of_window (hH : LateHeld) (hW : LateWindow) : LateOwn := by
  obtain ⟨C, hH⟩ := hH
  obtain ⟨C', hW⟩ := hW C
  refine ⟨C + C', fun δ hδ w hn ho h2 r hr α c hF s m T hE hm hyp u g h1 h3 L => ?_⟩
  obtain ⟨m₀, E₁, E₂⟩ := epochs_add C hE
  have x1 := epochs_le E₁
  have x2 := epochs_le E₂
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  have H : AllHeld r α c m₀ T := hH δ hδ w hn ho h2 r hr α c hF s m₀ T E₁ (by omega) hyp
  obtain ⟨a, a', a1, hE', a2, hR⟩ := hW δ hδ w hn ho h2 r hr α c hF s m₀ m T E₁ E₂ hm hyp
  have x3 := epochs_le hE'
  exact own_from_window (F.mono (show s ≤ a by omega) le_rfl) (H.mono a1 le_rfl) hE' (fun k g' k1 k2 _ => hR k g' k1 k2)
    u g (by omega) h3 L

/-- **Under `LateHeld` the two open statements say the same.** -/
theorem lateOwn_iff_window (hH : LateHeld) : LateOwn ↔ LateWindow := ⟨lateWindow_of_own, lateOwn_of_window hH⟩

/-- **The conclusion of `SevenSeen.InsideEnds` for even `n ≥ 8` follows from `LateHeld` and `LateWindow`**, both open. -/
theorem over_of_window (hH : LateHeld) (hW : LateWindow) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u :=
  SevenHeldService.over_of_held hH (SevenStillSignals.lateStill_of hH (lateOwn_of_window hH hW))

end late

end SevenForeignRanks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
