module

public import MobilityMatters.Survey.Separation.Async.SevenTwoLifts
public import MobilityMatters.Survey.Separation.Async.SevenRecentMover

@[expose] public section

/-!
# Seventh revision for `separation/async`: the reader of the last signal before a signal that is not right.  Even `n ≥ 8`

Hub task 7308, which continues 7273 (`Async/SevenSameHalf.lean`) and 7274 (`Async/SevenTwoLifts.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase
are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements
below are ours.  No survey row is booked.

| source | Lean (`SevenRecentCaller.`) | status |
|---|---|---|
| ours, item (1), the reader: a signal is right, or in the 8 epochs before it a follower of the same half obeyed a last signal, under a foreign rank or as the caller of a leader | `right_or_caller` | PROVED (CONDITIONAL: `Seen`, `Inside`) |
| ours, item (2) in part: a half without a caller gets right signals only, from 8 epochs on | `right_of_noCaller` | PROVED (CONDITIONAL: `Field`, own ranks in this half) |
| ours, item (2) in part: a signal is right, or in the 8 epochs before it a caller of the same half obeyed a last signal while something was `Pending` | `right_or_pending` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks) |
| ours: a half without last signals for 8 epochs gets right signals only | `right_of_none` | PROVED (CONDITIONAL: `Field`) |
| ours: 15 epochs without a last signal have 7 epochs with right signals only | `window_of_silence` | PROVED (CONDITIONAL: `Field`) |
| ours, item (2) in full: no such signal late, under own ranks | - | **NOT PROVED, NOT REFUTED** |
| ours, item (3) | `SevenSameHalf.SomeRight`, `SevenTwoLifts.LateRecent` | **OPEN**, STATED ONLY there, not used here |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside`
(`SevenSeen.lean`) on the stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is
not proved here.  "Own ranks": every last signal in question is an `OwnRank` (`SevenLateClear.lean`), the text of the open statement `LateOwn` on
this stretch.  "Right" is `RightSignal` (`SevenLateSignals.lean`).

The leg of such a signal (`Shape`) is in `Async/SevenRecentSignal.lean`.  The two files do not import each other: together their import closure
is over the limit of 108 files.  For the same reason `window_of_silence` is not put together with `SevenSameHalf.stays_right` in Lean.

## What is left (a flat list)

1. Item (2) for a half with a caller, when last signals never pause for 8 epochs and at each of them something is pending.  By hand each such signal
   needs an older one that was not right or was let go (`SevenRecentSignal.right_or_letGo`), and we have no end of this chain.
2. Item (3): `SomeRight` and `LateRecent`.
3. The own ranks (`LateOwn`), and `Seen` and `Inside` late in a run.

## Search: evidence, not a proof

Run before the proof: the exact program of task 7273 (integer vectors, no tolerance; an adversary that aims at wrong signals), with the reader of each last signal and
its rank.  About 11 CPU-minutes, random and not exhaustive.  `(n, colours)`:

* **Idle starts** (every robot at its target), `(8, 2)`, `(8, 3)`, `(10, 2)`, and the start of task 7160 with its neighbours, `(8, 2)`: 286369 last signals,
  no wrong signal, and no signal after a last signal of the same half.
* **Planted starts** (old targets that a run need not reach), the same sizes: wrong signals in the first epoch only.  After a last signal of the same half with own
  ranks only: 12242 signals in the first epoch, 12230 of them wrong; then 45, 3 and 1 in the next three, all right.
* A reader under its own rank that is no caller: never.
* **Control**: the homecoming of task 7160 is found by the same binary, `n = 6` (256 times) and `n = 8` (203 times).  `(12, 2)` was not run.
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

namespace SevenRecentCaller

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenLateSignals (RightSignal)
open SevenHeldSignals (Field field_of)
open SevenHeldService (foll_at abs_at half_or)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight)
open SevenCrossRanks (Pair)
open SevenRecentMover (caller_of Pending pending_of)

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- `Field` contains `SevenCrossRanks.Pair`. -/
theorem pair_of (F : Field r α c e b b' l l' s T) : Pair r α c e b b' l l' s T := ⟨F.duo, F.n8, F.near, F.quiet, F.view⟩

/-- **A half without last signals for eight epochs gets right signals only**, any number of colours: `SevenTwoLifts.right` under `Field`. -/
theorem right_of_none (F : Field r α c e b b' l l' s T) {m t : ℕ} (E : r.EpochsBetween 8 s m) (h1 : m ≤ t) (h2 : t < T)
    (hN : ∀ u, s ≤ u → u ≤ t → ∀ g, Own b (plc r α c u g).1 → ¬ LastSignal r α c u g) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f := by
  have P := pair_of (F.mono le_rfl (show t + 1 ≤ T from h2))
  exact SevenTwoLifts.right (P.unlifted le_rfl le_rfl fun u u1 u2 g hg => hN u u1 (Nat.lt_succ_iff.1 u2) g hg) P E h1 (Nat.lt_succ_self t)
    hf ho hM hoff

/-- **A half without a caller gets right signals only**, from eight epochs on, if its followers read last signals under their own ranks: neither the
closest follower of the colour of `l` nor that of the colour of `l'` is in the half of `l`.  Nothing is asked of earlier signals, nor of the ranks
that the other half reads. -/
theorem right_of_noCaller (F : Field r α c e b b' l l' s T) (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g →
      OwnRank r α c u g)
    (hC : ∀ g, Own b (plc r α c s g).1 → ¬ Caller w.1.col (plc r α c s) b l g ∧ ¬ Caller w.1.col (plc r α c s) b' l' g) {m t : ℕ}
    (E : r.EpochsBetween 8 s m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f := by
  refine right_of_none F E h1 h2 (fun u u1 u2 g hg hL => ?_) hf ho hM hoff
  have sT : s ≤ T := by omega
  obtain ⟨c1, c2⟩ := hC g (by rw [abs_at F u1 (by omega) le_rfl sT hL.1]; exact hg)
  exact (caller_of F u1 (by omega) le_rfl sT hL (hO u g u1 (by omega) hg hL)).elim c1 c2

/-- **Fifteen epochs without a last signal have seven epochs with right signals only**: the window that `SevenSameHalf.SomeRight` asks for.
Nothing is asked of ranks. -/
theorem window_of_silence (F : Field r α c e b b' l l' s T) {m : ℕ} (E : r.EpochsBetween 15 s m) (hm : m ≤ T)
    (hN : ∀ u, s ≤ u → u < m → ∀ g, ¬ LastSignal r α c u g) :
    ∃ s₁, r.EpochsBetween 8 s s₁ ∧ r.EpochsBetween 7 s₁ m ∧ AllRight r α c s₁ m := by
  obtain ⟨s₁, E₁, E₂⟩ := epochs_add 8 (show r.EpochsBetween (8 + 7) s m from E)
  refine ⟨s₁, E₁, E₂, fun t f h1 h2 hf hM hoff => ?_⟩
  rcases half_or F (t := t) (plc r α c t f).1 with h | h
  · exact ⟨b, l, F.duo.lead t, h, right_of_none F E₁ h1 (by omega) (fun u u1 u2 g _ => hN u u1 (by omega) g) hf h hM hoff⟩
  · exact ⟨b', l', F.duo.lead' t, h, right_of_none F.symm E₁ h1 (by omega) (fun u u1 u2 g _ => hN u u1 (by omega) g) hf h hM hoff⟩

/-- **The last signal before a signal that is not right, with its reader**: even `n ≥ 8`, any number of colours, under `Seen` and `Inside`.  In every span
of eight epochs that ends at the time `t` of a signal, inside the stretch: the signal is right, or a follower `g` of the same half obeyed a last signal in the
span, under a foreign rank or as the caller of one of the two leaders.  This is `SevenTwoLifts.right_or_recent` with the reader and its rank. -/
theorem right_or_caller (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {s' t : ℕ} (hs : s ≤ s') (hE : r.EpochsBetween 8 s' t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      ∃ u g, s' ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g ∧
        (¬ OwnRank r α c u g ∨ ∃ β p, Leads (plc r α c t) β p ∧ Caller w.1.col (plc r α c t) β p g)) := by
  obtain ⟨b, l, h1, h4, h | ⟨u, g, u1, u2, u3, hL⟩⟩ := SevenTwoLifts.right_or_recent hδ hr hn ho h2 hF hS hI hs hE h3 hf hM hoff
  · exact ⟨b, l, h1, h4, .inl h⟩
  refine ⟨b, l, h1, h4, .inr ⟨u, g, u1, u2, u3, hL, ?_⟩⟩
  by_cases hO : OwnRank r α c u g
  swap
  · exact .inl hO
  obtain ⟨e, b₁, b₂, l₁, l₂, F⟩ := field_of hδ hr hn ho h2 hF hS hI
  rcases caller_of F (by omega) (by omega) (show s ≤ t by omega) h3.le hL hO with h | h
  · exact .inr ⟨b₁, l₁, F.duo.lead t, h⟩
  · exact .inr ⟨b₂, l₂, F.duo.lead' t, h⟩

/-- **Item (2) in part: under own ranks every signal that is not right has a last signal with something pending behind it.**  Even `n ≥ 8`, any number
of colours, under `Seen` and `Inside`, no foreign rank from `s` on.  One epoch after `s` begins a span of eight epochs that ends at the time `t` of a
signal: the signal is right, or in the span the caller `g` of a leader, a follower of the same half, obeyed a last signal at a time `u` at which a
follower was on its way from a signal or a leader was about to leave its base column. -/
theorem right_or_pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {s' t : ℕ} (E : r.Epoch s s') (hE : r.EpochsBetween 8 s' t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      ∃ u g, s' ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g ∧
        (∃ β p, Leads (plc r α c t) β p ∧ Caller w.1.col (plc r α c t) β p g) ∧ Pending r α c s u) := by
  have e1 := E.1
  obtain ⟨b, l, h1, h4, h | ⟨u, g, u1, u2, u3, hL, h⟩⟩ := right_or_caller hδ hr hn ho h2 hF hS hI e1 hE h3 hf hM hoff
  · exact ⟨b, l, h1, h4, .inl h⟩
  obtain ⟨e, b₁, b₂, l₁, l₂, F⟩ := field_of hδ hr hn ho h2 hF hS hI
  exact ⟨b, l, h1, h4, .inr ⟨u, g, u1, u2, u3, hL, h.resolve_left fun h => h (hO u g (by omega) (by omega) hL),
    pending_of F hO E u1 u2 h3.le hL hoff⟩⟩

end runs

end SevenRecentCaller

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
