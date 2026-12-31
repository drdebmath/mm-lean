module

public import MobilityMatters.Survey.Separation.Async.SevenForeignChain

@[expose] public section

/-!
# Seventh revision for `separation/async`: the first signal after last signals, and how often signals return.  Even `n ≥ 8`

Hub task 7319, which continues 7307 (`Async/SevenForeignChain.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST
SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed
one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey
row is booked.

A *signal* is here a *Look* that moves a follower while some leader is off its base column; if all leaders are on their base columns it is a *last signal*.

**`LateStill` is NEITHER PROVED NOR REFUTED; it stays OPEN.**  Item (1) of the task is proved for the first signal after at least two epochs with last
signals only.  Item (2) is proved in part: signals that return after last signals come at least once in every `66` epochs; it is not excluded that they
return.  Item (3) is not reached.

| source | Lean (`SevenLateStill.`) | status |
|---|---|---|
| ours: after a last signal all followers but its reader are near their rows, place and target | `near_after`, `near_reader` | PROVED (CONDITIONAL: `Field`, `OnlyLast`, one or two epochs; the reader too if it read its own rank) |
| ours, item (1): what is pending comes from last signals | `pending` | PROVED (CONDITIONAL: `Field`, `OnlyLast`, one epoch) |
| ours: the two kinds of right signals to followers near their rows | `kinds`, `OnLevel`, `OnRows` | PROVED (CONDITIONAL: `Field`, a right signal, all followers but one near their rows) |
| ours, item (1): the first signal after last signals | `first_signal` | PROVED (CONDITIONAL: `Field`, `AllHeld`, `OnlyLast` before the signal, two epochs) |
| ours: `66` epochs with last signals only give a `Still` stretch | `still_after` | PROVED (CONDITIONAL: `Field`, `AllHeld`, `OnlyLast` in the window) |
| ours, item (2) in part: after such a window no signal follows a last signal | `never_again` | PROVED (CONDITIONAL: as in the row above) |
| ours, item (2) in part: signals that return come in every window of `66` epochs before | `returns_often` | PROVED (CONDITIONAL: `Field`, `AllHeld`) |
| ours: late there is one window of `66` epochs with last signals only, or without them | `LateGap` | STATED, OPEN |
| ours: `LateGap` gives `LateWindow`; `LateStill` gives `LateGap` | `lateWindow_of_gap`, `gap_of_lateStill` | PROVED (CONDITIONAL: `LateGap`, `LateStill`, open); implications between open statements |
| ours, item (3): `LateStill` and `LateGap` say the same | `lateStill_iff_gap` | PROVED (CONDITIONAL: `LateHeld`, open); an equivalence of open statements |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase.  `AllHeld` (`SevenHeldService.lean`): every signal is right and is held until it is
obeyed.  `OnlyLast` (`SevenForeignChain.lean`): only last signals are obeyed.  `LateHeld` (`SevenHeldSignals.lean`): from `C` epochs on all
signals are right and held; `LateStill` (`SevenHeldService.lean`): from `C` epochs on only last signals move followers after a last signal; `LateWindow`
(`SevenForeignRanks.lean`): late there is one window of `37` epochs without a foreign rank.  These three are open.

## The first signal

Let `Ξ` be the level that the last signals read; it is the same for all of them (`SevenForeignChain.one_level`).  Let `i` be the reader of one of them.

1. At this last signal all followers but `i` are within `1/4` of their rows under `Ξ`.  What is pending comes from last signals under the same `Ξ`, and a
   target of a foreign rank is on one side of `Ξ`, `3/4` or more away, so these targets are within `1/4` too.  Own ranks keep this.
2. The first signal is right.  Its reader `f` knows the level `Y` of the service, and all other followers are on `Y` or on their rows under `Y`, but for
   one in the other half that slides down while its leader is at its signal point.  The half of `f` has a third follower, not `i` and not `f`.
3. If this third follower is on `Y`, then `Y` is `5/4` or more under `Ξ`, and nobody near its row under `Ξ` can be on its row under `Y`; so all of them are
   on `Y`, and they have one colour (`OnLevel`).  If it is on its row, then `Y` is within `1/4` of `Ξ`, and all of them are on their rows (`OnRows`).

These are necessary conditions.  **It is not shown that either kind occurs after last signals**; the search found no such signal.

## Signals that return

After `29` epochs with last signals only all ranks are own ranks (`own_after_last`), and own ranks for `37` epochs stay own ranks while signals are held
(`own_from_window`).  Then the stretch is `Still`, and after a last signal the leaders stay on their base columns (`Still.stays`).  The number `66` is what
this proof gives; it is not claimed to be least.

## What is left (a flat list)

1. `LateStill` under `LateHeld`, now the same as `LateGap`: exclude that signals and last signals alternate for ever with less than `66` epochs of last
   signals only at a time.
2. Whether the two kinds of `first_signal` occur; we expect that the reader `i` needs a foreign rank for this (not proved).
3. Signals after the first one: `first_signal` needs two epochs with last signals only before it.
4. `LateHeld`, which follows from `LateRight` and `LateRank` (`SevenLateClear.lateHeld_of_rank`).

## Search: evidence, not a proof

Posted before the proof was finished: our program of task 7310 (exact field arithmetic, the literal rules) with new starts and counters, about 12 CPU-minutes.
The runs of the first 7 minutes had no signal at all and say nothing.  The last run had `n = 8`, `5` times `40` CPU-seconds; looks of a leader that see
neither a service nor a final phase were skipped, so the schedules are restricted.

* **Idle starts**, places planted and nothing pending, last signals and signals: two colours `529`, `54` and `555`, `89`; three colours `324`, `50`.
* **Planted old targets**: two colours `48`, `14`; three colours `18`, `0`.  No start is claimed to be reached from a frame.
* None of the `207` signals came after a last signal.  This is thin evidence, and an absence is no proof.
* Control: for `n = 6` and two colours the program finds the homecoming of task 7160 (`975` times).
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

namespace SevenLateStill

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenLateSignals (half_three)
open SevenHeldSignals (Field Gives HeldUntil)
open SevenHeldService (AllHeld OnSignal signal_of rest_or event_clear foll_at half_or below_ge no_mix same_hue)
open SevenLateClear (OwnRank)
open SevenStillSignals (lv Still)
open SevenForeignRanks (la own_from_window)
open SevenForeignChain (Under OnlyLast under one_level near_stays after_look far_side own_after_last)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' Ξ : ℝ} {l l' i g f : Fin w.1.n} {s m₀ m u t t' T k : ℕ}

/-! ## The followers after last signals -/

/-- The follower `g` has its place and its target within `1/4` of its row under `Ξ`. -/
def Near (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  |lv r α c t g - Ξ| ≤ 1 / 4 ∧ |la r α c t g - Ξ| ≤ 1 / 4

section near

variable (F : Field r α c e b b' l l' s t) (O : OnlyLast r α c s t)

include F O

/-- One level `Ξ` for all last signals of a stretch with last signals only. -/
theorem same_level (E₀ : r.Epoch s m₀) (h1 : m₀ ≤ u) (h2 : u ≤ t) (L : LastSignal r α c u i) (U : Under r α c u i Ξ k) :
    ∀ x j, m₀ ≤ x → x ≤ t → LastSignal r α c x j → ∃ k, Under r α c x j Ξ k := fun x j x1 x2 L' => by
  have s0 := E₀.1
  obtain ⟨Y, k', V⟩ := under F (show s ≤ x by omega) x2 L'
  rcases le_total x u with h | h
  · obtain rfl := one_level F O.held E₀ x1 h h2 (O.mono (by omega) h2) L' L V U
    exact ⟨k', V⟩
  · obtain rfl := one_level F O.held E₀ h1 h x2 (O.mono (by omega) x2) L L' U V
    exact ⟨k', V⟩

/-- **After a last signal all followers but its reader are near their rows**, place and target, as long as only last signals are obeyed. -/
theorem near_after (E₀ : r.Epoch s m₀) (E₁ : r.Epoch m₀ m) (h1 : m ≤ u) (h2 : u ≤ t) (L : LastSignal r α c u i) (U : Under r α c u i Ξ k)
    (hg : Foll w.1.n (plc r α c t g).1) (hgi : g ≠ i) : Near r α c Ξ t g := by
  have s0 := E₀.1
  have s1 := E₁.1
  have hU := same_level F O E₀ (by omega) h2 L U
  have F' := F.mono (show s ≤ m₀ by omega) le_rfl
  have O' := O.mono (show s ≤ m₀ by omega) le_rfl
  have hgu := foll_at F (show s ≤ t by omega) le_rfl (show s ≤ u by omega) h2 hg
  have n1 := U.near hgu hgi
  refine near_stays F' O' hU (show m₀ ≤ u by omega) hgu n1 ?_ t h2 le_rfl
  rcases event_clear F' O'.held E₁ h1 h2 (.inr ⟨i, L⟩) hgu with h | ⟨y, y1, y2, y3, y4⟩
  · unfold la; rw [h]; exact n1
  · obtain ⟨k', V⟩ := hU y g y1 (by omega) y3
    obtain ⟨p1, p2⟩ := after_look F.duo y3.2.1.1 y2 y4
    rw [p1]
    by_cases hk : k' = rk (palette w.1.col) (w.1.col g)
    · exact (V.is_own hk).2
    · exfalso
      have hb := V.band
      unfold SevenForeignChain.ra at hb
      have n1 := abs_le.1 n1
      rcases far_side (Ξ := Ξ) hk with f | f <;> rcases p2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith [f _ hb.1, f _ hb.2]

/-- The reader is near its row too, if it read its own rank. -/
theorem near_reader (E₀ : r.Epoch s m₀) (h1 : m₀ ≤ u) (h2 : u < t) (L : LastSignal r α c u i) (U : Under r α c u i Ξ k)
    (hk : k = rk (palette w.1.col) (w.1.col i)) : Near r α c Ξ t i := by
  have s0 := E₀.1
  have hU := same_level F O E₀ h1 h2.le L U
  have hx : lv r α c (u + 1) i = lv r α c u i := by unfold lv; rw [(F.duo.look L.2.1.1).2.1]
  refine near_stays (F.mono (show s ≤ m₀ by omega) le_rfl) (O.mono (show s ≤ m₀ by omega) le_rfl) hU (show m₀ ≤ u + 1 by omega)
    (foll_at F (show s ≤ u by omega) h2.le (by omega) h2 L.1) ?_ (U.is_own hk).2 t h2 le_rfl
  rw [hx]; exact (U.is_own hk).1

/-- **What is pending**: every follower rests, or it is on its way from a last signal. -/
theorem pending (E₀ : r.Epoch s m₀) (h1 : m₀ ≤ t) (hg : Foll w.1.n (plc r α c t g).1) : tgt r α c t g = plc r α c t g ∨
    ∃ x, s ≤ x ∧ x < t ∧ LastSignal r α c x g ∧ ∀ j, x < j → j < t → ¬ r.Looks j g := by
  refine (rest_or F E₀ h1 g).imp_right fun h => h.resolve_left ?_
  rintro ⟨x, x1, x2, hM, hno, -⟩
  exact hno (O x g x1 x2 (foll_at F (by omega) le_rfl x1 x2.le hg) hM)

end near

/-! ## The first signal -/

/-- **`g` is on its way down to its row under `Y` in the other half**, and its leader is at its signal point. -/
def Slides (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Y : ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  rowOf w.1.col Y g < (plc r α c t g).2 ∧ (plc r α c t g).2 < Y ∧
    ∃ β' p, Leads (plc r α c t) β' p ∧ Own β' (plc r α c t g).1 ∧ β' ≠ β ∧ plc r α c t p = signalFor w.1.col (plc r α c t) β' Y g

/-- **The first kind of signal**: the service has its level `Y` at least `5/4` under `Ξ`, and all followers but `i`, `f` and those that slide are on the
height `Y` and have one colour. -/
def OnLevel (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ Y : ℝ) (t : ℕ) (i f : Fin w.1.n) : Prop :=
  Y + 5 / 4 ≤ Ξ ∧ ∃ a, ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ i → g ≠ f →
    ((plc r α c t g).2 = Y ∧ w.1.col g = a) ∨ Slides r α c β Y t g

/-- **The second kind of signal**: the level `Y` of the service is within `1/4` of `Ξ`, all followers but `i`, `f` and those that slide are on their
rows under `Y`, and `f`, if it is not `i`, is at most `1/2` above its row. -/
def OnRows (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ Y : ℝ) (t : ℕ) (i f : Fin w.1.n) : Prop :=
  |Y - Ξ| ≤ 1 / 4 ∧ (∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ i → g ≠ f →
    (plc r α c t g).2 = rowOf w.1.col Y g ∨ Slides r α c β Y t g) ∧ (f ≠ i → (plc r α c t f).2 ≤ rowOf w.1.col Y f + 1 / 2)

/-- The two kinds, from the places of the followers. -/
theorem kinds (F : Field r α c e b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) {Y : ℝ} (G : Gives r α c b l t f Y)
    (N : ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ i → Near r α c Ξ t g) : OnLevel r α c b Ξ Y t i f ∨ OnRows r α c b Ξ Y t i f := by
  have h := F.team h1 h2
  have c3 := half_three h F.duo.even F.n8 (F.duo.lead t).1
  have c4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := i)
  have c5 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c t) b).erase i) (a := f)
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (((halfOf (plc r α c t) b).erase i).erase f).card by omega)
  obtain ⟨qf, hq⟩ := Finset.mem_erase.1 hq
  obtain ⟨qi, hq⟩ := Finset.mem_erase.1 hq
  obtain ⟨q1, q2⟩ := mem_half.1 hq
  have nq := (N q q1 qi).1
  rcases G.reads.half q q1 q2 qf with hY | hY
  · left
    refine ⟨?_, w.1.col q, fun g hg gi gf => ?_⟩
    · have := abs_le.1 nq
      unfold lv at this
      linarith [below_ge w.1.col q, this.1]
    · rcases G.reads.other g hg gf with (hg' | hg') | hs
      · exact .inl ⟨hg', same_hue (N g hg gi).1 nq (hg'.trans hY.symm)⟩
      · exact (no_mix nq (N g hg gi).1 hY hg').elim
      · exact .inr hs
  · right
    have eq : lv r α c t q = Y := by unfold lv; rw [hY, row_at]; ring
    rw [eq] at nq
    refine ⟨nq, fun g hg gi gf => ?_, fun fi => ?_⟩
    · rcases G.reads.other g hg gf with (hg' | hg') | hs
      · exact (no_mix (N g hg gi).1 (N q q1 qi).1 hg' hY).elim
      · exact .inl hg'
      · exact .inr hs
    · have a1 := abs_le.1 (N f G.foll fi).1
      have a2 := abs_le.1 nq
      unfold lv at a1
      rw [row_at]
      linarith [a1.2, a2.1]

/-- **Item (1): the first signal after last signals**, even `n ≥ 8`, any number of colours.  From `s` to `t` only last signals are obeyed, one of them,
read by `i` under `Ξ`, two epochs or more after `s`; at the time `t` the follower `f` obeys a signal.  Then every follower but `i` has place and
target within `1/4` of its row under `Ξ`, and `i` too if it read its own rank; every follower rests or is on its way from a last signal; and the
signal, which is right and held, is of one of the two kinds. -/
theorem first_signal (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (O : OnlyLast r α c s t) (E₀ : r.Epoch s m₀) (E₁ : r.Epoch m₀ m)
    (h1 : m ≤ u) (h2 : u < t) (h3 : t < T) (L : LastSignal r α c u i) (hf : Foll w.1.n (plc r α c t f).1) (hM : Moves r α c t f)
    (hno : ¬ LastSignal r α c t f) : ∃ Ξ k, Under r α c u i Ξ k ∧
      (∀ g, Foll w.1.n (plc r α c t g).1 → (g = i ∧ k ≠ rk (palette w.1.col) (w.1.col i)) ∨ Near r α c Ξ t g) ∧
      (∀ g, Foll w.1.n (plc r α c t g).1 → tgt r α c t g = plc r α c t g ∨
        ∃ x, s ≤ x ∧ x < t ∧ LastSignal r α c x g ∧ ∀ j, x < j → j < t → ¬ r.Looks j g) ∧
      ∃ β p Y, Leads (plc r α c t) β p ∧ Own β (plc r α c t f).1 ∧ Gives r α c β p t f Y ∧ HeldUntil r α c β p f Y t T ∧
        (OnLevel r α c β Ξ Y t i f ∨ OnRows r α c β Ξ Y t i f) := by
  have s0 := E₀.1
  have s1 := E₁.1
  have F' := F.mono le_rfl h3.le
  obtain ⟨Ξ, k, U⟩ := under F (show s ≤ u by omega) (by omega) L
  have N : ∀ g, Foll w.1.n (plc r α c t g).1 → g ≠ i → Near r α c Ξ t g := fun g hg hgi => near_after F' O E₀ E₁ h1 h2.le L U hg hgi
  refine ⟨Ξ, k, U, fun g hg => ?_, fun g hg => pending F' O E₀ (by omega) hg, ?_⟩
  · by_cases hgi : g = i
    · by_cases hk : k = rk (palette w.1.col) (w.1.col i)
      · right; rw [hgi]; exact near_reader F' O E₀ (by omega) h2 L U hk
      · exact .inl ⟨hgi, hk⟩
    · exact .inr (N g hg hgi)
  · rcases half_or F (t := t) (plc r α c t f).1 with ho | ho
    · obtain ⟨Y, G, K⟩ := signal_of F H (by omega) h3 hf ho hM hno
      exact ⟨b, l, Y, F.duo.lead t, ho, G, K, kinds F (by omega) h3.le G N⟩
    · obtain ⟨Y, G, K⟩ := signal_of F.symm H (by omega) h3 hf ho hM hno
      exact ⟨b', l', Y, F.duo.lead' t, ho, G, K, kinds F.symm (by omega) h3.le G N⟩

/-! ## Signals that return -/

/-- **A window of `66` epochs with last signals only makes the rest of the stretch `Still`**, from the time `a` on, `37` epochs before its end. -/
theorem still_after (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E : r.EpochsBetween 66 s m)
    (O : OnlyLast r α c s m) : ∃ a, s ≤ a ∧ r.EpochsBetween 37 a m ∧ Still r α c e b b' l l' a T := by
  obtain ⟨a, E₁, E₂⟩ := epochs_add 29 (b := 37) E
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  have F' := F.mono a1 le_rfl
  have H' := H.mono a1 le_rfl
  refine ⟨a, a1, E₂, F', H', fun u g u1 u2 L => own_from_window F' H' E₂ (fun k j k1 k2 k3 L' => ?_) u g u1 u2 L⟩
  exact own_after_last (F.mono le_rfl k3.le) (O.mono le_rfl k2.le) (epochs_later E₁ k1) L'

/-- **Item (2) in part: after `66` epochs with last signals only, signals never return**, as long as signals are held: once a last signal is obeyed after
such a window, both leaders are on their base columns for the rest of the stretch. -/
theorem never_again (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E : r.EpochsBetween 66 s m) (O : OnlyLast r α c s m)
    (h1 : m ≤ t) (h2 : t ≤ t') (h3 : t' < T) (L : LastSignal r α c t g) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t') β p) :
    (plc r α c t' p).1 = β := by
  obtain ⟨a, -, E', S⟩ := still_after F H E O
  obtain ⟨m₀, E₀, E'⟩ := Sys.split_epoch E'
  obtain ⟨m₁, E₁, E'⟩ := Sys.split_epoch E'.1
  obtain ⟨m₂, E₂, E'⟩ := Sys.split_epoch E'.1
  have := epochs_le E'.1
  exact S.stays E₀ E₁ E₂ (by omega) (by omega) L t' h2 h3.le β p hp

/-- **Signals that return come at least once in every `66` epochs**: if a follower obeys a signal after a last signal, then every window of `66` epochs
before this last signal, in the stretch with held signals, has a signal too. -/
theorem returns_often (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (h2 : t ≤ t') (h3 : t' < T) (L : LastSignal r α c t g)
    (hf : Foll w.1.n (plc r α c t' f).1) (hM : Moves r α c t' f) (hno : ¬ LastSignal r α c t' f) {a a' : ℕ} (h4 : s ≤ a)
    (E : r.EpochsBetween 66 a a') (h5 : a' ≤ t) :
    ∃ v j, a ≤ v ∧ v < a' ∧ Foll w.1.n (plc r α c v j).1 ∧ Moves r α c v j ∧ ¬ LastSignal r α c v j := by
  by_contra hcon
  push Not at hcon
  exact hno ⟨hf, hM, fun β p hp => never_again (F.mono h4 le_rfl) (H.mono h4 le_rfl) E (fun k j k1 k2 hj hM' => hcon k j k1 k2 hj hM')
    h5 h2 h3 L hp⟩

/-! ## Runs from a frame -/

/-- **Late in every long stretch there is, once, a window of `66` epochs that does not mix last signals and signals**: STATED, OPEN.  From `C` epochs
on there is, within `C'` more epochs, a window of `66` epochs in which only last signals are obeyed, or no last signal is. -/
def LateGap : Prop := ∀ C : ℕ, ∃ C' : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m m' T, r.EpochsBetween C s m → r.EpochsBetween C' m m' → m' ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∃ a a', m ≤ a ∧ r.EpochsBetween 66 a a' ∧ a' ≤ m' ∧ (OnlyLast r α c a a' ∨ ∀ u g, a ≤ u → u < a' → ¬ LastSignal r α c u g)

/-- `LateGap` gives the open `SevenForeignRanks.LateWindow`, without `LateHeld`. -/
theorem lateWindow_of_gap (hG : LateGap) : SevenForeignRanks.LateWindow := by
  intro C
  obtain ⟨C', hG⟩ := hG C
  refine ⟨C', fun δ hδ w hn ho h2 r hr α c hF s m m' T hE hE' hm hyp => ?_⟩
  obtain ⟨a, a', a1, E, a2, h⟩ := hG δ hδ w hn ho h2 r hr α c hF s m m' T hE hE' hm hyp
  obtain ⟨a₁, E₁, E₂⟩ := epochs_add 29 (b := 37) E
  have x0 := epochs_le hE
  have x1 := epochs_le E₁
  refine ⟨a₁, a', by omega, E₂, a2, fun u g u1 u2 L => ?_⟩
  rcases h with O | h
  · obtain ⟨e, b, b', l, l', F⟩ := SevenHeldSignals.field_of hδ hr hn ho h2 hF hyp.1 hyp.2
    exact own_after_last (F.mono (show s ≤ a by omega) (show u ≤ T by omega)) (O.mono le_rfl u2.le) (epochs_later E₁ u1) L
  · exact absurd L (h u g (by omega) u2)

/-- The open `LateStill` gives `LateGap`, without `LateHeld`. -/
theorem gap_of_lateStill (hS : SevenHeldService.LateStill) : LateGap := by
  obtain ⟨C₁, hS⟩ := hS
  refine fun C => ⟨C₁ + (66 + 66), fun δ hδ w hn ho h2 r hr α c hF s m m' T hE hE' hm hyp => ?_⟩
  obtain ⟨a, E₁, E⟩ := epochs_add C₁ hE'
  obtain ⟨a₁, E₂, E₃⟩ := epochs_add 66 E
  have x0 := epochs_le hE
  have x1 := epochs_le E₁
  have x2 := epochs_le E₂
  have x3 := epochs_le E₃
  by_cases hno : ∃ t g, a ≤ t ∧ t < a₁ ∧ LastSignal r α c t g
  · obtain ⟨t, g, t1, t2, L⟩ := hno
    refine ⟨a₁, m', by omega, E₃, le_rfl, .inl fun k j k1 k2 hj hM => ⟨hj, hM, ?_⟩⟩
    exact hS δ hδ w hn ho h2 r hr α c hF m a T E₁ (by omega)
      ⟨fun l t h => hyp.1 l t (by omega), fun t h => hyp.2 t (by omega)⟩ t k g j t1 (by omega) (by omega) L hj hM
  · exact ⟨a, a₁, x1, E₂, by omega, .inr fun u g u1 u2 L => hno ⟨u, g, u1, u2, L⟩⟩

/-- **Under `LateHeld` the open statements `LateStill` and `LateGap` say the same**: one window that does not mix the two sorts of moves is enough. -/
theorem lateStill_iff_gap (hH : SevenHeldSignals.LateHeld) : SevenHeldService.LateStill ↔ LateGap :=
  ⟨gap_of_lateStill, fun hG => (SevenForeignChain.lateStill_iff_window hH).2 (lateWindow_of_gap hG)⟩

end SevenLateStill

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
