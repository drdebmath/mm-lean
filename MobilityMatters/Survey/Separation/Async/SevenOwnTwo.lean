module

public import MobilityMatters.Survey.Separation.Async.SevenEightHalves
public import MobilityMatters.Survey.Separation.Async.SevenLateGap
public import MobilityMatters.Survey.Separation.Async.SevenWoken

@[expose] public section

/-!
# Seventh revision for `separation/async`: two colours.  A window with own ranks is enough, and six open statements are one.  Even `n ≥ 8`

Hub task 7337, which continues 7336 (`Async/SevenEightHalves.lean`) and 7327 (`Async/SevenLateGap.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113),
never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements below are
ours.  No survey row is booked.

**Item (1) of the task is proved**: `58` epochs with own ranks give own ranks, held signals and right signals for ever, with no hypothesis on
signals.  **Item (2) is proved** as an implication from the open `OwnWindow`.  **Item (3), that such a window comes, is NEITHER PROVED NOR REFUTED**;
proved is what a run without such a window looks like.

| source | Lean (`SevenOwnTwo.`) | status |
|---|---|---|
| ours: a signal that is not right | `WrongAt`, `allRight_iff` | DEFINITION, PROVED |
| ours, item (1): own ranks for `58` epochs are own ranks for ever | `own_from_window` | PROVED (CONDITIONAL: `Field`, two colours, the window) |
| ours, item (1): then signals are held and right, and no leader leaves after a last signal | `all_from_own` | PROVED (CONDITIONAL: the same) |
| ours: right signals are held, `18` epochs later | `held_half`, `held_of_right` | PROVED (CONDITIONAL: `Field`, two colours, `AllRight`) |
| ours: held signals give own ranks, `134` epochs later | `own_of_held` | PROVED (CONDITIONAL: `Field`, `AllHeld`; any number of colours) |
| ours: right signals give own ranks, `152` epochs later | `own_of_right` | PROVED (CONDITIONAL: `Field`, two colours, `AllRight`) |
| ours: a window of `210` epochs with right signals only does the same as one with own ranks | `all_from_right` | PROVED (CONDITIONAL: `Field`, two colours, the window) |
| ours, item (3) in part: before a foreign rank or a wrong signal every window of `58` epochs has a foreign rank | `foreign_in` | PROVED (CONDITIONAL: `Field`, two colours) |
| ours, item (3) in part: and every window of `210` epochs has a wrong signal | `wrong_in` | PROVED (CONDITIONAL: `Field`, two colours) |
| ours: if no wrong signal comes after a foreign rank, all ranks are own ranks from `268` epochs on | `own_of_order` | PROVED (CONDITIONAL: `Field`, two colours, this order) |
| ours: `LateOwn`, `LateRight`, `LateHeld` for two colours | `LateOwnTwo`, `LateRightTwo`, `LateHeldTwo` | **OPEN**, STATED ONLY |
| ours: one window with own ranks; one with right signals | `OwnWindow`, `RightWindow` | **OPEN**, STATED ONLY |
| ours: late no wrong signal comes after a foreign rank | `NoWrongAfter` | **OPEN**, STATED ONLY |
| ours, item (2): `LateOwnTwo` from `OwnWindow` | `lateOwnTwo_of_window` | PROVED (CONDITIONAL: `OwnWindow`, open) |
| ours: the six open statements are equivalent | `lateTwo_tfae` | PROVED; an equivalence of open statements, it proves none of them |
| ours: they are contained in `LateOwn` and in `LateRight` | `lateOwnTwo_of`, `lateRightTwo_of` | PROVED (CONDITIONAL: `LateOwn`, `LateRight`, both open) |
| ours: all conclusions together | `all_of_order` | PROVED (CONDITIONAL: `NoWrongAfter`, open) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no homecoming,
every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside` (`SevenSeen.lean`) on the
stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is not proved here; they are
premises inside `Late`, as in the originals.  "Two colours" is `(palette w.1.col).card ≤ 2`.  `AllHeld` (`SevenHeldService.lean`): every signal is right and
is held until it is obeyed.  `AllRight` (`SevenOwnRank.lean`): every signal is right.  `OwnRank` (`SevenLateClear.lean`): the last signal is read under the rank
of the reader's colour; else the rank is *foreign*.  A *signal* moves a follower while some leader is off its base column.

## Why

1. **Item (1).**  Suppose the ranks are own ranks for `58 = 21 + 37` epochs, and let `u` be the first time after them with a foreign rank.  All earlier ranks
   are own ranks, so `SevenEightHalves.held_two` holds every signal from the `21`st epoch on up to `u`.  This leaves `37` epochs with held signals and own
   ranks before `u`, and `SevenForeignRanks.no_first_foreign` excludes the foreign rank at `u`.
2. **From right signals.**  For two colours a right signal is held unless the closest follower and the called one have rank 1 and the closest one reads the
   rank 2 (`held_if`).  `SevenWoken.woken` and `SevenNearRanks.never_again` exclude this after `4 + 12` epochs with right signals.
3. **From held signals.**  After `68` epochs no signal follows a last signal (`SevenLateGap.still_from`).  If one of the next `37` epochs has a last signal, only last
   signals come after it, and `29` epochs later all ranks are own ranks (`SevenForeignChain.own_after_last`).  If none has one, these epochs are a window without a
   foreign rank (`SevenForeignRanks.own_from_window`).
4. **The chain.**  So a run in which something still goes wrong at a time `u` had a foreign rank in every window of `58` epochs before `u` and a wrong signal in
   every window of `210`: signals that are right and only let go do not keep such a chain alive.  The two kinds follow one another again and again.  If
   wrong signals never come after a foreign rank, the chain has no second link: either the first `58` epochs have no foreign rank, or only right
   signals come after it.

## What is left (a flat list)

1. `NoWrongAfter`, or any of the five others.  To show: the first wrong signal after a foreign rank does not occur late.  The hard case is a move that is still
   pending at the foreign rank and comes from an older wrong signal.
2. `Seen` and `Inside` late in a run.
3. Three colours or more: `own_of_held` holds there, `held_two` and `held_of_right` are used here for two colours only.
4. The numbers `58`, `210` and `268` are what the proofs give; they are not claimed to be least.

## Search: evidence, not a proof

Run and posted before the proof: the program of task 7336 (integer vectors over a cyclotomic basis, no tolerance; an adversary that aims at wrong signals and at
foreign ranks) with counters for the order of the two events.  About 20 CPU-minutes, two colours.

* **Idle starts** (place = target): `n = 8`, 315972 last signals, 248 with a foreign rank; `n = 10`, 152490 and 34; no wrong signal.  No signal at all came after a
  foreign rank in these runs, so they say nothing about `NoWrongAfter`.
* **Planted old targets**, which a run need not reach, `n = 8` and `10`: 1013 foreign ranks and 23240 wrong signals.
* All foreign ranks and all wrong signals are in epoch `0`.
* A foreign rank after a wrong signal: 14 times.  **A wrong signal after a foreign rank: never**, also in epoch `0`, while 27990 signals came after a foreign rank.
* **Control**: the homecoming of task 7160 is found by the same binary, `n = 6` (206 times) and `n = 8` (169 times).

**Correction** (hub task 7342, `SevenNoWrongAfter.lean`): "never" was a blind spot of this search.  Its program let a leader stop on a ray only at the abscissae of
signal points.  An exact run from planted old targets, `n = 8`, has a wrong signal after a foreign rank, in epoch `0`.  `NoWrongAfter` speaks of late times and stays open.

**Limits**: random and not exhaustive; an absence is no proof.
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

namespace SevenOwnTwo

open SevenSpan (plc tgt)
open SevenNoSink (Moves)
open SevenSeenService
open SevenLateSignals (RightSignal)
open SevenHeldSignals (Field field_of HeldUntil)
open SevenHeldService (AllHeld half_or)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight ReadsBelow held_if below_card rank_pos)
open SevenNearRanks (first_of mate_of two_or_own never_again)
open SevenEarlySignals (Foreign)

/-! ## In a stretch -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s m T : ℕ}

/-- **A wrong signal at the time `t`**: a *Look* moves a follower while some leader is off its base column, and it is no `RightSignal` of the
leader of its half. -/
def WrongAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ f, Foll w.1.n (plc r α c t f).1 ∧ Moves r α c t f ∧ (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) ∧
    ∀ b l, Leads (plc r α c t) b l → Own b (plc r α c t f).1 → ¬ RightSignal r α c b l t f

/-- All signals are right if and only if there is no wrong one. -/
theorem allRight_iff : AllRight r α c s T ↔ ∀ t, s ≤ t → t < T → ¬ WrongAt r α c t := by
  constructor
  · rintro h t h1 h2 ⟨f, hf, hM, hoff, hno⟩
    obtain ⟨b, l, hl, ho, R⟩ := h t f h1 h2 hf hM hoff
    exact hno b l hl ho R
  · intro h t f h1 h2 hf hM hoff
    by_contra hno
    push Not at hno
    exact h t h1 h2 ⟨f, hf, hM, hoff, hno⟩

/-- **Own ranks for `58` epochs are own ranks for ever**: two colours, even `n ≥ 8`; nothing is assumed about signals. -/
theorem own_from_window (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.EpochsBetween 58 s m)
    (hO : ∀ u g, s ≤ u → u < m → u < T → LastSignal r α c u g → OwnRank r α c u g) :
    ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := by
  obtain ⟨m₀, E₀, E₁⟩ := epochs_add 21 (b := 37) E
  have a0 := epochs_le E₀
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro g h1 h2 L
    by_cases hu : u < m
    · exact hO u g h1 hu h2 L
    have a1 := epochs_le E₁
    have before : ∀ k g, s ≤ k → k < u → LastSignal r α c k g → OwnRank r α c k g := fun k g k1 k2 => ih k k2 g k1 (k2.trans h2)
    have H := (SevenEightHalves.held_two (F.mono le_rfl h2.le) hK before E₀).1
    exact SevenForeignRanks.no_first_foreign (F.mono a0 h2.le) H (fun k g k1 k2 => before k g (a0.trans k1) k2)
      (epochs_later E₁ (not_lt.1 hu)) L

/-- **What a window with own ranks gives**, from its end `m` on and for ever: own ranks (also in the window), all signals held and right, and no
leader leaves its base column after a last signal. -/
theorem all_from_own (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.EpochsBetween 58 s m)
    (hO : ∀ u g, s ≤ u → u < m → u < T → LastSignal r α c u g → OwnRank r α c u g) :
    (∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) ∧ AllHeld r α c m T ∧ AllRight r α c m T ∧
      ∀ t t' g, m ≤ t → t ≤ t' → t' ≤ T → LastSignal r α c t g → ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  have O := own_from_window F hK E hO
  have H := SevenEightHalves.held_two F hK O (epochs_fewer E (by omega))
  exact ⟨O, H.1, H.2, fun t t' g h1 h2 h3 L => SevenEightHalves.stays_two F hK O (epochs_fewer E (by omega)) h1 h2 h3 L⟩

/-- One half of `held_of_right`. -/
theorem held_half (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (hR : AllRight r α c s T)
    (E : r.EpochsBetween 18 s m) {t : ℕ} {f : Fin w.1.n} (h1 : m ≤ t) (h2 : t < T) (hf : Foll w.1.n (plc r α c t f).1)
    (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ Ξ, SevenHeldSignals.Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  obtain ⟨n₁, D₁, E⟩ := Sys.split_epoch E
  obtain ⟨n₂, D₂, E⟩ := Sys.split_epoch E.1
  obtain ⟨n₃, D₃, E⟩ := Sys.split_epoch E.1
  obtain ⟨n₄, D₄, E⟩ := Sys.split_epoch E.1
  obtain ⟨p, E₁, E⟩ := epochs_add 12 (b := 2) E.1
  obtain ⟨p₁, D₅, E⟩ := Sys.split_epoch E
  obtain ⟨p₂, D₆, E⟩ := Sys.split_epoch E.1
  have d1 := D₁.1
  have d2 := D₂.1
  have d3 := D₃.1
  have d4 := D₄.1
  have d5 := epochs_le E₁
  have d6 := D₅.1
  have d7 := D₆.1
  have d8 := epochs_le E.1
  have ht := F.team (show s ≤ t by omega) h2.le
  obtain ⟨b₁, l₁, hl₁, ho₁, R⟩ := hR t f (by omega) h2 hf hM hoff
  obtain rfl := own_unique (F.duo.lead t).1 hl₁.1 (ht.onCol hf) ho ho₁
  obtain rfl := ht.lead_one (F.duo.lead t) hl₁
  obtain ⟨Ξ, Gv⟩ := F.gives_of (by omega) h2 hf hM hoff R
  refine ⟨Ξ, Gv, held_if (F.mono (show s ≤ p by omega) le_rfl) (fun k g k1 k2 => hR k g (by omega) k2) D₅ D₆ (by omega) h2 Gv
    fun g u u1 u2 hg hN hL => ?_⟩
  have hu := F.team (show s ≤ u by omega) (show u ≤ T by omega)
  have r1 := rank_pos g
  have r2 := rank_pos f
  by_cases h3 : 3 ≤ SevenOwnRank.rank w g + SevenOwnRank.rank w f
  · exact (below_card F (by omega) (by omega) hL).mono (by omega)
  have g1 : SevenOwnRank.rank w g = 1 := by omega
  have f1 : SevenOwnRank.rank w f = 1 := by omega
  rcases two_or_own F hK (by omega) (show u ≤ T by omega) hL with h | ⟨Ξ', R'⟩
  · exfalso
    have G := first_of F (show s ≤ t by omega) h2.le ((hu.same_foll ht).2 hL.1) hN g1
    have M := mate_of F (show s ≤ t by omega) h2.le hf ho hg.symm f1
    have G' : SevenNearRanks.First r α c b n₄ T g := ⟨fun k k1 => G.foll k (by omega), fun k k1 => G.near k (by omega), g1⟩
    have M' : SevenNearRanks.Mate r α c b n₄ T g f := ⟨fun k k1 => M.foll k (by omega), fun k k1 => M.own k (by omega), hg.symm, f1⟩
    obtain ⟨v, v1, v2, v3, v4⟩ := SevenWoken.woken (F.mono (show s ≤ n₄ by omega) le_rfl) hK G' M'
      (epochs_later E₁ (show p ≤ u by omega)) (by omega) h
    exact never_again F hR hK D₁ D₂ D₃ D₄ v1 G M v3 v4 u v2 (by omega) h
  · exact ⟨Ξ', 1, R'.reads, by omega⟩

/-- **Two colours: right signals are held**, `18` epochs after they began: `SevenWoken.lateHeldTwo_of_right` in one stretch. -/
theorem held_of_right (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (hR : AllRight r α c s T)
    (E : r.EpochsBetween 18 s m) : AllHeld r α c m T := by
  intro t f h1 h2 hf hM hoff
  rcases half_or F (t := t) (plc r α c t f).1 with h | h
  · obtain ⟨Ξ, a1, a2⟩ := held_half F hK hR E h1 h2 hf h hM hoff
    exact ⟨b, l, Ξ, F.duo.lead t, h, a1, a2⟩
  · obtain ⟨Ξ, a1, a2⟩ := held_half F.symm hK hR E h1 h2 hf h hM hoff
    exact ⟨b', l', Ξ, F.duo.lead' t, h, a1, a2⟩

/-- **Held signals give own ranks** after `134` epochs, any number of colours: `SevenLateGap.lateOwn_of_held` in one stretch. -/
theorem own_of_held (F : Field r α c e b b' l l' s T) (H : AllHeld r α c s T) (E : r.EpochsBetween 134 s m) :
    ∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := by
  obtain ⟨m₁, E₁, E⟩ := epochs_add 68 (b := 66) E
  obtain ⟨m₂, E₂, E₃⟩ := epochs_add 37 (b := 29) E
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  have a3 := epochs_le E₃
  intro u g h1 h2 L
  by_cases hex : ∃ t i, m₁ ≤ t ∧ t < m₂ ∧ LastSignal r α c t i
  · obtain ⟨t, i, t1, t2, Lt⟩ := hex
    exact SevenForeignChain.own_after_last (F.mono (show s ≤ m₂ by omega) h2.le)
      (fun k j k1 k2 hf hM => ⟨hf, hM, fun β p hp => SevenLateGap.still_from F H E₁ t1 Lt (by omega) (by omega) hp⟩)
      (epochs_later E₃ h1) L
  · exact SevenForeignRanks.own_from_window (F.mono a1 le_rfl) (H.mono a1 le_rfl) E₂
      (fun k i k1 k2 _ Lk => absurd ⟨k, i, k1, k2, Lk⟩ hex) u g (by omega) h2 L

/-- **Two colours: right signals give own ranks** after `152` epochs. -/
theorem own_of_right (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (hR : AllRight r α c s T)
    (E : r.EpochsBetween 152 s m) : ∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := by
  obtain ⟨m₀, E₀, E₁⟩ := epochs_add 18 (b := 134) E
  exact own_of_held (F.mono (epochs_le E₀) le_rfl) (held_of_right F hK hR E₀) E₁

/-- **What a window of `210` epochs with right signals only gives**, from its end on and for ever: the same as a window with own ranks. -/
theorem all_from_right (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.EpochsBetween 210 s m) (hm : m ≤ T)
    (hR : AllRight r α c s m) :
    (∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) ∧ AllHeld r α c m T ∧ AllRight r α c m T ∧
      ∀ t t' g, m ≤ t → t ≤ t' → t' ≤ T → LastSignal r α c t g → ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨m₀, E₀, E₁⟩ := epochs_add 152 (b := 58) E
  have O := own_of_right (F.mono le_rfl hm) hK hR E₀
  obtain ⟨a1, a2⟩ := all_from_own (F.mono (epochs_le E₀) le_rfl) hK E₁ fun u g u1 u2 _ => O u g u1 u2
  exact ⟨fun u g u1 => a1 u g ((epochs_le E₁).trans u1), a2⟩

/-- **The chain, its foreign ranks**: before a foreign rank or a wrong signal at the time `u`, every window of `58` epochs has a foreign rank. -/
theorem foreign_in (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) {a u : ℕ} (ha : s ≤ a)
    (E : r.EpochsBetween 58 a m) (h1 : m ≤ u) (h2 : u < T)
    (hu : (∃ i, LastSignal r α c u i ∧ ¬ OwnRank r α c u i) ∨ WrongAt r α c u) : Foreign r α c a m := by
  by_contra hno
  obtain ⟨O, -, R, -⟩ := all_from_own (F.mono ha le_rfl) hK E fun k g k1 k2 _ L => by
    by_contra h; exact hno ⟨k, g, k1, k2, L, h⟩
  rcases hu with ⟨i, L, h⟩ | h
  · exact h (O u i ((epochs_le E).trans h1) h2 L)
  · exact allRight_iff.1 R u h1 h2 h

/-- **The chain, its wrong signals**: before a foreign rank or a wrong signal at the time `u`, every window of `210` epochs has a wrong signal,
that is, not only one that is right and let go. -/
theorem wrong_in (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) {a u : ℕ} (ha : s ≤ a)
    (E : r.EpochsBetween 210 a m) (h1 : m ≤ u) (h2 : u < T)
    (hu : (∃ i, LastSignal r α c u i ∧ ¬ OwnRank r α c u i) ∨ WrongAt r α c u) : ∃ t, a ≤ t ∧ t < m ∧ WrongAt r α c t := by
  by_contra hno
  obtain ⟨O, -, R, -⟩ := all_from_right (F.mono ha le_rfl) hK E (by omega) (allRight_iff.2 fun t t1 t2 h => hno ⟨t, t1, t2, h⟩)
  rcases hu with ⟨i, L, h⟩ | h
  · exact h (O u i h1 h2 L)
  · exact allRight_iff.1 R u h1 h2 h

/-- **One forbidden order is enough**: if no wrong signal comes after a foreign rank, then all ranks are own ranks from `268` epochs on. -/
theorem own_of_order (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.EpochsBetween 268 s m) (hm : m ≤ T)
    (hW : ∀ v g t, s ≤ v → v < t → t < T → LastSignal r α c v g → ¬ OwnRank r α c v g → ¬ WrongAt r α c t) :
    ∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := by
  obtain ⟨m₀, E₀, E₁⟩ := epochs_add 58 (b := 210) E
  have a0 := epochs_le E₀
  have a1 := epochs_le E₁
  by_cases hex : Foreign r α c s m₀
  · obtain ⟨v, g, v1, v2, L, hv⟩ := hex
    exact (all_from_right (F.mono a0 le_rfl) hK E₁ hm
      (allRight_iff.2 fun t t1 t2 => hW v g t v1 (by omega) (by omega) L hv)).1
  · intro u g u1
    exact own_from_window F hK E₀ (fun k g k1 k2 _ L => by by_contra h; exact hex ⟨k, g, k1, k2, L, h⟩) u g (by omega)

end runs

/-! ## Runs from a frame -/

section late

/-- **Late in every stretch, for two colours**: there is a number `C` such that `P` holds for every even team `n ≥ 8` of exactly two colours, every
admitted run from a frame, and every stretch from `s` to `T` with `Seen` and `Inside` whose first `C` epochs end at `m`.  The frame of the open
statements `LateOwn`, `LateRight`, `LateHeld`, with `(palette w.1.col).card ≤ 2` added. -/
def Late (P : ∀ (δ : ℝ) (w : SepWorld), SepERun (axesAt δ) program w.1 w.junk → ℝ → ℝ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n → (palette w.1.col).card ≤ 2 →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → P δ w r α c s m T

/-- `LateOwn` for two colours: OPEN. -/
def LateOwnTwo : Prop := Late fun _ _ r α c _ m T => ∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g

/-- `LateRight` for two colours: OPEN. -/
def LateRightTwo : Prop := Late fun _ _ r α c _ m T => AllRight r α c m T

/-- `LateHeld` for two colours: OPEN. -/
def LateHeldTwo : Prop := Late fun _ _ r α c _ m T => AllHeld r α c m T

/-- **One window of `58` epochs with own ranks** within the first `C` epochs of every stretch, two colours: OPEN. -/
def OwnWindow : Prop := Late fun _ _ r α c s m _ => ∃ a a', s ≤ a ∧ r.EpochsBetween 58 a a' ∧ a' ≤ m ∧
  ∀ u g, a ≤ u → u < a' → LastSignal r α c u g → OwnRank r α c u g

/-- **One window of `210` epochs with right signals only** within the first `C` epochs of every stretch, two colours: OPEN. -/
def RightWindow : Prop := Late fun _ _ r α c s m _ => ∃ a a', s ≤ a ∧ r.EpochsBetween 210 a a' ∧ a' ≤ m ∧ AllRight r α c a a'

/-- **Late in a stretch no wrong signal comes after a foreign rank**, two colours: OPEN. -/
def NoWrongAfter : Prop := Late fun _ _ r α c _ m T => ∀ v g t, m ≤ v → v < t → t < T → LastSignal r α c v g → ¬ OwnRank r α c v g →
  ¬ WrongAt r α c t

/-- From one late statement to another, `k` epochs later, by an argument about one `Field`. -/
theorem Late.step {P Q : ∀ (δ : ℝ) (w : SepWorld), SepERun (axesAt δ) program w.1 w.junk → ℝ → ℝ → ℕ → ℕ → ℕ → Prop} (h : Late P) (k : ℕ)
    (H : ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
      (l l' : Fin w.1.n) (s m₀ m T : ℕ), Field r α c e b b' l l' s T → (palette w.1.col).card ≤ 2 → s ≤ m₀ → r.EpochsBetween k m₀ m →
      m ≤ T → P δ w r α c s m₀ T → Q δ w r α c s m T) : Late Q := by
  obtain ⟨C, h⟩ := h
  refine ⟨C + k, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hm hyp => ?_⟩
  obtain ⟨m₀, E₀, E₁⟩ := epochs_add C hE
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  exact H δ w r α c e b b' l l' s m₀ m T F hK (epochs_le E₀) E₁ hm
    (h δ hδ w hn ho hK hc r hr α c hF s m₀ T E₀ ((epochs_le E₁).trans hm) hyp)

/-- **`LateOwn` for two colours from one window with own ranks** (item (2) of the task). -/
theorem lateOwnTwo_of_window (h : OwnWindow) : LateOwnTwo :=
  Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK _ E _ ⟨_, _, a1, Ea, a2, O⟩ u g u1 u2 =>
    own_from_window (F.mono a1 le_rfl) hK Ea (fun k i k1 k2 _ => O k i k1 k2) u g
      ((epochs_le Ea).trans (a2.trans ((epochs_le E).trans u1))) u2

/-- **For two colours six open statements are one**: own ranks late, right signals late, held signals late, one window of `58` epochs with own
ranks, one window of `210` epochs with right signals, no wrong signal late after a foreign rank.  None of them is proved here. -/
theorem lateTwo_tfae : List.TFAE [LateOwnTwo, LateRightTwo, LateHeldTwo, OwnWindow, RightWindow, NoWrongAfter] := by
  tfae_have 1 → 2 := fun h => Late.step h 21 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK a E _ O =>
    (SevenEightHalves.held_two (F.mono a le_rfl) hK O E).2
  tfae_have 2 → 3 := fun h => Late.step h 18 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK a E _ R => held_of_right (F.mono a le_rfl) hK R E
  tfae_have 3 → 1 := fun h => Late.step h 134 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ a E _ H => own_of_held (F.mono a le_rfl) H E
  tfae_have 1 → 4 := fun h => Late.step h 58 fun _ _ _ _ _ _ _ _ _ _ _ m₀ m _ _ _ a E hm O =>
    ⟨m₀, m, a, E, le_rfl, fun u g u1 u2 => O u g u1 (u2.trans_le hm)⟩
  tfae_have 4 → 1 := lateOwnTwo_of_window
  tfae_have 2 → 5 := fun h => Late.step h 210 fun _ _ _ _ _ _ _ _ _ _ _ m₀ m _ _ _ a E hm R =>
    ⟨m₀, m, a, E, le_rfl, fun t f t1 t2 => R t f t1 (t2.trans_le hm)⟩
  tfae_have 5 → 1 := fun h => Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK _ E hm ⟨_, _, a1, Ea, a2, R⟩ u g u1 =>
    (all_from_right (F.mono a1 le_rfl) hK Ea (a2.trans ((epochs_le E).trans hm)) R).1 u g (a2.trans ((epochs_le E).trans u1))
  tfae_have 1 → 6 := fun h => Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E _ O v g _ v1 v2 v3 L hv =>
    absurd (O v g ((epochs_le E).trans v1) (v2.trans v3) L) hv
  tfae_have 6 → 1 := fun h => Late.step h 268 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK a E hm W => own_of_order (F.mono a le_rfl) hK E hm W
  tfae_finish

/-- `LateOwn` (open, any number of colours) contains its case of two colours. -/
theorem lateOwnTwo_of (h : SevenStillSignals.LateOwn) : LateOwnTwo := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun δ hδ w hn ho _ hc r hr α c hF s m T hE hm hyp => h δ hδ w hn ho hc r hr α c hF s m T hE hm hyp⟩

/-- `LateRight` (open, any number of colours) contains its case of two colours; so it gives all six statements of `lateTwo_tfae`. -/
theorem lateRightTwo_of (h : SevenLateSignals.LateRight) : LateRightTwo := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, fun δ hδ w hn ho _ hc r hr α c hF s m T hE hm hyp => h δ hδ w hn ho hc r hr α c hF s m T hE hm hyp⟩

/-- **What `NoWrongAfter` gives** (open), two colours: late in every stretch all ranks are own ranks, all signals are right and held, and no
leader leaves its base column after a last signal. -/
theorem all_of_order (h : NoWrongAfter) : Late fun _ _ r α c _ m T =>
    (∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) ∧ AllHeld r α c m T ∧ AllRight r α c m T ∧
      ∀ t t' g, m ≤ t → t ≤ t' → t' ≤ T → LastSignal r α c t g → ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β :=
  Late.step ((lateTwo_tfae.out 6 1).1 h) 58 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK a E _ O => by
    obtain ⟨a1, a2⟩ := all_from_own (F.mono a le_rfl) hK E fun u g u1 _ u3 => O u g u1 u3
    exact ⟨fun u g u1 => a1 u g ((epochs_le E).trans u1), a2⟩

end late

end SevenOwnTwo

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
