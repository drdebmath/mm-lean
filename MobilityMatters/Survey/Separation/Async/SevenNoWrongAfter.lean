module

public import MobilityMatters.Survey.Separation.Async.SevenOwnTwo
public import MobilityMatters.Survey.Separation.Async.SevenSameHalf

@[expose] public section

/-!
# Seventh revision for `separation/async`: a wrong signal after a foreign rank comes soon or not at all.  Even `n ≥ 8`, two colours

Hub task 7342, which continues 7337 (`Async/SevenOwnTwo.lean`, item 3 of its task).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on
p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here
says that the paper is right or wrong.  The paper has no statement of this form; all statements below are ours.  No survey row is booked.

**`NoWrongAfter` is NEITHER PROVED NOR REFUTED; it stays OPEN**, and so do the five statements that are equivalent to it (`SevenOwnTwo.lateTwo_tfae`).
**Item (1) of the task, the hard case, is answered in both ways it asks for**, under `Field`.  Proved: a move that is pending at a foreign rank, also one
from an older wrong signal, leads to no wrong signal later than `21` epochs after it, unless another foreign rank comes in between.  And there is an exact
run, from planted old moves, in which such moves do lead to a wrong signal, in the first epoch (section "Search"; it is not a Lean theorem).

| source | Lean (`SevenNoWrongAfter.`) | status |
|---|---|---|
| ours: every window of `21` epochs before a wrong signal has a foreign rank | `foreign_soon` | PROVED (CONDITIONAL: `Field`, two colours) |
| ours, item (1): what is pending at `v` gives no wrong signal later than `21` epochs after `v`, unless a foreign rank comes in between | `old_moves` | PROVED (CONDITIONAL: `Field`, two colours) |
| ours: after `7` epochs without a foreign rank or a wrong signal no wrong signal comes first | `not_first` | PROVED (CONDITIONAL: `Field`; any number of colours) |
| ours: a foreign rank, then the first wrong signal, fewer than `7` epochs later | `Close` | DEFINITION |
| ours: a wrong signal after a foreign rank gives a close pair | `close_of` | PROVED (CONDITIONAL: `Field`; any number of colours) |
| ours: before a foreign rank or a wrong signal every window of `173` epochs, with the time up to it, has a close pair | `close_in` | PROVED (CONDITIONAL: `Field`, two colours) |
| ours: `231` epochs without a close pair give own ranks, held and right signals for ever | `all_from_free` | PROVED (CONDITIONAL: `Field`, two colours, the window) |
| ours: a follower that obeys no last signal does not rise | `falls` | PROVED (CONDITIONAL: `Field`; one epoch after the start) |
| ours: an old move of a farther follower ends at most `5/2` below the level of a closer one | `farther_high` | PROVED (CONDITIONAL: `Field`, two colours; the closer one obeyed no last signal; the *Look* of the old move at least one epoch after the start) |
| ours: so at a last signal under `Ξ` it ends at `Ξ - 5/2` or above | `old_move_high` | PROVED (CONDITIONAL: the same; both are mute) |
| ours: late there is no close pair; one window without one | `NoClose`, `FreeWindow` | **OPEN**, STATED ONLY |
| ours: both say the same as `SevenOwnTwo.NoWrongAfter` | `noWrongAfter_iff_close`, `noWrongAfter_iff_free` | PROVED; equivalences of open statements, they prove none of them |
| ours: `LateOwnTwo`, `LateRightTwo`, `LateHeldTwo` | `lateTwo_of_close` | PROVED (CONDITIONAL: `NoClose`, open) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no homecoming,
every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside` (`SevenSeen.lean`) on the
stretch.  That these two hold late is not proved; they are premises inside `Late`.  "Two colours" is `(palette w.1.col).card ≤ 2`.  A signal is *wrong*
(`WrongAt`) if it is no `RightSignal` of the leader of its half; a rank is *foreign* if a last signal is not read under the rank of the reader's colour
(`OwnRank`).  A *mute* follower calls no leader (`SevenForeignRanks.Mute`).

## Why

1. **Soon** (`foreign_soon`, `old_moves`).  If a window of `21` epochs has own ranks only, `SevenEightHalves.held_two` makes the next signal right.  Its
   window may begin right after a foreign rank: nothing is asked of what is pending then, since every robot looks again within the first epoch.
2. **Sooner** (`not_first`, `close_of`).  Take the last foreign rank before the wrong signal and the first wrong signal after it.  Between them all ranks are own
   ranks and all signals are right, so `SevenSameHalf.half_right_or_foreign` leaves fewer than `7` epochs.
3. **The chain** (`close_in`).  A foreign rank has a wrong signal in the `152` epochs before it (`SevenOwnTwo.own_of_right`), and this one has a foreign rank in
   the `21` epochs before it.  So as long as anything goes wrong, close pairs come again and again, and `NoWrongAfter` is a statement about fewer than `7` epochs.
4. **Old moves** (`farther_high`).  A leader calls a follower only when all closer followers of its half are exactly on their rows under the level that is read;
   this holds for a wrong signal too, since it is part of the gate.  The new target is at most `5/2` below this level, and the closer one does not rise.

## Search: evidence, not a proof

Run and posted before the proof.  Exact arithmetic (integer vectors over a cyclotomic basis, no tolerance), the literal rules, two colours, about 8 CPU-minutes.

* **An exact run with a wrong signal after a foreign rank**, `n = 8`, from a **planted** start.  The followers `1, …, 6` have the colours `1, 2, 1, 1, 1, 1` and both
  leaders the colour `2`.  Robots `1, 4, 5, 6` are at the height `1` on their way to `-3/2`; `2` and `3` rest at `0`; the leaders are at `(b, 0)` and at `(b', 1)`, the
  second one on its way to `(b', 0)`.  Robot `3` obeys a last signal under the rank `2`, which is foreign, with the target `1/4`.  All old moves stop at `0`;
  both leaders see a service under `0` and go out on the ray of the angle `π/16`.  They stop where this ray meets the rays of the angles `4π/16` and `5π/16` under
  `Y = (sin (π/4) - tan (π/16) cos (π/4)) / 3 = 0.1888…`; robot `3` is then at `Y`, the old moves are at `Y - 3/2`, and robot `2` obeys a signal that is read under
  `Y`, not under `0`.  Every view of a leader is a service.
* So no argument that uses only the state at the foreign rank can prove `NoWrongAfter`.  The run has three old moves in one half that end at `Ξ - 4`;
  `old_move_high` excludes this one epoch after the start of a stretch, when a closer follower of the half obeyed no last signal.
* **Correction**: task 7337 reported that a wrong signal never came after a foreign rank.  Its program let a leader stop on a ray only at the abscissae of signal
  points, not where rays of two levels meet, so it could not find this run.
* **Random search** with these stops.  Planted starts near the run: `n = 8`, 10910 foreign ranks, 7 times a wrong signal after one; `n = 10`, 4174 and none.  Three older
  kinds of planted starts, `n = 8`: 188 foreign ranks, 7569 wrong signals, none after a foreign rank.  **Idle starts** (place = target): `n = 8`, 103 foreign ranks;
  `n = 10`, 11; no wrong signal.
* **All foreign ranks and all wrong signals are in epoch `0`**; the runs have up to 28 epochs.
* **Control**: the homecoming of task 7160 is found by the same binary, `n = 6` (108 times) and `n = 8` (141 times).

**Limits**: random and not exhaustive; an absence is no proof.

## What is left (a flat list)

1. `NoClose`: late there is no foreign rank with a wrong signal fewer than `7` epochs after it.  Not proved: that the wrong signal needs a move that was pending
   at the foreign rank.  By hand we expect this, since in the run above the old moves are what makes the second level possible.
2. Old moves of the closest follower of a half, and of followers for which every closer one obeyed a last signal: `farther_high` says nothing about them.
3. `Seen` and `Inside` late in a run.
4. The numbers `7`, `21`, `173` and `231` are what the proofs give; they are not claimed to be least.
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

namespace SevenNoWrongAfter

open SevenSpan (plc tgt)
open SevenSeenService
open SevenHeldSignals (Field)
open SevenHeldService (AllHeld half_or)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight)
open SevenEarlySignals (Foreign)
open SevenForeignRanks (Mute)
open SevenForeignChain (Under)
open SevenCallerChain (called_reads)
open SevenOwnTwo

/-! ## The last time before, the first time after -/

private theorem last_before {P : ℕ → Prop} {a t : ℕ} (h : ∃ v, a ≤ v ∧ v < t ∧ P v) :
    ∃ v, a ≤ v ∧ v < t ∧ P v ∧ ∀ j, v < j → j < t → ¬ P j := by
  obtain ⟨v, v1, v2, v3⟩ := h
  induction t, (show v + 1 ≤ t from v2) using Nat.le_induction with
  | base => exact ⟨v, v1, v2, v3, fun j j1 j2 => by omega⟩
  | succ t ht ih =>
    by_cases hP : P t
    · exact ⟨t, by omega, by omega, hP, fun j j1 j2 => by omega⟩
    · obtain ⟨u, u1, u2, u3, u4⟩ := ih ht
      refine ⟨u, u1, by omega, u3, fun j j1 j2 => ?_⟩
      rcases (Nat.lt_succ_iff.1 j2).eq_or_lt with rfl | hj
      · exact hP
      · exact u4 j j1 hj

/-! ## In a stretch -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s m T : ℕ}

/-- No last signal is obeyed at the time of a wrong signal: some leader is off its base column then. -/
theorem not_last_of_wrong {t : ℕ} (W : WrongAt r α c t) (g : Fin w.1.n) : ¬ LastSignal r α c t g := fun L => by
  obtain ⟨_, -, -, ⟨β, p, hp, hne⟩, -⟩ := W
  exact hne (L.2.2 β p hp)

/-- **A wrong signal needs a foreign rank shortly before it**: two colours, in every window of `21` epochs that ends at the wrong signal. -/
theorem foreign_soon (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) {a t : ℕ} (ha : s ≤ a)
    (E : r.EpochsBetween 21 a t) (ht : t < T) (W : WrongAt r α c t) : Foreign r α c a t := by
  by_contra hno
  have R := (SevenEightHalves.held_two (F.mono ha (show t + 1 ≤ T from ht)) hK (fun u g u1 u2 L => by
    by_contra h
    rcases (Nat.lt_succ_iff.1 u2).eq_or_lt with rfl | hu
    · exact not_last_of_wrong W g L
    · exact hno ⟨u, g, u1, hu, L, h⟩) E).2
  exact allRight_iff.1 R t le_rfl (Nat.lt_succ_self t) W

/-- **The hard case, bounded**: whatever is pending at the time `v`, also a move from an older wrong signal, leads to no wrong signal later than `21`
epochs after `v`, unless a last signal is read under a foreign rank in between.  Every robot has looked again by then. -/
theorem old_moves (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) {v t : ℕ} (h1 : s ≤ v)
    (E : r.EpochsBetween 21 (v + 1) m) (h2 : m ≤ t) (h3 : t < T) :
    (∀ g, ∃ x, v < x ∧ x < m ∧ r.Looks x g) ∧
      (WrongAt r α c t → ∃ u g, v < u ∧ u < t ∧ LastSignal r α c u g ∧ ¬ OwnRank r α c u g) := by
  refine ⟨fun g => ?_, fun W => ?_⟩
  · obtain ⟨n, E₁, -, hn⟩ := Sys.split_epoch E
    obtain ⟨x, x1, x2, x3⟩ := Sys.look_in E₁ g
    exact ⟨x, x1, by omega, x3⟩
  · obtain ⟨u, g, u1, u2, L, h⟩ := foreign_soon F hK (show s ≤ v + 1 by omega) (epochs_later E h2) h3 W
    exact ⟨u, g, u1, u2, L, h⟩

/-- **After `7` epochs without a wrong signal and without a foreign rank the next signal is right**, any number of colours. -/
theorem not_first (F : Field r α c e b b' l l' s T) {a t : ℕ} (ha : s ≤ a) (E : r.EpochsBetween 7 a m) (h1 : m ≤ t) (h2 : t < T)
    (hN : ¬ Foreign r α c a t) (hR : AllRight r α c a t) : ¬ WrongAt r α c t := by
  rintro ⟨f, hf, hM, hoff, hno⟩
  have F' := F.mono ha le_rfl
  rcases half_or F (t := t) (plc r α c t f).1 with h | h
  · exact hno b l (F.duo.lead t) h ((SevenSameHalf.half_right_or_foreign F' E h1 h2 hf h hM hoff hR).resolve_right hN)
  · exact hno b' l' (F.duo.lead' t) h ((SevenSameHalf.half_right_or_foreign F'.symm E h1 h2 hf h hM hoff hR).resolve_right hN)

/-- **A close pair**: a last signal is read under a foreign rank at the time `v`, a wrong signal comes at the time `t` after it, between them all ranks
are own ranks and all signals are right, and fewer than `7` epochs lie between them. -/
structure Close (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (v t : ℕ) : Prop where
  lt : v < t
  foreign : ∃ i, LastSignal r α c v i ∧ ¬ OwnRank r α c v i
  wrong : WrongAt r α c t
  own : ¬ Foreign r α c (v + 1) t
  right : AllRight r α c (v + 1) t
  near : ∀ m, r.EpochsBetween 7 (v + 1) m → t < m

/-- **A wrong signal after a foreign rank gives a close pair** between the two times, any number of colours: take the last foreign rank before the
wrong signal, and the first wrong signal after that. -/
theorem close_of (F : Field r α c e b b' l l' s T) {a t : ℕ} (ha : s ≤ a) (ht : t < T) (hF : Foreign r α c a t) (W : WrongAt r α c t) :
    ∃ v t', a ≤ v ∧ t' ≤ t ∧ Close r α c v t' := by
  obtain ⟨u, g, u1, u2, L, h⟩ := hF
  obtain ⟨v, v1, v2, v3, v4⟩ := last_before (P := fun v => ∃ i, LastSignal r α c v i ∧ ¬ OwnRank r α c v i) ⟨u, u1, u2, g, L, h⟩
  have hex : ∃ j, v < j ∧ WrongAt r α c j := ⟨t, v2, W⟩
  obtain ⟨x1, x2⟩ := Nat.find_spec hex
  have x3 : Nat.find hex ≤ t := Nat.find_min' hex ⟨v2, W⟩
  have x4 : ∀ j, v < j → j < Nat.find hex → ¬ WrongAt r α c j := fun j j1 j2 hj => Nat.find_min hex j2 ⟨j1, hj⟩
  generalize Nat.find hex = t' at x1 x2 x3 x4
  have hN : ¬ Foreign r α c (v + 1) t' := fun ⟨j, i, j1, j2, j3, j4⟩ => v4 j j1 (by omega) ⟨i, j3, j4⟩
  have hR : AllRight r α c (v + 1) t' := allRight_iff.2 fun j j1 j2 => x4 j j1 j2
  exact ⟨v, t', v1, x3, x1, v3, x2, hN, hR, fun m E => by
    by_contra hm
    exact not_first F (show s ≤ v + 1 by omega) E (not_lt.1 hm) (by omega) hN hR x2⟩

/-- **The chain is made of close pairs**: before a foreign rank or a wrong signal at the time `u`, every window of `173 = 21 + 152` epochs together with
the time up to `u` has a close pair.  Two colours. -/
theorem close_in (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) {a u : ℕ} (ha : s ≤ a) (E : r.EpochsBetween 173 a m)
    (h1 : m ≤ u) (h2 : u < T) (hu : (∃ i, LastSignal r α c u i ∧ ¬ OwnRank r α c u i) ∨ WrongAt r α c u) :
    ∃ v t, a ≤ v ∧ t ≤ u ∧ Close r α c v t := by
  obtain ⟨n, E₁, E₂⟩ := epochs_add 21 (b := 152) E
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  have key : ∀ t, n ≤ t → t ≤ u → WrongAt r α c t → ∃ v t, a ≤ v ∧ t ≤ u ∧ Close r α c v t := fun t t1 t2 W => by
    obtain ⟨v, t', v1, v2, C⟩ := close_of F ha (by omega) (foreign_soon F hK ha (epochs_later E₁ t1) (by omega) W) W
    exact ⟨v, t', v1, v2.trans t2, C⟩
  rcases hu with ⟨i, L, h⟩ | W
  · by_contra hno
    have hR : AllRight r α c n (u + 1) := allRight_iff.2 fun t t1 t2 W => hno (key t t1 (Nat.lt_succ_iff.1 t2) W)
    have F' := F.mono (show s ≤ n by omega) (show u + 1 ≤ T from h2)
    exact h (own_of_right F' hK hR (epochs_later E₂ h1) u i le_rfl (Nat.lt_succ_self u) L)
  · exact key u (by omega) le_rfl W

/-- **One window of `231 = 173 + 58` epochs without a close pair ends the chain**, two colours: from its end on and for ever all ranks are own ranks, all
signals are held and right, and no leader leaves its base column after a last signal. -/
theorem all_from_free (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.EpochsBetween 231 s m)
    (hC : ∀ v t, s ≤ v → t < m → ¬ Close r α c v t) :
    (∀ u g, m ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) ∧ AllHeld r α c m T ∧ AllRight r α c m T ∧
      ∀ t t' g, m ≤ t → t ≤ t' → t' ≤ T → LastSignal r α c t g → ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨n, E₁, E₂⟩ := epochs_add 173 (b := 58) E
  obtain ⟨O, R⟩ := all_from_own (F.mono (epochs_le E₁) le_rfl) hK E₂ fun u g u1 u2 u3 L => by
    by_contra h
    obtain ⟨v, t, v1, v2, C⟩ := close_in F hK le_rfl E₁ u1 u3 (.inl ⟨g, L, h⟩)
    exact hC v t v1 (by omega) C
  exact ⟨fun u g u1 => O u g ((epochs_le E₂).trans u1), R⟩

/-! ### Old moves at a last signal -/

/-- A follower that obeys no last signal does not rise, from one epoch after the start on. -/
theorem falls (F : Field r α c e b b' l l' s T) (E : r.Epoch s m) {x : Fin w.1.n} (hx : Foll w.1.n (plc r α c s x).1) {i j : ℕ}
    (h1 : m ≤ i) (ij : i ≤ j) (jT : j ≤ T) (hN : ∀ u, s ≤ u → u < j → ¬ LastSignal r α c u x) :
    (plc r α c j x).2 ≤ (plc r α c i x).2 := by
  have sm := E.1
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    refine le_trans ?_ (ih (by omega) fun u u1 u2 => hN u u1 (by omega))
    have fx := ((F.team le_rfl (show s ≤ T by omega)).same_foll (F.team (show s ≤ j by omega) (show j ≤ T by omega))).2 hx
    have dn : (tgt r α c j x).2 ≤ (plc r α c j x).2 := not_lt.1 fun hr => by
      obtain ⟨v, v1, v2, v3, -⟩ := SevenApartTwo.rise_last F E (by omega) (show j ≤ T by omega) fx hr
      exact hN v v1 (by omega) v3
    rcases F.duo.one j x with ⟨β, b0, -, x1, -⟩ | ⟨-, -, x1, -⟩
    · simp only [x1]
      unfold partWay
      simp only
      nlinarith [mul_nonneg b0 (sub_nonneg.2 dn)]
    · simp only [x1]; exact le_rfl

/-- **An old move of a farther follower does not go far below a closer one**: `x` and `y` are in the half of `b`, `x` closer; the last *Look* of `y` before
`t` obeyed a signal, right or wrong; `x` obeyed no last signal.  Then the target of `y` is at most `5/2` below the level of `x`. -/
theorem farther_high (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.Epoch s m) {x y : Fin w.1.n}
    (hx : x ∈ halfOf (plc r α c s) b) (hlt : far (plc r α c s) b x < far (plc r α c s) b y) {k t : ℕ} (h1 : m ≤ k) (h2 : k < t) (h3 : t ≤ T)
    (hS : SevenCallerChain.Called r α c b s k y) (hn : ∀ j, k < j → j < t → ¬ r.Looks j y) (hN : ∀ u, s ≤ u → u < t → ¬ LastSignal r α c u x) :
    (plc r α c t x).2 + below w.1.col x - 5 / 2 ≤ (tgt r α c t y).2 := by
  have sm := E.1
  obtain ⟨-, -, Y, -, -, C⟩ := called_reads F hK (show s ≤ k by omega) (by omega) hS
  have a1 := C.near x hx hlt
  have a2 := C.deep
  have a3 := falls F E (mem_half.1 hx).1 h1 h2.le h3 hN
  rw [(SevenHeldSignals.glide F.duo (show k + 1 ≤ t from h2) fun j j1 j2 => hn j j1 j2).1]
  linarith

/-- **What an old move can do at a last signal**, own rank or foreign: the last signal of `i` at the time `v` is read under `Ξ`; `x` and `y` are mute
followers of one half, `x` closer, and `x` obeyed no last signal; the last *Look* of `y` obeyed a signal, right or wrong.  Then `y` is on its row under `Ξ` now
and its target is not below the lowest row `Ξ - 5/2`. -/
theorem old_move_high (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) (E : r.Epoch s m) {x y i : Fin w.1.n} {v : ℕ}
    (hx : x ∈ halfOf (plc r α c s) b) (hlt : far (plc r α c s) b x < far (plc r α c s) b y) {k : ℕ} (h1 : m ≤ k) (h2 : k < v) (h3 : v ≤ T)
    (hS : SevenCallerChain.Called r α c b s k y) (hn : ∀ j, k < j → j < v → ¬ r.Looks j y) (hN : ∀ u, s ≤ u → u < v → ¬ LastSignal r α c u x)
    (L : LastSignal r α c v i) (xi : x ≠ i) (yi : y ≠ i) (Mx : Mute w.1.col (plc r α c v) x) (My : Mute w.1.col (plc r α c v) y) :
    ∃ Ξ j, Under r α c v i Ξ j ∧ (plc r α c v y).2 = Ξ - below w.1.col y ∧ Ξ - 5 / 2 ≤ (tgt r α c v y).2 := by
  have sm := E.1
  obtain ⟨Ξ, j, U⟩ := SevenForeignChain.under F (show s ≤ v by omega) h3 L
  have a1 := U.mute x xi Mx
  have a2 := U.mute y yi My
  have a3 := farther_high F hK E hx hlt h1 h2 h3 hS hn hN
  unfold SevenStillSignals.lv at a1 a2
  exact ⟨Ξ, j, U, by linarith, by linarith⟩

end runs

/-! ## Runs from a frame -/

section late

/-- **Late in a stretch there is no close pair**, two colours: OPEN, and equivalent to `NoWrongAfter`. -/
def NoClose : Prop := Late fun _ _ r α c _ m T => ∀ v t, m ≤ v → t < T → ¬ Close r α c v t

/-- **One window of `231` epochs without a close pair** within the first `C` epochs of every stretch, two colours: OPEN, and equivalent to
`NoWrongAfter`. -/
def FreeWindow : Prop := Late fun _ _ r α c s m _ => ∃ a a', s ≤ a ∧ r.EpochsBetween 231 a a' ∧ a' ≤ m ∧
  ∀ v t, a ≤ v → t < a' → ¬ Close r α c v t

/-- **`NoWrongAfter` is a statement about fewer than `7` epochs**: it says the same as `NoClose`.  Both are open. -/
theorem noWrongAfter_iff_close : NoWrongAfter ↔ NoClose := by
  constructor
  · refine fun h => Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E _ O v t v1 t1 C => ?_
    obtain ⟨g, L, hg⟩ := C.foreign
    exact O v g t ((epochs_le E).trans v1) C.lt t1 L hg C.wrong
  · refine fun h => Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F _ a E _ O v g t v1 v2 v3 L hv W => ?_
    have a1 := epochs_le E
    obtain ⟨v', t', x1, x2, C⟩ := close_of F (a.trans (a1.trans v1)) v3 ⟨v, g, le_rfl, v2, L, hv⟩ W
    exact O v' t' (a1.trans (v1.trans x1)) (by omega) C

/-- **One free window is enough**: `NoWrongAfter` and `FreeWindow` say the same.  Both are open. -/
theorem noWrongAfter_iff_free : NoWrongAfter ↔ FreeWindow := by
  constructor
  · refine fun h => Late.step (noWrongAfter_iff_close.1 h) 231 fun _ _ _ _ _ _ _ _ _ _ _ m₀ m _ _ _ a E hm O =>
      ⟨m₀, m, a, E, le_rfl, fun v t v1 t1 => O v t v1 (by omega)⟩
  · intro h
    have O : LateOwnTwo := Late.step h 0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hK _ E _ ⟨_, _, a1, Ea, a2, O⟩ u g u1 =>
      (all_from_free (F.mono a1 le_rfl) hK Ea O).1 u g (a2.trans ((epochs_le E).trans u1))
    exact (lateTwo_tfae.out 1 6).1 O

/-- **What `NoClose` gives** (open), two colours: the open statements `LateOwnTwo`, `LateRightTwo` and `LateHeldTwo`. -/
theorem lateTwo_of_close (h : NoClose) : LateOwnTwo ∧ LateRightTwo ∧ LateHeldTwo :=
  have h := noWrongAfter_iff_close.2 h
  ⟨(lateTwo_tfae.out 6 1).1 h, (lateTwo_tfae.out 6 2).1 h, (lateTwo_tfae.out 6 3).1 h⟩

end late

end SevenNoWrongAfter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
