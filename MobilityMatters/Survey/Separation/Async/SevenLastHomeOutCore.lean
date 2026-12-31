module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCrust

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Core`, old targets of followers

Hub task 8004, after 7981 (`SevenLastHomeOutCrust.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a follower above two others that are under their rows ends the start in time, wherever the leaders are.  This takes two kinds of old targets of followers out of `Core`: some targets above `H`, and some under the own row of the follower after it has landed there.
**Case (i) of `Core` is not closed**: the other old targets are left.  The new residual `Pith` is a condition on one state and its event, and is contained in `Core`.

The words of `SevenLastHomeOutCrust.lean` are used.  A *homecoming* (`HomeX`), a *good view* (`Snd`: a service or a final phase), a *final view* (`SeesFinal`).  *Over in time*: the run is over after the given number of epochs.  The *row* of a follower for the height `y` (`rowOf`) is `k + 1/2` under `y`, where `k` is the rank of its colour.
A follower `i` is **perched** (`Perched`) above the followers `j` and `g`: the target of `i` has the height `y`, and its place is not more than `3/4` under it; `j`, of the same half, is strictly under its own row for `y`; `g`, of any half, is not above its own row for `y`; `j` and `g` with place and target.

## Results

1. **`perched_ends`**: `n ≥ 5` even, any colours.  From a `Perched` state: over in time.  Nothing is asked of the two leaders (they may be inside, or enter, on old targets), nor of the other followers; no pair is needed.
2. **`perched_above`**: an old target *above* `H` of a follower that is `Near` `H`, beside two others that are not above their own rows under `H`, one of them in its half, is `Perched`.
   **`perched_below`**: beside a pair of its half, a third follower with place and target strictly *under* its own row under `H` gives `Perched`.
3. **`core_pith`**: from any `Core`, over in time, or a **`Pith`** at the same time: `Core`, and nobody is `Perched`.  `Pith.above` and `Pith.landed` say what this means in the two cases of 2.  `over_or_homePith` puts it into case B with both leaders home.

## Why

* **No final phase** can be read: `i` gives a level at least `1/2` above `y`, while `j`, and `g` too, give a level at most `1/4` above `y`.  A follower that looks does not count itself, but two of the three are left, one of them on each side, or it is `i` itself, for which the first estimate holds with any colour.
* **No signal calls `i`**: it would be for a level on `y` or higher, on which `j`, of the same half, has to be at the level or on its row; it is under both.  So `i` stays when it looks, and rests at `y` after at most one epoch.
* **`j` and `g` only go down**: they can be called, rightly or wrongly, but a signal is obeyed downwards only.  So `Perched` lasts (`Perched.next`).
* **No good view of a leader** when `i` rests at `y`: a service would have a level on `y` or higher, and `j` is under its row for this level.  **No homecoming**, as `i` and `j` have different heights.
* So both leaders are blind for ever beside a follower at rest, and `SevenLastHomeAlone.blind_over` ends the run.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds
for `N`, `J`).  *Perched* is `S : Perched r α c β y t i j g`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePith`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `HomePith` for one of the two leaders; the epochs of `over_or_homeCore`, `+ goneEpochs` |
| `HomePith.homeCore`; `OutPith.outCore`; `PithLeft.left`; **`Pith.core`** (a field) | `h`, the smaller residual | PROVED: the residual of 7981, at the same times |
| `outPith_of`; `pithLeft_of` | Open, Low, `h : OutCore` up to `σ`; `h : CoreLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutPith`; `PithLeft`; `goneEpochs` |
| **`core_pith`** | `h : Core`, Open, Low, `hE` | PROVED: `Pith` at the same time; `goneEpochs` |
| **`perched_ends`** | Open, Low, Perched at `s`, `hE` | PROVED: contradiction; `goneEpochs` |
| **`Perched.next`**; `Perched.look` | Perched, Open, `ht`; and also `hq` (`q` is one of the three), `hl` (it looks) | PROVED: `Perched` at `t + 1`; the new target of `q` is not above its place, and `i` stays, one event |
| **`Perched.blind`** | Perched, Duo, `hy` (the place of `i` has the height `y`), `hp : Leads` | PROVED: the leader `p` has no good view, one state |
| `Perched.no_final`; `Perched.no_home` | Perched, Duo, and `hp : Leads`; Perched, Duo | PROVED: no final view of `p`; no homecoming, one state |
| **`perched_above`** | `F : Near` for `i`, `hi`, `hj`, `hg` (followers), `jg : j ≠ g`, `hb : Base`, `oi`, `oj` (`i` and `j` are of the half of `β`), `up` (the target of `i` is above `H`), `h1`, `h2` (`j` and `g` are not above their rows under `H`, place and target) | PROVED: `Perched` for the height of the target of `i`, one state |
| **`perched_below`** | Duo, `P : Pair` with `f`, `g`, `hj`, `oj` (`j` is a follower of the half of `b`), `jg : j ≠ g`, `h` (`j` is strictly under its row under `H`, place and target) | PROVED: `Perched` for `H`, one state |
| `Pith.above` | `h : Pith`, `F`, `hi`, `up`, `hb`, `oi`, `hj`, `oj`, `h1`, `hg`, `jg` as in `perched_above` | PROVED: `g` is above its row under `H`, with its place or its target, one state |
| `Pith.landed` | `h : Pith`, Duo, `P : Pair`, `hj`, `oj`, `jg` as in `perched_below`, `at_` (the target of `j` is its place) | PROVED: `j` is not under its row under `H`, one state |
| `high_read`; `low_read` | `hk : 1 ≤ k`, `h` (not more than `3/4` under `y`), `h1` (within `1/4` of the row of rank `k` for `X`); `h` (not above the row for `y`), `h1` (within `1/4` of the row for `X`) | PROVED: `y + 1/2 ≤ X`; `X ≤ y + 1/4`, arithmetic |
| `Perched`, `Pith`, `PithLeft`, `OutPith`, `HomePith` | | DEFINED |

**Computation, not proof.**  Before this file case (i) was run by a program: a simulator with floating-point numbers, `n = 8` and `10`, 2 to 4 colours, random schedules with slow followers, about 12 minutes of processor time.  The start had both leaders at their ends, one follower of the half of `l` on its row under `H`, and others of this half with old targets under `H`.
In the last batch (27122 runs) case (i) with an old target was seen only in the first epoch and on one level; 586 runs were cut after 1500 events, and the others settled or ended.  No run that is never over was found.  This does not exclude one: the schedules were random, the leaders were not restricted to `Apart`, targets above `H` were not tried, and some moves that the program marked as wrong were not analysed.
No theorem here uses the program.

**Not covered here.**

* **`Pith`**, its cases.  Neither a run with it is given, nor a proof that there is none:
  * **(i) with another old target of a follower**, any colours, `Apart` or not: that case (i) comes again and again is **not excluded**, and there is no number that falls, so **item (1) of the task is not closed**.  Left are: a target between the own row and `H`; a target under the own row before the follower has landed (then `l` may rightly call the follower on `H`, and the level is lost), or after it, if there is no follower at rest on `H` in its half or
    no other one on its row or under it; a target above `H`, if fewer than two other followers are on their rows or under them, or none of them is in the same half;
  * (i) with `l` not inside and its target not `(b, H)`, if its half has no pair: left as in 7981 (three that hold `H`, with the target of `l` above the home line, or `Below` it with leaders that are `Apart` and `l` not `Shut`; and a half that does not hold `H`), but for `Perched` states (item (3) of the task);
  * (i) with `l` inside, with its place or its target, and `l` that `Enters` (item (4) of the task): only `Perched` states are taken out;
  * (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; and (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 7981.
* **Strictness**: `Pith` is contained in `Core`, and what is taken out is over in time; that a `Core` that is not a `Pith` occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 7981 as they are; later results on them are not joined here.
* Whether `OutPith` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomePith` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
* **`n = 6`**, odd teams, case A2.1.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutCore

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift)
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q : Fin w.1.n}
  {s t u v σ T N J τ : ℕ} {H B X y β : ℝ}

/-! ## 1. A follower above two others that are under their rows -/

/-- **The follower `i` is perched above `j` and `g`**, places and targets: the target of `i` has the height `y`, and its place is not more than `3/4` under it; `j` is of the same half (that of the base `β`) and strictly under its own row for `y`; `g`, of any half, is not above its own row for `y`. -/
structure Perched (r : SepERun (axesAt δ) program w.1 w.junk) (α c β y : ℝ) (t : ℕ) (i j g : Fin w.1.n) : Prop where
  foll : Fo r α c i ∧ Fo r α c j ∧ Fo r α c g
  ne : i ≠ j ∧ i ≠ g ∧ j ≠ g
  base : Base w.1.n β
  own : Own β (plc r α c 0 i).1 ∧ Own β (plc r α c 0 j).1
  top : y - 3 / 4 ≤ (plc r α c t i).2 ∧ (tgt r α c t i).2 = y
  low : (plc r α c t j).2 < rowOf w.1.col y j ∧ (tgt r α c t j).2 < rowOf w.1.col y j
  weak : (plc r α c t g).2 ≤ rowOf w.1.col y g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col y g

/-- Who is within `1/4` of its row for `X` and not more than `3/4` under `y` gives an `X` high above `y`. -/
theorem high_read {k : ℕ} (hk : 1 ≤ k) {z : ℝ} (h : y - 3 / 4 ≤ z) (h1 : |z - row X k| ≤ 1 / 4) : y + 1 / 2 ≤ X := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold row at h1
  linarith [(abs_le.1 h1).2]

/-- Who is within `1/4` of its row for `X` and not above its row for `y` gives an `X` at most `1/4` above `y`. -/
theorem low_read {z : ℝ} (h : z ≤ rowOf w.1.col y j) (h1 : |z - rowOf w.1.col X j| ≤ 1 / 4) : X ≤ y + 1 / 4 := by
  linarith [(abs_le.1 h1).1, rowOf_sub (w := w) X y j]

theorem Perched.no_home (S : Perched r α c β y t i j g) (D : Duo r α c e b b' l l') : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  have h1 := hX.1 i (D.inner t S.foll.1)
  have h2 := hX.1 j (D.inner t S.foll.2.1)
  linarith [S.top.1, S.low.1, rowOf_le w.1.col y j]

/-- **No leader reads a final phase.** -/
theorem Perched.no_final (S : Perched r α c β y t i j g) (D : Duo r α c e b b' l l') {β' : ℝ} (hp : Leads (plc r α c t) β' p) : ¬ SeesFinal r α c t p := by
  rintro ⟨a, -, X, hF⟩
  have h1 : y + 1 / 2 ≤ X := high_read (rk_pos (mem_palette _ i)) S.top.1 (near_final D hp hF S.foll.1)
  have h2 := low_read S.low.1.le (near_final D hp hF S.foll.2.1)
  linarith

/-- **A look of one of the three**: `i` stays, and the two others do not go up. -/
theorem Perched.look (S : Perched r α c β y t i j g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hq : q = i ∨ q = j ∨ q = g) (hl : r.Looks t q) :
    (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∧ (q = i → tgt r α c (t + 1) q = plc r α c t q) := by
  have D := O.duo
  obtain ⟨e0, -, hT⟩ := D.look hl
  obtain ⟨ij, ig, jg⟩ := S.ne
  have fq : Fo r α c q := by rcases hq with rfl | rfl | rfl; exacts [S.foll.1, S.foll.2.1, S.foll.2.2]
  have hq' := D.inner t fq
  have still : tgt r α c (t + 1) q = plc r α c t q → (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2 ∧ (q = i → tgt r α c (t + 1) q = plc r α c t q) :=
    fun h => ⟨by rw [h], fun _ => h⟩
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact still (SevenLastInsideOld.out_still O ht hq' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact still (SevenLastInsideOld.out_still O ht hq' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home D) hq'.foll hT with h | home | ⟨β', p, hp, hoβ, Ξ, k, -, -, -, oth, h1, -, h3⟩
  · exact still h
  · -- a final phase is read: one of the others gives a high level, and one a low level
    rcases crust_read tm hq'.foll hT home with h | ⟨a, ha, X, h1, h2⟩
    · exact still h
    exfalso
    have hi : q ≠ i → y + 1 / 2 ≤ X := fun h => high_read (rk_pos (mem_palette _ i)) S.top.1 (h2 i h.symm (D.inner t S.foll.1).foll).1
    have hj : q ≠ j → X ≤ y + 1 / 4 := fun h => low_read S.low.1.le (h2 j h.symm (D.inner t S.foll.2.1).foll).1
    have hg : q ≠ g → X ≤ y + 1 / 4 := fun h => low_read S.weak.1 (h2 g h.symm (D.inner t S.foll.2.2).foll).1
    rcases hq with rfl | rfl | rfl
    · linarith [high_read (rk_pos ha) S.top.1 h1, hj ij]
    · linarith [hi ij.symm, hg jg]
    · linarith [hi ig.symm, hj jg.symm]
  · -- a signal is read: it does not call `i`, as `j` does not fit
    refine ⟨h3, fun hqi => ?_⟩
    exfalso
    subst hqi
    have hj := D.inner t S.foll.2.1
    have oq : Own β (plc r α c t q).1 := by rw [D.column t S.foll.1]; exact S.own.1
    have hβ : β' = β := own_unique hp.1 S.base (tm.onCol hq'.foll) hoβ oq
    subst hβ
    have h4 : (plc r α c t q).2 = y := by rw [← e0]; exact S.top.2
    rw [h4] at h1
    have h5 := rowOf_sub (w := w) Ξ y j
    have h6 := rowOf_le w.1.col y j
    rcases oth j hj.foll (by rw [D.column t S.foll.2.1]; exact S.own.2) ij.symm with h | h <;> linarith [S.low.1]

/-- **One event: `Perched` lasts**, wherever the leaders are. -/
theorem Perched.next (S : Perched r α c β y t i j g) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : Perched r α c β y (t + 1) i j g := by
  have D := O.duo
  have down : ∀ {q : Fin w.1.n} {Y : ℝ}, q = i ∨ q = j ∨ q = g → (plc r α c t q).2 ≤ Y ∧ (tgt r α c t q).2 ≤ Y → (plc r α c (t + 1) q).2 ≤ Y ∧ (tgt r α c (t + 1) q).2 ≤ Y := by
    rintro q Y hq ⟨h1, h2⟩
    rcases D.one t q with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) ≤ Y
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1]; exact ⟨h1, (S.look O ht hq hl).1.trans h1⟩
  refine ⟨S.foll, S.ne, S.base, S.own, ?_, ?_, down (.inr (.inr rfl)) S.weak⟩
  · obtain ⟨h1, h2⟩ := S.top
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show _ ≤ (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2)
      rw [h2]
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1, (S.look O ht (.inl rfl) hl).2 rfl, ← e0]; exact ⟨by rw [h2]; linarith, h2⟩
  · have h := down (q := j) (.inr (.inl rfl)) ⟨le_max_left _ _, le_max_right _ _⟩
    exact ⟨h.1.trans_lt (max_lt S.low.1 S.low.2), h.2.trans_lt (max_lt S.low.1 S.low.2)⟩

/-- **When `i` has come to its target, no leader has a good view.** -/
theorem Perched.blind (S : Perched r α c β y t i j g) (D : Duo r α c e b b' l l') (hy : (plc r α c t i).2 = y) {β' : ℝ} (hp : Leads (plc r α c t) β' p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  swap
  · exact S.no_final D hp ⟨a, ha, X, hF⟩
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have hX : y ≤ X := by
    rw [← hy]
    rcases (Sv.foll i (D.inner t S.foll.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · exact h.le
    · rw [h]; linarith [rowOf_le w.1.col X i]
    · exact h
  have h1 := rowOf_sub (w := w) X y j
  have h2 := rowOf_le w.1.col y j
  have h3 := S.low.1
  rcases (Sv.foll j (D.inner t S.foll.2.1).foll).2 with ⟨-, h | h⟩ | ⟨h, h', -⟩ <;> linarith

/-- **A follower above two others that are under their rows ends the start**, wherever the leaders are: over in time. -/
theorem perched_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Perched r α c β y s i j g) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨x, E, hE⟩ := epochs_add 1 hE
  have xT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ T → Perched r α c β y τ i j g := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ _ ih => exact fun a => (ih (by omega)).next O (by omega)
  obtain ⟨x', E, hx⟩ := E
  have hx : x' ≤ x := hx
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E i
  have land : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ i).2 = y ∧ (tgt r α c τ i).2 = y := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun a => ⟨by rw [← (D.look v3).1]; exact (all v v1 a).top.2, (all v v1 a).top.2⟩
    | succ τ hτ ih =>
      intro a
      have h := ih (by omega)
      exact SevenLastHomeOutHalf.rest_next D h fun hl => by rw [((all τ (by omega) (by omega)).look O (by omega) (.inl rfl) hl).2 rfl]
  exact SevenLastHomeAlone.blind_over (g := i) (y := y) O hB hN hJ S.foll.1 (fun τ h1 h2 => (all τ (by omega) h2).no_home D)
    (fun τ h1 h2 _ => (all τ (by omega) h2).blind D (land τ h1 h2).1 (D.lead' τ)) land (epochs_earlier (by omega) hE)

/-! ## 2. The two cases in which an old target of a follower gives `Perched` -/

/-- **An old target above `H`** of a follower that is `Near` `H`, beside two followers that are not above their own rows under `H`, one of them in the same half. -/
theorem perched_above (F : SevenLastHomeOutLess.Near r α c H t i) (hi : Fo r α c i) (hj : Fo r α c j) (hg : Fo r α c g) (jg : j ≠ g) (hb : Base w.1.n β) (oi : Own β (plc r α c 0 i).1) (oj : Own β (plc r α c 0 j).1)
    (up : H < (tgt r α c t i).2) (h1 : (plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 ≤ rowOf w.1.col H j)
    (h2 : (plc r α c t g).2 ≤ rowOf w.1.col H g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col H g) : Perched r α c β (tgt r α c t i).2 t i j g := by
  obtain ⟨⟨n1, n2⟩, -⟩ := F
  have k1 := rowOf_sub (w := w) (tgt r α c t i).2 H j
  have k2 := rowOf_sub (w := w) (tgt r α c t i).2 H g
  have k3 := rowOf_le w.1.col H j
  have k4 := rowOf_le w.1.col H g
  have a1 := (abs_le.1 n1).1
  have a2 := (abs_le.1 n2).2
  refine ⟨⟨hi, hj, hg⟩, ⟨?_, ?_, jg⟩, hb, ⟨oi, oj⟩, ⟨by linarith, rfl⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩, by linarith [h2.1], by linarith [h2.2]⟩
  · rintro rfl; linarith [h1.2]
  · rintro rfl; linarith [h2.2]

/-- **An old target under the own row, after landing**: beside a pair of its half, a third follower whose place and target are strictly under its own row under `H`. -/
theorem perched_below (D : Duo r α c e b b' l l') (P : Pair r α c b H t f g) (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) (jg : j ≠ g)
    (h : (plc r α c t j).2 < rowOf w.1.col H j ∧ (tgt r α c t j).2 < rowOf w.1.col H j) : Perched r α c b H t f j g := by
  refine ⟨⟨P.foll.1, hj, P.foll.2⟩, ⟨?_, P.ne, jg⟩, (D.lead t).1, ⟨P.own.1, oj⟩, ⟨by rw [P.rest.1.1]; linarith, P.rest.1.2⟩, h, P.rest.2.1.le, P.rest.2.2.le⟩
  rintro rfl
  have := h.1
  rw [P.rest.1.1] at this
  linarith [rowOf_le w.1.col H f]

/-! ## 3. The residual -/

/-- **The residual, a condition on one state and its event**: `Core`, and no follower is `Perched` above two others. -/
structure Pith (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  core : Core r α c b b' l l' H t
  free : ∀ β y i j g, ¬ Perched r α c β y t i j g

/-- **From `Core`**: over in time, or `Pith` at the same time. -/
theorem core_pith (h : Core r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (goneEpochs J N) t T) : Pith r α c b b' l l' H t :=
  ⟨h, fun _ _ _ _ _ S => perched_ends O hB hN hJ S hE⟩

/-- **In a `Pith`, a follower with an old target above `H` has at most one other follower that is not above its own row under `H`**, if one such follower is in its half. -/
theorem Pith.above (h : Pith r α c b b' l l' H t) (F : SevenLastHomeOutLess.Near r α c H t i) (hi : Fo r α c i) (up : H < (tgt r α c t i).2) (hb : Base w.1.n β) (oi : Own β (plc r α c 0 i).1)
    (hj : Fo r α c j) (oj : Own β (plc r α c 0 j).1) (h1 : (plc r α c t j).2 ≤ rowOf w.1.col H j ∧ (tgt r α c t j).2 ≤ rowOf w.1.col H j)
    (hg : Fo r α c g) (jg : j ≠ g) : rowOf w.1.col H g < (plc r α c t g).2 ∨ rowOf w.1.col H g < (tgt r α c t g).2 := by
  by_contra k
  push Not at k
  exact h.free _ _ _ _ _ (perched_above F hi hj hg jg hb oi oj up h1 k)

/-- **In a `Pith` with a pair, no third follower of its half has landed under its own row.** -/
theorem Pith.landed (h : Pith r α c b b' l l' H t) (D : Duo r α c e b b' l l') (P : Pair r α c b H t f g) (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) (jg : j ≠ g) (at_ : tgt r α c t j = plc r α c t j) :
    rowOf w.1.col H j ≤ (plc r α c t j).2 := by
  by_contra k
  have k := not_le.1 k
  exact h.free _ _ _ _ _ (perched_below D P hj oj jg ⟨k, by rw [at_]; exact k⟩)

/-! ## 4. Case B with both leaders home -/

/-- `CoreLeft` with `Pith` in place of `Core`. -/
def PithLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Pith r α c b b' l l' H τ)

theorem PithLeft.left (h : PithLeft r α c b b' l l' H s T) : CoreLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Pith.core⟩

theorem pithLeft_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : CoreLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (goneEpochs J N) σ T) : PithLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (core_pith h3 O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutCore` with `Pith` in place of `Core`.** -/
structure OutPith (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ PithLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutPith` is contained in `OutCore`.** -/
theorem OutPith.outCore (h : OutPith r α c b b' l l' X t T) : OutCore r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outPith_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutCore r α c b b' l l' X t σ) (hE : r.EpochsBetween (goneEpochs J N) σ T) : OutPith r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, pithLeft_of O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutPith`, or `InLess` as it is. -/
def HomePith (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutPith r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomePith` is contained in `HomeCore`.** -/
theorem HomePith.homeCore (h : HomePith r α c b b' l l' t T) : HomeCore r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutPith.outCore id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomePith` for one of the leaders. -/
theorem over_or_homePith (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomePith r α c b b' l l' t T ∨ HomePith r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases over_or_homeCore D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outPith_of O hB hN hJ h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outPith_of O.symm hB.symm hN hJ h hE₂) id⟩)

end SevenLastHomeOutCore

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
