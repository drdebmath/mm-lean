module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRelapseIn

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: a target `Below` the home line, and one follower with any old target

Hub task 8081, after 8061 (`SevenLastHomeOutRelapseIn.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a part of items (2) and (3) of the task, for states in which the target of one leader is `Below` its home line, and a smaller residual.  Items (1) and (4) are not closed, and no case of item (2) is closed in full.

The words of `SevenLastHomeOutRelapseIn.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, *final view*, `Below`, `Apart`, `Free`, `Jammed`, `JammedOldKept`, `RelapseUp`, `RelapseIn` (*a relapse*), `RelapseInLift`, `RelapseInLeft`.
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.  The *row* of a follower under `X` is `rowOf X f`.

## Results

`RelapseInLeftKept X d` is a condition on one state.  The half of `l'` rests on `X` but maybe for the follower `d`, of which **any place and any old target** is allowed.  The follower `d` is of the half of `l'`, or `n ≥ 10`.  The leader `l` is not above `X`, place and target.  And (a) or (b) holds:
(a) some follower of the half of `l` is on or under its row, place and target, and the others of this half are free;
(b) all followers but `d` and one more, `i`, rest on `X`, where `i`, if it is of the half of `l` and does not rest on `X`, only goes down and is the nearest of its half but maybe for `d`; and either `RelapseInLeftHue d` holds, or `d` is of the half of `l'`, at `X`, with no target under `X`.
`RelapseInLeftHue d` is a condition on the colours only: whichever `i` is left out beside `d`, two other followers have different colours.  With followers of two colours or more it fails only if exactly one other follower has the colour of `d` and all the rest have one colour (`relapseInLeft_not_hue`).

1. **`relapseInLeft_below_ends`**: a `Jammed` state, `n ≥ 8`, with `RelapseInLeftKept` and the target of `l'` `Below` its home line, is over in time.  Two cases of it:
   * **`relapseInLeft_only_ends`**: `d` is the only follower off `X`.  It may go up or down, from `X` or from its row, and need not be the nearest of its half.
     It is of the half of `l'`, or `n ≥ 10`; and `RelapseInLeftHue d` holds, or `d` is of the half of `l'` and goes up from `X`.  The last is a case of `RelapseInLift`, here also for `n = 8`.
   * **`relapseInLeft_row_ends`**: two or more followers off `X`: `d` in the half of `l'`, and the half of `l` with one follower as in (a).
2. **The residual** `RelapseInLeftRest`, a condition on one state (`relapseInLeft_rest`): `RelapseInLeft`, and for neither leader does `RelapseInLeftKept` hold with its target `Below` its home line.  `RelapseInLeft` is a field, so it is contained in it; what it takes out are the states of 1, for either leader, and these are over in time.
   If `d` is of the half of `l'` and does not rest on `X`, the invariant `JammedOldKept` of 8022 fails for this order of the leaders (`relapseInLeft_not_kept`), so its theorem `jammedOld_below_ends` does not apply there.  It is not shown that the states taken out occur.
3. **`over_or_homeRelapseInLeft`** puts 2 into the reduction for case B with both leaders home.

## Why

* **The half of `l'` is never called**, for `l'` leaves the end `(b', X)` for a place under it or outside, and does not come inside without a good view.  A reading of a final phase is near `X + m` with an integer `m ≠ 0`, so it moves no follower that rests on `X` (`relapseInLeft_look`).  So two followers of this half, at least, rest on `X` for ever, whatever `d` does.
* **No good view but at the end** (`RelapseInLeftKept.level`).  A service has the level `X`, for a follower rests there, and then `l'` is exactly at `(b', X)`.  A final view does not fit a follower at `X` and one on or under its row; nor two followers at `X` with different colours, and there are two such ones in (b).
* **(a) or (b) lasts** (`RelapseInLeftKept.next`).  If `l` calls `j` while `i` is off `X`, then `i` is nearer than `j`, so it is on its row, and (a) holds from then on.  If `i` rests, `j` takes its part.  For this a third follower of the half of `l` must be at `X`, other than `d`: so `n ≥ 10` if `d` is of this half.
* **If `d` goes up from `X`** (`RelapseInLeftUp`), all others are not above `X`.  A service would have its level at `l'`, so not above `X`, but `d` is above it.  In a final view all followers are exactly on their rows (`relapseInLeft_final`), but `d` has a colour twin that is not above `X`.
* So `l'` has no good view for ever beside a follower at rest, and `blind_over` (`SevenLastHomeAlone.lean`) ends the run.
* **Why `RelapseInLeftHue`** (by hand, no theorem): if `d` and `i` are the only followers of their colour and all others have one colour and rest on `X`, both can be on their way down at one height `X - m`; with both leaders on their base columns this may be a final view of level more than `1` above `X`, and `l'` may go up again.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Apart* is `A : Apart` (no follower has the colour of a leader), *Hues* is `hu : Hues` (followers of two colours), *Now* is `ht : t ≤ T`.
*Not inside* is `o` (`l'` is not inside at `t`), *No home* is `hH` (no homecoming at `t`), *Leads* is `hp` (`p` is the leader of base `β` at `t`), *Under* is `hz` (the target of `l'` is `Below` its home line).  `hE` gives the number of epochs named in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRelapseInLeft`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeRelapseInLeft` for one of the two leaders; `allEpochs`, then `homeRelapseInLeftEpochs` |
| **`apart_relapseInLeft`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `RelapseInLeftRest` state from `s` to `T`, and a `RelapseIn` of a leader after it if it is a `RelapseUp` for this leader; `relapseInLeftRestEpochs` |
| **`relapseInLeft_rest`** | Open, Eight, Low, `h : RelapseInLeft` at `s`, `hE` from `s` | PROVED: `RelapseInLeftRest` at `s`; `jammedOldBlind` |
| **`relapseInLeft_below_ends`** | Open, Eight, Low, `h : Jammed` at `s`, `K : RelapseInLeftKept` at `s`, Under at `s`, `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| **`relapseInLeft_only_ends`** | Open, Eight, Low, `h : Jammed` at `s`, Under at `s`, `rest` (all followers but `d` rest on `X`), `side` (`d` is of the half of `l'`, or `n ≥ 10`), `C` (`RelapseInLeftHue d`, or `d` is of the half of `l'`, at `X`, with no target under `X`), `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| **`relapseInLeft_row_ends`** | Open, Eight, Low, `h : Jammed` at `s`, Under at `s`, `hd` (`d` is of the half of `l'`), `half` (the others of this half rest on `X`), `hg`, `low` (`g` is of the half of `l`, on or under its row, place and target), `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| `relapseInLeft_sunk_ends` | Open, Eight, Low, Apart, Hues, `S : RelapseInLeftSunk` at `s`, `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| `relapseInLeft_lead` | Duo, `h : Jammed`, Under, both at `t` | PROVED: the target of `l` is `(b, X)` |
| `relapseInLeft_not_kept` | `hd` (`d` is of the half of `l'`), `nd` (it does not rest on `X`) | PROVED: not `JammedOldKept` for this order of the leaders, for any `k` |
| `relapseInLeft_not_hue` | Duo, Apart, Hues, `h` (`RelapseInLeftHue d` fails) | PROVED: one other follower `i` has the colour of `d`, and all the rest have one other colour |
| `relapseInLeft_hue` | Duo, Apart, `hf`, `hg` (`f`, `g` are followers), `fg`, `fd`, `gd` (they and `d` have three different colours) | PROVED: `RelapseInLeftHue d` |
| `RelapseInLeftKept.next` | `S : RelapseInLeftKept` at `t`, Open, Now, Eight, Apart, Hues, Not inside, No home | PROVED: the same at `t + 1`, or `d` is of the half of `l'` and above `X`, place and target, the others of this half rest on `X`, and no other follower, nor `l`, is above `X` |
| `RelapseInLeftKept.level` | `S : RelapseInLeftKept` at `t`, Duo, Eight, Apart, Hues, Not inside, Leads, `hS` (`p` has a good view) | PROVED: `l'` is at `(b', X)`, and `p` sees a service of level `X` |
| `RelapseInLeftKept.no_final` | `S : RelapseInLeftKept` at `t`, Duo, Eight, Apart, Hues, Leads, `hF` (`p` sees a final phase) | PROVED: contradiction |
| `RelapseInLeftSunk.next` | `S : RelapseInLeftSunk` at `t`, Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1`, or `RelapseInLeftUp` |
| `RelapseInLeftSunk.blind` | `S : RelapseInLeftSunk` at `t`, Duo, Eight, Apart, Hues, `hl` (`l'` looks) | PROVED: `l'` has no good view |
| `RelapseInLeftUp.next` | `S : RelapseInLeftUp` at `t`, Open, Now, Eight, Apart | PROVED: the same at `t + 1` |
| `RelapseInLeftUp.blind` | `S : RelapseInLeftUp` at `t`, Duo, Eight, Apart, Leads | PROVED: no good view of `p` |
| `RelapseInLeftSunk.no_home`, `RelapseInLeftUp.no_home` | `S` (the state at `t`), Duo, Eight | PROVED: no homecoming |
| `relapseInLeft_look` | Open, Now, Eight, Apart, Not inside, `half` (the half of `l'` is at `X` but maybe for `d`), `lo` (`l` is not above `X`), No home, `hi`, `hl` (the follower `i` looks) | PROVED: the three cases of the docstring |
| `relapseInLeft_final` | Duo, Apart, `tm : Team` at `t`, `lo` (no leader is above `X`), `hg`, `pg` (the follower `g` is at `X`), Leads, `hF` | PROVED: the level is above `X + 1`, and all followers are exactly on their rows under it |
| `relapseInLeft_small` | `m0 : m ≠ 0`, `h` | PROVED: arithmetic |
| `RelapseInLeftRest.symm` | `h : RelapseInLeftRest` | PROVED: the same with the leaders exchanged |
| `RelapseInLeftHue`, `RelapseInLeftTwo`, `RelapseInLeftKept`, `RelapseInLeftUp`, `RelapseInLeftSunk`, `RelapseInLeftRest`, `HomeRelapseInLeft`, and the numbers `relapseInLeftRestEpochs`, `homeRelapseInLeftEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **What follows a `RelapseIn`**, item (1): neither over in time, nor a number that falls from relapse to relapse, nor an admitted run with relapses for ever.  Looked at by hand only, without a result.  So `JammedFlat` with a target at least `δ / α` above `X` stays open, and so does every `RelapseUp`.  If a follower does not rest on `X` at the relapse, nothing is said of `l`.
* **`Jammed` with a follower that has an old target**, item (2), and item (3) for `n = 8`.  Open are:
  * **both leaders at rest**: all of it but `RelapseInLift` for `n ≥ 10`; with `JammedOldKept` only a relapse is proved;
  * **a leader that goes straight up**, by any height, also with only one follower off `X`; with `JammedOldKept` only a relapse is proved, or over in time for a target less than `δ / α` or more than `3/4` above `X`;
  * **the target of `l'` `Below` its home line**, if neither `JammedOldKept` nor `RelapseInLeftKept` holds, nor `RelapseInLift` with `n ≥ 10`.  That is: two or more followers of the half of `l'` are off `X`;
    or `n = 8` and a follower of the half of `l` off `X` goes up, or down without being the nearest, with none of this half on or under its row, place and target, also if it is the only one off `X`;
    or no follower of the half of `l` is on or under its row, place and target, and `RelapseInLeftHue d` fails, and `d` does not go up from `X`;
    or none is so, and two or more followers off `X` do not fit `RelapseInLeftTwo` (two of the half of `l` besides `d`; or one that goes up, or is not the nearest).
* **Whether the states that `RelapseLeft` and `RelapseInLeft` take out occur**, item (4): not settled; nor whether those that `RelapseInLeftRest` takes out occur, nor whether `RelapseInLeftRest`, `RelapseIn` or `HomeRelapseInLeft` occurs.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeRelapseInLeft` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* `HomeRelapseInLeft`, like `HomeRelapseIn`, speaks of all states up to `T₁`, and its new part only of those with `Apart` and `Free`; only `RelapseInLeftRest` is a condition on one state.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutRelapseInLeft

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo Turn)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base colOf Fol)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutCalled (At AllAt)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutServed (allEpochs)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutStale (own_at sig_facts sig_eq half_or)
open SevenLastHomeOutSkewed (lead_ne foll_ne)
open SevenLastHomeOutHalf (Free view_exact rowOf_sub near_final rest_next lead_col apart_symm steepMoves)
open SevenLastHomeOutAjar
open SevenLastHomeOutJarred
open SevenLastHomeOutJammed
open SevenLastHomeOutJammedOld
open SevenLastHomeOutRelapse
open SevenLastHomeOutRelapseIn

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g i j k p : Fin w.1.n}
  {s t τ T T₁ N J : ℕ} {B X Y Z β γ y : ℝ} {a : Fin w.1.m}

/-! ## 1. Looks and views beside a half that rests on `X` but for one follower -/

/-- No height is within `1/4` of itself plus an integer `m ≠ 0`. -/
theorem relapseInLeft_small {m : ℤ} (m0 : m ≠ 0) (h : |X - (X + m)| ≤ 1 / 4) : False := by
  have h1 := relapseIn_int m0 h le_rfl
  linarith [(abs_le.1 h).2]

/-- **One look of a follower**, `l'` not inside, its half on `X` but for the follower `d`, and `l` not above `X`: it stays; or it has read a final phase, near a height `X + m`, `m ≠ 0` an integer, where its target is too, and the others are on their rows; or `l` calls it, down,
and then the others of its half are on one level or their rows under it, the nearer ones on their rows. -/
theorem relapseInLeft_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1) (half : ∀ f, InHalf r α c b' f → f ≠ d → (plc r α c t f).2 = X)
    (lo : (plc r α c t l).2 ≤ X) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
      (∃ m : ℤ, m ≠ 0 ∧ |(plc r α c t i).2 - (X + m)| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - (X + m)| ≤ 1 / 4 ∧ ∃ W, ∀ f, Fo r α c f → f ≠ i → (plc r α c t f).2 = rowOf w.1.col W f) ∨
      (InHalf r α c b i ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ ∃ Ξ, Ξ ≤ X + 1 / 3 ∧ (∀ g, InHalf r α c b g → g ≠ i → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g) ∧
        ∀ g, InHalf r α c b g → |colOf e g - b| < |colOf e i - b| → (plc r α c t g).2 = rowOf w.1.col Ξ g) := by
  have D := O.duo
  have hi' := D.inner t hi
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · left; rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z]
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · left; rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']
  have tm := SevenLastMono.team_in D z z'
  by_cases mv : tgt r α c (t + 1) i = plc r α c t i
  · left; rw [mv]
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, rest, h1, h2, h3⟩
  · exact absurd h mv
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, W, V, γ, σ, g0, g1, ez, hs, hs0⟩
    · exact absurd h mv
    by_cases ha : a = w.1.col l
    · subst ha
      right; left
      obtain ⟨j, hj, ji, jd⟩ := third_in D.symm n8 i d
      have e1 := view_exact D A V hj.1 ji
      rw [half j hj jd] at e1
      have ow := V.own.1
      have key : row W (rk (palette w.1.col) (w.1.col l)) = X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) := by
        rw [e1]; unfold rowOf row; push_cast; ring
      rw [key] at ow ez
      refine ⟨_, fun h => A.2 j hj.1 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (by omega)), ow, ?_, W, fun f hf fi => view_exact D A V hf fi⟩
      rw [ez]
      generalize X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) = y at ow
      obtain ⟨a1, a2⟩ := abs_le.1 ow
      obtain ⟨a3, a4⟩ := abs_le.1 hs
      refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg g0 (sub_nonneg.2 a4), mul_nonneg g0 (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a2)]
    · left
      have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have k1 : σ = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have k2 : (plc r α c t i).2 - row W (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      rw [ez, k1]; linear_combination -γ * k2
  · right; right
    obtain ⟨s1, -, s3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
    rw [← hs] at s1 s3
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    swap
    · linarith
    have hc := D.cells t
    have fol : ∀ {j}, Fo r α c j → Fol e j := fun hj => (SevenRowGroups.fol_iff D.n5 hc).2 (D.inner t hj)
    have at' : ∀ {j}, Fo r α c j → (plc r α c t j).1 = colOf e j := fun hj => SevenRowGroups.at_col D.n5 hc (fol hj)
    have mem : ∀ {j}, InHalf r α c β j → SevenPoor.In e β j := fun hj => ⟨fol hj.1, by rw [← at' hj.1]; exact own_at D hj⟩
    have hib : InHalf r α c β i := ⟨hi, by rwa [D.column t hi] at own⟩
    have C : SevenPoor.Called e w.1.col (plc r α c t) β i Ξ κ := ⟨hp.1, mem hib, k1, k2, ⟨p, hp, by rw [← at' hi]; exact hs⟩, fun g gi hg => by
      have hg' := (SevenRowGroups.fol_iff D.n5 hc).1 hg.1
      exact rest g hg'.foll (by rw [SevenRowGroups.at_col D.n5 hc hg.1]; exact hg.2) gi⟩
    exact ⟨hib, h3, Ξ, by linarith, fun g hg gi => rest g (D.inner t hg.1).foll (own_at D hg) gi, fun g hg lt => SevenLooseHalves.rows_of_call tm (by omega) D.even hc C hT mv (mem hg) lt⟩

/-- **In a final view beside a follower at `X`, the leaders not above `X`, all followers are exactly on their rows**, and the level is above `X + 1`. -/
theorem relapseInLeft_final (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (lo : (plc r α c t l).2 ≤ X ∧ (plc r α c t l').2 ≤ X) (hg : Fo r α c g) (pg : (plc r α c t g).2 = X)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : X + 1 < Z ∧ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f := by
  have hZ : X + 1 < Z := by
    have h1 := (abs_le.1 (near_final D hp hF hg)).2
    have h2 := rowOf_le w.1.col Z g
    linarith
  refine ⟨hZ, fun f hf => ?_⟩
  by_contra off
  obtain ⟨β', q, hq, qp, hq'⟩ : ∃ β' q, Leads (plc r α c t) β' q ∧ q ≠ p ∧ (plc r α c t q).2 ≤ X := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b', l', D.lead' t, (lead_ne D).symm, lo.2⟩
    · exact ⟨b, l, D.lead t, lead_ne D, lo.1⟩
  have no : ¬ ∃ s ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n s.1.1 ∧ s.2 = w.1.col q := by
    rintro ⟨s, hs, sf, sc⟩
    obtain ⟨j, rfl, hj⟩ := relapseIn_seen D tm hp hs sf
    exact A.2 j hj (sc.trans (lead_col D A hq))
  have fp : f ≠ p := fun h => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [(foll_ne D hf).1 h, (foll_ne D hf).2 h]
  rcases hF.2 β' hq.1 _ (SevenSeenInside.mem_seenBy qp) hq.2 with ⟨h, -⟩ | h | ⟨-, -, -, s, hs, sf, sc, -⟩ | ⟨h, -⟩
  · exact no h
  · have h : plc r α c t q = (β', Z) := h
    rw [h] at hq'
    have : Z ≤ X := hq'
    linarith
  · exact no ⟨s, hs, sf, sc⟩
  · exact off (h _ (SevenSeenInside.mem_seenBy fp) (D.inner t hf).foll)

/-! ## 2. The state -/

/-- **Not all followers but `d` and one more have one colour**: whichever robot `i` is left out beside `d`, two others have different colours.  A condition on the team only. -/
def RelapseInLeftHue (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (d : Fin w.1.n) : Prop :=
  ∀ i, ∃ f f', (Fo r α c f ∧ f ≠ d ∧ f ≠ i) ∧ (Fo r α c f' ∧ f' ≠ d ∧ f' ≠ i) ∧ w.1.col f ≠ w.1.col f'

/-- All followers but `d` and `i` rest on `X`; and `i`, if it is another one than `d`, of the half of `l`, and does not rest on `X`, is not above `X`, only goes down, and is the nearest one of its half but maybe for `d`. -/
def RelapseInLeftTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (X : ℝ) (d i : Fin w.1.n) (t : ℕ) : Prop :=
  (∀ f, Fo r α c f → f ≠ d → f ≠ i → At r α c X t f) ∧ (InHalf r α c b i → i ≠ d → ¬ At r α c X t i → (plc r α c t i).2 ≤ X ∧ (tgt r α c t i).2 ≤ (plc r α c t i).2 ∧
    ∀ f, InHalf r α c b f → f ≠ i → f ≠ d → |colOf e i - b| < |colOf e f - b|)

/-- **What lasts while `l'` does not signal, for any place and any old target of one follower `d`**: the half of `l'` rests on `X` but maybe for `d`; `d` is of this half, or `n ≥ 10`; `l` is not above `X`, place and target; and one of two things holds.
Either some follower of the half of `l` is on or under its row, place and target.  Or `RelapseInLeftTwo` holds for some `i`, and the followers are `RelapseInLeftHue`, or `d` is of the half of `l'`, at `X`, with no target under `X`. -/
structure RelapseInLeftKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  side : InHalf r α c b' d ∨ 10 ≤ w.1.n
  rest : (∃ g, InHalf r α c b g ∧ RelapseInRow r α c X t g) ∨
    ((∃ i, RelapseInLeftTwo r α c b e X d i t) ∧ (RelapseInLeftHue r α c d ∨ (InHalf r α c b' d ∧ (plc r α c t d).2 = X ∧ X ≤ (tgt r α c t d).2)))
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X

/-- **`d`, of the half of `l'`, has gone up from `X`**: all other followers are not above `X`, and those of the half of `l'` rest on `X`; the leaders are not above `X`, and `l'` is not inside; all this for places and targets. -/
structure RelapseInLeftUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : InHalf r α c b' d
  up : X < (plc r α c t d).2 ∧ X < (tgt r α c t d).2
  half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  le : ∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 ≤ X ∧ (tgt r α c t f).2 ≤ X
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X
  lead' : (0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ X) ∧ 0 ≤ offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ X

/-- **`l'` goes under the end of its home line**: `RelapseInLeftKept`; `l'` is not inside and not above `X`, and its target is so too, and not the end `(b', X)`. -/
structure RelapseInLeftSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  kept : RelapseInLeftKept r α c b b' e l X d t
  place : 0 ≤ offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ X
  aim : JammedOldUnder b' X (tgt r α c t l')

/-! ## 3. Good views -/

/-- No reading of a final phase. -/
theorem RelapseInLeftKept.no_final (S : RelapseInLeftKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  have same : ∀ {f f'}, Fo r α c f → Fo r α c f' → (plc r α c t f).2 = X → (plc r α c t f').2 = X → w.1.col f = w.1.col f' := fun hf hf' h h' =>
    SevenLastHomeOutLess.one_hue (Z := Z) (near_final D hp hF hf) (near_final D hp hF hf') (by rw [h, h', sub_self, abs_zero]; norm_num)
  rcases S.rest with ⟨g, hg, g1, -⟩ | ⟨⟨i, R, -⟩, C | ⟨-, C, -⟩⟩
  · obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
    have h1 := abs_le.1 (near_final D hp hF hf.1)
    have h2 := abs_le.1 (near_final D hp hF hg.1)
    rw [(S.half f hf fd).1] at h1
    have h3 := rowOf_sub (w := w) Z X g
    have h4 := rowOf_le w.1.col Z f
    linarith [h1.1, h1.2, h2.1, h2.2]
  · obtain ⟨f, f', ⟨hf, fd, fi⟩, ⟨hf', fd', fi'⟩, nc⟩ := C i
    exact nc (same hf hf' (R f hf fd fi).1 (R f' hf' fd' fi').1)
  · obtain ⟨f, f', ⟨hf, fi⟩, ⟨hf', fi'⟩, nc⟩ := two_but D A hu i
    have pl : ∀ f, Fo r α c f → f ≠ i → (plc r α c t f).2 = X := fun f hf fi => by
      by_cases fd : f = d
      · rw [fd]; exact C
      · exact (R f hf fd fi).1
    exact nc (same hf hf' (pl f hf fi) (pl f' hf' fi'))

/-- **A good view of a leader, `l'` not inside**: a service of level `X`, and `l'` is exactly at `(b', X)`. -/
theorem RelapseInLeftKept.level (S : RelapseInLeftKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    plc r α c t l' = (b', X) ∧ ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' o).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  swap
  · exact (S.no_final D n8 A hu hp hF).elim
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have pf := (S.half f hf fd).1
  have lY : Y - 1 / 3 ≤ (plc r α c t l).2 := by
    obtain ⟨g, hg, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
    have hg0 : Fo r α c g := D.inner 0 (inner_of tm hg)
    have h := sig_facts (H := Y) D (f := g) ⟨hg0, by rwa [D.column t hg0] at ho⟩
    rw [sig_eq D hg0] at ex
    rw [ex]
    show _ ≤ Y + s * (_ - Y)
    nlinarith [h.2.1, h.2.2.1]
  have XY : X = Y := by
    rcases (Sv.foll f (D.inner t hf.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β', q, hq, ho, hs, -⟩
    · exact pf.symm.trans h
    · have := rowOf_le w.1.col Y f
      linarith [S.lead.1]
    · exact (jammedOld_halves D (caller_in D home' hf.1 hq ho hs).1 hf).elim
  subst XY
  exact ⟨Prod.ext home' top, a, ha, hI⟩

theorem RelapseInLeftSunk.no_home (S : RelapseInLeftSunk r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf fd).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  have h3 := hH.2.1 b' l' (D.lead' t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.kept.lead.1]) (by linarith [h3.1.1, h3.2, S.place.2]) h

theorem RelapseInLeftSunk.blind (S : RelapseInLeftSunk r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hl : r.Looks t l') :
    ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  have h := S.aim
  rw [(D.look hl).1, (S.kept.level D n8 A hu S.place.1 (D.lead' t) hS).1] at h
  exact lt_irrefl _ (h.2.2 (offs_base D.b0'))

theorem RelapseInLeftUp.no_home (S : RelapseInLeftUp r α c b' l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  have h1 := hH.1 f (D.inner t hf.1)
  have h2 := hH.1 d (D.inner t S.foll.1)
  rw [(S.half f hf fd).1] at h1
  linarith [S.up.1]

/-- **Once `d` is above `X`, no leader has a good view**: a service would have its level at `l'`, which is not above `X`; and in a final view `d` and a follower of its colour would be at one height. -/
theorem RelapseInLeftUp.blind (S : RelapseInLeftUp r α c b' l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.lead'.1.1).trans (offs_base D.b0').symm)
  obtain ⟨a, -, -, Y, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have hY : Y ≤ X := top ▸ S.lead'.1.2
    have h1 := rowOf_le w.1.col Y d
    have h2 := S.up.1
    rcases (Sv.foll d (D.inner t S.foll.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩ <;> linarith
  · obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
    obtain ⟨-, F⟩ := relapseInLeft_final D A tm ⟨S.lead.1, S.lead'.1.2⟩ hf.1 (S.half f hf fd).1 hp hF
    obtain ⟨g, hg, gd, cg⟩ := twin D A S.foll.1
    have h1 := F d S.foll.1
    have h2 := F g hg
    have h3 : rowOf w.1.col Y g = rowOf w.1.col Y d := by unfold rowOf; rw [cg]
    linarith [(S.le g hg gd).1, S.up.1]

/-! ## 4. One event -/

/-- **One event for `RelapseInLeftKept`**, `l'` not inside and no homecoming; nothing is asked of the look of `l'`.  It lasts; or `d`, of the half of `l'`, has left `X` upwards, and all other followers are not above `X`. -/
theorem RelapseInLeftKept.next (S : RelapseInLeftKept r α c b b' e l X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) : RelapseInLeftKept r α c b b' e l X d (t + 1) ∨
      (InHalf r α c b' d ∧ (X < (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2) ∧ (∀ f, InHalf r α c b' f → f ≠ d → At r α c X (t + 1) f) ∧
        (∀ f, Fo r α c f → f ≠ d → (plc r α c (t + 1) f).2 ≤ X ∧ (tgt r α c (t + 1) f).2 ≤ X) ∧ (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X) := by
  have D := O.duo
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseInLeft_look (d := d) O ht n8 A o (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  have half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X (t + 1) f := fun f hf fd => rest_next D (S.half f hf fd) fun hl => by
    rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf fd).1] at h; exact (relapseInLeft_small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  have lead : (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        have tm := SevenLastMono.team_in D z z'
        obtain ⟨-, a, -, hI⟩ := S.level D n8 A hu o (D.lead t) hS
        obtain ⟨Sv, -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fun ⟨_, _, _, hF⟩ => S.no_final D n8 A hu (D.lead t) hF
        obtain ⟨f, hf, ho, -, s', -, -, s0, s1, -, ey, -⟩ := Sv.lead b l (D.lead t)
        have hf0 : Fo r α c f := D.inner 0 (inner_of tm hf)
        have h := (sig_facts (H := X) D (f := f) ⟨hf0, by rwa [D.column t hf0] at ho⟩).2.1
        rw [Function.update_self, sig_eq D hf0] at ey
        rw [ey]
        show X + s' * (_ - X) ≤ X
        nlinarith
      · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans u1
  rcases S.rest with ⟨g, hg, g1, g2⟩ | ⟨⟨i, R, M⟩, C⟩
  · refine .inl ⟨half, S.side, .inl ⟨g, hg, ?_⟩, lead⟩
    unfold RelapseInRow
    rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 g1 g2, g2⟩
    · rw [e1]
      refine ⟨g1, ?_⟩
      rcases look hg.1 hl with h | ⟨m, -, h, h', -⟩ | ⟨-, h, -⟩
      · rw [h]; exact g1
      · rw [relapseIn_row] at g1 ⊢
        generalize (rk (palette w.1.col) (w.1.col g) : ℤ) = q at g1 ⊢
        have h3 := (abs_le.1 h).1
        have h4 := (abs_le.1 h').2
        have h5 : ((q + m : ℤ) : ℝ) < 0 := by push_cast; linarith
        have h6 : q + m < 0 := by exact_mod_cast h5
        have h7 : ((q + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : q + m ≤ -1)
        push_cast at h7
        linarith
      · exact h.trans g1
  -- what becomes of `d`
  have C' : (RelapseInLeftHue r α c d ∨ (InHalf r α c b' d ∧ (plc r α c (t + 1) d).2 = X ∧ X ≤ (tgt r α c (t + 1) d).2)) ∨ (InHalf r α c b' d ∧ X < (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2) := by
    rcases C with C | ⟨hd, c1, c2⟩
    · exact .inl (.inl C)
    rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) d).2 = X + γ * ((tgt r α c t d).2 - X) := by rw [e1, ← c1]; rfl
      have h := mul_nonneg b0 (sub_nonneg.2 c2)
      rcases h.eq_or_lt with h | h
      · exact .inl (.inr ⟨hd, by rw [e3, ← h, add_zero], by rw [e2]; exact c2⟩)
      · refine .inr ⟨hd, by rw [e3]; linarith, ?_⟩
        rw [e2]
        by_contra k
        rw [le_antisymm (not_lt.1 k) c2, sub_self, mul_zero] at h
        exact lt_irrefl _ h
    · refine .inl (.inr ⟨hd, by rw [e1]; exact c1, ?_⟩)
      rcases look hd.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
      · rw [h]; exact c1.ge
      · rw [c1] at h; exact (relapseInLeft_small m0 h).elim
      · exact (jammedOld_halves D h hd).elim
  have join : ∀ i, RelapseInLeftTwo r α c b e X d i (t + 1) → RelapseInLeftKept r α c b b' e l X d (t + 1) ∨
      (InHalf r α c b' d ∧ (X < (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2) ∧ (∀ f, InHalf r α c b' f → f ≠ d → At r α c X (t + 1) f) ∧
        (∀ f, Fo r α c f → f ≠ d → (plc r α c (t + 1) f).2 ≤ X ∧ (tgt r α c (t + 1) f).2 ≤ X) ∧ (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X) := by
    intro i K
    rcases C' with h | ⟨h1, h2⟩
    · exact .inl ⟨half, S.side, .inr ⟨⟨i, K⟩, h⟩, lead⟩
    refine .inr ⟨h1, h2, half, fun f hf fd => ?_, lead⟩
    by_cases k : At r α c X (t + 1) f
    · exact ⟨k.1.le, k.2.le⟩
    by_cases fi : f = i
    · subst fi
      have hb : InHalf r α c b f := (half_or D hf).resolve_right fun h => k (half f h fd)
      obtain ⟨m1, m2, -⟩ := K.2 hb fd k
      exact ⟨m1, m2.trans m1⟩
    · exact absurd (K.1 f hf fd fi) k
  by_cases mv : ∃ j, Fo r α c j ∧ j ≠ d ∧ r.Looks t j ∧ (tgt r α c (t + 1) j).2 ≠ (plc r α c t j).2
  swap
  · push Not at mv
    refine join i ⟨fun f hf fd fi => rest_next D (R f hf fd fi) (mv f hf fd), fun hi id' ni => ?_⟩
    obtain ⟨m1, m2, m3⟩ := M hi id' fun h => ni (rest_next D h (mv i hi.1 id'))
    rcases D.one t i with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
      rw [e3, e2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 m2)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m2)], m3⟩
    · rw [e1, mv i hi.1 id' hl]
      exact ⟨m1, le_rfl, m3⟩
  obtain ⟨j, hj, jd, hl, mv⟩ := mv
  have e1 := (D.look hl).2.1
  have keep : ∀ k, k ≠ j → tgt r α c (t + 1) k = tgt r α c t k := fun k hk => by
    rcases D.one t k with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd (looks_same h'.1 hl) hk
  have same : ∀ {k y}, k ≠ j → At r α c y t k → At r α c y (t + 1) k := fun hk h => ⟨by rw [e1]; exact h.1, by rw [keep _ hk]; exact h.2⟩
  rcases look hj hl with h | ⟨m, m0, h, -, W, hW⟩ | ⟨hjb, h3, Ξ, hΞ, rows, near⟩
  · exact absurd h mv
  · exfalso
    by_cases ji : j = i
    · subst ji
      rcases C with C | ⟨-, C, -⟩
      · obtain ⟨f, f', ⟨hf, fd, fi⟩, ⟨hf', fd', fi'⟩, nc⟩ := C j
        exact nc (col_of_row ((hW f hf fi).symm.trans (((R f hf fd fi).1.trans (R f' hf' fd' fi').1.symm).trans (hW f' hf' fi'))))
      · obtain ⟨f, f', ⟨hf, fi⟩, ⟨hf', fi'⟩, nc⟩ := two_but D A hu j
        have pl : ∀ f, Fo r α c f → f ≠ j → (plc r α c t f).2 = X := fun f hf fi => by
          by_cases fd : f = d
          · rw [fd]; exact C
          · exact (R f hf fd fi).1
        exact nc (col_of_row ((hW f hf fi).symm.trans (((pl f hf fi).trans (pl f' hf' fi').symm).trans (hW f' hf' fi'))))
    · rw [(R j hj jd ji).1] at h; exact relapseInLeft_small m0 h
  have XΞ : X = Ξ := by
    obtain ⟨f, hf, fi, fj, fd⟩ : ∃ f, InHalf r α c b f ∧ f ≠ i ∧ f ≠ j ∧ f ≠ d := by
      rcases S.side with hd | n10
      · obtain ⟨f, hf, fi, fj⟩ := third_in D n8 i j
        exact ⟨f, hf, fi, fj, fun h => jammedOld_halves D hf (h ▸ hd)⟩
      · exact relapseIn_four D n10 (D.lead 0).1 i j d
    rcases rows f hf fj with h | h <;> rw [(R f hf.1 fd fi).1] at h
    · exact h
    · have := rowOf_le w.1.col Ξ f
      linarith
  subst XΞ
  by_cases dm : InHalf r α c b i ∧ i ≠ d ∧ ¬ At r α c X t i ∧ j ≠ i
  · obtain ⟨hi, id', ni, ji⟩ := dm
    obtain ⟨-, m2, m3⟩ := M hi id' ni
    have h := near i hi (m3 j hjb ji jd)
    refine .inl ⟨half, S.side, .inl ⟨i, hi, ?_⟩, lead⟩
    unfold RelapseInRow
    rw [e1, keep i (Ne.symm ji)]
    exact ⟨h.le, m2.trans h.le⟩
  have all : ∀ f, Fo r α c f → f ≠ d → f ≠ j → At r α c X t f := fun f hf fd fj => by
    by_cases fi : f = i
    · subst fi
      rcases half_or D hf with h | h
      · by_contra k
        exact dm ⟨h, fd, k, Ne.symm fj⟩
      · exact S.half f h fd
    · exact R f hf fd fi
  refine join j ⟨fun f hf fd fj => same fj (all f hf fd fj), fun _ _ _ => ⟨?_, by rw [e1]; exact h3, fun f hf fj fd => ?_⟩⟩
  · rw [e1]
    by_cases k : At r α c X t j
    · exact k.1.le
    by_cases ji : j = i
    · subst ji; exact (M hjb jd k).1
    · exact absurd (R j hj jd ji) k
  · refine lt_of_le_of_ne (not_lt.1 fun lt => ?_) fun h => fj (SevenRowGroups.dist_inj D.n5 D.even (D.lead t).1 h).symm
    have h1 := near f hf lt
    rw [(all f hf.1 fd fj).1] at h1
    linarith [rowOf_le w.1.col X f]

/-- **One event for `RelapseInLeftSunk`**: it lasts, or `RelapseInLeftUp` comes. -/
theorem RelapseInLeftSunk.next (S : RelapseInLeftSunk r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    RelapseInLeftSunk r α c b b' e l l' X d (t + 1) ∨ RelapseInLeftUp r α c b' l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  have key : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (plc r α c (t + 1) l').2 ≤ X) ∧ JammedOldUnder b' X (tgt r α c (t + 1) l') := by
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, relapseIn_le_mix b0 b1 S.place.2 S.aim.2.1⟩, S.aim⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 S.aim.1, mul_nonneg (sub_nonneg.2 b1) S.place.1]
    · rw [e1]
      have h := S.aim
      rw [e0] at h
      obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, S.blind D n8 A hu hl⟩
      have k0 : 0 ≤ min (2 / 5) (offs b' (plc r α c t l').1) := le_min (by norm_num) h.1
      refine ⟨S.place, k0.trans k1, k2.trans h.2.1, fun o => k2.trans_lt (h.2.2 ?_)⟩
      by_contra k
      have := lt_min (show (0 : ℝ) < 2 / 5 by norm_num) (lt_of_le_of_ne h.1 (Ne.symm k))
      linarith
  rcases S.kept.next O ht n8 A hu S.place.1 hH with K | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl ⟨K, key.1, key.2⟩
  · exact .inr ⟨h1, h2, h3, h4, h5, key.1, key.2.1, key.2.2.1⟩

/-- **One event for `RelapseInLeftUp`**: it lasts. -/
theorem RelapseInLeftUp.next (S : RelapseInLeftUp r α c b' l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') : RelapseInLeftUp r α c b' l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => relapseInLeft_look (d := d) O ht n8 A S.lead'.1.1 (fun f hf fd => (S.half f hf fd).1) S.lead.1 hH hi hl
  refine ⟨S.foll, ?_, fun f hf fd => rest_next D (S.half f hf fd) fun hl => ?_, fun f hf fd => ?_, ?_, ?_⟩
  · obtain ⟨u1, u2⟩ := S.up
    rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) d).2 = (plc r α c t d).2 + γ * ((tgt r α c t d).2 - (plc r α c t d).2) := by rw [e1]; rfl
      rw [e2, e3]
      refine ⟨?_, u2⟩
      rcases b0.eq_or_lt with rfl | b0'
      · linarith
      · nlinarith [mul_pos b0' (sub_pos.2 u2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1.le)]
    · rw [e1]
      refine ⟨u1, ?_⟩
      rcases look S.foll.1 hl with h | ⟨m, m0, h, h', -⟩ | ⟨h, -⟩
      · rw [h]; exact u1
      · have h1 := (abs_le.1 h).2
        have h2 : (-1 : ℝ) < m := by linarith
        have h3 : -1 < m := by exact_mod_cast h2
        have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        linarith [(abs_le.1 h').1]
      · exact (jammedOld_halves D h S.foll).elim
  · rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf fd).1] at h; exact (relapseInLeft_small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  · obtain ⟨u1, u2⟩ := S.le f hf fd
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      rcases look hf hl with h | ⟨m, m0, h, h', -⟩ | ⟨-, h, -⟩
      · rw [h]; exact u1
      · linarith [relapseIn_int m0 h u1, (abs_le.1 h').2]
      · exact h.trans u1
  · obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]; exact ⟨u1, (D.symm.bad_mono hl ⟨hH, S.blind D n8 A (D.lead t)⟩).2.trans u1⟩
  · obtain ⟨⟨u1, u2⟩, u3, u4⟩ := S.lead'
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, relapseIn_le_mix b0 b1 u2 u4⟩, u3, u4⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 u3, mul_nonneg (sub_nonneg.2 b1) u1]
    · rw [e1]
      obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, S.blind D n8 A (D.lead' t)⟩
      exact ⟨⟨u1, u2⟩, (le_min (by norm_num) u1).trans k1, k2.trans u2⟩

/-! ## 5. Over in time -/

/-- **`RelapseInLeftSunk`: over in time.**  `l'` has no good view for ever, beside a follower that rests on `X`. -/
theorem relapseInLeft_sunk_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseInLeftSunk r α c b b' e l l' X d s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → RelapseInLeftSunk r α c b b' e l l' X d τ ∨ RelapseInLeftUp r α c b' l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => .inl S
    | succ τ h1 ih =>
      intro h2
      rcases ih (by omega) with K | K
      · exact K.next O (by omega) n8 A hu
      · exact .inr (K.next O (by omega) n8 A)
  obtain ⟨f, hf, fd, -⟩ := third_in D.symm n8 d d
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).elim (fun k => k.no_home D n8) fun k => k.no_home D n8)
    (fun τ h1 h2 hl => (run τ h1 h2).elim (fun k => k.blind D n8 A hu hl) fun k => k.blind D n8 A (D.lead' τ))
    (fun τ h1 h2 => (run τ h1 h2).elim (fun k => k.kept.half f hf fd) fun k => k.half f hf fd) hE

/-- **A `Jammed` state with `RelapseInLeftKept` and the target of `l'` `Below` its home line: over in time.** -/
theorem relapseInLeft_below_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (K : RelapseInLeftKept r α c b b' e l X d s) (hz : Below b' X (tgt r α c s l'))
    (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have R := h.jarred.ajar.rejoin
  have on : offs b' (tgt r α c s l').1 = 0 → (tgt r α c s l').2 < X := fun o => by
    rcases hz.2 with k | ⟨k, -⟩
    · rw [o, min_eq_right (by norm_num)] at k; linarith
    · rw [o] at k; norm_num at k
  refine relapseInLeft_sunk_ends O n8 hB hN hJ R.apart R.hues ⟨K, by rw [R.ends.2]; exact ⟨(offs_base D.b0').ge, le_rfl⟩, hz.1, ?_, on⟩ hE
  rcases hz.1.eq_or_lt with o | o
  · exact (on o.symm).le
  · exact h.low' o

/-- With the target of one leader `Below` its home line, the other one rests in a `Jammed` state. -/
theorem relapseInLeft_lead (D : Duo r α c e b b' l l') (h : Jammed r α c b b' l l' X t) (hz : Below b' X (tgt r α c t l')) : tgt r α c t l = (b, X) := by
  refine h.rest.resolve_right fun k => ?_
  rw [k] at hz
  have o : offs b' (b', X).1 = 0 := offs_base D.b0'
  rcases hz.2 with k | ⟨k, -⟩
  · rw [o, min_eq_right (by norm_num)] at k
    have : X < X + 0 / 4 := k
    linarith
  · rw [o] at k; norm_num at k

/-- **The only follower off `X` is `d`, and the target of `l'` is `Below` its home line: over in time**, whether `d` goes up or down and from wherever it starts, for `n ≥ 8` with `d` in the half of `l'`, and for `n ≥ 10` in each half;
if `RelapseInLeftHue` holds, or `d` is of the half of `l'`, at `X`, with no target under `X`. -/
theorem relapseInLeft_only_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hz : Below b' X (tgt r α c s l')) (rest : ∀ f, Fo r α c f → f ≠ d → At r α c X s f)
    (side : InHalf r α c b' d ∨ 10 ≤ w.1.n) (C : RelapseInLeftHue r α c d ∨ (InHalf r α c b' d ∧ (plc r α c s d).2 = X ∧ X ≤ (tgt r α c s d).2))
    (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False :=
  relapseInLeft_below_ends O n8 hB hN hJ h ⟨fun f hf fd => rest f hf.1 fd, side, .inr ⟨⟨d, fun f hf fd _ => rest f hf fd, fun _ k => absurd rfl k⟩, C⟩,
    by rw [h.jarred.ajar.rejoin.ends.1, relapseInLeft_lead O.duo h hz]; exact ⟨le_rfl, le_rfl⟩⟩ hz hE

/-- **Two or more followers off `X`, and the target of `l'` `Below` its home line: over in time** for `n ≥ 8`, if the half of `l'` rests on `X` but for one follower `d` of it, and some follower of the half of `l` is on or under its row, place and target.
Nothing is asked of `d`, nor of the other followers of the half of `l`. -/
theorem relapseInLeft_row_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hz : Below b' X (tgt r α c s l')) (hd : InHalf r α c b' d) (half : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X s f)
    (hg : InHalf r α c b g) (low : RelapseInRow r α c X s g) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False :=
  relapseInLeft_below_ends O n8 hB hN hJ h ⟨half, .inl hd, .inl ⟨g, hg, low⟩, by rw [h.jarred.ajar.rejoin.ends.1, relapseInLeft_lead O.duo h hz]; exact ⟨le_rfl, le_rfl⟩⟩ hz hE

/-- With `d` in the half of `l'` and not at rest on `X`, the state is not one with the invariant of `SevenLastHomeOutJammedOld.lean`, for the same order of the leaders. -/
theorem relapseInLeft_not_kept (hd : InHalf r α c b' d) (nd : ¬ At r α c X t d) : ¬ JammedOldKept r α c b b' e l X k t := fun K => nd (K.half d hd)

/-- `RelapseInLeftHue` if each of two colours other than that of `d` is on a follower: each colour of a follower is on two of them. -/
theorem relapseInLeft_hue (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hf : Fo r α c f) (hg : Fo r α c g) (fg : w.1.col f ≠ w.1.col g) (fd : w.1.col f ≠ w.1.col d) (gd : w.1.col g ≠ w.1.col d) :
    RelapseInLeftHue r α c d := by
  have one : ∀ {f}, Fo r α c f → w.1.col f ≠ w.1.col d → ∀ i, ∃ f', (Fo r α c f' ∧ f' ≠ d ∧ f' ≠ i) ∧ w.1.col f' = w.1.col f := fun {f} hf fd i => by
    by_cases fi : f = i
    · obtain ⟨g, hg, gf, cg⟩ := twin D A hf
      exact ⟨g, ⟨hg, fun h => fd (by rw [← cg, h]), fi ▸ gf⟩, cg⟩
    · exact ⟨f, ⟨hf, fun h => fd (by rw [h]), fi⟩, rfl⟩
  intro i
  obtain ⟨f', h1, c1⟩ := one hf fd i
  obtain ⟨g', h2, c2⟩ := one hg gd i
  exact ⟨f', g', h1, h2, by rw [c1, c2]; exact fg⟩

/-- **When `RelapseInLeftHue` fails**: the followers have two colours, that of the follower `d` is on `d` and one other follower `i` only, and all the others have one colour. -/
theorem relapseInLeft_not_hue (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) (h : ¬ RelapseInLeftHue r α c d) :
    ∃ i, Fo r α c i ∧ i ≠ d ∧ w.1.col i = w.1.col d ∧ ∀ f, Fo r α c f → f ≠ d → f ≠ i → w.1.col f ≠ w.1.col d ∧ ∀ f', Fo r α c f' → f' ≠ d → f' ≠ i → w.1.col f = w.1.col f' := by
  unfold RelapseInLeftHue at h
  push Not at h
  obtain ⟨i, h⟩ := h
  have key : ∀ {f f'}, (Fo r α c f ∧ f ≠ d) → (Fo r α c f' ∧ f' ≠ d) → w.1.col f ≠ w.1.col f' → f = i → Fo r α c i ∧ i ≠ d ∧ w.1.col i = w.1.col d ∧ w.1.col f' ≠ w.1.col d ∧ f' ≠ i := by
    rintro f f' ⟨hf, fd⟩ ⟨hf', fd'⟩ nc rfl
    have n' : f' ≠ f := fun k => nc (by rw [k])
    obtain ⟨g, hg, gf, cg⟩ := twin D A hf
    have gd : g = d := by
      by_contra gd
      exact nc (cg.symm.trans (h g f' ⟨hg, gd, gf⟩ ⟨hf', fd', n'⟩))
    subst gd
    exact ⟨hf, fd, cg.symm, fun k => nc (cg.symm.trans k.symm), n'⟩
  obtain ⟨f, f', h1, h2, nc⟩ := two_but D A hu d
  obtain ⟨k1, k2, k3, q, hq, qd, qi, cq⟩ : Fo r α c i ∧ i ≠ d ∧ w.1.col i = w.1.col d ∧ ∃ q, Fo r α c q ∧ q ≠ d ∧ q ≠ i ∧ w.1.col q ≠ w.1.col d := by
    by_cases fi : f = i
    · obtain ⟨a1, a2, a3, a4, a5⟩ := key h1 h2 nc fi
      exact ⟨a1, a2, a3, f', h2.1, h2.2, a5, a4⟩
    by_cases fi' : f' = i
    · obtain ⟨a1, a2, a3, a4, a5⟩ := key h2 h1 (Ne.symm nc) fi'
      exact ⟨a1, a2, a3, f, h1.1, h1.2, a5, a4⟩
    exact absurd (h f f' ⟨h1.1, h1.2, fi⟩ ⟨h2.1, h2.2, fi'⟩) nc
  exact ⟨i, k1, k2, k3, fun f hf fd fi => ⟨fun k => cq ((h q f ⟨hq, qd, qi⟩ ⟨hf, fd, fi⟩).trans k), fun f' hf' fd' fi' => h f f' ⟨hf, fd, fi⟩ ⟨hf', fd', fi'⟩⟩⟩

/-! ## 6. What is left -/

/-- **What is left of `RelapseInLeft`**, a condition on one state: it is `RelapseInLeft`; and for neither leader does `RelapseInLeftKept` hold, for any `d`, with the target of this leader `Below` its home line. -/
structure RelapseInLeftRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : RelapseInLeft r α c b b' e l l' X t
  shut : ∀ d, RelapseInLeftKept r α c b b' e l X d t → ¬ Below b' X (tgt r α c t l')
  shut' : ∀ d, RelapseInLeftKept r α c b' b e l' X d t → ¬ Below b X (tgt r α c t l)

theorem RelapseInLeftRest.symm (h : RelapseInLeftRest r α c b b' e l l' X t) : RelapseInLeftRest r α c b' b e l' l X t := ⟨h.left.symm, h.shut', h.shut⟩

/-- **A `RelapseInLeft` state: over in time, or `RelapseInLeftRest`.** -/
theorem relapseInLeft_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseInLeft r α c b b' e l l' X s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : RelapseInLeftRest r α c b b' e l l' X s :=
  ⟨h, fun _ K hz => relapseInLeft_below_ends O n8 hB hN hJ h.left.left.left.jammed K hz hE, fun _ K hz => relapseInLeft_below_ends O.symm n8 hB.symm hN hJ h.left.left.left.jammed.symm K hz hE⟩

/-- **`HomeRelapseIn`, and**: the `RelapseInLeft` state that comes from every state up to `T₁` with the leaders `Apart` and neither inside is a `RelapseInLeftRest`; a `RelapseIn` comes after it if it is a `RelapseUp`. -/
structure HomeRelapseInLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeRelapseIn r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseInLeftRest r α c b b' e l l' X v ∧
    (RelapseUp r α c b b' e l l' X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b b' e l l' X u) ∧
    (RelapseUp r α c b' b e l' l X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b' b e l' l X u)

/-- The epochs of `apart_relapseInLeft`. -/
def relapseInLeftRestEpochs (J N S m q : ℕ) : ℕ := relapseInLeftEpochs J N S m q + jammedOldBlind J N

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `RelapseInLeftRest` state, with a `RelapseIn` after it if it is a `RelapseUp`. -/
theorem apart_relapseInLeft (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (relapseInLeftRestEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseInLeftRest r α c b b' e l l' X v ∧
    (RelapseUp r α c b b' e l l' X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b b' e l l' X u) ∧
    (RelapseUp r α c b' b e l' l X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b' b e l' l X u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h, U, U'⟩ := apart_relapseIn (O.mono hT) n8 hB hN hJ A F E₁
  exact ⟨X, v, h1, h2.trans hT, relapseInLeft_rest O n8 hB hN hJ h (epochs_earlier h2 E₂), fun k => (U k).elim fun u ⟨a1, a2, a3⟩ => ⟨u, a1, a2.trans hT, a3⟩,
    fun k => (U' k).elim fun u ⟨a1, a2, a3⟩ => ⟨u, a1, a2.trans hT, a3⟩⟩

/-- The epochs of `over_or_homeRelapseInLeft` after `T₁`, for `n` robots. -/
@[irreducible] def homeRelapseInLeftEpochs (n J N S m k q : ℕ) : ℕ := homeRelapseInEpochs n J N S m k q + relapseInLeftRestEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRelapseInLeft` for one of the leaders. -/
theorem over_or_homeRelapseInLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeRelapseInLeftEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRelapseInLeft r α c b b' e l l' t T₁ T ∨ HomeRelapseInLeft r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRelapseInLeftEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeRelapseIn D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_relapseInLeft O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_relapseInLeft O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end SevenLastHomeOutRelapseInLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
