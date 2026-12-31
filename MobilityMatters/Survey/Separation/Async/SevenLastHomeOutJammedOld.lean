module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutJammed

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: `JammedLeft`, followers with old targets, and `JammedFlat`

Hub task 8022, after 7998 (`SevenLastHomeOutJammed.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that
the paper is right or wrong, and no survey row is booked.  **Partial result**: a smaller residual, a condition on one state (`JammedOldLeft`), and what `JammedFlat` comes to.  None of the three items of the task is closed.

The words of `SevenLastHomeOutJammed.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, `Below`, `Apart`, `Free`, `Jammed`, `JammedFlat`.  *Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place.  The *row* of a follower under `X` is `rowOf X f`; it is at least `3/2` under `X`.

## Results

`JammedOldKept X d` is a condition on one state.  All followers of the half of `l'` rest on `X`; `l` is not above `X`, place and target; and one of two things holds.  Either some follower of the half of `l` is on or under its row, place and target, and the others of this half are free, with any old targets.  Or all followers but `d` rest on `X`; and `d`, if it is in the half of `l` and does not rest on `X`, is not above `X`, has no target above its place, and is the nearest one of its half to the base column.

1. **`jammedOld_below_ends`** (part of item (2)): a `Jammed` state with `JammedOldKept` and the target of `l'` `Below` its home line is over in time.
2. **`jammedOld_short_ends`** (part of items (2) and (3)): `JammedOldKept`, `l'` on its base column, its target there, above `X` by less than the least step `δ / α` (and by at most `3/4`): over in time.
3. **`jammedOld_relapse`** (items (1) to (3), a part of each): `JammedOldKept`, `l'` on its base column, its target there, from `X` up to `X + 3/4` (`JammedOldFall`).  Then the run is over in time, or there comes a `JammedOldRelapse`: `l'` looks exactly at the end `(b', X)`, it has a good view, a service view of level `X`, and `JammedOldKept` still holds.  `JammedFlat` is such a state (`jammedOld_flat`).
4. **The residual** (`over_or_homeJammedOld`, for case B with both leaders home): `HomeJammedOld` is `HomeJammedLeft` of 7998 (a field), and from each state up to `T₁` with leaders that are `Apart`, neither inside, there comes a `JammedOldLeft` state up to `T`; if this one is a `JammedOldFall` for one of the leaders, then a `JammedOldRelapse` of this leader comes after it.

`JammedOldLeft` has `JammedLeft` as a field, so it is contained in it.  What it takes out are the states of 1 and 2, for either leader, and these are over in time (`jammedOld_left`).  It is not shown that the states taken out occur.

## Why

* **The invariant lasts** while `l'` is not inside and there is no homecoming (`JammedOldKept.next`).  A follower that looks (`jammedOld_look`) keeps its height, or it reads a final phase near `X + m` with an integer `m ≠ 0`, or `l` calls it.  A reading cannot move a follower on `X`, and it takes no follower that is on or under its row above this row.  If `l` calls, the called follower goes down, and the nearer ones are on their rows; so the called one is the new `d`,
  or the old `d` is on its row.
* **No good view off the end** (`JammedOldKept.level`).  No leader reads a final phase, for a follower on `X` and one on or under its row, or two followers on `X` with different colours, do not fit.  A service has the level `X`, and then `l'` is exactly at `(b', X)`.
* **`l'` once under the end, or outside with a follower under `X`**, has no good view for ever, and there is no homecoming (`JammedOldSunk`, `JammedOldOut`).  Some follower rests on `X` all the time, so `blind_over` ends the run.
* **The way down.**  `l'` looks at its old target `(b', y)`, `X ≤ y ≤ X + 3/4`.  A good view is a relapse.  Without one it goes out level if some follower is more than `3/4` lower (`break_level`), and else straight down, by a step `δ / α` at least (`jammedOld_drop`).  If it comes under `X` it is `Sunk`.  So after at most `jammedOldMoves + 1` looks, where `jammedOldMoves` is at least `(3/4) / (δ / α)`, the run is over in time, or a relapse has come.
* **Why a relapse stays open**: `l'` has a good view there, so it may begin a new signal or go to its next rest, and nothing here goes down from one relapse to the next.  This is a remark, not a theorem.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Apart* is `A : Apart` (no follower has the colour of a leader), *Hues* is `hu : Hues` (followers of two colours), *Now* is `ht : t ≤ T`.
*Not inside* is `o` (`l'` is not inside at `t`), *No home* is `hH` (no homecoming at `t`).  `hE` gives the number of epochs named in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeJammedOld`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeJammedOld` for one of the two leaders; `allEpochs`, then `homeJammedOldEpochs` |
| **`apart_jammedOld`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `JammedOldLeft` state from `s` to `T`, and a relapse of a leader after it if it is a `JammedOldFall` for this leader; `jammedOldEpochs` |
| **`jammedOld_left`** | Open, Eight, Low, `h : JammedLeft` at `s`, `hE` from `s` | PROVED: `JammedOldLeft` at `s`; `1 + jammedOldBlind` |
| **`jammedOld_below_ends`** | Open, Eight, Low, `h : Jammed` at `s`, `K : JammedOldKept` at `s`, `hz` (the target of `l'` is `Below`), `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| **`jammedOld_short_ends`** | Open, Eight, Low, Apart, Hues, `S : JammedOldFall` at `s`, `up`, `lt` (the target of `l'` is above `X`, by less than `δ / α`), `hE` from `s` | PROVED: contradiction; `1 + jammedOldBlind` |
| **`jammedOld_relapse`** | Open, Eight, Low, Apart, Hues, `F : JammedOldFall` at `s`, `hE` from `s` | PROVED: a `JammedOldRelapse` from `s` to `T`; `jammedOldFallEpochs` with `jammedOldMoves` |
| `jammedOld_fall` | Open, Eight, Low, Apart, Hues; for all `m`, `s`, `d`: `JammedOldFall` at `s`, the target of `l'` at most `m` steps `δ / α` above `X`, epochs from `s` | PROVED: the same; `jammedOldFallEpochs` with `m` |
| `jammedOld_flat` | `h : Jammed`, `F : JammedFlat` at `t` | PROVED: `JammedOldFall` at `t`, with `d = l` |
| `JammedOldLeft.flat` | `h : JammedOldLeft`, `F : JammedFlat` at `t` | PROVED: the target of `l'` is at least `δ / α` above `X` |
| `jammedOld_turn` | Open, Eight, Low, Apart, Hues, `K : JammedOldKept` at `t`, `hl` (`l'` looks), `home'` (on its base column), `ge`, `le` (from `X` up to `X + 3/4`), `hE` from `t + 1` | PROVED: a relapse at `t`, or `JammedOldFall` at `t + 1` with a target at least `δ / α` lower; `jammedOldBlind` |
| `JammedOldFall.look` | `S : JammedOldFall` at `s`, Open, Eight, Apart, Hues, `E` (an epoch from `s` to `u`), `hu' : u ≤ T` | PROVED: in this epoch `l'` looks at its old target, with `JammedOldKept` |
| `jammedOld_sunk_ends` | Open, Eight, Low, Apart, Hues, `S : JammedOldSunk` at `s`, `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| `jammedOld_out_ends` | Open, Eight, Low, Apart, Hues, `S : JammedOldOut` at `s`, `hE` from `s` | PROVED: contradiction; `jammedOldBlind` |
| `JammedOldSunk.next`, `JammedOldOut.next` | `S` (the state at `t`), Open, Now, Eight, Apart, Hues | PROVED: the same at `t + 1`, for some `d'` |
| `JammedOldSunk.no_home`, `JammedOldOut.no_home` | `S` (the state at `t`), Duo, Eight | PROVED: no homecoming |
| `JammedOldSunk.blind` | `S : JammedOldSunk` at `t`, Duo, Eight, Apart, Hues, `hl` (`l'` looks) | PROVED: `l'` has no good view |
| `JammedOldSunk.off` | `S : JammedOldSunk` at `t` | PROVED: `l'` is not inside |
| `JammedOldKept.next` | `S : JammedOldKept` at `t`, Open, Now, Eight, Apart, Hues, Not inside, No home | PROVED: the same at `t + 1`, for some `d'` |
| `JammedOldKept.low_next` | `S : JammedOldKept` at `t`, Open, Now, Eight, Apart, Not inside, No home, `hg` (`g` is a follower), `h` (under `X`, place and target) | PROVED: `g` is so at `t + 1` |
| `JammedOldKept.level` | `S : JammedOldKept` at `t`, Duo, Eight, Apart, Hues, Not inside, `hp` (`p` is a leader), `hS` (it has a good view) | PROVED: `l'` is at `(b', X)`, and `p` sees a service of level `X` |
| `JammedOldKept.no_final` | `S : JammedOldKept` at `t`, Duo, Eight, Apart, Hues, `hp` (`p` is a leader), `hF` (it sees a final phase) | PROVED: contradiction |
| `JammedOldKept.no_home` | `S : JammedOldKept` at `t`, Duo, Eight, `o` (`l'` is on its base column) | PROVED: no homecoming |
| `jammedOld_look` | Open, Now, Eight, Apart, Not inside, `half` (the half of `l'` is on `X`), `lo` (`l` is not above `X`), No home, `hi`, `hl` (the follower `i` looks) | PROVED: the three cases of the docstring |
| `jammedOld_drop` | `hn : 5 ≤ n`, `hl` (`i` is a leader), `hT` (its new target is `z`), `hH`, `hWt`, `hS` (no homecoming, no complete break, no good view), `hρ : 0 < ρ`, `o` (on its base column), `hf`, `le` (the follower `f` is not higher), `no` (no follower is more than `3/4` lower) | PROVED: straight down, by `ρ` at least, or to a height at least `2` under `f` |
| `jammedOld_halves` | Duo, `h`, `h'` (`f` is in both halves) | PROVED: contradiction |
| `JammedOldUnder.below` | `h : JammedOldUnder` | PROVED: `Below` |
| `JammedOldUnder.mix` | `hb` (the base is not `0`), `hp`, `hz` (both ends are `JammedOldUnder`), `b0`, `b1` (`0 ≤ β ≤ 1`) | PROVED: so is the point between |
| `JammedOldLeft.symm` | `h : JammedOldLeft` | PROVED: the same with the leaders exchanged |
| `JammedOldUnder`, `JammedOldKept`, `JammedOldSunk`, `JammedOldOut`, `JammedOldFall`, `JammedOldRelapse`, `JammedOldLeft`, `HomeJammedOld`, and the numbers `jammedOldBlind`, `jammedOldFallEpochs`, `jammedOldMoves`, `jammedOldEpochs`, `homeJammedOldEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **What follows a `JammedOldRelapse`**: nothing is proved from there on, neither over in time nor an admitted run that is never over.  So `JammedFlat` with a target at least `δ / α` above `X`, item (3), stays open, and it is not shown that it occurs.
* **`Jammed` with both leaders at rest and a follower that has an old target**, item (1).  With `JammedOldKept` (for one of the leaders as `l`) only a relapse is proved; without it nothing.
* **`Jammed` with one leader at rest, the other one going straight up, and a follower that has an old target**, the first half of item (2).  With `JammedOldKept` and a target at most `3/4` above `X` only a relapse is proved, or over in time if the target is less than `δ / α` above `X`; with a target more than `3/4` above `X`, or without `JammedOldKept`, nothing.
* **`Jammed` with one leader at rest, the target of the other one `Below` its home line (or above its end), and such a follower**, the second half of item (2), if `JammedOldKept` does not hold.
* **`JammedOldKept` does not hold**, with the going leader as `l'`, in these cases: a follower of the half of `l'` does not rest on `X`; or the target of `l` is above `X`; or no follower of the half of `l` is on or under its row with place and target, and two followers do not rest on `X`, or the only one goes up or is not the nearest of its half.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeJammedOld` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* Whether `JammedOldLeft`, `JammedOldRelapse` or `HomeJammedOld` occurs, whether the states that `JammedOldLeft` takes out occur, and whether an admitted run comes to a relapse again and again, is not proved.  `HomeJammedOld`, like `HomeJammedLeft`, speaks of all states up to `T₁`; only `JammedOldLeft` is a condition on one state.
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

namespace SevenLastHomeOutJammedOld

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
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
open SevenLastHomeOutBack (goneEpochs)
open SevenLastHomeOutCalled (At AllAt)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutServed (allEpochs)
open SevenLastHomeOutMeets (Below)
open SevenLastHomeOutStale (own_at sig_facts sig_eq half_or)
open SevenLastHomeOutHalf (Free view_exact rowOf_sub near_final rest_next apart_symm lead_col steepMoves)
open SevenLastHomeOutAjar
open SevenLastHomeOutJarred
open SevenLastHomeOutJammed

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i f : Fin n} {b ρ : ℝ} {z : ℝ × ℝ}

/-- **A bad look of a leader on its base column, no follower more than `3/4` lower and one not higher**: it goes straight down, by a step `ρ` at least, or to a height at least `2` under this follower. -/
theorem jammedOld_drop (hn : 5 ≤ n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (hρ : 0 < ρ) (o : offs b (x i).1 = 0) (hf : Inner n (x f).1) (le : (x f).2 ≤ (x i).2) (no : ∀ g, Inner n (x g).1 → (x i).2 ≤ (x g).2 + 3 / 4) :
    z.1 = (x i).1 ∧ (z.2 ≤ (x i).2 - ρ ∨ z.2 ≤ (x f).2 - 2) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hfi : f ≠ i := fun h => hf b' hb' (h ▸ hw')
  have hw : w ≤ (x f).2 - (x i).2 := hlow _ (inner_tidy (hQ.mem hfi) hf) hf.foll
  have hw' : -(3 / 4) ≤ w := by
    obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    have h3 := no j h2
    have h4 : (x j).2 - (x i).2 = w := hqw
    linarith
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨-, ⟨⟨-, h6⟩, -⟩ | ⟨-, rfl⟩⟩⟩
  · rw [o] at h; norm_num at h
  · linarith
  · linarith
  have e1 : z.1 = (x i).1 := by rw [hz]; unfold partWay; simp
  have e2 : z.2 = (x i).2 + β * (w - 2 * (palette col).card - 2) := by rw [hz]; unfold partWay; simp
  refine ⟨e1, hd.symm.imp (fun h => ?_) fun h => ?_⟩
  · unfold Service.sqDist at h
    rw [e1] at h
    have h7 : z.2 ≤ (x i).2 := by rw [e2]; nlinarith
    have := abs_le_abs (a := ρ) (b := (x i).2 - z.2)
    nlinarith
  · rw [e2, h]; linarith

end look

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g i j p : Fin w.1.n}
  {s t τ T T₁ N J k : ℕ} {B X Y Z β : ℝ} {z q : ℝ × ℝ} {a : Fin w.1.m}

/-! ## 1. Under the end of the home line -/

/-- **Not inside, not above `X`, and not at the end `(b, X)`**.  It is a part of `Below`. -/
def JammedOldUnder (b X : ℝ) (z : ℝ × ℝ) : Prop := 0 ≤ offs b z.1 ∧ z.2 ≤ X ∧ (offs b z.1 = 0 → z.2 < X)

theorem JammedOldUnder.below (h : JammedOldUnder b X z) : Below b X z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, .inl ?_⟩
  rcases h1.eq_or_lt with o | o
  · rw [← o, min_eq_right (by norm_num)]; linarith [h3 o.symm]
  · have : 0 < min (2 / 5) (offs b z.1) := lt_min (by norm_num) o
    linarith

theorem JammedOldUnder.mix (hb : b ≠ 0) (hp : JammedOldUnder b X q) (hz : JammedOldUnder b X z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : JammedOldUnder b X (partWay q z β) := by
  have e1 : offs b (partWay q z β).1 = offs b q.1 + β * (offs b z.1 - offs b q.1) := offs_mix hb _ _ _
  have e2 : (partWay q z β).2 = q.2 + β * (z.2 - q.2) := rfl
  have c1 := sub_nonneg.2 b1
  have k1 := mul_nonneg b0 hz.1
  have k2 := mul_nonneg c1 hp.1
  refine ⟨by rw [e1]; linarith, by rw [e2]; nlinarith [mul_nonneg b0 (sub_nonneg.2 hz.2.1), mul_nonneg c1 (sub_nonneg.2 hp.2.1)], fun o => ?_⟩
  rw [e1] at o
  rcases b0.eq_or_lt with rfl | b0'
  · rw [SevenRowGroups.part_zero]; exact hp.2.2 (by linarith)
  have oz : offs b z.1 = 0 := (mul_eq_zero.1 (by linarith : β * offs b z.1 = 0)).resolve_left b0'.ne'
  rw [e2]
  nlinarith [mul_pos b0' (sub_pos.2 (hz.2.2 oz)), mul_nonneg c1 (sub_nonneg.2 hp.2.1)]

/-! ## 2. The invariant -/

/-- **What lasts while `l'` does not signal**: its half rests on `X`; `l` is not above `X`, place and target; and some follower of the half of `l` is on or under its row, place and target, or all followers but `d` rest on `X`, and `d`,
if it is of the half of `l` and does not rest on `X`, is not above `X`, only goes down, and is the nearest one of its half. -/
structure JammedOldKept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  half : ∀ f, InHalf r α c b' f → At r α c X t f
  rest : (∃ g, InHalf r α c b g ∧ (plc r α c t g).2 ≤ rowOf w.1.col X g ∧ (tgt r α c t g).2 ≤ rowOf w.1.col X g) ∨
    ((∀ f, Fo r α c f → f ≠ d → At r α c X t f) ∧ (InHalf r α c b d → ¬ At r α c X t d → (plc r α c t d).2 ≤ X ∧ (tgt r α c t d).2 ≤ (plc r α c t d).2 ∧
      ∀ f, InHalf r α c b f → f ≠ d → |colOf e d - b| < |colOf e f - b|))
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X

/-- The two halves are disjoint. -/
theorem jammedOld_halves (D : Duo r α c e b b' l l') (h : InHalf r α c b f) (h' : InHalf r α c b' f) : False :=
  D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) h.1⟩ h.2 h'.2)

/-- No reading of a final phase. -/
theorem JammedOldKept.no_final (S : JammedOldKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  rcases S.rest with ⟨g, hg, g1, -⟩ | ⟨R, -⟩
  · obtain ⟨f, hf, -⟩ := third_in D.symm n8 g g
    have h1 := abs_le.1 (near_final D hp hF hf.1)
    have h2 := abs_le.1 (near_final D hp hF hg.1)
    rw [(S.half f hf).1] at h1
    have h3 := rowOf_sub (w := w) Z X g
    have h4 := rowOf_le w.1.col Z f
    linarith [h1.1, h1.2, h2.1, h2.2]
  · obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu d
    refine nc (SevenLastHomeOutLess.one_hue (Z := Z) (near_final D hp hF hf) (near_final D hp hF hf') ?_)
    rw [(R f hf fd).1, (R f' hf' fd').1, sub_self, abs_zero]; norm_num

/-- **A good view of a leader, `l'` not inside**: a service of level `X`, and `l'` is exactly at `(b', X)`. -/
theorem JammedOldKept.level (S : JammedOldKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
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
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  have pf := (S.half f hf).1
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

/-- No homecoming with `l'` on its base column. -/
theorem JammedOldKept.no_home (S : JammedOldKept r α c b b' e l X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (o : offs b' (plc r α c t l').1 = 0) : ¬ ∃ H, HomeX (plc r α c t) H := by
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.half f hf).1] at h1
  have h2 := hH.2.1 b l (D.lead t)
  exact snd_no_home D (by linarith [h2.1.1, h2.2, S.lead.1]) o.le h

/-- **One look of a follower**, `l'` not inside, its half on `X` and `l` not above `X`: it stays; or it has read a final phase, near a height `X + m`, `m ≠ 0` an integer, and the others are on their rows; or `l` calls it, down,
and then the others of its half are on one level or their rows under it, the nearer ones on their rows. -/
theorem jammedOld_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1) (half : ∀ f, InHalf r α c b' f → (plc r α c t f).2 = X)
    (lo : (plc r α c t l).2 ≤ X) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
      (∃ m : ℤ, m ≠ 0 ∧ |(plc r α c t i).2 - (X + m)| ≤ 1 / 4 ∧ (tgt r α c (t + 1) i).2 ≤ max (plc r α c t i).2 (X + m + 1 / 4) ∧ ∃ W, ∀ f, Fo r α c f → f ≠ i → (plc r α c t f).2 = rowOf w.1.col W f) ∨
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
      obtain ⟨j, hj, ji, -⟩ := third_in D.symm n8 i i
      have e1 := view_exact D A V hj.1 ji
      rw [half j hj] at e1
      have ow := V.own.1
      have key : row W (rk (palette w.1.col) (w.1.col l)) = X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) := by
        rw [e1]; unfold rowOf row; push_cast; ring
      rw [key] at ow ez
      refine ⟨_, fun h => A.2 j hj.1 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (by omega)), ow, ?_, W, fun f hf fi => view_exact D A V hf fi⟩
      rw [ez]
      generalize X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) = y
      have h4 := (abs_le.1 hs).2
      rcases le_total (plc r α c t i).2 (y + 1 / 4) with h | h
      · exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left h4 g0, mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)])
      · exact le_max_of_le_left (by nlinarith [mul_le_mul_of_nonneg_left h4 g0, mul_nonneg g0 (sub_nonneg.2 h)])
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

/-- **The invariant lasts**, for some other `d` it may be, while `l'` is not inside and there is no homecoming; nothing is asked of the look of `l'`. -/
theorem JammedOldKept.next (S : JammedOldKept r α c b b' e l X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) : ∃ d', JammedOldKept r α c b b' e l X d' (t + 1) := by
  have D := O.duo
  have look := fun {i} (hi : Fo r α c i) (hl : r.Looks t i) => jammedOld_look O ht n8 A o (fun f hf => (S.half f hf).1) S.lead.1 hH hi hl
  have small : ∀ {m : ℤ}, m ≠ 0 → |X - (X + m)| ≤ 1 / 4 → False := fun {m} h0 h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases lt_or_gt_of_ne h0 with k | k
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt k
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast k
      linarith
  have half : ∀ f, InHalf r α c b' f → At r α c X (t + 1) f := fun f hf => rest_next D (S.half f hf) fun hl => by
    rcases look hf.1 hl with h | ⟨m, m0, h, -⟩ | ⟨h, -⟩
    · exact h
    · rw [(S.half f hf).1] at h; exact (small m0 h).elim
    · exact (jammedOld_halves D h hf).elim
  have lead : (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, u2⟩
      show (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) ≤ X
      nlinarith [mul_nonneg b0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1)]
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
  rcases S.rest with ⟨g, hg, g1, g2⟩ | ⟨R, M⟩
  · refine ⟨d, half, .inl ⟨g, hg, ?_⟩, lead⟩
    rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨?_, g2⟩
      show (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) ≤ _
      nlinarith [mul_nonneg b0 (sub_nonneg.2 g2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)]
    · rw [e1]
      refine ⟨g1, ?_⟩
      rcases look hg.1 hl with h | ⟨m, -, h, h', -⟩ | ⟨-, h, -⟩
      · rw [h]; exact g1
      · refine h'.trans (max_le g1 ?_)
        have h1 := (abs_le.1 h).1
        have e3 : rowOf w.1.col X g = X - ((rk (palette w.1.col) (w.1.col g) : ℤ) : ℝ) - 1 / 2 := by unfold rowOf row; push_cast; ring
        rw [e3] at g1 ⊢
        have h2 : (m : ℝ) + (rk (palette w.1.col) (w.1.col g) : ℤ) < 0 := by linarith
        have h3 : m + (rk (palette w.1.col) (w.1.col g) : ℤ) ≤ -1 := by
          have : m + (rk (palette w.1.col) (w.1.col g) : ℤ) < 0 := by exact_mod_cast h2
          omega
        have h4 : (m : ℝ) + (rk (palette w.1.col) (w.1.col g) : ℤ) ≤ -1 := by exact_mod_cast h3
        linarith
      · exact h.trans g1
  by_cases mv : ∃ i, Fo r α c i ∧ r.Looks t i ∧ (tgt r α c (t + 1) i).2 ≠ (plc r α c t i).2
  swap
  · push Not at mv
    refine ⟨d, half, .inr ⟨fun f hf fd => rest_next D (R f hf fd) (mv f hf), fun hd nd => ?_⟩, lead⟩
    obtain ⟨m1, m2, m3⟩ := M hd fun h => nd (rest_next D h (mv d hd.1))
    rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : (plc r α c (t + 1) d).2 = (plc r α c t d).2 + γ * ((tgt r α c t d).2 - (plc r α c t d).2) := by rw [e1]; rfl
      rw [e3, e2]
      exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 m2)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 m2)], m3⟩
    · rw [e1, mv d hd.1 hl]
      exact ⟨m1, le_rfl, m3⟩
  obtain ⟨i, hi, hl, mv⟩ := mv
  have e1 := (D.look hl).2.1
  have keep : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
    rcases D.one t j with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd (looks_same h'.1 hl) hj
  have same : ∀ {j y}, j ≠ i → At r α c y t j → At r α c y (t + 1) j := fun hj h => ⟨by rw [e1]; exact h.1, by rw [keep _ hj]; exact h.2⟩
  rcases look hi hl with h | ⟨m, m0, h, -, W, hW⟩ | ⟨hib, h3, Ξ, hΞ, rows, near⟩
  · exact absurd h mv
  · exfalso
    by_cases id' : i = d
    · subst id'
      obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu i
      exact nc (col_of_row ((hW f hf fd).symm.trans (((R f hf fd).1.trans (R f' hf' fd').1.symm).trans (hW f' hf' fd'))))
    · rw [(R i hi id').1] at h; exact small m0 h
  have nr : ∀ {g}, InHalf r α c b g → (plc r α c t g).2 = X → ¬ |colOf e g - b| < |colOf e i - b| := fun {g} hg pg lt => by
    have h1 := near g hg lt
    have h2 := rowOf_le w.1.col Ξ g
    linarith
  by_cases dm : InHalf r α c b d ∧ ¬ At r α c X t d ∧ i ≠ d
  · obtain ⟨hd, nd, id'⟩ := dm
    obtain ⟨m1, m2, m3⟩ := M hd nd
    obtain ⟨g, hg, gi, gd⟩ := third_in D n8 i d
    obtain rfl : X = Ξ := by
      rcases rows g hg gi with h | h <;> rw [(R g hg.1 gd).1] at h
      · exact h
      · have := rowOf_le w.1.col Ξ g
        linarith
    refine ⟨d, half, .inl ⟨d, hd, ?_⟩, lead⟩
    rw [e1, keep d id'.symm]
    rcases rows d hd id'.symm with h | h
    · exact absurd (m3 i hib id') (nr hd h)
    · exact ⟨h.le, m2.trans h.le⟩
  · have all : ∀ f, Fo r α c f → f ≠ i → At r α c X t f := fun f hf fi => by
      by_cases fd : f = d
      · subst fd
        rcases half_or D hf with h | h
        · by_contra k
          exact dm ⟨h, k, fi.symm⟩
        · exact S.half f h
      · exact R f hf fd
    refine ⟨i, half, .inr ⟨fun f hf fi => same fi (all f hf fi), fun _ _ => ⟨?_, ?_, fun f hf fi => ?_⟩⟩, lead⟩
    · rw [e1]
      by_cases id' : i = d
      · subst id'
        by_cases k : At r α c X t i
        · exact k.1.le
        · exact (M hib k).1
      · exact (R i hi id').1.le
    · rw [e1]; exact h3
    · refine lt_of_le_of_ne (not_lt.1 (nr hf (all f hf.1 fi).1)) fun h => fi (SevenRowGroups.dist_inj D.n5 D.even (D.lead t).1 h).symm

/-- **A follower under `X`, place and target, stays so.** -/
theorem JammedOldKept.low_next (S : JammedOldKept r α c b b' e l X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1)
    (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hg : Fo r α c g) (h : (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X) : (plc r α c (t + 1) g).2 < X ∧ (tgt r α c (t + 1) g).2 < X := by
  obtain ⟨g1, g2⟩ := h
  rcases O.duo.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    exact ⟨SevenLastBadInside.mix_lt b0 b1 g1 g2, g2⟩
  rw [e1]
  refine ⟨g1, ?_⟩
  rcases jammedOld_look O ht n8 A o (fun f hf => (S.half f hf).1) S.lead.1 hH hg hl with h | ⟨m, m0, h, h', -⟩ | ⟨-, h, -⟩
  · rw [h]; exact g1
  · refine h'.trans_lt (max_lt g1 ?_)
    have h1 := (abs_le.1 h).1
    have h2 : (m : ℝ) < 1 := by linarith
    have h3 : m < 1 := by exact_mod_cast h2
    have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    linarith
  · exact h.trans_lt g1

/-! ## 3. `l'` without a good view for ever -/

/-- **`l'` goes under the end of its home line**: the invariant, its target `Under`, and its place too, or on the base column, and then it goes straight down or it is at the end. -/
structure JammedOldSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  kept : JammedOldKept r α c b b' e l X d t
  aim : JammedOldUnder b' X (tgt r α c t l')
  place : JammedOldUnder b' X (plc r α c t l') ∨ (offs b' (plc r α c t l').1 = 0 ∧ X ≤ (plc r α c t l').2 ∧ (offs b' (tgt r α c t l').1 = 0 ∨ (plc r α c t l').2 = X))

/-- **`l'` goes outside**, and some follower is under `X`, place and target. -/
structure JammedOldOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d g : Fin w.1.n) (t : ℕ) : Prop where
  kept : JammedOldKept r α c b b' e l X d t
  foll : Fo r α c g
  low : (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X
  place : 0 ≤ offs b' (plc r α c t l').1
  aim : 0 < offs b' (tgt r α c t l').1

theorem JammedOldSunk.off (S : JammedOldSunk r α c b b' e l l' X d t) : 0 ≤ offs b' (plc r α c t l').1 := S.place.elim (fun h => h.1) fun h => h.1.ge

theorem JammedOldSunk.no_home (S : JammedOldSunk r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rcases S.place with ⟨h1, h2, -⟩ | h
  swap
  · exact S.kept.no_home D n8 h.1
  intro h
  obtain ⟨H, hH⟩ := id h
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  have h3 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf).1] at h3
  have h4 := hH.2.1 b' l' (D.lead' t)
  exact S.kept.no_home D n8 (by linarith [h4.1.1, h4.2]) h

theorem JammedOldSunk.blind (S : JammedOldSunk r α c b b' e l l' X d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hl : r.Looks t l') :
    ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
  have h := S.aim
  rw [(D.look hl).1, (S.kept.level D n8 A hu S.off (D.lead' t) hS).1] at h
  exact lt_irrefl _ (h.2.2 (offs_base D.b0'))

theorem JammedOldSunk.next (S : JammedOldSunk r α c b b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    ∃ d', JammedOldSunk r α c b b' e l l' X d' (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  obtain ⟨d', K⟩ := S.kept.next O ht n8 A hu S.off hH
  refine ⟨d', (?_ : _ ∧ _).elim fun h1 h2 => ⟨K, h1, h2⟩⟩
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [e1, e2]
    refine ⟨S.aim, ?_⟩
    rcases S.place with h | ⟨h1, h2, h3⟩
    · exact .inl (h.mix D.b0' S.aim b0 b1)
    rcases h3 with h3 | h3
    · have o : offs b' (partWay (plc r α c t l') (tgt r α c t l') γ).1 = 0 := by
        show offs b' ((plc r α c t l').1 + γ * _) = 0
        rw [offs_mix D.b0', h1, h3]; ring
      rcases lt_or_ge (partWay (plc r α c t l') (tgt r α c t l') γ).2 X with k | k
      · exact .inl ⟨o.ge, k.le, fun _ => k⟩
      · exact .inr ⟨o, k, .inl h3⟩
    · rcases b0.eq_or_lt with rfl | b0'
      · rw [SevenRowGroups.part_zero]; exact .inr ⟨h1, h2, .inr h3⟩
      · obtain ⟨k1, k2, k3⟩ := S.aim
        have e3 : offs b' (partWay (plc r α c t l') (tgt r α c t l') γ).1 = γ * offs b' (tgt r α c t l').1 := by
          show offs b' ((plc r α c t l').1 + γ * _) = _
          rw [offs_mix D.b0', h1]; ring
        have e4 : (partWay (plc r α c t l') (tgt r α c t l') γ).2 = X + γ * ((tgt r α c t l').2 - X) := by
          show (plc r α c t l').2 + γ * _ = _
          rw [h3]
        refine .inl ⟨by rw [e3]; exact mul_nonneg b0 k1, by rw [e4]; nlinarith [mul_nonneg b0 (sub_nonneg.2 k2)], fun h => ?_⟩
        rw [e3] at h
        have := k3 ((mul_eq_zero.1 h).resolve_left b0'.ne')
        rw [e4]; nlinarith [mul_pos b0' (sub_pos.2 this)]
  · rw [e1]
    have h := S.aim
    rw [e0] at h
    obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, S.blind D n8 A hu hl⟩
    have k0 : 0 ≤ min (2 / 5) (offs b' (plc r α c t l').1) := le_min (by norm_num) h.1
    refine ⟨⟨k0.trans k1, k2.trans h.2.1, fun o => k2.trans_lt (h.2.2 ?_)⟩, .inl h⟩
    by_contra k
    have := lt_min (show (0 : ℝ) < 2 / 5 by norm_num) (lt_of_le_of_ne h.1 (Ne.symm k))
    linarith

theorem JammedOldOut.no_home (S : JammedOldOut r α c b b' e l l' X d g t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  have h1 := hH.1 f (D.inner t hf.1)
  rw [(S.kept.half f hf).1] at h1
  have h2 := hH.1 g (D.inner t S.foll)
  linarith [S.low.1]

theorem JammedOldOut.next (S : JammedOldOut r α c b b' e l l' X d g t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    ∃ d', JammedOldOut r α c b b' e l l' X d' g (t + 1) := by
  have D := O.duo
  have hH := S.no_home D n8
  obtain ⟨d', K⟩ := S.kept.next O ht n8 A hu S.place hH
  refine ⟨d', (?_ : _ ∧ _).elim fun h1 h2 => ⟨K, S.foll, S.kept.low_next O ht n8 A S.place hH S.foll S.low, h1, h2⟩⟩
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, S.aim⟩
    show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
    rw [offs_mix D.b0']
    nlinarith [mul_nonneg b0 S.aim.le, mul_nonneg (sub_nonneg.2 b1) S.place]
  · rw [e1]
    refine ⟨S.place, ?_⟩
    have h := S.aim
    rw [e0] at h
    exact (lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' t) h D.b0' l'⟩).1

/-- The epochs of a leader without a good view beside a resting follower (`blind_over`). -/
def jammedOldBlind (J N : ℕ) : ℕ := J + (N + 2 + 1) + 1

/-- **`JammedOldSunk`: over in time.** -/
theorem jammedOld_sunk_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : JammedOldSunk r α c b b' e l l' X d s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → ∃ d', JammedOldSunk r α c b b' e l l' X d' τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨d, S⟩
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).elim fun _ k => k.next O (by omega) n8 A hu
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  exact SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).elim fun _ k => k.no_home D n8) (fun τ h1 h2 hl => (run τ h1 h2).elim fun _ k => k.blind D n8 A hu hl)
    (fun τ h1 h2 => (run τ h1 h2).elim fun _ k => k.kept.half f hf) hE

/-- **`JammedOldOut`: over in time.** -/
theorem jammedOld_out_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : JammedOldOut r α c b b' e l l' X d g s) (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → ∃ d', JammedOldOut r α c b b' e l l' X d' g τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨d, S⟩
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).elim fun _ k => k.next O (by omega) n8 A hu
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  refine SevenLastHomeAlone.blind_over O hB hN hJ hf.1 (fun τ h1 h2 => (run τ h1 h2).elim fun _ k => k.no_home D n8) (fun τ h1 h2 hl => ?_)
    (fun τ h1 h2 => (run τ h1 h2).elim fun _ k => k.kept.half f hf) hE
  obtain ⟨d', k⟩ := run τ h1 h2
  have h := k.aim
  rw [(D.look hl).1] at h
  exact SevenMixed.out_not_snd (D.lead' τ) h D.b0' l'

/-! ## 4. The way down the base column -/

/-- **The invariant, and `l'` on its base column with a target there**, not under `X` and at most `3/4` above. -/
structure JammedOldFall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  kept : JammedOldKept r α c b b' e l X d t
  home : (plc r α c t l').1 = b'
  aim : (tgt r α c t l').1 = b'
  ge : X ≤ (tgt r α c t l').2
  le : (tgt r α c t l').2 ≤ X + 3 / 4

/-- **What a way down can come to**: `l'` looks exactly at the end `(b', X)`, with a good view, and the invariant holds. -/
structure JammedOldRelapse (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  kept : ∃ d, JammedOldKept r α c b b' e l X d t
  looks : r.Looks t l'
  place : plc r α c t l' = (b', X)
  good : Snd w.1.col (plc r α c t) l'
  serve : ∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l' a) X

/-- **The next look of `l'`**, in the same epoch: it is at its old target, and the invariant holds. -/
theorem JammedOldFall.look (S : JammedOldFall r α c b b' e l l' X d s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) {u : ℕ} (E : r.Epoch s u) (hu' : u ≤ T) :
    ∃ v, s ≤ v ∧ v < u ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ ∃ d', JammedOldKept r α c b b' e l X d' v := by
  have D := O.duo
  have run : ∀ t, s ≤ t → t ≤ T → (∃ v, s ≤ v ∧ v < t ∧ r.Looks v l' ∧ plc r α c v l' = tgt r α c s l' ∧ ∃ d', JammedOldKept r α c b b' e l X d' v) ∨
      ((∃ d', JammedOldKept r α c b b' e l X d' t) ∧ (plc r α c t l').1 = b' ∧ tgt r α c t l' = tgt r α c s l') := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => .inr ⟨⟨d, S.kept⟩, S.home, rfl⟩
    | succ t h1 ih =>
      intro h2
      rcases ih (by omega) with ⟨v, k1, k2, k3⟩ | ⟨⟨d', K⟩, k1, k2⟩
      · exact .inl ⟨v, k1, by omega, k3⟩
      have o : offs b' (plc r α c t l').1 = 0 := by rw [k1]; exact offs_base D.b0'
      rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · refine .inr ⟨K.next O (by omega) n8 A hu o.ge (K.no_home D n8 o), ?_, e2.trans k2⟩
        rw [e1, k2]
        show (plc r α c t l').1 + γ * ((tgt r α c s l').1 - (plc r α c t l').1) = b'
        rw [k1, S.aim]; ring
      · exact .inl ⟨t, h1, by omega, hl, e0.symm.trans k2, d', K⟩
  obtain ⟨v, v1, v2, hl, v3, -⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 (by omega) with ⟨v', k1, k2, k3⟩ | ⟨K, -, -⟩
  · exact ⟨v', k1, by omega, k3⟩
  · exact ⟨v, v1, v2, hl, v3, K⟩

/-- **A look of `l'` on its base column, not under `X` and at most `3/4` above**: a relapse, or it goes on down by a step at least, or the run is over in time. -/
theorem jammedOld_turn (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (K : JammedOldKept r α c b b' e l X d t) (hl : r.Looks t l') (home' : (plc r α c t l').1 = b')
    (ge : X ≤ (plc r α c t l').2) (le : (plc r α c t l').2 ≤ X + 3 / 4) (hE : r.EpochsBetween (jammedOldBlind J N) (t + 1) T) :
    JammedOldRelapse r α c b b' e l l' X t ∨ ∃ d', JammedOldFall r α c b b' e l l' X d' (t + 1) ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 - δ / α := by
  have D := O.duo
  have ht : t + 1 ≤ T := epochs_le hE
  have o : offs b' (plc r α c t l').1 = 0 := by rw [home']; exact offs_base D.b0'
  have hH := K.no_home D n8 o
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨h1, h2⟩ := K.level D n8 A hu o.ge (D.lead' t) hS
    exact .inl ⟨⟨d, K⟩, hl, h1, hS, h2⟩
  right
  obtain ⟨-, e1, hT⟩ := D.look hl
  have nw := O.no_wait (by omega : t ≤ T)
  obtain ⟨d', K'⟩ := K.next O (by omega) n8 A hu o.ge hH
  obtain ⟨f, hf, -⟩ := third_in D.symm n8 l l
  have pf := (K.half f hf).1
  by_cases no : ∀ g, Inner w.1.n (plc r α c t g).1 → (plc r α c t l').2 ≤ (plc r α c t g).2 + 3 / 4
  · obtain ⟨h1, h2⟩ := jammedOld_drop D.n5 (D.lead' t) hT hH nw hS D.step_pos o (D.inner t hf.1) (pf.trans_le ge) no
    have o1 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [h1]; exact o
    have sunk : ¬ (tgt r α c (t + 1) l').2 < X := fun h => by
      refine jammedOld_sunk_ends O n8 hB hN hJ A hu ⟨K', ⟨o1.ge, h.le, fun _ => h⟩, .inr ?_⟩ hE
      rw [e1]; exact ⟨o, ge, .inl o1⟩
    rcases h2 with h2 | h2
    · exact ⟨d', ⟨K', by rw [e1]; exact home', h1.trans home', not_lt.1 sunk, by linarith [D.step_pos]⟩, h2⟩
    · exact absurd (by linarith) sunk
  exfalso
  push Not at no
  obtain ⟨g, hg, lt⟩ := no
  obtain ⟨β, b0, b1, h1, h2, h3⟩ := break_level D.n5 (D.lead' t) D.b0' hT hH nw hS hg lt (by rw [o]; norm_num)
  have g0 : Fo r α c g := D.inner 0 hg
  have glow : (plc r α c t g).2 < X := by linarith
  have gd : ∃ g, Fo r α c g ∧ (plc r α c t g).2 < X ∧ (tgt r α c t g).2 < X := by
    rcases K.rest with ⟨g', hg', k1, k2⟩ | ⟨R, M⟩
    · have := rowOf_le w.1.col X g'
      exact ⟨g', hg'.1, by linarith, by linarith⟩
    · have e0 : g = d := by
        by_contra k
        rw [(R g g0 k).1] at glow; exact lt_irrefl _ glow
      subst e0
      have hb : InHalf r α c b g := (half_or D g0).resolve_right fun k => by rw [(K.half g k).1] at glow; exact lt_irrefl _ glow
      obtain ⟨-, m2, -⟩ := M hb fun k => glow.ne k.1
      exact ⟨g, g0, glow, m2.trans_lt glow⟩
  obtain ⟨g', hg', gl⟩ := gd
  have bp : 0 < β := by
    rcases h3 with h3 | h3
    · rw [h3]; norm_num
    refine lt_of_le_of_ne b0 fun k => ?_
    subst k
    rw [sq_offs D.b0', h1, h2] at h3
    nlinarith [pow_pos D.step_pos 2]
  refine jammedOld_out_ends O n8 hB hN hJ A hu ⟨K', hg', K.low_next O (by omega) n8 A o.ge hH hg' gl, by rw [e1]; exact o.ge, ?_⟩ hE
  rw [h1, o]; linarith

/-- The epochs of a way down in `m` moves. -/
def jammedOldFallEpochs (J N m : ℕ) : ℕ := (m + 1) + jammedOldBlind J N

/-- **A way down of at most `m` steps comes to a relapse**, in an open run. -/
theorem jammedOld_fall (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) :
    ∀ (m s : ℕ) (d : Fin w.1.n), JammedOldFall r α c b b' e l l' X d s → (tgt r α c s l').2 ≤ X + m * (δ / α) → r.EpochsBetween (jammedOldFallEpochs J N m) s T → ∃ v, s ≤ v ∧ v ≤ T ∧ JammedOldRelapse r α c b b' e l l' X v := by
  have D := O.duo
  intro m
  induction m with
  | zero =>
    intro s d S hm hE
    obtain ⟨u, E, hE⟩ := epochs_add 1 hE
    obtain ⟨u', E, hu'⟩ := E
    have hu' : u' ≤ u := hu'
    have hT := epochs_le hE
    obtain ⟨v, v1, v2, hl, v3, d', K⟩ := S.look O n8 A hu E (by omega)
    rcases jammedOld_turn O n8 hB hN hJ A hu K hl (by rw [v3]; exact S.aim) (by rw [v3]; exact S.ge) (by rw [v3]; exact S.le) (epochs_earlier (by omega) hE) with h | ⟨d'', F, h⟩
    · exact ⟨v, v1, by omega, h⟩
    · rw [v3] at h
      push_cast at hm
      linarith [F.ge, D.step_pos]
  | succ m ih =>
    intro s d S hm hE
    have hE : r.EpochsBetween (1 + jammedOldFallEpochs J N m) s T := by
      have : jammedOldFallEpochs J N (m + 1) = 1 + jammedOldFallEpochs J N m := by unfold jammedOldFallEpochs; omega
      rwa [this] at hE
    obtain ⟨u, E, hE⟩ := epochs_add 1 hE
    obtain ⟨u', E, hu'⟩ := E
    have hu' : u' ≤ u := hu'
    have hT := epochs_le hE
    obtain ⟨v, v1, v2, hl, v3, d', K⟩ := S.look O n8 A hu E (by omega)
    have hE' := epochs_earlier (show v + 1 ≤ u by omega) hE
    rcases jammedOld_turn O n8 hB hN hJ A hu K hl (by rw [v3]; exact S.aim) (by rw [v3]; exact S.ge) (by rw [v3]; exact S.le) (epochs_fewer hE' (Nat.le_add_left _ _)) with h | ⟨d'', F, h⟩
    · exact ⟨v, v1, by omega, h⟩
    · rw [v3] at h
      push_cast at hm
      obtain ⟨v', k1, k2, k3⟩ := ih (v + 1) d'' F (by linarith) hE'
      exact ⟨v', by omega, k2, k3⟩

/-- **A way down from less than one step above `X`, but not from `X`: over in time.** -/
theorem jammedOld_short_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : JammedOldFall r α c b b' e l l' X d s) (up : X < (tgt r α c s l').2)
    (lt : (tgt r α c s l').2 < X + δ / α) (hE : r.EpochsBetween (1 + jammedOldBlind J N) s T) : False := by
  obtain ⟨u, E, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E, hu'⟩ := E
  have hu' : u' ≤ u := hu'
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, hl, v3, d', K⟩ := S.look O n8 A hu E (by omega)
  rcases jammedOld_turn O n8 hB hN hJ A hu K hl (by rw [v3]; exact S.aim) (by rw [v3]; exact S.ge) (by rw [v3]; exact S.le) (epochs_earlier (by omega) hE) with h | ⟨d'', F, h⟩
  · exact up.ne (congrArg Prod.snd (h.place.symm.trans v3))
  · rw [v3] at h
    linarith [F.ge]

/-! ## 5. What is left of `JammedLeft` -/

/-- **A `Jammed` state with the invariant and the target of `l'` `Below` its home line: over in time.**  The follower `d`, and all other followers of the half of `l` if one of them is on or under its row, may have old targets. -/
theorem jammedOld_below_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (K : JammedOldKept r α c b b' e l X d s) (hz : Below b' X (tgt r α c s l'))
    (hE : r.EpochsBetween (jammedOldBlind J N) s T) : False := by
  have D := O.duo
  have R := h.jarred.ajar.rejoin
  have on : offs b' (tgt r α c s l').1 = 0 → (tgt r α c s l').2 < X := fun o => by
    rcases hz.2 with k | ⟨k, -⟩
    · rw [o, min_eq_right (by norm_num)] at k; linarith
    · rw [o] at k; norm_num at k
  refine jammedOld_sunk_ends O n8 hB hN hJ R.apart R.hues ⟨K, ⟨hz.1, ?_, on⟩, .inr ?_⟩ hE
  · rcases hz.1.eq_or_lt with o | o
    · exact (on o.symm).le
    · exact h.low' o
  · rw [R.ends.2]; exact ⟨offs_base D.b0', le_rfl, .inr rfl⟩

/-- `JammedFlat` is the start of a way down. -/
theorem jammedOld_flat (h : Jammed r α c b b' l l' X t) (F : JammedFlat r α c b b' l l' X t) : JammedOldFall r α c b b' e l l' X l t := by
  obtain ⟨F1, F2, F3, F4, F5⟩ := F
  obtain ⟨p1, p2⟩ := h.jarred.ajar.rejoin.ends
  refine ⟨⟨fun f hf => F1 f hf.1, .inr ⟨fun f hf _ => F1 f hf, fun k nk => absurd (F1 l k.1) nk⟩, by rw [p1, F2]; exact ⟨le_rfl, le_rfl⟩⟩, by rw [p2], F3, F4.le, F5⟩

/-- **What is left of `JammedLeft`**, a condition on one state: it is `JammedLeft`; for neither leader does the invariant hold with a target `Below`; and if it holds with a target straight above `X` by at most `3/4`, then this target is
at least the least step `δ / α` above `X`. -/
structure JammedOldLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : JammedLeft r α c b b' l l' X t
  shut : ∀ d, JammedOldKept r α c b b' e l X d t → ¬ Below b' X (tgt r α c t l')
  shut' : ∀ d, JammedOldKept r α c b' b e l' X d t → ¬ Below b X (tgt r α c t l)
  high : ∀ d, JammedOldFall r α c b b' e l l' X d t → X < (tgt r α c t l').2 → X + δ / α ≤ (tgt r α c t l').2
  high' : ∀ d, JammedOldFall r α c b' b e l' l X d t → X < (tgt r α c t l).2 → X + δ / α ≤ (tgt r α c t l).2

theorem JammedOldLeft.symm (h : JammedOldLeft r α c b b' e l l' X t) : JammedOldLeft r α c b' b e l' l X t := ⟨h.left.symm, h.shut', h.shut, h.high', h.high⟩

/-- The flat part of the residual: the target is at least one least step above `X`. -/
theorem JammedOldLeft.flat (h : JammedOldLeft r α c b b' e l l' X t) (F : JammedFlat r α c b b' l l' X t) : X + δ / α ≤ (tgt r α c t l').2 :=
  h.high l (jammedOld_flat h.left.jammed F) F.2.2.2.1

/-- **A `JammedLeft` state: over in time, or `JammedOldLeft`.** -/
theorem jammedOld_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : JammedLeft r α c b b' l l' X s) (hE : r.EpochsBetween (1 + jammedOldBlind J N) s T) : JammedOldLeft r α c b b' e l l' X s := by
  have R := h.jammed.jarred.ajar.rejoin
  have E := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨h, fun d K hz => jammedOld_below_ends O n8 hB hN hJ h.jammed K hz E, fun d K hz => jammedOld_below_ends O.symm n8 hB.symm hN hJ h.jammed.symm K hz E,
    fun d F up => not_lt.1 fun lt => jammedOld_short_ends O n8 hB hN hJ R.apart R.hues F up lt hE,
    fun d F up => not_lt.1 fun lt => jammedOld_short_ends O.symm n8 hB.symm hN hJ (apart_symm R.apart) R.hues F up lt hE⟩

/-- A number of least steps that is `3/4` at least. -/
def jammedOldMoves (ρ : ℝ) : ℕ := ⌈3 / 4 / ρ⌉₊

/-- **From a way down at a `Jammed` state there comes a relapse**, in an open run; so from `JammedFlat`. -/
theorem jammedOld_relapse (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (F : JammedOldFall r α c b b' e l l' X d s)
    (hE : r.EpochsBetween (jammedOldFallEpochs J N (jammedOldMoves (δ / α))) s T) : ∃ v, s ≤ v ∧ v ≤ T ∧ JammedOldRelapse r α c b b' e l l' X v :=
  jammedOld_fall O n8 hB hN hJ A hu (jammedOldMoves (δ / α)) s d F (by have := (div_le_iff₀ O.duo.step_pos).1 (Nat.le_ceil (3 / 4 / (δ / α))); unfold jammedOldMoves; linarith [F.le]) hE

/-! ## 6. Case B with both leaders home -/

/-- **`HomeJammedLeft`, and**: from every state up to `T₁` with the leaders `Apart` and neither inside there comes a `JammedOldLeft` state, and from this one a relapse if it is the start of a way down (`JammedFlat` is one). -/
structure HomeJammedOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  jammed : HomeJammedLeft r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ JammedOldLeft r α c b b' e l l' X v ∧
    ((∃ d, JammedOldFall r α c b b' e l l' X d v) → ∃ u, v ≤ u ∧ u ≤ T ∧ JammedOldRelapse r α c b b' e l l' X u) ∧
    ((∃ d, JammedOldFall r α c b' b e l' l X d v) → ∃ u, v ≤ u ∧ u ≤ T ∧ JammedOldRelapse r α c b' b e l' l X u)

/-- The epochs of `apart_jammedOld`. -/
def jammedOldEpochs (J N S m q : ℕ) : ℕ := jammedLeftEpochs J N S m + jammedOldFallEpochs J N q

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `JammedOldLeft` state, with a relapse after it if it is the start of a way down. -/
theorem apart_jammedOld (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (jammedOldEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ JammedOldLeft r α c b b' e l l' X v ∧
    ((∃ d, JammedOldFall r α c b b' e l l' X d v) → ∃ u, v ≤ u ∧ u ≤ T ∧ JammedOldRelapse r α c b b' e l l' X u) ∧
    ((∃ d, JammedOldFall r α c b' b e l' l X d v) → ∃ u, v ≤ u ∧ u ≤ T ∧ JammedOldRelapse r α c b' b e l' l X u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h⟩ := apart_jammedLeft (O.mono hT) n8 hB hN hJ A F E₁
  have E := epochs_earlier h2 E₂
  have hu := h.jammed.jarred.ajar.rejoin.hues
  exact ⟨X, v, h1, h2.trans hT, jammedOld_left O n8 hB hN hJ h (epochs_fewer E (by unfold jammedOldFallEpochs; omega)), fun ⟨_, K⟩ => jammedOld_relapse O n8 hB hN hJ A hu K E,
    fun ⟨_, K⟩ => jammedOld_relapse O.symm n8 hB.symm hN hJ (apart_symm A) hu K E⟩

/-- The epochs of `over_or_homeJammedOld` after `T₁`, for `n` robots. -/
@[irreducible] def homeJammedOldEpochs (n J N S m k q : ℕ) : ℕ := homeJammedLeftEpochs n J N S m k + jammedOldEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeJammedOld` for one of the leaders. -/
theorem over_or_homeJammedOld (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeJammedOldEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeJammedOld r α c b b' e l l' t T₁ T ∨ HomeJammedOld r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeJammedOldEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeJammedLeft D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_jammedOld O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_jammedOld O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end time

end SevenLastHomeOutJammedOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
