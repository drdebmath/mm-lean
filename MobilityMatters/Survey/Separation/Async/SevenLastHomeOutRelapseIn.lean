module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRelapse


/-!
# Even teams, `n ≥ 8`, case B with both leaders home: the only follower with an old target goes up from `X`

Hub task 8061, after 8042 (`SevenLastHomeOutRelapse.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: one part of item (2) of the task, for `n ≥ 10`, and a smaller residual.  Items (1) and (3) are not closed, and nothing new is proved for `n = 8`.

The words of `SevenLastHomeOutRelapse.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *service*, *final view*, `Below`, `Apart`, `Free`, `Jammed`, `JammedOldKept` (*the invariant*), `RelapseLeft`, `RelapseUp`, `RelapseIn` (*a relapse*).
*Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place; else it has an *old target*.

## Results

1. **`relapseIn_lift_ends`** (item (2), a part of the case "the only follower off `X` goes up"): a `Jammed` state, `n ≥ 10`; all followers but `d` rest on `X`; `d`, in either half, stands on `X` with its target above `X`; and no leader has its target above `X` (`RelapseInLift`).  Then the run is over in time.
   The invariant holds in no such state, for either leader (`RelapseInLift.not_kept`, `RelapseInLift.symm`).
2. **The residual** `RelapseInLeft`, a condition on one state (`relapseIn_left`): `RelapseLeft`, and for `n ≥ 10` the state is for no `d` a `RelapseInLift`.  `RelapseLeft` is a field, so it is contained in it; what it takes out are the states of 1, and these are over in time.  It is not shown that they occur.
3. **`relapseIn_up_ends`**, for `n ≥ 10` and not only from `Jammed`: once a follower `d` is strictly above `X` with its target above `X`, and all other robots are at `X` or under it in the order of `RelapseInUp`, the run is over in time.
4. **`over_or_homeRelapseIn`** puts 2 into the reduction for case B with both leaders home.

## Why

* **`d` above `X`.**  No leader has a good view (`RelapseInUp.blind`).  In a final view all followers would be exactly on their rows under a level more than `1` above `X`, for no leader is that high; but `d` has a colour twin, which is not above `X`.  In a service the level would be in `(X, X + 1/3]`;
  each half has, for `n ≥ 10`, two settled followers besides `d`, none on this level or its row under it; both would have to be called by the leader of this half, which calls one at a time.  So nobody is called, and there is no homecoming.
  The other robots stay at `X` or under it; `d` can only read a last signal near `X + m` with an integer `m`, so it stays in a band of width `1`, and `blind_ends` (`SevenLastHomeFew.lean`) applies.
* **Before `d` leaves `X`**, which takes at most one epoch.  If both leaders rest at their ends, then all is in order but the old target of `d`, and stays so (`RelapseInCalm`).  If the target of a leader is `Below` its home line, the half of this leader rests on `X` but for `d`, and this leader does not come inside (`RelapseInSunk`).
  These are the only cases of a `Jammed` state with no leader going up.
* **Why the other cases stay open** (by hand, no theorem).  For `n = 8` the half of `d` has only two other followers, so a wrong call with a level a little above `X` is not excluded.  If a leader goes straight up, it can come above `X` before `d` does.
  If `d` goes down from `X` and is not the nearest of its half, a service can see the nearer ones at `X` while `d` is on its way.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`, *Ten* is `n10 : 10 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Apart* is `A : Apart` (no follower has the colour of a leader), *Hues* is `hu : Hues` (followers of two colours), *Now* is `ht : t ≤ T`.
*Up* is `S : RelapseInUp` at the time given (at `t` if none is given), *Gone* is `gt` (`d` is strictly above `X`), *Team* is `tm : Team` (the places at `t` are those of a team with its columns), *Leads* is `hp` (`p` is the leader of base `β` at `t`).  `hE` gives the number of epochs named in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeRelapseIn`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeRelapseIn` for one of the two leaders; `allEpochs`, then `homeRelapseInEpochs` |
| **`apart_relapseIn`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `RelapseInLeft` state from `s` to `T`, and a `RelapseIn` of a leader after it if it is a `RelapseUp` for this leader; `relapseInLeftEpochs` |
| **`relapseIn_left`** | Open, Low, `h : RelapseLeft` at `s`, `hE` from `s` | PROVED: `RelapseInLeft` at `s`; `relapseInEpochs` |
| **`relapseIn_lift_ends`** | Open, Ten, Low, `h : Jammed` at `s`, `L : RelapseInLift` at `s`, `hE` from `s` | PROVED: contradiction; `relapseInEpochs` |
| **`relapseIn_up_ends`** | Open, Ten, Low, Apart, Up at `s`, Gone at `s`, `hE` from `s` | PROVED: contradiction; `relapseInUpEpochs` |
| `relapseIn_calm_ends` | Open, Ten, Low, Apart, `S : RelapseInCalm` at `s`, `hE` from `s` | PROVED: contradiction; `relapseInEpochs` |
| `relapseIn_sunk_ends` | Open, Ten, Low, Apart, Hues, `S : RelapseInSunk` at `s`, `hE` from `s` | PROVED: contradiction; `relapseInEpochs` |
| `RelapseInLift.not_kept` | `L : RelapseInLift` at `t`, Duo | PROVED: not `JammedOldKept` at `t`, for any `k` |
| `RelapseInLift.calm` | `L : RelapseInLift`, Duo, `h : Jammed`, `tl`, `tl'` (both leaders have their ends as targets) | PROVED: `RelapseInCalm` |
| `RelapseInLift.sunk` | `L : RelapseInLift`, Duo, `h : Jammed`, `hz` (the target of `l'` is `Below`) | PROVED: `RelapseInSunk` |
| `RelapseInCalm.next` | `S : RelapseInCalm` at `t`, Duo | PROVED: the same at `t + 1`, or `RelapseInUp` with `d` strictly above `X` |
| `RelapseInSunk.next` | `S : RelapseInSunk` at `t`, Open, Now, Ten, Apart, Hues | PROVED: the same at `t + 1`, or `RelapseInUp` with `d` strictly above `X` |
| `RelapseInSunk.level` | `S : RelapseInSunk`, Duo, Ten, Apart, Hues, Leads, `hS` (`p` has a good view) | PROVED: `l'` is exactly at `(b', X)`, the view is a service of level `X`, and no view of `p` is final |
| `relapseIn_order` | `tm : Team`, `od : InOrder` under `X`, `hodd` (`n` even), `hd` (`d` is on a follower column), `xd` (`d` is at `X`) | PROVED: no leader is above `X`, place and target; each follower rests on `X` or on its row, or goes down with its leader at its signal and `Clear` |
| `relapseIn_of_order` | Duo, `tm : Team`, `od : InOrder` under `X` for `x`, `y`, `hd` (`d` is a follower), `xd` (`x d` is at `X`), `xc` (`x d` is on the column of `d`), `hx`, `hy` (`x`, `y` are the places and targets at `t` but for `d`), `up` (`d` is not under `X`, its target above) | PROVED: `RelapseInUp` at `t` |
| `RelapseInUp.go` | Up, Open, Now, Ten, Apart, Gone | PROVED: Up and Gone at `t + 1` |
| `RelapseInUp.next` | Up, Open, Now, Ten, Apart, `h1`, `h2` (no leader is above `X` at `t + 1`, place and target) | PROVED: Up at `t + 1` |
| `RelapseInUp.d_next` | Up, Open, Now, Ten, Apart | PROVED: `d` is not under `X` at `t + 1`, its target above `X`; and it is strictly above `X` if it was |
| `RelapseInUp.set_next` | Up, Open, Now, Ten, Apart, `hf` (`f` is a follower) | PROVED: on or under its row `f` stays so; at `X` it stays so, or it looks and is called down |
| `RelapseInUp.look` | Up, Open, Now, Ten, Apart, `hi` (`i` is a follower), `hl` (`i` looks) | PROVED: `i` keeps its height, or reads a last signal near `X + m`, `m ≠ 0`, or is another one than `d` and is called down by a leader inside |
| `RelapseInUp.blind` | Up, Duo, Ten, Apart, Gone, Leads | PROVED: no good view |
| `RelapseInUp.no_service` | Up, Duo, Ten, Team, Gone, Leads, `hI` (a view of `p` is a service) | PROVED: contradiction |
| `RelapseInUp.no_final` | Up, Duo, Apart, Team, Gone, Leads, `hF` (a view of `p` is final) | PROVED: contradiction |
| `RelapseInUp.final` | Up, Duo, Apart, Team, Leads, `hF` | PROVED: the level is above `X + 1`, and all followers are on their rows under it |
| `RelapseInUp.no_home`, `RelapseInUp.leads` | Up, Duo; the second Leads | PROVED: no homecoming; `p` is not above `X` |
| `RelapseInUp.two` | Up, Duo, Ten, `hb` (`β` is a base) | PROVED: a settled follower in the half of `β` that is neither `d` nor a given `i` |
| `relapseIn_four` | Duo, Ten, `hb` (`β` is a base) | PROVED: a follower in the half of `β` that is none of three given robots |
| `relapseIn_seen` | Duo, Team, Leads, `hq` (`q` is in the view of `p`), `hf` (`q` is on a follower column) | PROVED: `q` is a follower with its place and colour |
| `relapseIn_off` | `h` (`f` is settled), `lo`, `hi` (`X < Y ≤ X + 1/3`) | PROVED: `f` is not at `Y`, nor on its row under `Y` |
| `relapseIn_row`, `relapseIn_int`, `relapseIn_row_int`, `relapseIn_near_mix`, `relapseIn_le_mix` | none; `m0`, `h`, `le`; `h`; `b0`, `b1`, `h`, `h'`; `b0`, `b1`, `h`, `h'` | PROVED: arithmetic of rows and of points on a segment |
| `RelapseInUp.symm`, `RelapseInLift.symm`, `RelapseInLeft.symm` | the state named | PROVED: the same with the leaders exchanged |
| `RelapseInRow`, `RelapseInSet`, `RelapseInDown`, `RelapseInUp`, `RelapseInCalm`, `RelapseInSunk`, `RelapseInLift`, `RelapseInLeft`, `HomeRelapseIn`, and the numbers `relapseInUpEpochs`, `relapseInEpochs`, `relapseInLeftEpochs`, `homeRelapseInEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **What follows a `RelapseIn`**, item (1): neither over in time, nor a number that falls from relapse to relapse, nor an admitted run with relapses for ever.  So `JammedFlat` with a target at least `δ / α` above `X` stays open, and so does every `RelapseUp`.  If a follower does not rest on `X` at the relapse, nothing is said of `l`.
* **`JammedOldKept` does not hold**, item (2), with the going leader as `l'`: a follower of the half of `l'` does not rest on `X`; or the target of `l` is above `X`; or no follower of the half of `l` is on or under its row with place and target, and two followers do not rest on `X`, or the only one goes up or is not the nearest of its half.
  Of these cases only `RelapseInLift` with `n ≥ 10` is closed.  So these stay open for `Jammed` with a follower that has an old target:
  **`n = 8`**, all of them; **a leader that goes straight up**, by any height, also with only one follower off `X`; **the only follower off `X` goes up, but starts under `X`** (from its row or from between); **the only follower off `X` goes down, but is not the nearest of its half, or is in the half of `l'`**; **two or more followers off `X`**.
* **Whether the states that `RelapseLeft` takes out occur**, item (3): not settled; nor whether those that `RelapseInLeft` takes out occur, nor whether `RelapseInLeft`, `RelapseIn` or `HomeRelapseIn` occurs.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeRelapseIn` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* `HomeRelapseIn`, like `HomeRelapse`, speaks of all states up to `T₁`, and its new part only of those with `Apart` and `Free`; only `RelapseInLeft` is a condition on one state.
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

namespace SevenLastHomeOutRelapseIn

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
open SevenLastHomeOutStale (own_at sig_facts sig_eq half_or tgt_line)
open SevenLastHomeOutSkewed (lead_ne foll_ne)
open SevenLastHomeOutHalf (Free view_exact rowOf_sub near_final lead_col apart_symm steepMoves)
open SevenLastHomeOutAjar
open SevenLastHomeOutJarred
open SevenLastHomeOutJammed
open SevenLastHomeOutJammedOld
open SevenLastHomeOutRelapse

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g i j k p : Fin w.1.n}
  {s t τ T T₁ N J : ℕ} {B X Y Z β γ y : ℝ} {a : Fin w.1.m}

/-! ## 1. Heights -/

/-- The row of a follower, with its rank. -/
theorem relapseIn_row (X : ℝ) (f : Fin w.1.n) : rowOf w.1.col X f = X - ((rk (palette w.1.col) (w.1.col f) : ℤ) : ℝ) - 1 / 2 := by
  unfold rowOf row; push_cast; ring

/-- A height near `X + m`, for an integer `m ≠ 0`, that is not above `X`: then `m ≤ -1` (so it is at least `3/4` under `X`). -/
theorem relapseIn_int {m : ℤ} (m0 : m ≠ 0) (h : |y - (X + m)| ≤ 1 / 4) (le : y ≤ X) : (m : ℝ) ≤ -1 := by
  have h1 := (abs_le.1 h).1
  have h2 : (m : ℝ) < 1 := by linarith
  have h3 : m < 1 := by exact_mod_cast h2
  exact_mod_cast (by omega : m ≤ -1)

/-- No row is near `X + m` for an integer `m`. -/
theorem relapseIn_row_int {m : ℤ} (h : |rowOf w.1.col X f - (X + m)| ≤ 1 / 4) : False := by
  rw [relapseIn_row] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  generalize (rk (palette w.1.col) (w.1.col f) : ℤ) = q at h1 h2
  have h3 : ((q + m : ℤ) : ℝ) < 0 := by push_cast; linarith
  have h4 : (-1 : ℝ) < ((q + m : ℤ) : ℝ) := by push_cast; linarith
  have h5 : q + m < 0 := by exact_mod_cast h3
  have h6 : -1 < q + m := by exact_mod_cast h4
  omega

/-- Four followers in each half for `n ≥ 10`: one is none of three given ones. -/
theorem relapseIn_four (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hb : Base w.1.n β) (i j k : Fin w.1.n) : ∃ f, InHalf r α c β f ∧ f ≠ i ∧ f ≠ j ∧ f ≠ k := by
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hr : (10 : ℝ) ≤ w.1.n := by exact_mod_cast n10
  have pick : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ f, InHalf r α c β f ∧ |(plc r α c 0 f).1 - β| = d := by
    intro d d1 d4
    have d1' : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have d4' : (d : ℝ) ≤ 4 := by exact_mod_cast d4
    have main : ∀ i : ℕ, ∀ hi : i < w.1.n, ((i : ℝ) - half w.1.n = β + d ∧ β = -half w.1.n ∨ (i : ℝ) - half w.1.n = β - d ∧ β = half w.1.n) →
        ∃ f, InHalf r α c β f ∧ |(plc r α c 0 f).1 - β| = d := by
      intro i hi h
      have he : ((e (e.symm ⟨i, hi⟩) : ℕ) : ℝ) = i := by rw [Equiv.apply_symm_apply]
      have hf : Fo r α c (e.symm ⟨i, hi⟩) := by
        refine (Settle.inner_iff D.n5 (D.cells 0)).2 ?_
        rw [he, base_even D.even]
        rintro (h1 | h1) <;> rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> linarith
      have hx := Settle.inner_at D.n5 (D.cells 0) hf
      rw [he] at hx
      refine ⟨_, ⟨hf, ?_⟩, ?_⟩
      · unfold Own
        rw [hx]
        rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2]; nlinarith
        · rw [h2]; nlinarith
      · rw [hx]
        rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, add_sub_cancel_left, abs_of_nonneg (by linarith)]
        · rw [h2, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by linarith)]
    rcases (base_even D.even).1 hb with h2 | h2
    · refine main (w.1.n - 1 - d) (by omega) (.inr ⟨?_, h2⟩)
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), h2, hh]; push_cast; ring
    · exact main d (by omega) (.inl ⟨by rw [h2]; ring, h2⟩)
  obtain ⟨f₁, a1, c1⟩ := pick 1 le_rfl (by omega)
  obtain ⟨f₂, a2, c2⟩ := pick 2 (by omega) (by omega)
  obtain ⟨f₃, a3, c3⟩ := pick 3 (by omega) (by omega)
  obtain ⟨f₄, a4, c4⟩ := pick 4 (by omega) le_rfl
  have n12 : f₁ ≠ f₂ := fun h => by rw [h, c2] at c1; norm_num at c1
  have n13 : f₁ ≠ f₃ := fun h => by rw [h, c3] at c1; norm_num at c1
  have n14 : f₁ ≠ f₄ := fun h => by rw [h, c4] at c1; norm_num at c1
  have n23 : f₂ ≠ f₃ := fun h => by rw [h, c3] at c2; norm_num at c2
  have n24 : f₂ ≠ f₄ := fun h => by rw [h, c4] at c2; norm_num at c2
  have n34 : f₃ ≠ f₄ := fun h => by rw [h, c4] at c3; norm_num at c3
  by_contra no
  push Not at no
  have o1 := no f₁ a1
  have o2 := no f₂ a2
  have o3 := no f₃ a3
  have o4 := no f₄ a4
  by_cases h1 : f₁ = i
  · have m2 : f₂ ≠ i := fun h => n12 (h1.trans h.symm)
    have m3 : f₃ ≠ i := fun h => n13 (h1.trans h.symm)
    have m4 : f₄ ≠ i := fun h => n14 (h1.trans h.symm)
    by_cases h2 : f₂ = j
    · exact n34 ((o3 m3 fun h => n23 (h2.trans h.symm)).trans (o4 m4 fun h => n24 (h2.trans h.symm)).symm)
    · have k2 := o2 m2 h2
      by_cases h3 : f₃ = j
      · exact n24 (k2.trans (o4 m4 fun h => n34 (h3.trans h.symm)).symm)
      · exact n23 (k2.trans (o3 m3 h3).symm)
  by_cases h1' : f₁ = j
  · have m2 : f₂ ≠ j := fun h => n12 (h1'.trans h.symm)
    have m3 : f₃ ≠ j := fun h => n13 (h1'.trans h.symm)
    have m4 : f₄ ≠ j := fun h => n14 (h1'.trans h.symm)
    by_cases h2 : f₂ = i
    · exact n34 ((o3 (fun h => n23 (h2.trans h.symm)) m3).trans (o4 (fun h => n24 (h2.trans h.symm)) m4).symm)
    · have k2 := o2 h2 m2
      by_cases h3 : f₃ = i
      · exact n24 (k2.trans (o4 (fun h => n34 (h3.trans h.symm)) m4).symm)
      · exact n23 (k2.trans (o3 h3 m3).symm)
  have k1 := o1 h1 h1'
  have r2 : f₂ = i ∨ f₂ = j := by by_contra h; push Not at h; exact n12 (k1.trans (o2 h.1 h.2).symm)
  have r3 : f₃ = i ∨ f₃ = j := by by_contra h; push Not at h; exact n13 (k1.trans (o3 h.1 h.2).symm)
  have r4 : f₄ = i ∨ f₄ = j := by by_contra h; push Not at h; exact n14 (k1.trans (o4 h.1 h.2).symm)
  rcases r2 with h2 | h2 <;> rcases r3 with h3 | h3 <;> rcases r4 with h4 | h4 <;> first
    | exact n23 (h2.trans h3.symm)
    | exact n24 (h2.trans h4.symm)
    | exact n34 (h3.trans h4.symm)

/-! ## 2. The state: one follower goes up from `X`, all else is at `X` or under it -/

/-- The follower `f` is on or under its row, place and target. -/
def RelapseInRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop := (plc r α c t f).2 ≤ rowOf w.1.col X f ∧ (tgt r α c t f).2 ≤ rowOf w.1.col X f

/-- The follower `f` is **settled**: it rests on `X`, or it is on or under its row. -/
def RelapseInSet (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop := At r α c X t f ∨ RelapseInRow r α c X t f

/-- The follower `f` does not go up, or place and target are within `1/4` of `X + m` for one integer `m`. -/
def RelapseInDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  (tgt r α c t f).2 ≤ (plc r α c t f).2 ∨ ∃ m : ℤ, |(plc r α c t f).2 - (X + m)| ≤ 1 / 4 ∧ |(tgt r α c t f).2 - (X + m)| ≤ 1 / 4

/-- **The follower `d` goes up from `X`, and no other robot is above `X`**: `d` is not under `X` and its target is above `X`; all other robots are not above `X`, place and target; and in each half at most one follower but `d` is not settled, it does not go up
(but for a last signal), and the nearer ones but `d` are on or under their rows. -/
structure RelapseInUp (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : Fo r α c d
  up : X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2
  le : ∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 ≤ X ∧ (tgt r α c t f).2 ≤ X
  half : ∀ β, Base w.1.n β → ∀ g, InHalf r α c β g → g ≠ d → ¬ RelapseInSet r α c X t g → RelapseInDown r α c X t g ∧
    ∀ f, InHalf r α c β f → f ≠ d → f ≠ g → RelapseInSet r α c X t f ∧ (|colOf e f - β| < |colOf e g - β| → RelapseInRow r α c X t f)
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X
  lead' : (plc r α c t l').2 ≤ X ∧ (tgt r α c t l').2 ≤ X

theorem RelapseInUp.symm (S : RelapseInUp r α c e l l' X d t) : RelapseInUp r α c e l' l X d t := ⟨S.foll, S.up, S.le, S.half, S.lead', S.lead⟩

theorem RelapseInUp.leads (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) : (plc r α c t p).2 ≤ X := by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [S.lead.1, S.lead'.1]

/-- A settled follower is not on a level a little above `X`, nor on its row under it. -/
theorem relapseIn_off (h : RelapseInSet r α c X t f) (lo : X < Y) (hi : Y ≤ X + 1 / 3) : (plc r α c t f).2 ≠ Y ∧ (plc r α c t f).2 ≠ rowOf w.1.col Y f := by
  have h1 := rowOf_le w.1.col Y f
  have h2 := rowOf_sub (w := w) Y X f
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; exact ⟨lo.ne, fun k => by linarith⟩
  · exact ⟨fun k => by linarith, fun k => by linarith⟩

/-- **A settled follower in each half** that is neither `d` nor a given `i`, for `n ≥ 10`. -/
theorem RelapseInUp.two (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hb : Base w.1.n β) (i : Fin w.1.n) :
    ∃ f, InHalf r α c β f ∧ f ≠ d ∧ f ≠ i ∧ RelapseInSet r α c X t f := by
  obtain ⟨f, hf, fd, fi, -⟩ := relapseIn_four D n10 hb d i i
  by_cases h : RelapseInSet r α c X t f
  · exact ⟨f, hf, fd, fi, h⟩
  obtain ⟨g, hg, gd, gi, gf⟩ := relapseIn_four D n10 hb d i f
  exact ⟨g, hg, gd, gi, ((S.half β hb f hf fd h).2 g hg gd gf).1⟩

/-- No homecoming. -/
theorem RelapseInUp.no_home (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h1, h2, β, p, hp, ne⟩
  have h3 := h1 d (D.inner t S.foll)
  obtain ⟨⟨h4, -⟩, h5⟩ := h2 β p hp
  have h6 := S.leads D hp
  have hb : β ≠ 0 := by
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [D.b0, D.b0']
  exact ne (offs_inj hb ((le_antisymm (by linarith [S.up.1]) h4).trans (offs_base hb).symm))

/-- The robots that a view shows as followers. -/
theorem relapseIn_seen (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) {q : (ℝ × ℝ) × Fin w.1.m} (hq : q ∈ seenBy w.1.col (plc r α c t) p a)
    (hf : Foll w.1.n q.1.1) : ∃ j, q = (plc r α c t j, w.1.col j) ∧ Fo r α c j := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  have hj : Foll w.1.n (plc r α c t j).1 := hf
  have ne : j ≠ p := fun h => tm.not_foll hp (h ▸ hj)
  exact ⟨j, by simp [ne], D.inner 0 (inner_of tm hj)⟩

/-- **In a final view all followers are exactly on their rows**, and the level is above `X + 1`. -/
theorem RelapseInUp.final (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p)
    (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : X + 1 < Z ∧ ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col Z f := by
  have hZ : X + 1 < Z := by
    have h1 := (abs_le.1 (near_final D hp hF S.foll)).2
    have h2 := rowOf_le w.1.col Z d
    linarith [S.up.1]
  refine ⟨hZ, fun f hf => ?_⟩
  by_contra off
  obtain ⟨β', q, hq, qp⟩ : ∃ β' q, Leads (plc r α c t) β' q ∧ q ≠ p := by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨b', l', D.lead' t, (lead_ne D).symm⟩
    · exact ⟨b, l, D.lead t, lead_ne D⟩
  have no : ¬ ∃ s ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n s.1.1 ∧ s.2 = w.1.col q := by
    rintro ⟨s, hs, sf, sc⟩
    obtain ⟨j, rfl, hj⟩ := relapseIn_seen D tm hp hs sf
    exact A.2 j hj (sc.trans (lead_col D A hq))
  have hZ' := S.leads D hq
  have fp : f ≠ p := fun h => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [(foll_ne D hf).1 h, (foll_ne D hf).2 h]
  rcases hF.2 β' hq.1 _ (SevenSeenInside.mem_seenBy qp) hq.2 with ⟨h, -⟩ | h | ⟨-, -, -, s, hs, sf, sc, -⟩ | ⟨h, -⟩
  · exact no h
  · have h : plc r α c t q = (β', Z) := h
    rw [h] at hZ'
    have : Z ≤ X := hZ'
    linarith
  · exact no ⟨s, hs, sf, sc⟩
  · exact off (h _ (SevenSeenInside.mem_seenBy fp) (D.inner t hf).foll)

/-- **Once `d` is above `X`, no leader reads a final phase**: a follower of the colour of `d` is not above `X`. -/
theorem RelapseInUp.no_final (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (gt : X < (plc r α c t d).2)
    (hp : Leads (plc r α c t) β p) (hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z) : False := by
  obtain ⟨-, F⟩ := S.final D A tm hp hF
  obtain ⟨g, hg, gd, cg⟩ := twin D A S.foll
  have h1 := F d S.foll
  have h2 := F g hg
  have h3 : rowOf w.1.col Z g = rowOf w.1.col Z d := by unfold rowOf; rw [cg]
  linarith [(S.le g hg gd).1]

/-- **Once `d` is above `X`, no leader reads a service.** -/
theorem RelapseInUp.no_service (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (tm : Team (plc r α c t) w.1.col e) (gt : X < (plc r α c t d).2)
    (hp : Leads (plc r α c t) β p) (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Y) : False := by
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have lo : X < Y := by
    refine gt.trans_le ?_
    have h1 := rowOf_le w.1.col Y d
    rcases (Sv.foll d (D.inner t S.foll).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
    · exact h.le
    · rw [h]; linarith
    · exact h
  have hi : Y ≤ X + 1 / 3 := by
    obtain ⟨g, hg, ho, s, -, s0, s1, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
    have hg0 : Fo r α c g := D.inner 0 (inner_of tm hg)
    have h := sig_facts (H := Y) D (f := g) ⟨hg0, by rwa [D.column t hg0] at ho⟩
    rw [sig_eq D hg0] at ex
    have h2 := S.lead.1
    rw [ex] at h2
    have h2 : Y + s * ((signalFor w.1.col (plc r α c 0) b Y g).2 - Y) ≤ X := h2
    nlinarith [h.2.1, h.2.2.1]
  obtain ⟨f, hf, fd, -, sf⟩ := S.two D n10 (D.lead 0).1 d
  obtain ⟨g, hg, gd, gf, sg⟩ := S.two D n10 (D.lead 0).1 f
  have call : ∀ f, InHalf r α c b f → RelapseInSet r α c X t f → plc r α c t l = signalFor w.1.col (plc r α c t) b Y f := by
    intro f hf sf
    obtain ⟨n1, n2⟩ := relapseIn_off sf lo hi
    rcases (Sv.foll f (D.inner t hf.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β', q, hq, ho, hs, -⟩
    · exact absurd h n1
    · exact absurd h n2
    · rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · rw [D.column t hf.1] at ho
        exact (jammedOld_halves D hf ⟨hf.1, ho⟩).elim
  have one : ∀ P : ℝ × ℝ, onWay b Y P 1 = P := fun P => by unfold onWay; ext <;> simp
  refine gf ((ray_one (Ξ := Y) (s := 1) (s' := 1) tm (D.lead t).1 (D.inner t hf.1).foll (own_at D hf) (D.inner t hg.1).foll (own_at D hg) one_pos le_rfl zero_le_one le_rfl ?_).2).symm
  rw [one, one, ← call f hf sf, ← call g hg sg]

/-- **Once `d` is above `X`, no leader has a good view.** -/
theorem RelapseInUp.blind (S : RelapseInUp r α c e l l' X d t) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') (gt : X < (plc r α c t d).2)
    (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := fun hS => by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, -, -, Y, hI | hF⟩ := hS
  · exact S.no_service D n10 tm gt hp hI
  · exact S.no_final D A tm gt hp hF

/-! ## 3. One look of a follower -/

/-- **One look of a follower.**  It stays; or it has read a final phase, near a height `X + m`, `m ≠ 0` an integer; or a leader calls it.  Then it is not `d`, it goes down, the leader is inside; and if it was at `X`, all others of its half but `d` are settled, the
nearer ones on or under their rows. -/
theorem RelapseInUp.look (S : RelapseInUp r α c e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨
      (∃ m : ℤ, m ≠ 0 ∧ |(plc r α c t i).2 - (X + m)| ≤ 1 / 4 ∧ |(tgt r α c (t + 1) i).2 - (X + m)| ≤ 1 / 4) ∨
      (i ≠ d ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2 ∧ (∃ β p, Leads (plc r α c t) β p ∧ InHalf r α c β i ∧ offs β (plc r α c t p).1 < 0) ∧
        ((plc r α c t i).2 = X → ∀ β, Base w.1.n β → InHalf r α c β i → ∀ f, InHalf r α c β f → f ≠ d → f ≠ i →
          RelapseInSet r α c X t f ∧ (|colOf e f - β| < |colOf e i - β| → RelapseInRow r α c X t f))) := by
  have D := O.duo
  have hi' := D.inner t hi
  have hH := S.no_home D
  obtain ⟨e0, -, hT⟩ := D.look hl
  -- `d` looks only above `X`
  have dgt : i = d → X < (plc r α c t d).2 := fun h => by
    subst h; rw [← e0]; exact S.up.2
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
      have ow := V.own.1
      have WX : X < W := by
        by_cases id' : i = d
        · have h1 := dgt id'
          subst id'
          have h2 := (abs_le.1 ow).2
          have h3 : row W (rk (palette w.1.col) (w.1.col l)) ≤ W := by unfold row; have : (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col l) : ℝ) := Nat.cast_nonneg _; linarith
          have h4 : row W (rk (palette w.1.col) (w.1.col l)) ≤ W - 1 / 2 := by unfold row; have : (0 : ℝ) ≤ (rk (palette w.1.col) (w.1.col l) : ℝ) := Nat.cast_nonneg _; linarith
          linarith
        · have h1 := view_exact D A V S.foll (Ne.symm id')
          have h2 := rowOf_le w.1.col W d
          linarith [S.up.1]
      obtain ⟨j, hj, jd, ji, sj⟩ := S.two D n10 (D.lead 0).1 i
      have e1 := view_exact D A V hj.1 ji
      have pj : (plc r α c t j).2 = X := by
        rcases sj with h | ⟨h, -⟩
        · exact h.1
        · have := rowOf_sub (w := w) W X j
          linarith
      rw [pj] at e1
      have key : row W (rk (palette w.1.col) (w.1.col l)) = X + (((rk (palette w.1.col) (w.1.col j) : ℤ) - rk (palette w.1.col) (w.1.col l) : ℤ) : ℝ) := by
        rw [e1]; unfold rowOf row; push_cast; ring
      rw [key] at ow ez
      refine ⟨_, fun h => A.2 j hj.1 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (by omega)), ow, ?_⟩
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
    have hΞ : Ξ ≤ X + 1 / 3 := by linarith [S.leads D hp]
    have hc := D.cells t
    have fol : ∀ {j}, Fo r α c j → Fol e j := fun hj => (SevenRowGroups.fol_iff D.n5 hc).2 (D.inner t hj)
    have at' : ∀ {j}, Fo r α c j → (plc r α c t j).1 = colOf e j := fun hj => SevenRowGroups.at_col D.n5 hc (fol hj)
    have mem : ∀ {j}, InHalf r α c β j → SevenPoor.In e β j := fun hj => ⟨fol hj.1, by rw [← at' hj.1]; exact own_at D hj⟩
    have hib : InHalf r α c β i := ⟨hi, by rwa [D.column t hi] at own⟩
    have rest' : ∀ g, InHalf r α c β g → g ≠ i → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g := fun g hg gi => rest g (D.inner t hg.1).foll (own_at D hg) gi
    have C : SevenPoor.Called e w.1.col (plc r α c t) β i Ξ κ := ⟨hp.1, mem hib, k1, k2, ⟨p, hp, by rw [← at' hi]; exact hs⟩, fun g gi hg => by
      have hg' := (SevenRowGroups.fol_iff D.n5 hc).1 hg.1
      exact rest g hg'.foll (by rw [SevenRowGroups.at_col D.n5 hc hg.1]; exact hg.2) gi⟩
    have low : Ξ ≤ X := by
      by_contra h
      obtain ⟨f, hf, -, fi, sf⟩ := S.two D n10 hp.1 i
      obtain ⟨n1, n2⟩ := relapseIn_off sf (not_le.1 h) hΞ
      exact (rest' f hf fi).elim n1 n2
    refine ⟨fun h => ?_, h3, ⟨β, p, hp, hib, s1⟩, fun iX β₁ hβ₁ hi₁ f hf fd fi => ?_⟩
    · have := dgt h
      subst h
      linarith
    obtain rfl : β₁ = β := own_unique hβ₁ hp.1 ⟨e i, (e i).2, Settle.inner_at D.n5 (D.cells 0) hi⟩ hi₁.2 hib.2
    obtain rfl : X = Ξ := le_antisymm (iX ▸ h1) low
    have near : |colOf e f - β₁| < |colOf e i - β₁| → (plc r α c t f).2 = rowOf w.1.col X f := fun lt => SevenLooseHalves.rows_of_call tm (by omega) D.even hc C hT mv (mem hf) lt
    have hrow : RelapseInSet r α c X t f → |colOf e f - β₁| < |colOf e i - β₁| → RelapseInRow r α c X t f := fun sf lt => sf.resolve_left fun k => by
      have h4 := near lt
      rw [k.1] at h4
      linarith [rowOf_le w.1.col X f]
    suffices sf : RelapseInSet r α c X t f from ⟨sf, hrow sf⟩
    by_contra nf
    obtain ⟨dn, K⟩ := S.half β₁ hβ₁ f hf fd nf
    have id' : i ≠ d := fun h => by have := dgt h; subst h; linarith
    have ni : ¬ |colOf e i - β₁| < |colOf e f - β₁| := fun lt => by
      have h4 := ((K i hib id' (Ne.symm fi)).2 lt).1
      linarith [rowOf_le w.1.col X i]
    have pf := near (lt_of_le_of_ne (not_lt.1 ni) fun h => fi (SevenRowGroups.dist_inj D.n5 D.even hβ₁ h))
    rcases dn with h | ⟨m, h, -⟩
    · exact nf (.inr ⟨pf.le, h.trans pf.le⟩)
    · rw [pf] at h; exact relapseIn_row_int h

/-! ## 4. One event -/

/-- A way between two heights near one height stays near. -/
theorem relapseIn_near_mix {u v z : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : |u - z| ≤ 1 / 4) (h' : |v - z| ≤ 1 / 4) : |u + β * (v - u) - z| ≤ 1 / 4 := by
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨a3, a4⟩ := abs_le.1 h'
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 a4), mul_nonneg b0 (sub_nonneg.2 a3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a2)]

/-- A way between two heights not above `z` is not above `z`. -/
theorem relapseIn_le_mix {u v z : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : u ≤ z) (h' : v ≤ z) : u + β * (v - u) ≤ z := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]

/-- **One event for the follower `d`**: it stays strictly above `X` if it was, and its target too. -/
theorem RelapseInUp.d_next (S : RelapseInUp r α c e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') :
    (X ≤ (plc r α c (t + 1) d).2 ∧ X < (tgt r α c (t + 1) d).2) ∧ (X < (plc r α c t d).2 → X < (plc r α c (t + 1) d).2) := by
  have D := O.duo
  obtain ⟨u1, u2⟩ := S.up
  rcases D.one t d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · have e3 : (plc r α c (t + 1) d).2 = (plc r α c t d).2 + γ * ((tgt r α c t d).2 - (plc r α c t d).2) := by rw [e1]; rfl
    rw [e2, e3]
    refine ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 u2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1)], u2⟩, fun h => ?_⟩
    rcases b0.eq_or_lt with rfl | b0'
    · linarith
    · nlinarith [mul_pos b0' (sub_pos.2 u2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h.le)]
  · have gt : X < (plc r α c t d).2 := by rw [← e0]; exact u2
    rw [e1]
    refine ⟨⟨u1, ?_⟩, id⟩
    rcases S.look O ht n10 A S.foll hl with h | ⟨m, m0, h, h'⟩ | ⟨h, -⟩
    · rw [h]; exact gt
    · have h1 := (abs_le.1 h).2
      have h2 : (-1 : ℝ) < m := by linarith
      have h3 : -1 < m := by exact_mod_cast h2
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith [(abs_le.1 h').1]
    · exact absurd rfl h

/-- **One event for a settled follower**: it is settled again, or it was at `X` and a leader called it. -/
theorem RelapseInUp.set_next (S : RelapseInUp r α c e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') (hf : Fo r α c f) :
    (RelapseInRow r α c X t f → RelapseInRow r α c X (t + 1) f) ∧ (At r α c X t f → At r α c X (t + 1) f ∨ (r.Looks t f ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2 ∧
      (∃ β p, Leads (plc r α c t) β p ∧ InHalf r α c β f ∧ offs β (plc r α c t p).1 < 0) ∧ ∀ β, Base w.1.n β → InHalf r α c β f → ∀ g, InHalf r α c β g → g ≠ d → g ≠ f →
          RelapseInSet r α c X t g ∧ (|colOf e g - β| < |colOf e f - β| → RelapseInRow r α c X t g))) := by
  have D := O.duo
  constructor
  · rintro ⟨h1, h2⟩
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · unfold RelapseInRow; rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 h1 h2, h2⟩
    unfold RelapseInRow; rw [e1]
    refine ⟨h1, ?_⟩
    rcases S.look O ht n10 A hf hl with h | ⟨m, -, h, h'⟩ | ⟨-, h, -⟩
    · rw [h]; exact h1
    · rw [relapseIn_row] at h1 ⊢
      generalize (rk (palette w.1.col) (w.1.col f) : ℤ) = q at h1 ⊢
      have h3 := (abs_le.1 h).1
      have h4 := (abs_le.1 h').2
      have h5 : ((q + m : ℤ) : ℝ) < 0 := by push_cast; linarith
      have h6 : q + m < 0 := by exact_mod_cast h5
      have h7 : ((q + m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : q + m ≤ -1)
      push_cast at h7
      linarith
    · exact h.trans h1
  · intro hA
    by_cases st : r.Looks t f → (tgt r α c (t + 1) f).2 = (plc r α c t f).2
    · exact .inl (SevenLastHomeOutHalf.rest_next D hA st)
    push Not at st
    obtain ⟨hl, ne⟩ := st
    right
    rcases S.look O ht n10 A hf hl with h | ⟨m, m0, h, -⟩ | ⟨-, h, h', h''⟩
    · exact absurd h ne
    · exfalso
      have h1 := relapseIn_int m0 h hA.1.le
      rw [hA.1] at h
      linarith [(abs_le.1 h).2]
    · exact ⟨hl, h, h', h'' hA.1⟩

/-- **One event**, if no leader goes above `X`. -/
theorem RelapseInUp.next (S : RelapseInUp r α c e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n10 : 10 ≤ w.1.n) (A : Apart r α c l l')
    (h1 : (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X) (h2 : (plc r α c (t + 1) l').2 ≤ X ∧ (tgt r α c (t + 1) l').2 ≤ X) : RelapseInUp r α c e l l' X d (t + 1) := by
  have D := O.duo
  have set_or : ∀ {f}, Fo r α c f → RelapseInSet r α c X t f → RelapseInSet r α c X (t + 1) f ∨ (At r α c X t f ∧ r.Looks t f) := fun hf h => by
    rcases h with h | h
    · rcases (S.set_next O ht n10 A hf).2 h with k | k
      · exact .inl (.inl k)
      · exact .inr ⟨h, k.1⟩
    · exact .inl (.inr ((S.set_next O ht n10 A hf).1 h))
  refine ⟨S.foll, (S.d_next O ht n10 A).1, fun f hf fd => ?_, fun β hβ g hg gd ng => ?_, h1, h2⟩
  · obtain ⟨u1, u2⟩ := S.le f hf fd
    rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    rw [e1]
    refine ⟨u1, ?_⟩
    rcases S.look O ht n10 A hf hl with h | ⟨m, m0, h, h'⟩ | ⟨-, h, -⟩
    · rw [h]; exact u1
    · linarith [relapseIn_int m0 h u1, (abs_le.1 h').2]
    · exact h.trans u1
  by_cases sg : RelapseInSet r α c X t g
  · rcases sg with h | h
    swap
    · exact absurd (.inr ((S.set_next O ht n10 A hg.1).1 h)) ng
    rcases (S.set_next O ht n10 A hg.1).2 h with k | ⟨hl, k1, -, k2⟩
    · exact absurd (.inl k) ng
    have e1 := (D.look hl).2.1
    refine ⟨.inl (by rw [e1]; exact k1), fun f hf fd fg => ?_⟩
    obtain ⟨a1, a2⟩ := k2 β hβ hg f hf fd fg
    refine ⟨(set_or hf.1 a1).resolve_right fun h => fg (looks_same h.2 hl), fun lt => (S.set_next O ht n10 A hf.1).1 (a2 lt)⟩
  obtain ⟨dn, K⟩ := S.half β hβ g hg gd sg
  refine ⟨?_, fun f hf fd fg => ?_⟩
  · rcases D.one t g with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · unfold RelapseInDown
      have e3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
      rw [e3, e2]
      rcases dn with h | ⟨m, h, h'⟩
      · exact .inl (by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)])
      · exact .inr ⟨m, relapseIn_near_mix b0 b1 h h', h'⟩
    · unfold RelapseInDown
      rw [e1]
      rcases S.look O ht n10 A hg.1 hl with h | ⟨m, -, h, h'⟩ | ⟨-, h, -⟩
      · exact .inl h.le
      · exact .inr ⟨m, h, h'⟩
      · exact .inl h
  · obtain ⟨a1, a2⟩ := K f hf fd fg
    refine ⟨?_, fun lt => (S.set_next O ht n10 A hf.1).1 (a2 lt)⟩
    rcases a1 with h | h
    · rcases (S.set_next O ht n10 A hf.1).2 h with k | ⟨-, -, -, k⟩
      · exact .inl k
      · exact absurd (k β hβ hf g hg gd (Ne.symm fg)).1 sg
    · exact .inr ((S.set_next O ht n10 A hf.1).1 h)

/-! ## 5. Once `d` is above `X`: over in time -/

/-- **One event once `d` is above `X`**: the same state, for no leader has a good view. -/
theorem RelapseInUp.go (S : RelapseInUp r α c e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') (gt : X < (plc r α c t d).2) :
    RelapseInUp r α c e l l' X d (t + 1) ∧ X < (plc r α c (t + 1) d).2 := by
  have key : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Opn r α c e b b' l l' T → Apart r α c l l' → RelapseInUp r α c e l l' X d t → (plc r α c (t + 1) l').2 ≤ X ∧ (tgt r α c (t + 1) l').2 ≤ X := by
    intro b b' l l' O A S
    have D := O.duo
    obtain ⟨u1, u2⟩ := S.lead'
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]; exact ⟨u1, (D.bad_mono hl ⟨S.no_home D, S.blind D n10 A gt (D.lead' t)⟩).2.trans u1⟩
  exact ⟨S.next O ht n10 A (key O.symm (apart_symm A) S.symm) (key O A S), (S.d_next O ht n10 A).2 gt⟩

/-- The epochs of `relapseIn_up_ends`. -/
def relapseInUpEpochs (J N : ℕ) : ℕ := 1 + jammedOldBlind J N

/-- **The follower `d` strictly above `X`: over in time.**  No leader has a good view again, and `d` stays in a band of width `1`. -/
theorem relapseIn_up_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : RelapseInUp r α c e l l' X d s) (gt : X < (plc r α c s d).2)
    (hE : r.EpochsBetween (relapseInUpEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → RelapseInUp r α c e l l' X d τ ∧ X < (plc r α c τ d).2 := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨S, gt⟩
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).1.go O (by omega) n10 A (ih (by omega)).2
  obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E d
  have e0 := (D.look hl).1
  obtain ⟨y, hy⟩ : ∃ y, y = (plc r α c v d).2 := ⟨_, rfl⟩
  have band : ∀ τ, v ≤ τ → τ ≤ T → ((plc r α c τ d).2 = y ∧ (tgt r α c τ d).2 = y) ∨ ∃ m : ℤ, |y - (X + m)| ≤ 1 / 4 ∧ |(plc r α c τ d).2 - (X + m)| ≤ 1 / 4 ∧ |(tgt r α c τ d).2 - (X + m)| ≤ 1 / 4 := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => .inl ⟨hy.symm, by rw [e0]; exact hy.symm⟩
    | succ τ h1 ih =>
      intro h2
      have ih := ih (by omega)
      rcases D.one τ d with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · have e3 : (plc r α c (τ + 1) d).2 = (plc r α c τ d).2 + γ * ((tgt r α c τ d).2 - (plc r α c τ d).2) := by rw [e1]; rfl
        rw [e3, e2]
        rcases ih with ⟨h, h'⟩ | ⟨m, h, h', h''⟩
        · exact .inl ⟨by rw [h, h']; ring, h'⟩
        · exact .inr ⟨m, h, relapseIn_near_mix b0 b1 h' h'', h''⟩
      · rw [e1]
        rcases (run τ (by omega) (by omega)).1.look O (by omega) n10 A S.foll hl with k | ⟨m, -, k, k'⟩ | ⟨k, -⟩
        · rw [k]
          rcases ih with ⟨h, -⟩ | ⟨m, h, h', -⟩
          · exact .inl ⟨h, h⟩
          · exact .inr ⟨m, h, h', h'⟩
        · rcases ih with ⟨h, -⟩ | ⟨m', h, h', -⟩
          · exact .inr ⟨m, by rw [← h]; exact k, k, k'⟩
          · have : m = m' := by
              obtain ⟨a1, a2⟩ := abs_le.1 k
              obtain ⟨a3, a4⟩ := abs_le.1 h'
              have b1 : ((m - m' : ℤ) : ℝ) < 1 := by push_cast; linarith
              have b2 : (-1 : ℝ) < ((m - m' : ℤ) : ℝ) := by push_cast; linarith
              have b3 : m - m' < 1 := by exact_mod_cast b1
              have b4 : -1 < m - m' := by exact_mod_cast b2
              omega
            subst this
            exact .inr ⟨m, h, k, k'⟩
        · exact absurd rfl k
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hvT : v ≤ T := by omega
  have hrel := ((hR v hvT).2 d (D.inner v S.foll)).2.1
  rw [← hy] at hrel
  have h1 : -(1 / 3) ≤ offs b' (tgt r α c v l').1 := by
    by_contra h
    have h := not_le.1 h
    have hp : Leads (tgt r α c v) b' l' := Settle.same_lead D.n5 (D.cells v) (fun j => ((D.stay v).2 j).2) (D.lead' v)
    obtain ⟨h1, h2⟩ := abs_lt.1 (SevenSeenOver.inside_abs D.b0' hp.2 (SevenLastHomeOld.not_out D.b0' (by linarith)))
    rw [SevenReturns.offs_end D.b0'] at h
    rcases sign_cases D.b0' with hs | hs <;> rw [hs] at h <;> linarith
  refine SevenLastHomeFew.blind_ends (g := d) (y := y - 1 / 2) O hB0 hR (N := N) (by linarith) S.foll J v (fun τ h1 h2 => (run τ (by omega) h2).1.no_home D)
    (fun τ h1 h2 _ => (run τ (by omega) h2).1.blind D n10 A (run τ (by omega) h2).2 (D.lead' τ)) (fun τ m1 m2 => ?_) ?_ (epochs_earlier (by omega) hE)
  · rcases band τ m1 m2 with ⟨h, h'⟩ | ⟨m, h, h', h''⟩
    · rw [h, h']; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · obtain ⟨a1, a2⟩ := abs_le.1 h
      obtain ⟨a3, a4⟩ := abs_le.1 h'
      obtain ⟨a5, a6⟩ := abs_le.1 h''
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · linarith

/-! ## 6. Before `d` leaves `X`: all else in order -/

/-- What an orderly state under `X` with a follower at `X` says: the leaders are not above `X`; each follower rests on `X` or on its row, or it is on its way down and its leader holds the signal for it, the nearer ones on their rows. -/
theorem relapseIn_order {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {X : ℝ} {d : Fin n} (tm : Team x col e) (od : Service.InOrder col x y X)
    (hodd : ¬ Odd n) (hd : Foll n (x d).1) (xd : (x d).2 = X) :
    (∀ β q, Leads x β q → (x q).2 ≤ X ∧ (y q).2 ≤ X) ∧ ∀ f, Foll n (x f).1 → (y f = x f ∧ ((x f).2 = X ∨ (x f).2 = rowOf col X f)) ∨
      ((y f).2 ≤ (x f).2 ∧ (x f).2 ≤ X ∧ ∃ β q, Leads x β q ∧ Own β (x f).1 ∧ x q = signalFor col x β X f ∧ Clear col x β X f) := by
  have one : ∀ (β : ℝ) (P : ℝ × ℝ), onWay β X P 1 = P := fun β P => by unfold onWay; ext <;> simp
  rcases od.1 with ⟨Sv, Od⟩ | F
  swap
  · exfalso
    have h1 := (F.foll d hd).2.1
    have h2 := rowOf_le col X d
    unfold gap at h1
    rw [xd] at h1
    linarith [(abs_le.1 h1).2]
  refine ⟨fun β q hq => ?_, fun f hf => ?_⟩
  · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', ex, ey, -⟩ := Sv.lead β q hq
    have h : (signalFor col x β X f).2 ≤ X := by
      obtain ⟨-, h, -⟩ := SevenRowGroups.sig_point (Ξ := X) tm.n5 hodd hq.1 (tm.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
      exact h.le
    rw [ex, ey]
    constructor
    · show X + s * (_ - X) ≤ X
      nlinarith
    · show X + s' * (_ - X) ≤ X
      nlinarith
  · rcases (Sv.foll f hf).2 with h | ⟨-, h1, h2, β, q, hq, ho, hs, -⟩
    · exact .inl h
    · exact .inr ⟨h1, h2, β, q, hq, ho, hs, (Od β q hq).1 f hf ho 1 one_pos le_rfl (by rw [one]; exact hs)⟩

/-- **From an orderly state to `RelapseInUp`**: with some height of `d` from `X` on and a target above `X` in place of `d` at rest on `X`. -/
theorem relapseIn_of_order (D : Duo r α c e b b' l l') {x y : Fin w.1.n → ℝ × ℝ} (tm : Team x w.1.col e) (od : Service.InOrder w.1.col x y X) (hd : Fo r α c d) (xd : (x d).2 = X) (xc : (x d).1 = (plc r α c t d).1)
    (hx : ∀ j, j ≠ d → x j = plc r α c t j) (hy : ∀ j, j ≠ d → y j = tgt r α c t j) (up : X ≤ (plc r α c t d).2 ∧ X < (tgt r α c t d).2) : RelapseInUp r α c e l l' X d t := by
  have col : ∀ {f}, Fo r α c f → (x f).1 = (plc r α c 0 f).1 := fun {f} hf => by
    by_cases fd : f = d
    · rw [fd] at hf ⊢; rw [xc]; exact D.column t hf
    · rw [hx f fd]; exact D.column t hf
  have fol : ∀ {f}, Fo r α c f → Foll w.1.n (x f).1 := fun hf => by rw [col hf]; exact Inner.foll hf
  obtain ⟨H1, H2⟩ := relapseIn_order tm od D.even (fol hd) xd
  have ll := D.lead t
  have ll' := D.lead' t
  have dl : l ≠ d := (foll_ne D hd).1.symm
  have dl' : l' ≠ d := (foll_ne D hd).2.symm
  have lx : Leads x b l := ⟨ll.1, by rw [hx l dl]; exact ll.2⟩
  have lx' : Leads x b' l' := ⟨ll'.1, by rw [hx l' dl']; exact ll'.2⟩
  have sett : ∀ {f}, f ≠ d → y f = x f → ((x f).2 = X ∨ (x f).2 = rowOf w.1.col X f) → RelapseInSet r α c X t f := fun {f} fd h1 h2 => by
    rw [hy f fd, hx f fd] at h1
    rw [hx f fd] at h2
    rcases h2 with h2 | h2
    · exact .inl ⟨h2, by rw [h1]; exact h2⟩
    · exact .inr ⟨h2.le, by rw [h1]; exact h2.le⟩
  refine ⟨hd, up, fun f hf fd => ?_, fun β hβ g hg gd ng => ?_, ?_, ?_⟩
  · rw [← hx f fd, ← hy f fd]
    rcases H2 f (fol hf) with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · rw [h1]
      rcases h2 with h2 | h2
      · exact ⟨h2.le, h2.le⟩
      · have := rowOf_le w.1.col X f
        exact ⟨by linarith, by linarith⟩
    · exact ⟨h2, h1.trans h2⟩
  · rcases H2 g (fol hg.1) with ⟨h1, h2⟩ | ⟨h1, -, β₁, q, hq, ho, hs, hc⟩
    · exact absurd (sett gd h1 h2) ng
    have own : ∀ {f}, InHalf r α c β f → Own β (x f).1 := fun hf => by rw [col hf.1]; exact hf.2
    obtain rfl : β = β₁ := own_unique hβ hq.1 (tm.onCol (fol hg.1)) (own hg) ho
    refine ⟨.inl (by rw [← hx g gd, ← hy g gd]; exact h1), fun f hf fd fg => ?_⟩
    have sf : RelapseInSet r α c X t f := by
      rcases H2 f (fol hf.1) with ⟨h1, h2⟩ | ⟨-, -, β₂, q', hq', ho', hs', -⟩
      · exact sett fd h1 h2
      exfalso
      obtain rfl : β = β₂ := own_unique hβ hq'.1 (tm.onCol (fol hf.1)) (own hf) ho'
      obtain rfl : q = q' := tm.lead_one hq hq'
      have one : ∀ P : ℝ × ℝ, onWay β X P 1 = P := fun P => by unfold onWay; ext <;> simp
      refine fg ((ray_one (col := w.1.col) (Ξ := X) (s := 1) (s' := 1) tm hβ (fol hf.1) ho' (fol hg.1) ho one_pos le_rfl zero_le_one le_rfl ?_).2)
      rw [one, one, ← hs, ← hs']
    refine ⟨sf, fun lt => sf.resolve_left fun k => ?_⟩
    have at' : ∀ {j}, Fo r α c j → (x j).1 = colOf e j := fun hj => by rw [col hj]; exact SevenRowGroups.at_col D.n5 (D.cells 0) ((SevenRowGroups.fol_iff D.n5 (D.cells 0)).2 hj)
    have h3 := hc f (fol hf.1) (own hf) (by rw [at' hf.1, at' hg.1]; exact lt)
    rw [hx f fd, k.1] at h3
    linarith [rowOf_le w.1.col X f]
  · have := H1 b l lx
    rwa [hx l dl, hy l dl] at this
  · have := H1 b' l' lx'
    rwa [hx l' dl', hy l' dl'] at this

/-- **All but the old target of the follower `d` is in order under `X`**, a condition on one state: `d` stands on `X`, with a target above it; and with its place for its target the state is in order. -/
structure RelapseInCalm (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : Fo r α c d
  stay : (plc r α c t d).2 = X
  aim : X < (tgt r α c t d).2
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) d (plc r α c t d)) X

/-- **One event**: the same, or `d` has left, and the state is `RelapseInUp`. -/
theorem RelapseInCalm.next (S : RelapseInCalm r α c e X d t) (D : Duo r α c e b b' l l') : RelapseInCalm r α c e X d (t + 1) ∨ (RelapseInUp r α c e l l' X d (t + 1) ∧ X < (plc r α c (t + 1) d).2) := by
  have hne : tgt r α c t d ≠ plc r α c t d := fun h => by
    have h1 := S.aim; rw [h, S.stay] at h1; exact lt_irrefl _ h1
  by_cases hl : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hl
    obtain ⟨idle, eP, hT⟩ := D.look hi
    have hid : i ≠ d := by rintro rfl; exact hne idle
    have keep : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨-, -, -, -, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (looks_same h hi) hj
    refine .inl ⟨S.foll, by rw [eP]; exact S.stay, by rw [keep d hid.symm]; exact S.aim, by rw [eP]; exact S.team, ?_⟩
    have h1 := SevenLastHomeOutRegained.look_order S.team S.order (i := i) hT (by rw [Function.update_of_ne hid]; exact idle)
    rw [eP]
    convert h1 using 1
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, Function.update_of_ne hid]
    · rw [Function.update_of_ne hj]
      by_cases hd : j = d
      · subst hd; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hd, Function.update_of_ne hd, keep j hj]
  · have key : ∀ i, ∃ γ : ℝ, (0 ≤ γ ∧ γ ≤ 1) ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) γ ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i => by
      rcases D.one t i with ⟨γ, h0, h1, h2, h3⟩ | h
      · exact ⟨γ, ⟨h0, h1⟩, h2, h3⟩
      · exact absurd ⟨i, h.1⟩ hl
    choose γ hγ h1 h2 using key
    obtain ⟨tm, od⟩ := Service.inOrder_stop S.team S.order hγ
    obtain ⟨x, hx⟩ : ∃ x, x = fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) d (plc r α c t d) j) (γ j) := ⟨_, rfl⟩
    rw [← hx] at tm od
    have xd : x d = plc r α c t d := by rw [hx]; simp only; rw [Function.update_self, mix_self]
    have xj : ∀ j, j ≠ d → x j = plc r α c (t + 1) j := fun j hj => by rw [hx, h1 j]; simp only; rw [Function.update_of_ne hj]
    have yj : ∀ j, j ≠ d → Function.update (tgt r α c t) d (plc r α c t d) j = tgt r α c (t + 1) j := fun j hj => by rw [Function.update_of_ne hj, h2 j]
    have e3 : (plc r α c (t + 1) d).2 = X + γ d * ((tgt r α c t d).2 - X) := by rw [h1 d, ← S.stay]; rfl
    rcases (hγ d).1.eq_or_lt with g0 | g0
    · have hs : plc r α c (t + 1) d = plc r α c t d := by rw [h1 d, ← g0]; exact SevenRowGroups.part_zero
      have ex : x = plc r α c (t + 1) := by
        funext j
        by_cases hj : j = d
        · subst hj; rw [xd, hs]
        · exact xj j hj
      rw [ex] at tm od
      have ey : Function.update (tgt r α c (t + 1)) d (plc r α c (t + 1) d) = Function.update (tgt r α c t) d (plc r α c t d) := by rw [hs, funext h2]
      exact .inl ⟨S.foll, by rw [hs]; exact S.stay, by rw [h2 d]; exact S.aim, tm, by rw [ey]; exact od⟩
    · have gt : X < (plc r α c (t + 1) d).2 := by rw [e3]; nlinarith [mul_pos g0 (sub_pos.2 S.aim)]
      exact .inr ⟨relapseIn_of_order D tm od S.foll (by rw [xd]; exact S.stay) (by rw [xd, D.column t S.foll, D.column (t + 1) S.foll]) xj yj ⟨gt.le, by rw [h2 d]; exact S.aim⟩, gt⟩

/-- The epochs until `d` has left, and then of `relapseIn_up_ends`. -/
def relapseInEpochs (J N : ℕ) : ℕ := 1 + relapseInUpEpochs J N

/-- **All in order under `X` but one follower that is to go up from `X`: over in time.** -/
theorem relapseIn_calm_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : RelapseInCalm r α c e X d s) (hE : r.EpochsBetween (relapseInEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → (∃ v ≤ τ, RelapseInUp r α c e l l' X d v ∧ X < (plc r α c v d).2) ∨ RelapseInCalm r α c e X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact .inr S
    | succ τ h1 ih =>
      rcases ih with ⟨v, k1, k2⟩ | K
      · exact .inl ⟨v, by omega, k2⟩
      · rcases K.next D with h | h
        · exact .inr h
        · exact .inl ⟨τ + 1, le_rfl, h⟩
  obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E d
  rcases run v v1 with ⟨v', k1, k2, k3⟩ | K
  · exact relapseIn_up_ends O n10 hB hN hJ A k2 k3 (epochs_earlier (by omega) hE)
  · have := K.aim
    rw [(D.look hl).1, K.stay] at this
    exact lt_irrefl _ this

/-! ## 7. Before `d` leaves `X`: a leader goes under the end of its home line -/

/-- **`l'` goes under the end of its home line, and `d` is still at `X`**, with a target above it: the state is `RelapseInUp`, the half of `l'` rests on `X` (but maybe `d`), and `l'` is not inside, with its target under the end `(b', X)`. -/
structure RelapseInSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  up : RelapseInUp r α c e l l' X d t
  stay : (plc r α c t d).2 = X
  rest : ∀ f, InHalf r α c b' f → f ≠ d → At r α c X t f
  place : 0 ≤ offs b' (plc r α c t l').1
  aim : JammedOldUnder b' X (tgt r α c t l')

/-- **A good view beside `RelapseInSunk`** is a service of level `X`, and `l'` is exactly at `(b', X)`. -/
theorem RelapseInSunk.level (S : RelapseInSunk r α c b' e l l' X d t) (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (hp : Leads (plc r α c t) β p)
    (hS : Snd w.1.col (plc r α c t) p) : plc r α c t l' = (b', X) ∧ (∃ a ∈ palette w.1.col, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
      ∀ a Z, ¬ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.place).trans (offs_base D.b0').symm)
  obtain ⟨f, hf, fd, -⟩ := relapseIn_four D n10 (D.lead' 0).1 d d d
  have pf := (S.rest f hf fd).1
  have nF : ∀ a Z, ¬ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Z := by
    intro a Z hF
    obtain ⟨hZ, F⟩ := S.up.final D A tm hp hF
    obtain ⟨g, hg, cg⟩ : ∃ g, Fo r α c g ∧ w.1.col g ≠ w.1.col f := by
      obtain ⟨g, g', hg, hg', ne⟩ := hu
      by_cases h : w.1.col g = w.1.col f
      · exact ⟨g', hg', fun h' => ne (h.trans h'.symm)⟩
      · exact ⟨g, hg, h⟩
    obtain ⟨g', hg', gg, cg'⟩ := twin D A hg
    have off : ∀ g, Fo r α c g → w.1.col g ≠ w.1.col f → g ≠ d ∧ InHalf r α c b g ∧ ¬ RelapseInSet r α c X t g := by
      intro g hg cg
      have px : (plc r α c t g).2 ≠ X := fun h => cg (col_of_row ((F g hg).symm.trans (h.trans (pf.symm.trans (F f hf.1)))))
      have gd : g ≠ d := fun h => px (by rw [h]; exact S.stay)
      refine ⟨gd, (half_or D hg).resolve_right fun h => px (S.rest g h gd).1, fun h => ?_⟩
      rcases h with h | ⟨h, -⟩
      · exact px h.1
      · have := rowOf_sub (w := w) Z X g
        linarith [F g hg]
    obtain ⟨o1, o2, o3⟩ := off g hg cg
    obtain ⟨p1, p2, p3⟩ := off g' hg' (by rw [cg']; exact cg)
    exact p3 ((S.up.half b (D.lead 0).1 g o2 o1 o3).2 g' p2 p1 gg).1
  obtain ⟨a, ha, -, Y, hI | hF⟩ := id hS
  swap
  · exact (nF a Y hF).elim
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  have XY : X = Y := by
    rcases (Sv.foll f (D.inner t hf.1).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β', q, hq, ho, hs, -⟩
    · exact pf.symm.trans h
    · have := rowOf_le w.1.col Y f
      linarith [S.up.lead'.1]
    · exact (jammedOld_halves D (caller_in D home' hf.1 hq ho hs).1 hf).elim
  subst XY
  exact ⟨Prod.ext home' top, ⟨a, ha, hI⟩, nF⟩

/-- **One event**: the same, or `d` has left, and the state is `RelapseInUp`. -/
theorem RelapseInSunk.next (S : RelapseInSunk r α c b' e l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n10 : 10 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    RelapseInSunk r α c b' e l l' X d (t + 1) ∨ (RelapseInUp r α c e l l' X d (t + 1) ∧ X < (plc r α c (t + 1) d).2) := by
  have D := O.duo
  have hH := S.up.no_home D
  have lead : (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    obtain ⟨u1, u2⟩ := S.up.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
    · rw [e1, e2]; exact ⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩
    · rw [e1]
      refine ⟨u1, ?_⟩
      by_cases hS : Snd w.1.col (plc r α c t) l
      · obtain ⟨z, z'⟩ := in_of_snd D hS
        have tm := SevenLastMono.team_in D z z'
        obtain ⟨-, ⟨a, -, hI⟩, nF⟩ := S.level D n10 A hu (D.lead t) hS
        obtain ⟨Sv, -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI fun ⟨a, _, Z, hF⟩ => nF a Z hF
        obtain ⟨f, hf, ho, -, s', -, -, s0, s1, -, ey, -⟩ := Sv.lead b l (D.lead t)
        have hf0 : Fo r α c f := D.inner 0 (inner_of tm hf)
        have h := (sig_facts (H := X) D (f := f) ⟨hf0, by rwa [D.column t hf0] at ho⟩).2.1
        rw [Function.update_self, sig_eq D hf0] at ey
        rw [ey]
        show X + s' * (_ - X) ≤ X
        nlinarith
      · exact (D.symm.bad_mono hl ⟨hH, hS⟩).2.trans u1
  have lead' : ((plc r α c (t + 1) l').2 ≤ X ∧ (tgt r α c (t + 1) l').2 ≤ X) ∧ 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ JammedOldUnder b' X (tgt r α c (t + 1) l') := by
    obtain ⟨u1, u2⟩ := S.up.lead'
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨relapseIn_le_mix b0 b1 u1 u2, u2⟩, ?_, S.aim⟩
      show 0 ≤ offs b' ((plc r α c t l').1 + γ * _)
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 S.aim.1, mul_nonneg (sub_nonneg.2 b1) S.place]
    · rw [e1]
      have h := S.aim
      rw [e0] at h
      have bl : ¬ Snd w.1.col (plc r α c t) l' := fun hS => by
        rw [(S.level D n10 A hu (D.lead' t) hS).1] at h
        exact lt_irrefl _ (h.2.2 (offs_base D.b0'))
      obtain ⟨k1, k2⟩ := D.bad_mono hl ⟨hH, bl⟩
      have k0 : 0 ≤ min (2 / 5) (offs b' (plc r α c t l').1) := le_min (by norm_num) h.1
      refine ⟨⟨u1, k2.trans u1⟩, h.1, k0.trans k1, k2.trans h.2.1, fun o => k2.trans_lt (h.2.2 ?_)⟩
      by_contra k
      have := lt_min (show (0 : ℝ) < 2 / 5 by norm_num) (lt_of_le_of_ne h.1 (Ne.symm k))
      linarith
  have U := S.up.next O ht n10 A lead lead'.1
  rcases U.up.1.eq_or_lt with h | h
  swap
  · exact .inr ⟨U, h⟩
  refine .inl ⟨U, h.symm, fun f hf fd => ?_, lead'.2.1, lead'.2.2⟩
  refine ((S.up.set_next O ht n10 A hf.1).2 (S.rest f hf fd)).resolve_right fun ⟨_, _, ⟨β, p, hp, hi, o⟩, _⟩ => ?_
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact jammedOld_halves D hi hf
  · exact absurd S.place (not_le.2 o)

/-- **`RelapseInSunk`: over in time.** -/
theorem relapseIn_sunk_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : RelapseInSunk r α c b' e l l' X d s)
    (hE : r.EpochsBetween (relapseInEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have hT := epochs_le hE
  have run : ∀ τ, s ≤ τ → τ ≤ T → (∃ v ≤ τ, RelapseInUp r α c e l l' X d v ∧ X < (plc r α c v d).2) ∨ RelapseInSunk r α c b' e l l' X d τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => .inr S
    | succ τ h1 ih =>
      intro h2
      rcases ih (by omega) with ⟨v, k1, k2⟩ | K
      · exact .inl ⟨v, by omega, k2⟩
      · rcases K.next O (by omega) n10 A hu with h | h
        · exact .inr h
        · exact .inl ⟨τ + 1, le_rfl, h⟩
  obtain ⟨v, v1, v2, hl, -⟩ := SevenLooseCut.next_look D E d
  rcases run v v1 (by omega) with ⟨v', k1, k2, k3⟩ | K
  · exact relapseIn_up_ends O n10 hB hN hJ A k2 k3 (epochs_earlier (by omega) hE)
  · have := K.up.up.2
    rw [(D.look hl).1, K.stay] at this
    exact lt_irrefl _ this

/-! ## 8. The case of `Jammed` -/

/-- **The only follower off `X` goes up from `X`, and no leader goes up**, a condition on one state: all followers but `d` rest on `X`; `d` stands on `X` and has its target above it; no leader has its target above `X`. -/
structure RelapseInLift (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  foll : Fo r α c d
  rest : ∀ f, Fo r α c f → f ≠ d → At r α c X t f
  stay : (plc r α c t d).2 = X
  aim : X < (tgt r α c t d).2
  lead : (tgt r α c t l).2 ≤ X
  lead' : (tgt r α c t l').2 ≤ X

theorem RelapseInLift.symm (L : RelapseInLift r α c l l' X d t) : RelapseInLift r α c l' l X d t := ⟨L.foll, L.rest, L.stay, L.aim, L.lead', L.lead⟩

/-- Such a state is not one with the invariant of `SevenLastHomeOutJammedOld.lean`. -/
theorem RelapseInLift.not_kept (L : RelapseInLift r α c l l' X d t) (D : Duo r α c e b b' l l') : ¬ JammedOldKept r α c b b' e l X k t := fun K => by
  have nA : ¬ At r α c X t d := fun h => L.aim.ne' h.2
  have pl : ∀ f, Fo r α c f → (plc r α c t f).2 = X := fun f hf => by
    by_cases fd : f = d
    · rw [fd]; exact L.stay
    · exact (L.rest f hf fd).1
  rcases half_or D L.foll with hd | hd
  swap
  · exact nA (K.half d hd)
  rcases K.rest with ⟨g, hg, h, -⟩ | ⟨R, M⟩
  · rw [pl g hg.1] at h
    linarith [rowOf_le w.1.col X g]
  · by_cases dk : d = k
    · subst dk
      have h := (M hd nA).2.1
      rw [L.stay] at h
      exact absurd L.aim (not_lt.2 h)
    · exact nA (R d L.foll dk)

/-- With both leaders at rest at their ends the state is `RelapseInCalm`. -/
theorem RelapseInLift.calm (L : RelapseInLift r α c l l' X d t) (D : Duo r α c e b b' l l') (h : Jammed r α c b b' l l' X t) (tl : tgt r α c t l = (b, X)) (tl' : tgt r α c t l' = (b', X)) :
    RelapseInCalm r α c e X d t := by
  have R := h.jarred.ajar.rejoin
  obtain ⟨p1, p2⟩ := R.ends
  obtain ⟨β, p, hp, hl, hS, hF⟩ := R.view
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := by rw [p2]
  obtain ⟨a, ha, -, Y, hI | hF'⟩ := id hS
  swap
  · exact absurd ⟨a, ha, Y, hF'⟩ hF
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  rw [p2] at top
  obtain rfl : X = Y := top
  have hs := SevenSeenService.serve_of tm hp hI
  have od : Service.InOrder w.1.col (plc r α c t) (plc r α c t) X := ⟨.inl hs, SevenSeenService.serve_notLow tm hs.1⟩
  refine ⟨L.foll, L.stay, L.aim, tm, ?_⟩
  convert od using 1
  funext j
  by_cases jd : j = d
  · subst jd; rw [Function.update_self]
  rw [Function.update_of_ne jd]
  by_cases jl : j = l
  · subst jl; rw [tl, p1]
  by_cases jl' : j = l'
  · subst jl'; rw [tl', p2]
  have hj := SevenLastHomeOutStale.foll_of D jl jl'
  exact Prod.ext (tgt_line D hj) ((L.rest j hj jd).2.trans (L.rest j hj jd).1.symm)

/-- With `l'` on its way `Below` its home line the state is `RelapseInSunk`. -/
theorem RelapseInLift.sunk (L : RelapseInLift r α c l l' X d t) (D : Duo r α c e b b' l l') (h : Jammed r α c b b' l l' X t) (hz : Below b' X (tgt r α c t l')) : RelapseInSunk r α c b' e l l' X d t := by
  obtain ⟨p1, p2⟩ := h.jarred.ajar.rejoin.ends
  have on : offs b' (tgt r α c t l').1 = 0 → (tgt r α c t l').2 < X := fun o => by
    rcases hz.2 with k | ⟨k, -⟩
    · rw [o, min_eq_right (by norm_num)] at k; linarith
    · rw [o] at k; norm_num at k
  refine ⟨⟨L.foll, ⟨L.stay.ge, L.aim⟩, fun f hf fd => ⟨(L.rest f hf fd).1.le, (L.rest f hf fd).2.le⟩, fun β _ g hg gd ng => absurd (.inl (L.rest g hg.1 gd)) ng, ⟨by rw [p1], L.lead⟩, by rw [p2], L.lead'⟩,
    L.stay, fun f hf fd => L.rest f hf.1 fd, by rw [p2]; exact (offs_base D.b0').ge, hz.1, L.lead', on⟩

/-- **A `Jammed` state in which the only follower off `X` goes up from `X`, and no leader goes up: over in time**, for `n ≥ 10`. -/
theorem relapseIn_lift_ends (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (L : RelapseInLift r α c l l' X d s) (hE : r.EpochsBetween (relapseInEpochs J N) s T) : False := by
  have key : ∀ {b b' : ℝ} {l l' : Fin w.1.n}, Opn r α c e b b' l l' T → Low r α c B l l' → Jammed r α c b b' l l' X s → RelapseInLift r α c l l' X d s → tgt r α c s l = (b, X) → False := by
    intro b b' l l' O hB h L tl
    have R := h.jarred.ajar.rejoin
    rcases h.aim' with k | ⟨-, k⟩ | k
    · exact relapseIn_calm_ends O n10 hB hN hJ R.apart (L.calm O.duo h tl k) hE
    · exact absurd L.lead' (not_le.2 k)
    · exact relapseIn_sunk_ends O n10 hB hN hJ R.apart R.hues (L.sunk O.duo h k) hE
  rcases h.rest with k | k
  · exact key O hB h L k
  · exact key O.symm hB.symm h.symm L.symm k

/-! ## 9. What is left -/

/-- **What is left of `RelapseLeft`**, a condition on one state: it is `RelapseLeft`; and for `n ≥ 10` it is for no follower `d` a `RelapseInLift`. -/
structure RelapseInLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  left : RelapseLeft r α c b b' e l l' X t
  lift : 10 ≤ w.1.n → ∀ d, ¬ RelapseInLift r α c l l' X d t

theorem RelapseInLeft.symm (h : RelapseInLeft r α c b b' e l l' X t) : RelapseInLeft r α c b' b e l' l X t := ⟨h.left.symm, fun n10 d L => h.lift n10 d L.symm⟩

/-- **A `RelapseLeft` state: over in time, or `RelapseInLeft`.** -/
theorem relapseIn_left (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : RelapseLeft r α c b b' e l l' X s) (hE : r.EpochsBetween (relapseInEpochs J N) s T) : RelapseInLeft r α c b b' e l l' X s :=
  ⟨h, fun n10 _ L => relapseIn_lift_ends O n10 hB hN hJ h.left.left.jammed L hE⟩

/-- **`HomeRelapse`, and**: the `RelapseLeft` state that comes from every state up to `T₁` with the leaders `Apart` and neither inside is a `RelapseInLeft`; a `RelapseIn` comes after it if it is a `RelapseUp`. -/
structure HomeRelapseIn (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  old : HomeRelapse r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseInLeft r α c b b' e l l' X v ∧
    (RelapseUp r α c b b' e l l' X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b b' e l l' X u) ∧
    (RelapseUp r α c b' b e l' l X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b' b e l' l X u)

/-- The epochs of `apart_relapseIn`. -/
def relapseInLeftEpochs (J N S m q : ℕ) : ℕ := relapseEpochs J N S m q + relapseInEpochs J N

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `RelapseInLeft` state, with a `RelapseIn` after it if it is a `RelapseUp`. -/
theorem apart_relapseIn (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (relapseInLeftEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) s T) : ∃ X v, s ≤ v ∧ v ≤ T ∧ RelapseInLeft r α c b b' e l l' X v ∧
    (RelapseUp r α c b b' e l l' X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b b' e l l' X u) ∧
    (RelapseUp r α c b' b e l' l X v → ∃ u, v ≤ u ∧ u ≤ T ∧ RelapseIn r α c b' b e l' l X u) := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, v, h1, h2, h, U, U'⟩ := apart_relapse (O.mono hT) n8 hB hN hJ A F E₁
  exact ⟨X, v, h1, h2.trans hT, relapseIn_left O hB hN hJ h (epochs_earlier h2 E₂), fun k => (U k).elim fun u ⟨a1, a2, a3⟩ => ⟨u, a1, a2.trans hT, a3⟩,
    fun k => (U' k).elim fun u ⟨a1, a2, a3⟩ => ⟨u, a1, a2.trans hT, a3⟩⟩

/-- The epochs of `over_or_homeRelapseIn` after `T₁`, for `n` robots. -/
@[irreducible] def homeRelapseInEpochs (n J N S m k q : ℕ) : ℕ := homeRelapseEpochs n J N S m k q + relapseInLeftEpochs J N S k q

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeRelapseIn` for one of the leaders. -/
theorem over_or_homeRelapseIn (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeRelapseInEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α)) (jammedOldMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeRelapseIn r α c b b' e l l' t T₁ T ∨ HomeRelapseIn r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeRelapseInEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeRelapse D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_relapseIn O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_relapseIn O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end SevenLastHomeOutRelapseIn

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
