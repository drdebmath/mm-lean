module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatLow

@[expose] public section

/-!
# Even teams, case B with both leaders home: a home line on which a leader goes below it, with a crowd of pending followers

Hub task 8105, after 8088 (`SevenLastHomeOutFlatLow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `FlatLowStill`: item (1) of the brief is **not** settled (hand analysis below, no theorem); the part of item (2) in which a leader is not at its target, which 8088 left open, is cut down; item (3) is cut to
leaders with a target inside, above the home line, or further out on it.  There is no counterexample.

**The question.**  At a `Homeline` all followers are level at `Z = H - 5/2` and both leaders are on the home line to this height.  A robot is *pending* if it is not at its target.  8088 left `FlatLowStill`: some follower is pending, and beside a pending leader fewer than two followers of its half or fewer
than three of the second colour are at rest; or both leaders are at their targets.

## Results

1. **A pending leader in a crowd** (`flatStill_settled`): the start is over in time if a leader has its target below the home line and the followers are `FlatStillFree` for its half: some follower of this half has its target on `Z` or higher, and besides each robot there are a follower `d` of the second colour in
   this half and one `a` of the first colour, anywhere, with the target of `a` less than `3/4` above that of `d`.  **No follower has to be at rest**, their number does not matter, and nothing is asked of the other leader.  The targets of the followers are more than `Z - 1/2` and at most `Z + 1/2`, as in 8088.
2. **The smaller residual** (`over_or_flatStillLeft`): from a `Strayed` state the start is over in time or reaches a `FlatStillLeft` state: a condition on one state, `FlatLowStill` in which the half of no pending leader is `FlatStillFree`.  It is contained in `FlatLowStill` (the field `still`), and what it takes
   out is over in time (`flatStill_left`).
3. **What is left beside a pending leader** (`FlatStillLeft.what`, and `FlatStillLeft.symm` for the other leader): all followers of its half have their targets below `Z`; or at most one of them has the second colour; or all followers of the first colour but one at most have their targets above `Z + 1/4`.
   In the usual case (`FlatStillLeft.half`) only the first is left: its **whole half** is pending, downwards.  8088 needed two followers of its half and three of the second colour at rest.
4. **All followers at rest** (`flatStill_rest`): if the start is not over in time, some leader has a target that is neither below the home line nor on it and at most as far out as its place.
5. `over_or_flatStillRest` and `over_or_homeFlatStillRest` put `FlatStillLeft` into the residuals `FlatLowStillRest` and `HomeFlatLowStillRest` of 8088.  As there, `FlatStillRest` is not a condition on the state at `t` alone: it asks for a later state, up to `T`, that is `FlatStillLeft`.

## Why

Let `l'` be the leader with a target below the home line, and `k`, `d`, `a` as in 1.
* **Heights replace followers at rest.**  A follower of the half of `l'` is called only by a leader inside its base, and `l'` is on the home line or below it, never inside.  So `k` stays on `Z` or higher and `d` above the lower of `Z` and its target.  The followers of the other half can be called, but only downwards, so
  `a` never rises above the higher of `Z` and its target.
* **No final phase**: there the first colour is at least `3/4` above the second (`flatStill_pat`).
* **Before `l'` moves** a service is read only on `Z`; **after it has moved** (within one epoch) it could be read only on the height of `l'`, which is below `Z` and so below `k`, whatever colour `k` shows (`flatStill_service`); a homecoming would need all followers level with `k`.  So `l'` never has a good view again, and this
  ends the start (`dark_over`, 7857).

## Item (1) by hand (NOT a proof, no Lean statement)

Only `f` is pending, its target is below `Z`, both leaders are at their targets.  Let `p` be the leader of its half; the colours are the first (rank 1) and the second (rank 2), and `f` has rank 1.
* While `f` is strictly between `Z` and its row, and the others are on `Z` or on their rows, a view of another robot can be good only if `p` is exactly at the signal point of `f` for rank 1; for `f` itself, which does not know its colour, also at that for rank 2.  If `f` leaves `Z` while `p`, place and target, is
  not inside, the start is over in time by the argument of `FlatMurky` (8069).
* **The wrong rank.**  `p`, stopped on the ray of `f`, has a bad view when `f` has left `Z`.  If nobody is more than `3/4` below it, it goes straight down, and it can be stopped exactly at the signal point of `f` for rank 2; `f` then goes to `Z - 5/2`.  After that `p` goes below the disc of the signals, or, if `f` is by then more than `3/4`
  below it, sideways.  Sideways it can meet the ray of the **next** follower `q`, and if `f` is exactly on its own row at that moment (it can be stopped there, or pass) while all followers nearer than `q` are on their rows, the places are again those of a service.  So the wrong rank alone does not make `p` blind for good.
* **Why no endless run is expected.**  A bad look moves a leader only downwards or outwards, hence onto strictly steeper rays; a good view needs all nearer followers on their rows.  So in each half a leader comes back to a good view at most once for each follower.  This count was not carried out in Lean.
* **The last signals** remain unclear also by hand: `f` on its way to `Z - 5/2` passes within `1/4` of its row, and if all others are on their rows a final phase can be read then, while the other leader still has a target from a bad look.

## Status

*Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.  *Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, from the state to `T`.
*Eight*: `n8`, `n ≥ 8`.  *Team*: `h`.  *Crew*: `C : FlatCrew` for `F`, a condition on the start (exactly two colours, `|F| + 6 ≤ n`, all followers outside `F` of the second colour, followers of both colours and in both halves besides each robot).  *Line*: `L : Homeline` at `u`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatStill_settled`** | Open, Crew, Low, Sizes, Epochs (`halfWrongEpochs`), Line; `low`: the target of `l'` is `FlatBelow`; `band`: every target of a follower is more than `Z - 1/2` and at most `Z + 1/2`; `A : FlatStillFree` for the half of `l'` at `u` | PROVED: contradiction with Open, so over by `T` |
| **`over_or_flatStillLeft`** | Duo, Two, Frame, Low, Sizes, Epochs (`flatStillEpochs`); `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatStillLeft` at some `u` from `s` to `T`, where all robots of `F` but `f` have their old targets |
| `flatStill_left` | Open, Low, Sizes, Epochs (`halfWrongEpochs`); `h : FlatLowStill` at `u` | PROVED: `FlatStillLeft` at `u` |
| **`FlatStillLeft.what`** | `FlatStillLeft` at `u`; `ne`: the leader `l` is pending | PROVED: one of the three cases of result 3 |
| `FlatStillLeft.half` | `FlatStillLeft` at `u`, Duo; `ne`; `two`: besides each robot the half of `l` has a follower of the second colour; `one`: besides each robot some follower of the first colour has its target at most at `Z + 1/4` | PROVED: all followers of the half of `l` are pending, with targets below `Z` |
| **`flatStill_rest`** | Open, Eight, Crew, Low, Sizes, Epochs (`halfWrongEpochs`), Line; `rest`: all followers are at their targets | PROVED: some leader has a target that is not `FlatBelow`, and not on the home line at most as far out as its place |
| `over_or_flatStillRest` | Duo, Two, Frame, Low, Sizes, Epochs (`flatStillEpochs`); `h : HalfWrong` at `t` | PROVED: over by `T`, or `FlatStillRest` at `t` up to `T` |
| `over_or_homeFlatStillRest` | Duo, Eight, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatStillRest` for one of the leaders |
| `FlatStillStep.flatLowStillStep`; `HomeFlatStillRest.homeFlatLowStillRest` | the smaller residual | PROVED: containment |
| `FlatStillDrift.ends` | `G : FlatStillDrift` at `u`, Open, Crew, Low, Sizes, Epochs (`halfWrongEpochs`) | PROVED: contradiction with Open |
| `FlatStillDrift.next` | `FlatStillDrift` at `t`, Open, `ht`, Crew | PROVED, one event: `FlatStillDrift`; `k` stays once it is at its target; a leader `l'` below the home line stays below |
| `FlatStillDrift.foll` | `FlatStillDrift` at `t`, Open, `ht`, Crew; `hj`: `j` is a follower | PROVED, one event: upper bounds for place and target are kept; in the half of `l'` also lower bounds, and rest |
| `FlatStillDrift.look` | `FlatStillDrift` at `t`, Open, `ht`, Crew; `hi`: `i` looks; `fi`: it is a follower | PROVED, one look: it stays, or it is called downwards in the half of `b` |
| `FlatStillDrift.no_home`, `FlatStillDrift.blind` | `FlatStillDrift` at `t`, Duo; `L`: `l'` is below the home line | PROVED, one state: no homecoming; no good view of `l'` |
| `FlatStillDrift.no_pat` | `FlatStillDrift` at `t`, Duo; `hU`: all followers but `i` are in `U` | PROVED, one view: no final phase |
| `flatStill_fall` | Open, `ht`; `hl`: `l'` looks; `hH`, `hS`: no homecoming, no good view; `hk`, `zk`: a follower at most at `Z + 1/2`; `B`: `l'` is below the home line | PROVED, one look: its new target is below the home line |
| `flatStill_pat` | `P`: a pattern of a final phase for the followers `V`; `va`, `fa`, `ra`: `a` in `V` of the first colour; `vd`, `fd`, `rd`: `d` in `V` of the second | PROVED, one view: `a` is at least `3/4` above `d` |
| `flatStill_service` | Team; `hc`: the colours shown for followers are colours of the team; `hp`, `b0`, `o`, `B`: a leader on its base column `β ≠ 0`, below the home line; `fk`, `zk`: a follower on `Z` or higher | PROVED, one view: no service |
| `flatStill_aim`; `flatStill_side`; `FlatStillLeft.symm` | `β ≠ 0`, a `FlatPosed` leader on the home line, `ne`: pending; Duo and a follower in both halves; `FlatStillLeft` | PROVED: helpers |
| `FlatStillDrift`, `FlatStillFree`, `FlatStillLeft`, `FlatStillRest`, `FlatStillStep`, `HomeFlatStillRest`, `flatStillEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **Item (1)**: only `f` is pending, its target is below `Z`, and both leaders are at their targets.  Nothing of it is proved here: `FlatStillLeft` is `FlatLowStill` in this case.  The wrong rank and the last signals are discussed by hand above; neither is settled.
* **The rest of item (2)**: more than `n - 7` pending followers, or one with its target below `Z` whose leader is at its target, if **both** leaders are at their targets (nothing new here); and beside a pending leader the three cases of `FlatStillLeft.what`, as far as 8088 does not end them.
* **The rest of item (3)**: a `Homeline` with all followers at rest and a leader whose target is strictly inside its base, above the home line, or on it and further out than its place.
* **Whether `FlatLowStill` or `FlatStillLeft` occurs in an admitted run, and whether `FlatStillLeft` is strictly smaller there**: no run is given; only the containment is proved, and that the difference is over in time.
* **All that 8069 and 8048 list as open outside `FlatLow`**, taken over: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; another depth (a target above the place, less than `1/2` below it, or `3/2` or more below it); a leader of its half with its colour; the leader `l` with
  a wrong target; which of these cases and which `Strayed` states occur; whether any of it occurs after a first last step of case B (7932); three or more colours; `HalfStuck`, the other alternative of `FlatStillStep`; and what 7940, 7962, 7988, 8011, 8032 and the files before them list.  So the correctness
  of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutFlatLowStill

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown gate)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutFoll (AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (fullEpochs)
open SevenLastHomeOutHalf (halfEpochs steepMoves)
open SevenLastHomeOutHalfServed
open SevenLastHomeOutHalfAway
open SevenLastHomeOutHalfWrong
open SevenLastHomeOutHalfWrongLeft (mix_gt)
open SevenLastHomeOutHalfWrongEight
open SevenLastHomeOutEightFlat
open SevenLastHomeOutFlatRest
open SevenLastHomeOutFlatDeep
open SevenLastHomeOutFlatPending
open SevenLastHomeOutFlatLow

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Z v X β : ℝ} {a d k p : Fin n}
  {c : Fin n → Fin m} {V : Fin n → Prop}

/-- **In a final phase the first colour is at least `3/4` above the second.** -/
theorem flatStill_pat (P : Pat col x V c X) (va : V a) (fa : Foll n (x a).1) (ra : (rk (palette col) (col a) : ℝ) = 1) (vd : V d) (fd : Foll n (x d).1) (rd : (rk (palette col) (col d) : ℝ) = 2) :
    (x d).2 + 3 / 4 ≤ (x a).2 := by
  have h1 := abs_le.1 (P.near a va fa)
  have h2 := abs_le.1 (P.near d vd fd)
  have o := P.one a d va vd fa fd
  unfold gap at h1 h2 o
  rw [row_val, ra] at h1 o
  rw [row_val, rd] at h2 o
  by_contra hno
  have e1 := o (fun h => by linarith [h2.1, h2.2]) (fun h => by linarith [h1.1, h1.2])
  rw [e1, rd] at ra; norm_num at ra

/-- **No service is read** while a leader is on its base column under `Z` and a follower is on `Z` or higher, whatever colours are shown. -/
theorem flatStill_service (h : Team x col e) (hc : ∀ j, Foll n (x j).1 → c j ∈ palette col) (hp : Leads x β p) (b0 : β ≠ 0) (o : offs β (x p).1 = 0) (B : FlatBelow β Z (x p))
    (fk : Foll n (x k).1) (zk : Z ≤ (x k).2) : ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have low : (x p).2 < Z := by have := B.1.2; rw [o] at this; linarith
  have lev := flatLow_level h hc hp (offs_inj b0 (o.trans (offs_base b0).symm)) hI
  rcases hI.2.1 _ (SevenLastBadInside.Shown.mem k) fk with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
  · have h1 : (x k).2 - v = X := h1
    linarith
  · have h1 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h1
    have : (0 : ℝ) ≤ rk (palette col) (c k) := Nat.cast_nonneg _
    linarith
  · have h1 : (x k).2 - v < X := h1
    linarith

end static

/-! ## 2. A leader with a target below the home line -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p : Fin w.1.n}
  {s t u T T' T₁ N J : ℕ} {H B Z β : ℝ} {F : Finset (Fin w.1.n)}

/-- **The state while the leader `l'` has a target below the home line**, before and after its first move.  The follower `k` of its half is on `Z` or higher, place and target.  Besides each robot there are a follower `d` of the second colour in this half and one `a` of the first colour, in any half, such that `a`
and its target are always less than `3/4` above `d` and its target.  All followers and their targets are from `3` below to `1/2` above `Z`.  Nothing is said of `l`, and nobody but `k` has to be at rest or on `Z`. -/
structure FlatStillDrift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' k : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  high : Fo r α c k ∧ Own b' (plc r α c 0 k).1 ∧ Z ≤ (plc r α c t k).2 ∧ Z ≤ (tgt r α c t k).2
  near : ∀ i, ∃ d a, ∃ A E : ℝ, (d ≠ i ∧ Fo r α c d ∧ Own b' (plc r α c 0 d).1 ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2 ∧ E ≤ (plc r α c t d).2 ∧ E ≤ (tgt r α c t d).2) ∧
    (a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1 ∧ (plc r α c t a).2 ≤ A ∧ (tgt r α c t a).2 ≤ A) ∧ A < E + 3 / 4
  band : ∀ j, Fo r α c j → (Z - 3 ≤ (plc r α c t j).2 ∧ Z - 3 ≤ (tgt r α c t j).2) ∧ (plc r α c t j).2 ≤ Z + 1 / 2 ∧ (tgt r α c t j).2 ≤ Z + 1 / 2
  lead : FlatBelow b' Z (tgt r α c t l') ∧ (SevenMixed.Line b' Z (plc r α c t l') ∨ FlatBelow b' Z (plc r α c t l'))

/-- **No final phase is read by the robot `i`.** -/
theorem FlatStillDrift.no_pat (G : FlatStillDrift r α c b' l' k Z t) (D : Duo r α c e b b' l l') {d : Fin w.1.n → Fin w.1.m} {X : ℝ} {U : Fin w.1.n → Prop}
    (hU : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → U j) : ¬ Pat w.1.col (plc r α c t) U d X := fun P => by
  obtain ⟨q, a, A, E, ⟨q1, q2, -, q3, q4, -⟩, ⟨a1, a2, a3, a4, -⟩, lt⟩ := G.near i
  have fa := (D.inner t a2).foll
  have fq := (D.inner t q2).foll
  linarith [flatStill_pat P (hU a a1 fa) fa a3 (hU q q1 fq) fq q3]

/-- **After the leader has left the home line** there is no homecoming. -/
theorem FlatStillDrift.no_home (G : FlatStillDrift r α c b' l' k Z t) (D : Duo r α c e b b' l l') (L : FlatBelow b' Z (plc r α c t l')) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h1, h2, -⟩
  have h3 := h1 k (D.inner t G.high.1)
  have h4 := (h2 b' l' (D.lead' t)).2
  linarith [G.high.2.2.1, L.1.2]

/-- **After the leader has left the home line** it has no good view. -/
theorem FlatStillDrift.blind (G : FlatStillDrift r α c b' l' k Z t) (D : Duo r α c e b b' l l') (L : FlatBelow b' Z (plc r α c t l')) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  have z := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 l' hS
  have z' := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' l' hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨d, hd, X, hX⟩ := snd_shown hS
  have hd' : ∀ j, Foll w.1.n (plc r α c t j).1 → d j = w.1.col j := fun j hj => hd j fun e' => tm.not_foll (D.lead' t) (e' ▸ hj)
  rcases hX with hI | hF
  · exact flatStill_service tm (fun j hj => by rw [hd' j hj]; exact mem_palette _ _) (D.lead' t) D.b0' (le_antisymm z' L.1.1) L (D.inner t G.high.1).foll G.high.2.2.1 hI
  · exact G.no_pat D (i := l') (fun _ h _ => h) (pat_of_final (V := (· ≠ l')) hF fun j hj => hd j hj)

/-- **One look of a follower `i`**: it stays, or it is in the half of `b` and its new target is from its place down to `Z - 5/2`. -/
theorem FlatStillDrift.look (G : FlatStillDrift r α c b' l' k Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (hi : r.Looks t i) (fi : Fo r α c i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (Own b (plc r α c 0 i).1 ∧ Z - 5 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  by_cases hH : ∃ X, HomeX (plc r α c t) X
  · obtain ⟨X, hX⟩ := hH
    exact .inl (flatDeep_stay ii hT hX)
  have oz : 0 ≤ offs b' (plc r α c t l').1 := G.lead.2.elim (fun h => h.1.1) fun h => h.1.1
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ii.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, -, h2, h3⟩
  · exact .inl h
  · rcases look_pat tm D.even ii.foll hT home with h | ⟨a, X, -, P, -⟩
    · exact .inl h
    · exact (G.no_pat D (i := i) (fun _ h _ => h) P).elim
  obtain ⟨β0, pl⟩ : β = b ∧ p = l := (D.third hp).resolve_right fun ⟨h4, h5⟩ => by
    subst h4 h5
    exact absurd (sig_inside D.b0' hp.1 tm ii.foll o q1 q2 hs).1 (not_lt.2 oz)
  subst β0 pl
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact .inl h
  swap
  · exact (G.no_pat D (i := i) (fun _ h h' => ⟨h, h'⟩) (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => hd j hj.1 hj.2)).elim
  rcases G.lead.2 with L | L
  swap
  · exact absurd hI (flatStill_service tm (fun j _ => hc j) (D.lead' t) D.b0' (le_antisymm z' oz) L (D.inner t G.high.1).foll G.high.2.2.1)
  have at' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' oz).trans (offs_base D.b0').symm)
  have lev := flatLow_level tm (fun j _ => hc j) (D.lead' t) at' hI
  rw [flatDeep_end D.b0' L at'] at lev
  have lev : X + (plc r α c t i).2 = Z := lev
  obtain ⟨j, ji, j1, j2⟩ := C.half i
  obtain ⟨e1, -⟩ := flatLow_call tm D.even hc hd D.b0 hp ii.foll o q1 q2 hs good ji (D.inner t j1).foll (by rw [D.column t j1]; exact j2) hI
  rw [lev] at e1
  subst e1
  refine .inr ⟨by rwa [D.column t fi] at o, ?_, h3⟩
  have : (q : ℝ) ≤ 2 := by rw [C.card] at q2; exact_mod_cast q2
  unfold row at h2; linarith

/-- A follower is not in both halves. -/
theorem flatStill_side (D : Duo r α c e b b' l l') (hj : Fo r α c j) (o : Own b (plc r α c 0 j).1) (o' : Own b' (plc r α c 0 j).1) : False :=
  D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells 0) hj⟩ o o')

/-- **One event of a follower**: no upper bound for its place and target is lost, nor the bound `Z - 3`; in the half of `l'` no lower bound is lost, and a follower at its target stays there. -/
theorem FlatStillDrift.foll (G : FlatStillDrift r α c b' l' k Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (hj : Fo r α c j) :
    (∀ A : ℝ, (plc r α c t j).2 ≤ A → (tgt r α c t j).2 ≤ A → (plc r α c (t + 1) j).2 ≤ A ∧ (tgt r α c (t + 1) j).2 ≤ A) ∧ (Z - 3 ≤ (plc r α c (t + 1) j).2 ∧ Z - 3 ≤ (tgt r α c (t + 1) j).2) ∧
      (Own b' (plc r α c 0 j).1 → (∀ A : ℝ, A ≤ (plc r α c t j).2 → A ≤ (tgt r α c t j).2 → A ≤ (plc r α c (t + 1) j).2 ∧ A ≤ (tgt r α c (t + 1) j).2) ∧
        (tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = plc r α c t j)) := by
  have D := O.duo
  obtain ⟨⟨b1, b2⟩, -⟩ := G.band j hj
  rcases D.one t j with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, idle, eP, -⟩
  · have hh : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [h1]; rfl
    rw [h2, hh]
    refine ⟨fun A a1 a2 => ⟨SevenLastInside.mix_le g0 g1 a1 a2, a2⟩, ⟨mix_ge g0 g1 b1 b2, b2⟩, fun _ => ⟨fun A a1 a2 => ⟨mix_ge g0 g1 a1 a2, a2⟩, fun h => ⟨by rw [h1, h, mix_self], h⟩⟩⟩
  rw [eP]
  rcases G.look O ht C hl hj with h | ⟨o, h1, h2⟩
  · rw [h]; exact ⟨fun A a1 _ => ⟨a1, a1⟩, ⟨b1, b1⟩, fun _ => ⟨fun A a1 _ => ⟨a1, a1⟩, fun _ => ⟨rfl, rfl⟩⟩⟩
  · exact ⟨fun A a1 _ => ⟨a1, h2.trans a1⟩, ⟨b1, by linarith⟩, fun o' => (flatStill_side D hj o o').elim⟩

/-- **A leader below the home line without a good view stays below it** when it looks; `flatDeep_fall` with a follower that is at most `1/2` above `Z` in place of one on `Z`. -/
theorem flatStill_fall (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hl : r.Looks t l') (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hS : ¬ Snd w.1.col (plc r α c t) l') (hk : Fo r α c k)
    (zk : (plc r α c t k).2 ≤ Z + 1 / 2) (B : FlatBelow b' Z (plc r α c t l')) : FlatBelow b' Z (tgt r α c (t + 1) l') := by
  have D := O.duo
  obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨hH, hS⟩
  obtain ⟨⟨B1, B2⟩, B3⟩ := B
  rcases le_or_gt (offs b' (plc r α c t l').1) (2 / 5) with h | h
  · rw [min_eq_right h] at m1
    exact ⟨⟨B1.trans m1, by linarith⟩, m2.trans B3⟩
  rw [min_eq_left h.le] at m1
  refine ⟨⟨by linarith, ?_⟩, m2.trans B3⟩
  obtain ⟨W, -, hW, o₁, h₁, β, b0, b1, e1, e2, C⟩ := SevenLastSixBelow.look_dest D.n5 (D.lead' t) D.b0' (D.look hl).2.2 hH (O.no_wait ht) hS
  have w1 := hW k (D.inner t hk)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases C with ⟨ho, -⟩ | ⟨h2, -⟩ | ⟨ho, -⟩ | h2 | ⟨-, h2, -⟩ | ⟨-, h2, -⟩
  · linarith
  · rw [e1, h2, sub_self, mul_zero, add_zero]; linarith
  · linarith
  · linarith
  · have : 2 / 5 < offs b' (tgt r α c (t + 1) l').1 := by rw [e1, h2]; exact mix_gt b0 b1 h (by norm_num)
    linarith
  · rw [e1, h2, sub_self, mul_zero, add_zero]; linarith

/-- **One event keeps this state**; `k` stays once it is at its target, and a leader below the home line stays below. -/
theorem FlatStillDrift.next (G : FlatStillDrift r α c b' l' k Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) :
    FlatStillDrift r α c b' l' k Z (t + 1) ∧ (tgt r α c t k = plc r α c t k → plc r α c (t + 1) k = plc r α c t k ∧ tgt r α c (t + 1) k = plc r α c t k) ∧
      (FlatBelow b' Z (plc r α c t l') → FlatBelow b' Z (plc r α c (t + 1) l')) := by
  have D := O.duo
  have L := fun {j} (hj : Fo r α c j) => G.foll O ht C hj
  obtain ⟨k1, k2, k3, k4⟩ := G.high
  have lead : (FlatBelow b' Z (tgt r α c (t + 1) l') ∧ (SevenMixed.Line b' Z (plc r α c (t + 1) l') ∨ FlatBelow b' Z (plc r α c (t + 1) l'))) ∧
      (FlatBelow b' Z (plc r α c t l') → FlatBelow b' Z (plc r α c (t + 1) l')) := by
    rcases D.one t l' with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, idle, eP, -⟩
    · rw [h2, h1]
      refine ⟨⟨G.lead.1, ?_⟩, fun h => flatDeep_mix D.b0' h G.lead.1 g0 g1⟩
      rcases G.lead.2 with h | h
      · rcases flatDeep_leave D.b0' h G.lead.1 g0 g1 with m | m
        · left; rw [m]; exact h
        · exact .inr m
      · exact .inr (flatDeep_mix D.b0' h G.lead.1 g0 g1)
    · have B' := G.lead.1
      rw [idle] at B'
      rw [eP]
      exact ⟨⟨flatStill_fall O ht hl (G.no_home D B') (G.blind D B') k1 (G.band k k1).2.1 B', .inr B'⟩, id⟩
  refine ⟨⟨⟨k1, k2, ((L k1).2.2 k2).1 Z k3 k4⟩, fun i => ?_, fun j hj => ?_, lead.1⟩, ((L k1).2.2 k2).2, lead.2⟩
  · obtain ⟨d, a, A, E, ⟨d1, d2, d3, d4, d5, d6⟩, ⟨a1, a2, a3, a4, a5⟩, lt⟩ := G.near i
    exact ⟨d, a, A, E, ⟨d1, d2, d3, d4, ((L d2).2.2 d3).1 E d5 d6⟩, ⟨a1, a2, a3, (L a2).1 A a4 a5⟩, lt⟩
  · obtain ⟨-, j1, j2⟩ := G.band j hj
    exact ⟨(L hj).2.1, (L hj).1 _ j1 j2⟩

/-- **From such a state the start is over in time.** -/
theorem FlatStillDrift.ends (G : FlatStillDrift r α c b' l' k Z u) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) : False := by
  have D := O.duo
  unfold halfWrongEpochs at hE
  obtain ⟨T₂, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ T₂ := h1
  have h2 := epochs_le E₂
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E l'
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E k
  have key : ∀ τ, u ≤ τ → τ ≤ T → FlatStillDrift r α c b' l' k Z τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => ((ih (by omega)).next O (by omega) C).1
  have Bv : FlatBelow b' Z (plc r α c v l') := by
    have := (key v v1 (by omega)).lead.1
    rwa [v5, ← v4] at this
  have low : ∀ τ, v ≤ τ → τ ≤ T → FlatBelow b' Z (plc r α c τ l') := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => Bv
    | succ τ hτ ih => exact fun h => ((key τ (by omega) (by omega)).next O (by omega) C).2.2 (ih (by omega))
  have rest : ∀ τ, q ≤ τ → τ ≤ T → plc r α c τ k = plc r α c q k ∧ tgt r α c τ k = plc r α c q k := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, q5.trans q4.symm⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨a3, a4⟩ := ((key τ (by omega) (by omega)).next O (by omega) C).2.1 (a2.trans a1.symm)
      exact ⟨a3.trans a1, a4.trans a1⟩
  have dk : Dark r α c l' (Z - 3) (plc r α c q k).2 k s₁ T :=
    ⟨fun τ h3 h4 => (key τ (by omega) h4).no_home D (low τ (by omega) h4), fun τ h3 h4 => (key τ (by omega) h4).blind D (low τ (by omega) h4),
      fun τ h3 h4 i hi => ((key τ (by omega) h4).band i (D.inner 0 hi)).1.1,
      fun τ h3 h4 => ⟨by rw [(rest τ (by omega) h4).1], by rw [(rest τ (by omega) h4).2]⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ G.high.1 dk (by
    rw [C.card]
    have h5 := (low s₁ (by omega) (by omega)).2
    have h7 := (key s₁ (by omega) (by omega)).lead.1.2
    have h6 := hB.1
    push_cast
    constructor <;> linarith) (epochs_earlier h1 E₂)
  exact O.opn u' hu h3

/-! ## 3. A home line on which a leader has a target below it -/

/-- **The followers beside a leader with base `β` for which its first move ends the start**, a condition on the targets at one time: a follower of its half has its target on `Z` or higher; and besides each robot there are a follower `d` of the second colour in this half and one `a` of the first
colour, in any half, with the target of `a` less than `3/4` above that of `d`. -/
def FlatStillFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Z : ℝ) (u : ℕ) : Prop :=
  (∃ k, Fo r α c k ∧ Own β (plc r α c 0 k).1 ∧ Z ≤ (tgt r α c u k).2) ∧
    ∀ i, ∃ d a, (d ≠ i ∧ Fo r α c d ∧ Own β (plc r α c 0 d).1 ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2) ∧ (a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1) ∧
      (tgt r α c u a).2 < (tgt r α c u d).2 + 3 / 4

/-- **A `Homeline` on which the leader `l'` has a target below the line**, with `FlatStillFree` for its half: over in time.  Any number of followers may be pending; nothing is asked of the other leader. -/
theorem flatStill_settled (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T)
    (L : Homeline (plc r α c u) b b' l l' H) (low : FlatBelow b' (H - 5 / 2) (tgt r α c u l'))
    (band : ∀ j, Fo r α c j → H - 5 / 2 - 1 / 2 < (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ H - 5 / 2 + 1 / 2) (A : FlatStillFree r α c b' (H - 5 / 2) u) : False := by
  have D := O.duo
  obtain ⟨h1, -, h3⟩ := L
  obtain ⟨⟨k, k1, k2, k3⟩, A⟩ := A
  have on : ∀ {j}, Fo r α c j → (plc r α c u j).2 = H - 5 / 2 := fun {j} hj => h1 j (D.inner u hj)
  refine FlatStillDrift.ends (k := k) (Z := H - 5 / 2) ⟨⟨k1, k2, (on k1).ge, k3⟩, fun i => ?_, fun j hj => ?_, low, .inl h3⟩ O C hB hN hJ hE
  · obtain ⟨d, a, ⟨d1, d2, d3, d4⟩, ⟨a1, a2, a3⟩, lt⟩ := A i
    refine ⟨d, a, max (H - 5 / 2) (tgt r α c u a).2, min (H - 5 / 2) (tgt r α c u d).2, ⟨d1, d2, d3, d4, by rw [on d2]; exact min_le_left _ _, min_le_right _ _⟩,
      ⟨a1, a2, a3, by rw [on a2]; exact le_max_left _ _, le_max_right _ _⟩, ?_⟩
    have b1 := band d d2
    have b2 := band a a2
    rw [max_lt_iff]
    constructor <;> rw [← sub_lt_iff_lt_add, lt_min_iff] <;> constructor <;> linarith [b1.1, b2.2]
  · have := band j hj
    rw [on hj]
    exact ⟨⟨by linarith, by linarith [this.1]⟩, by linarith, this.2⟩

/-- **Item (3), all followers at rest.**  At a `Homeline` with all followers at their targets the start is over in time if each leader has its target on the home line and not further out than its place, or below the line.  `FlatPosed` is not asked. -/
theorem flatStill_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T)
    (L : Homeline (plc r α c u) b b' l l' H) (rest : ∀ j, Fo r α c j → tgt r α c u j = plc r α c u j) :
    ∃ β p, Leads (plc r α c u) β p ∧ ¬ (SevenMixed.Line β (H - 5 / 2) (tgt r α c u p) ∧ offs β (tgt r α c u p).1 ≤ offs β (plc r α c u p).1) ∧ ¬ FlatBelow β (H - 5 / 2) (tgt r α c u p) := by
  by_contra hno
  push Not at hno
  have D := O.duo
  obtain ⟨h1, h2, h3⟩ := L
  have fo : ∀ j, Fo r α c j → (plc r α c u j).2 = H - 5 / 2 ∧ tgt r α c u j = plc r α c u j := fun j hj => ⟨h1 j (D.inner u hj), rest j hj⟩
  have A : ∀ β p, Leads (plc r α c u) β p → (SevenMixed.Line β (H - 5 / 2) (tgt r α c u p) ∧ offs β (tgt r α c u p).1 ≤ offs β (plc r α c u p).1) ∨ FlatBelow β (H - 5 / 2) (tgt r α c u p) := fun β p hp =>
    or_iff_not_imp_left.2 fun h => hno β p hp fun a => not_le.1 fun b => h ⟨a, b⟩
  rcases A b' l' (D.lead' u) with A' | A'
  swap
  · exact FlatHomely.ends (Z := H - 5 / 2) ⟨fo, ⟨h2, A b l (D.lead u)⟩, h3, A'⟩ O n8 C.card C hB hN hJ hE
  rcases A b l (D.lead u) with A | A
  swap
  · exact FlatHomely.ends (Z := H - 5 / 2) ⟨fo, ⟨h3, .inl A'⟩, h2, A⟩ O.symm n8 C.card C.symm hB.symm hN hJ hE
  refine O.opn u (epochs_le hE) ?_
  have at_end : ∀ {β : ℝ} {p : Fin w.1.n}, β ≠ 0 → SevenMixed.Line β (H - 5 / 2) (plc r α c u p) → (plc r α c u p).1 = β →
      (SevenMixed.Line β (H - 5 / 2) (tgt r α c u p) ∧ offs β (tgt r α c u p).1 ≤ offs β (plc r α c u p).1) → tgt r α c u p = plc r α c u p := fun hb Lp e1 a => by
    have e2 := flatDeep_end hb Lp e1
    obtain ⟨a1, a2⟩ := a
    rw [e2] at a2 ⊢
    exact flatDeep_end hb a1 (offs_inj hb ((le_antisymm (a2.trans (offs_base hb).le) a1.1.1).trans (offs_base hb).symm))
  by_cases hne : (plc r α c u l).1 = b ∧ (plc r α c u l').1 = b'
  · have tm : Team (plc r α c u) w.1.col e := SevenLastMono.team_in D (by rw [hne.1, offs_base D.b0]) (by rw [hne.2, offs_base D.b0'])
    have ey : tgt r α c u = plc r α c u := by
      funext j
      rcases flatDeep_kinds D j with h | rfl | rfl
      · exact rest j h
      · exact at_end D.b0 h2 hne.1 A
      · exact at_end D.b0' h3 hne.2 A'
    refine flatDeep_clean (X := H - 5 / 2) D tm ?_
    rw [ey]
    refine flatDeep_start tm D.even n8 (fun j hj => h1 j (inner_of tm hj)) (fun β p hp => ?_) ?_
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact flatDeep_end D.b0 h2 hne.1
      · exact flatDeep_end D.b0' h3 hne.2
    · obtain ⟨a, -, a1, a2⟩ := C.one l
      obtain ⟨d, -, d1, d2⟩ := C.two l
      exact ⟨a, d, (D.inner u a1).foll, (D.inner u d1).foll, fun h => by rw [h, d2] at a2; norm_num at a2⟩
  · have hH : HomeX (plc r α c u) (H - 5 / 2) := by
      refine ⟨h1, fun β p hp => ?_, ?_⟩
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · exact h3
      · by_cases h : (plc r α c u l).1 = b
        · exact ⟨b', l', D.lead' u, fun h' => hne ⟨h, h'⟩⟩
        · exact ⟨b, l, D.lead u, h⟩
    refine .inr (.inr ⟨H - 5 / 2, ?_, fun g hg => (congrArg Prod.snd (rest g (D.inner 0 hg))).trans (h1 g hg), fun β p hp => ?_⟩)
    · have := (SevenOver.homeAt_iff (n := w.1.n) (H := H - 5 / 2) (v := 0) (SevenSpan.image_iff (plc r α c u))).2 (by rwa [add_zero])
      exact this
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨⟨A.1.1.1, A.2⟩, A.1.2⟩
      · exact ⟨⟨A'.1.1.1, A'.2⟩, A'.1.2⟩

/-! ## 4. A smaller residual -/

/-- **What is left of `FlatLowStill`, a condition on the state at `u`**: beside no leader that is not at its target the followers are `FlatStillFree`. -/
structure FlatStillLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop where
  still : FlatLowStill r α c e b b' l l' F H f u
  free : tgt r α c u l ≠ plc r α c u l → ¬ FlatStillFree r α c b (H - 5 / 2) u
  free' : tgt r α c u l' ≠ plc r α c u l' → ¬ FlatStillFree r α c b' (H - 5 / 2) u

theorem FlatStillLeft.symm (h : FlatStillLeft r α c e b b' l l' F H f u) : FlatStillLeft r α c e b' b l' l F H f u := ⟨h.still.symm, h.free', h.free⟩

/-- On the home line a `FlatPosed` leader that is not at its target has its target below the line. -/
theorem flatStill_aim (hb : β ≠ 0) {x z : ℝ × ℝ} (L : SevenMixed.Line β Z x) (P : FlatPosed β Z x z) (ne : z ≠ x) : FlatBelow β Z z :=
  (flatDeep_aim hb L (P.resolve_left fun h => by linarith [h.1, L.1.2, L.2])).resolve_left ne

/-- **What `FlatStillLeft` takes out of `FlatLowStill` is over in time.** -/
theorem flatStill_left (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) (h : FlatLowStill r α c e b b' l l' F H f u) : FlatStillLeft r α c e b b' l l' F H f u :=
  ⟨h, fun ne A => flatStill_settled O.symm h.low.crew.symm hB.symm hN hJ hE h.low.line.symm (flatStill_aim O.duo.b0 h.low.line.2.1 h.low.posed ne) h.low.band A,
    fun ne A => flatStill_settled O h.low.crew hB hN hJ hE h.low.line (flatStill_aim O.duo.b0' h.low.line.2.2 h.low.posed' ne) h.low.band A⟩

/-- **A leader that is not at its target in the residual**: all followers of its half have their targets below the level; or at most one follower of its half has the second colour; or all followers of the first colour but one at most have their targets more than `1/4` above the level. -/
theorem FlatStillLeft.what (h : FlatStillLeft r α c e b b' l l' F H f u) (ne : tgt r α c u l ≠ plc r α c u l) :
    (∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (tgt r α c u j).2 < H - 5 / 2) ∨
      (∃ i, ∀ d, Fo r α c d → Own b (plc r α c 0 d).1 → (rk (palette w.1.col) (w.1.col d) : ℝ) = 2 → d = i) ∨
      ∃ i, ∀ a, Fo r α c a → (rk (palette w.1.col) (w.1.col a) : ℝ) = 1 → a ≠ i → H - 5 / 2 + 1 / 4 < (tgt r α c u a).2 := by
  have h1 := h.free ne
  unfold FlatStillFree at h1
  rw [not_and_or] at h1
  rcases h1 with h1 | h1
  · push Not at h1; exact .inl h1
  push Not at h1
  obtain ⟨i, h1⟩ := h1
  refine .inr (or_iff_not_imp_left.2 fun h2 => ?_)
  push Not at h2
  obtain ⟨d, d1, d2, d3, d4⟩ := h2 i
  exact ⟨i, fun a a1 a2 a3 => by linarith [h1 d a ⟨d4, d1, d2, d3⟩ ⟨a3, a1, a2⟩, (h.still.low.band d d1).1]⟩

/-- **The usual kind of what is left beside a pending leader.**  If the half of `l` has two followers of the second colour, and besides each robot some follower of the first colour has its target at most `1/4` above the level, then a leader `l` that is not at its target has all followers of its half pending, with targets below the level. -/
theorem FlatStillLeft.half (h : FlatStillLeft r α c e b b' l l' F H f u) (D : Duo r α c e b b' l l') (ne : tgt r α c u l ≠ plc r α c u l)
    (two : ∀ i, ∃ d, d ≠ i ∧ Fo r α c d ∧ Own b (plc r α c 0 d).1 ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2)
    (one : ∀ i, ∃ a, a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1 ∧ (tgt r α c u a).2 ≤ H - 5 / 2 + 1 / 4) :
    ∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → (tgt r α c u j).2 < H - 5 / 2 ∧ tgt r α c u j ≠ plc r α c u j := by
  rcases h.what ne with h1 | ⟨i, h1⟩ | ⟨i, h1⟩
  · exact fun j j1 j2 => ⟨h1 j j1 j2, fun e' => by have := h1 j j1 j2; rw [e', h.still.low.line.1 j (D.inner u j1)] at this; exact lt_irrefl _ this⟩
  · obtain ⟨d, d1, d2, d3, d4⟩ := two i
    exact absurd (h1 d d2 d3 d4) d1
  · obtain ⟨a, a1, a2, a3, a4⟩ := one i
    linarith [h1 a a2 a3 a1]

/-- Epochs from a `Strayed` state to the end of the start, or to a `FlatStillLeft` state. -/
def flatStillEpochs (J N : ℕ) : ℕ := flatLowEpochs J N + halfWrongEpochs J N

/-- **A `Strayed` state at a `HalfAway`**, two colours: over in time, or `FlatStillLeft` at some later state, at which all robots of `F` but the fallen one `f` still have their old targets. -/
theorem over_or_flatStillLeft (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatStillEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatStillLeft r α c e b b' l l' F H f u := by
  unfold flatStillEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h h' => hO ⟨u, h, h'⟩⟩
  obtain ⟨u, f, h1, h2, h3, h4, h5⟩ := (over_or_flatLowStill D hκ hF hB hN hJ A L hE₁).resolve_left fun ⟨u, h1, h2⟩ => hO ⟨u, h1.trans l2, h2⟩
  exact .inr ⟨u, f, h1, h2.trans l2, h3, h4, flatStill_left O hB hN hJ (epochs_earlier h2 hE₂) h5⟩

/-- **What is left of `FlatLowStillRest`**: every `Strayed` state at `t` leads to a `FlatStillLeft` state up to `T`. -/
structure FlatStillRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  old : FlatLowStillRest r α c e b b' l l' H t T
  left : ∀ F, Strayed r α c e b b' l l' F H t → ∃ u f, t ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c t g) ∧ FlatStillLeft r α c e b b' l l' F H f u

/-- **What `FlatStillRest` takes out of `FlatLowStillRest` is over in time**, two colours. -/
theorem over_or_flatStillRest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (flatStillEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatStillRest r α c e b b' l l' H t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨(over_or_flatLowStillRest D hκ hF hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _))).resolve_left hO, fun F L => (over_or_flatStillLeft D hκ hF hB hN hJ h.away L hE).resolve_left hO⟩

/-- `FlatLowStillStep` with `FlatStillRest` in place of `FlatLowStillRest`. -/
def FlatStillStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T T' : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatStillRest r α c e b b' l l' H σ T' ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatStillStep.flatLowStillStep (h : FlatStillStep r α c e b b' l l' s T T') : FlatLowStillStep r α c e b b' l l' s T T' := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatStillStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatStillRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T T' : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatStillStep r α c e b b' l l' s T T' ∧ FlatStillStep r α c e b' b l' l s T T'

/-- **`HomeFlatStillRest` is contained in `HomeFlatLowStillRest`.** -/
theorem HomeFlatStillRest.homeFlatLowStillRest (h : HomeFlatStillRest r α c e b b' l l' t T₁ T T') : HomeFlatLowStillRest r α c e b b' l l' t T₁ T T' :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.flatLowStillStep, (h.rest s hs).2.flatLowStillStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatStillRest` for one of the leaders.  The hypotheses are those of `SevenLastHomeOutFlatLow.over_or_homeFlatLowStillRest`, with `flatStillEpochs` for the last epochs. -/
theorem over_or_homeFlatStillRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (flatStillEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatStillRest r α c e b b' l l' t T₁ T T' ∨ HomeFlatStillRest r α c e b' b l' l t T₁ T T' := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → FlatLowStillStep r α c e b b' l l' s T T' → FlatStillStep r α c e b b' l l' s T T' := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatStillRest D hκ hF hB hN hJ h.old.old.old.old.wrong (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases (over_or_homeFlatLowStillRest D n8 hκ hF hB hN hJ K st first St home home' off hE₁ hE₂ (epochs_fewer hE₃ (Nat.le_add_right _ _))).resolve_left hO with h | h
  · exact .inr (.inl ⟨h.old, fun s hs => ⟨step D hB (h.rest s hs).1, step D.symm hB.symm (h.rest s hs).2⟩⟩)
  · exact .inr (.inr ⟨h.old, fun s hs => ⟨step D.symm hB.symm (h.rest s hs).1, step D hB (h.rest s hs).2⟩⟩)

end time

end SevenLastHomeOutFlatLowStill

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
