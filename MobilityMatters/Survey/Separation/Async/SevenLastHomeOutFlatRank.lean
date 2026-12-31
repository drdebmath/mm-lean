module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFlatLowStill
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsWay

@[expose] public section

/-!
# Even teams, case B with both leaders home: followers pending upwards on a home line, two followers off it, and the wrong rank

Hub task 8122, after 8105 (`SevenLastHomeOutFlatLowStill.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on `FlatStillLeft`: none of the three items of the brief is settled in full.  There is no counterexample.

**The question.**  At a `Homeline` all followers are level at `Z = H - 5/2` and both leaders are on the home line to this height.  A robot is *pending* if it is not at its target.  8105 left `FlatStillLeft`; it says nothing new if both leaders are at their targets.  The brief asks for (1) one pending follower `f` with its target below `Z`,
first of all when its leader stops at a signal point of `f` for the wrong rank; (2) more than `n - 7` pending followers; both with the leaders at their targets; (3) all followers at rest and a leader with its target inside, above the home line or further out, and whether the height cap in `FlatBelow` leaves out a far target.

## Results

1. **A follower pending upwards** (`flatRank_settled`, part of item (2)): the start is over in time if some follower `f` has its target above `Z`, a follower `g` of the same half, further from the base, has its target on `Z` or lower, and besides each robot there are a follower `d` of the second colour in this half, not nearer to
   the base than `f`, and one `a` of the first colour, anywhere, with the target of `a` less than `3/4` above that of `d`.  **The leaders may be at their targets or not, and any number of followers may be pending.**
2. **The smaller residual** (`over_or_flatRankLeft`): a condition on one state, `FlatStillLeft` without such an `f` in either half (`FlatRankFront`) and with no leader target more than `2/5` outside.  It is contained in `FlatStillLeft` (the field `still`), and what it takes out is over in time (`flatRank_left`).
3. **What is left of followers pending upwards** (`FlatRankLeft.what`, and `FlatRankLeft.symm` for the other half): from such an `f` outwards all followers of its half are pending upwards; or at most one of them has the second colour; or all followers of the first colour but one at most have their targets above `Z + 1/4`.
4. **The wrong rank** (`flatRank_sunk`, a part of item (1)): if at some time a follower rests on a height `Y` and another one is, place and target, strictly below **its own row** under `Y`, the start is over in time.  So if `f`, of rank 1, is sent to the row of rank 2 and arrives there while some follower rests on `Z`, all is over.
   No `Homeline` is asked, and nothing of the other followers but that they are at most `3` below `Y`.
5. **Two followers off the line** (`flatRank_two`, towards item (2)): if two followers of one half are, place and target, strictly between `Z - 1` and `Z`, and another one rests on `Z`, then under the conditions of `FlatRankTwo` on colours and leaders the start is over in time.
6. **The cap in `FlatBelow`** (item (3)): below the slanted line it leaves out only targets more than `2/5` outside (`flatRank_cap`), and these end the start whatever the followers do (`flatRank_uncapped`, from `cutsWay_far_ends` of `SevenLastHomeOutCutsWay.lean`).  So nothing is lost by the cap.
7. `over_or_flatRankRest` and `over_or_homeFlatRankRest` put `FlatRankLeft` into the residuals `FlatStillRest` and `HomeFlatStillRest` of 8105.  As there, `FlatRankRest` is not a condition on the state at `t` alone: it asks for a later state, up to `T`, that is `FlatRankLeft`.

**Results 4 and 5 are about later states.**  They do not make `FlatRankLeft` smaller: from a `Homeline` it is not proved that such a state is reached.

## Why

* **Result 1.**  While `f` is on `Z` it is not on its row, and a leader calls nobody before all nearer followers of its half are on their rows; so from `f` outwards nobody is called.  A service on another level would need `f` and `g` both called by one leader (`flatRank_level`).  Once `f` has left `Z` (within one epoch) the same
  argument excludes every service, and `f`, `g` are not level, so there is no homecoming.  A final phase needs `a` at least `3/4` above `d`.  So `f` rests and the leaders never have a good view again, which ends the start (`dark_over`, 7857).
* **Result 4.**  The follower on `Y` needs a level of `Y` or higher; the one below its row needs a lower one.  So nobody has a good view but the sunk follower itself, which does not know its colour, and it can only be called further down.
* **Result 5.**  The level would be `Z` or higher, so both followers would have to be called by the same leader, which stands at one signal point only.

## By hand (NOT a proof, no Lean statement)

* **Item (1).**  After the wrong rank, `f` on its way from `Z` to `Z - 5/2` can stop on its own row `Z - 3/2` or above it for as long as the scheduler likes.  Exactly on its row it is no obstacle for a service on `Z`, so other followers can be served meanwhile.  Result 4 begins only when `f`, place and target, is below its row.
* **Item (2).**  A follower with its target strictly between its row and `Z` is no obstacle for good: if its leader is exactly at its signal point it is called and goes on to its row.  So pending followers of one half can leave `Z` one after the other, and `flatRank_two` does not apply.
* **How much result 1 takes out.**  In the runs behind this residual the old targets of the robots of `F` are below their own rows, and a robot of `F` that is still on its way to one has come down to `Z`; so its target is not above `Z`.  A follower pending upwards must have got its target later.  No run with one is known, so
  result 1 may take out only states that do not occur.  The usual kind, pending downwards with both leaders at their targets, is still in `FlatRankLeft`.

## Status

*Duo*: `D : Duo`, an admitted run of an even team with `n ≥ 5`, two colours or more, and its two leaders.  *Open*: `O : Opn … T`, `Duo`, Frame and not over up to `T`; with *`ht`*, `t ≤ T`.  *Two*: `hκ`, exactly two colours.  *Frame*: `hF`.  *Low*: `hB`.  *Sizes*: `hN`, `hJ`.  *Epochs*: `hE`, from the state to `T`.
*Eight*: `n8`, `n ≥ 8`.  *Team*: `h` or `tm`.  *Crew*: `C : FlatCrew` for `F`, a condition on the start (exactly two colours, `|F| + 6 ≤ n`, all followers outside `F` of the second colour, followers of both colours and in both halves besides each robot).  *Line*: `L : Homeline` at `u`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`flatRank_settled`** | Open, Crew, Low, Sizes, Epochs (`halfWrongEpochs`), Line; `low`, `low'`: the targets of the leaders are at most `Z + 1/10`; `band`: every target of a follower is more than `Z - 1/2` and at most `Z + 1/2`; `A : FlatRankFront` for the half of `l` at `u` | PROVED: contradiction with Open, so over by `T` |
| **`over_or_flatRankLeft`** | Duo, Two, Frame, Low, Sizes, Epochs (`flatRankEpochs`); `A : HalfAway` at `s`; `L : Strayed` for `F` at `s` | PROVED: over by `T`, or `FlatRankLeft` at some `u` from `s` to `T`, where all robots of `F` but `f` have their old targets |
| `flatRank_left` | Open, Low, Sizes, Epochs (`flatRankLast`); `h : FlatStillLeft` at `u` | PROVED: `FlatRankLeft` at `u` |
| **`FlatRankLeft.what`** | `FlatRankLeft` at `u`; `f1`, `f2`, `up`: `f` is a follower of the half of `b` with its target above `Z` | PROVED: one of the three cases of result 3 |
| **`flatRank_sunk`** | `G : FlatRankSunk` at `u`, Open, Crew, Low, Sizes, Epochs (`darkEpochs`); `top`: place and target of `l'` are at most `Y + 10` | PROVED: contradiction with Open |
| **`flatRank_two`** | `G : FlatRankTwo` at `u`, Open, Low, Sizes, Epochs (`darkEpochs`) | PROVED: contradiction with Open |
| `flatRank_cap` | `h0`, `h1`: outside, below the slanted line; `h2`: not `FlatBelow` | PROVED: more than `2/5` outside |
| `flatRank_uncapped` | Open, Low, Sizes, Epochs (`1 + goneEpochs`); `h0`, `h1`: the target of `l'` is outside and below the slanted line | PROVED: it is `FlatBelow` |
| `over_or_flatRankRest` | Duo, Two, Frame, Low, Sizes, Epochs (`flatRankEpochs`); `h : HalfWrong` at `t` | PROVED: over by `T`, or `FlatRankRest` at `t` up to `T` |
| `over_or_homeFlatRankRest` | Duo, Eight, Two, Frame, Low, Sizes; `K : RestRooted` at `s`; `st : s ≤ t`; `first`: no last step from `s` on before `t`; `St : LastStep` at `t`; `home`, `home'`: both leaders on their base columns; `off`: the target of one of them is off its base column; `hE₁`, `hE₂`, `hE₃` (epochs from `t` to `T₁`, `T`, `T'`) | PROVED: over by `T'`, or `HomeFlatRankRest` for one of the leaders |
| `FlatRankStep.flatStillStep`; `HomeFlatRankRest.homeFlatStillRest` | the smaller residual | PROVED: containment |
| `FlatRankRise.ends` | `G : FlatRankRise` at `u`, Open, Crew, Low, Sizes, Epochs (`halfWrongEpochs`) | PROVED: contradiction with Open |
| `FlatRankRise.next`, `FlatRankSunk.next` | the state at `t`, Open, `ht`, Crew | PROVED, one event: the state is kept |
| `FlatRankTwo.next` | the state at `t`, Open, `ht` | PROVED, one event: the state is kept |
| `FlatRankRise.foll` | `FlatRankRise` at `t`, Open, `ht`, Crew; `hj`: `j` is a follower | PROVED, one event: upper bounds for place and target are kept; from `f` outwards the target, lower bounds and rest too |
| `FlatRankRise.led` | `FlatRankRise` at `t`, Duo; `D'`: Duo with `p'` for one of its leaders; `h`: place and target of `p'` are at most `Z + 1/10` | PROVED, one event: so they are after it |
| `FlatRankRise.look`, `FlatRankSunk.look` | the state at `t`, Open, `ht`, Crew; `hi`, `fi`: the follower `i` looks | PROVED, one look: it stays, or it goes down and is nearer than `f` or in the other half; or it stays, or it is `f` and goes down |
| `FlatRankTwo.look`; `FlatRankTwo.stay` | `FlatRankTwo` at `t`, Open, `ht`; `hi`, `fi`: the follower `i` looks; or Team, `hH`: no homecoming, `hT`: `f` looks, `hc`, `hd`, `hI`: it reads a service with the right colours for the other followers | PROVED, one look: the follower stays |
| `FlatRankRise.aim` | `FlatRankRise` at `t`, Duo; `D'`, `hl`: the leader `p'` looks | PROVED, one look: its new target is at most `Z + 1/10` |
| `FlatRankRise.good`, `FlatRankRise.home`, `FlatRankRise.low`, `FlatRankRise.no_pat` | `FlatRankRise` at `t`, Duo; for `good` a leader `hp` with a good view `hS`; for `home` a homecoming `h`; for `no_pat` `hU`: all followers but `i` are in `U` | PROVED, one state: `f` is on `Z`, and the leader gets no target above it; the homecoming is to `Z`; no leader is above `Z + 1/10`; no final phase |
| `FlatRankSunk.blind`; `FlatRankTwo.blind` | the state at `t`, Duo, a leader `hp`; for the first also Two | PROVED, one state: no homecoming, no good view of this leader |
| `FlatRankTwo.no_service`, `FlatRankTwo.no_pat`, `FlatRankTwo.low`, `FlatRankTwo.swap` | `FlatRankTwo` at `t`, Duo (not for `swap`); for `no_service` Team, `df`, `dg`: the colours of `f`, `g` are shown right; for `no_pat` `hU` | PROVED: helpers |
| `flatRank_level` | Team; `S`, `O`: a service on `Ξ` in order; `hb`; `low`: no leader above `Z + 1/10`; `f`, `g` followers of this half, `far`: `g` is further from the base, `zf`, `zg`, `zg'`: `f` on `Z` or higher, `g` on `Z` or less than `1/2` lower | PROVED, one state: `Ξ = Z`, and `f` is on it |
| `flatRank_look` | Team; `hp`, `hS`: a leader with a good view; `no`: no final phase | PROVED, one look: a service on some `Ξ` in order, and no new target above `Ξ` |
| `flatRank_pair` | Team, `hb`, `low`; `fk`, `zk`: a follower on `Z`; two followers `ne` of this half between `Z - 1` and `Z`, their colours shown right | PROVED, one view: no service |
| `flatRank_no_service`; `flatRank_no_final` | a follower on `Y`, one below its own row under `Y`; `hc`: its colour is shown right; or Two and `hc`: all colours shown are colours of the team | PROVED, one view: no service; no final phase |
| `flatRank_sig`, `flatRank_top`, `flatRank_posed`, `FlatRankLeft.symm` | a leader at a signal point; a follower in a service view; a `FlatPosed` leader on the home line; `FlatRankLeft` | PROVED: helpers |
| `FlatRankPast`, `FlatRankRise`, `FlatRankFront`, `FlatRankSunk`, `FlatRankTwo`, `FlatRankLeft`, `FlatRankRest`, `FlatRankStep`, `HomeFlatRankRest`, `flatRankLast`, `flatRankEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **Item (1)**: only `f` is pending, its target is below `Z`, and both leaders are at their targets.  `FlatRankLeft` is `FlatStillLeft` in this case.  Only the end is settled in which `f`, place and target, gets below its own row while a follower rests on `Z` (`flatRank_sunk`).  Open: that `f` gets there; `f` on its row or above it while
  others are served; the leader that goes straight down and is stopped at the signal point for the wrong rank, before `f` has arrived; and the last signals while a leader still has an old target.
* **The rest of item (2)**: more than `n - 7` pending followers with both leaders at their targets, if none is pending upwards or one of the three cases of `FlatRankLeft.what` holds.  This has the usual case, all pending followers with targets below `Z`; there only the later states of `flatRank_two` are settled.  Beside a pending leader,
  what `FlatStillLeft.what` lists.
* **The rest of item (3)**: a `Homeline` with all followers at rest and a leader whose target is strictly inside its base, above the home line, or on it and further out than its place, up to `2/5`.
* **Whether `FlatStillLeft`, `FlatRankLeft`, `FlatRankFront`, `FlatRankSunk` or `FlatRankTwo` occurs in an admitted run, and whether `FlatRankLeft` is strictly smaller there**: no run is given; only the containment is proved, and that the difference is over in time.
* **All that 8069 and 8048 list as open outside `FlatLow`**, taken over: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; another depth (a target above the place, less than `1/2` below it, or `3/2` or more below it); a leader of its half with its colour; the leader `l` with
  a wrong target; which of these cases and which `Strayed` states occur; whether any of it occurs after a first last step of case B (7932); three or more colours; `HalfStuck`, the other alternative of `FlatRankStep`; and what 7940, 7962, 7988, 8011, 8032 and the files before them list.  So the correctness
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

namespace SevenLastHomeOutFlatRank

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastBadInside (Shown gate svc_foll)
open SevenLastAloneAfter (Dark darkEpochs dark_over snd_shown)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_inj)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (goneEpochs)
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
open SevenLastHomeOutFlatLowStill
open SevenLastHomeOutCutsWay (cutsWay_far_ends)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {Z Y v X Ξ β ρ γ : ℝ} {a d f g i j k p : Fin n} {z : ℝ × ℝ}
  {c : Fin n → Fin m} {V : Fin n → Prop}

/-- A leader at a signal point is at most `1/3` below the level. -/
theorem flatRank_sig (h : Team x col e) (hb : Base n β) (fi : Foll n (x i).1) (oi : Own β (x i).1) {q : ℕ} (q1 : 1 ≤ q) (q2 : q ≤ (palette col).card)
    (hs : x p = sig n (palette col).card β Ξ (x i).1 q) : Ξ - 1 / 3 ≤ (x p).2 := by
  obtain ⟨σ, a, d, -, a0, d0, had, -, he⟩ := sig_form hb (h.onCol fi) oi fi q1 q2
  rw [hs, he Ξ]
  show Ξ - 1 / 3 ≤ Ξ - d
  nlinarith

/-- **The level of a service while `f` is on `Z` or higher and `g`, of the same half and further from its base, is on `Z` or lower**, less than `1/2`: it is `Z`, and `f` is on it.  For a level above `Z` both would have to be called, but `g` is not called before `f` is on its row. -/
theorem flatRank_level (h : Team x col e) (S : Serve col x x Ξ) (O : Ord col x x Ξ) (hb : Base n β) (low : ∀ γ p, Leads x γ p → (x p).2 ≤ Z + 1 / 10)
    (ff : Foll n (x f).1) (of : Own β (x f).1) (zf : Z ≤ (x f).2) (fg : Foll n (x g).1) (og : Own β (x g).1) (far : |(x f).1 - β| < |(x g).1 - β|)
    (zg : (x g).2 ≤ Z) (zg' : Z - 1 / 2 < (x g).2) : Ξ = Z ∧ (x f).2 = Z := by
  obtain ⟨p, hp⟩ := h.lead_ex hb
  have top : Ξ ≤ Z + 1 / 10 + 1 / 3 := by
    obtain ⟨q, fq, oq, s, s', s0, s1, -, -, e1, -⟩ := S.lead β p hp
    obtain ⟨σ, a, d, -, a0, d0, had, -, he⟩ := sig_form hb (h.onCol fq) oq fq (rk_pos (mem_palette col q)) (rk_le (palette col) (col q))
    have e2 : (x p).2 = Ξ + s * ((sig n (palette col).card β Ξ (x q).1 (rk (palette col) (col q))).2 - Ξ) := congrArg Prod.snd e1
    rw [he Ξ] at e2
    have e2 : (x p).2 = Ξ + s * (Ξ - d - Ξ) := e2
    have : d ≤ 1 / 3 := by nlinarith
    nlinarith [low β p hp]
  have rf := rowOf_le col Ξ f
  have rg := rowOf_le col Ξ g
  have f1 : (x f).2 ≤ Ξ ∧ (x f).2 ≠ rowOf col Ξ f := by
    refine ⟨?_, fun h => by linarith⟩
    rcases (S.foll f ff).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩
    · exact h1.le
    · linarith
    · exact h1
  rcases (S.foll g fg).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, γ, p', hp', o', e1, -⟩
  · exact ⟨by linarith [f1.1], by linarith [f1.1]⟩
  · linarith
  · exfalso
    obtain rfl := own_unique hp'.1 hb (h.onCol fg) o' og
    exact f1.2 ((O γ p' hp').1 g fg og 1 one_pos le_rfl (by rw [onWay_one]; exact e1) f ff of far)

/-- **A leader that looks at a good view which is no final phase** reads a service, and its new target is not above the level. -/
theorem flatRank_look (h : Team x col e) (hp : Leads x β p) (hS : Snd col x p) (no : ∀ X c, ¬ Pat col x (· ≠ p) c X) :
    ∃ Ξ, Serve col x x Ξ ∧ Ord col x x Ξ ∧ ∀ ρ z, Turn col x p ρ z → z.2 ≤ Ξ := by
  have eS : ∀ d, SevenSeenInside.seenBy col x p d = Shown x (fun j => if j = p then d else col j) 0 := fun d => by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  have nf : ¬ ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (SevenSeenInside.seenBy col x p a) Ξ := by
    rintro ⟨a, -, Ξ, hF⟩
    rw [eS a] at hF
    exact no _ _ (pat_of_final (V := (· ≠ p)) hF fun j hj => ite_eq_right hj)
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x p a) Ξ := hI.resolve_right fun hF => nf ⟨a, ha, Ξ, hF⟩
  obtain ⟨S, O⟩ := SevenSeenService.serve_of h hp hI
  refine ⟨Ξ, S, O, fun ρ z hT => ?_⟩
  obtain ⟨S', -⟩ := SevenSeenService.lead_look h hp hT hI nf
  obtain ⟨q, fq, oq, s, s', -, -, s0, s1, -, e1, -⟩ := S'.lead β p hp
  obtain ⟨σ, a, d, -, a0, d0, -, -, he⟩ := sig_form hp.1 (h.onCol fq) oq fq (rk_pos (mem_palette col q)) (rk_le (palette col) (col q))
  rw [Function.update_self] at e1
  have e2 : z.2 = Ξ + s' * ((sig n (palette col).card β Ξ (x q).1 (rk (palette col) (col q))).2 - Ξ) := congrArg Prod.snd e1
  rw [he Ξ] at e2
  have e2 : z.2 = Ξ + s' * (Ξ - d - Ξ) := e2
  nlinarith

/-- In a service view no follower is above the level, whatever colours are shown. -/
theorem flatRank_top (fk : Foll n (x k).1) (hI : InService n (palette col) (Shown x c v) X) : (x k).2 ≤ X + v := by
  rcases hI.2.1 _ (SevenLastBadInside.Shown.mem k) fk with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
  · have h1 : (x k).2 - v = X := h1
    linarith
  · have h1 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h1
    have : (0 : ℝ) ≤ rk (palette col) (c k) := Nat.cast_nonneg _
    linarith
  · have h1 : (x k).2 - v < X := h1
    linarith

/-- **A follower `f` strictly below its own row under `Y` and a follower `k` on `Y`: no service** is read by a robot that knows the colour of `f`. -/
theorem flatRank_no_service (hc : c f = col f) (fk : Foll n (x k).1) (zk : (x k).2 = Y) (ff : Foll n (x f).1) (zf : (x f).2 < rowOf col Y f) : ¬ InService n (palette col) (Shown x c v) X := fun hI => by
  have h1 := flatRank_top fk hI
  have r1 := rowOf_le col Y f
  rw [row_val] at zf
  rcases svc_foll hc ff hI with h2 | h2 | ⟨-, -, -, -, -, h2, -⟩
  · rw [← row_val] at zf; linarith
  · rw [row_val] at h2; linarith
  · rw [row_val] at h2; linarith

/-- **The same two followers fit no final phase**, two colours, whatever colours of the team are shown. -/
theorem flatRank_no_final (hκ : (palette col).card = 2) (hc : ∀ j, c j ∈ palette col) (fk : Foll n (x k).1) (zk : (x k).2 = Y) (ff : Foll n (x f).1) (zf : (x f).2 < rowOf col Y f) :
    ¬ InFinal n (palette col) (Shown x c v) X := fun hF => by
  have h1 : |(x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (SevenLastBadInside.Shown.mem k) fk).1
  have h2 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (SevenLastBadInside.Shown.mem f) ff).1
  have r1 := rowOf_le col Y f
  have a1 : (1 : ℝ) ≤ rk (palette col) (c k) := by exact_mod_cast rk_pos (hc k)
  have a2 : (rk (palette col) (c f) : ℝ) ≤ 2 := by
    rcases two_ranks hκ (hc f) with h | h <;> linarith
  linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- **Two followers of one half strictly between `Z - 1` and `Z`, and a follower on `Z`: no service** is read by a robot that knows the colours of the two.  The level would be `Z` or higher, so both would have to be called by the same leader. -/
theorem flatRank_pair (h : Team x col e) (hb : Base n β) (low : ∀ γ p, Leads x γ p → (x p).2 ≤ Z + 1 / 10) (fk : Foll n (x k).1) (zk : (x k).2 = Z) (ne : f ≠ g)
    (cf : c f = col f) (ff : Foll n (x f).1) (of : Own β (x f).1) (zf : Z - 1 < (x f).2 ∧ (x f).2 < Z) (cg : c g = col g) (fg : Foll n (x g).1) (og : Own β (x g).1) (zg : Z - 1 < (x g).2 ∧ (x g).2 < Z) :
    ¬ InService n (palette col) (Shown x c v) X := fun hI => by
  have lev := flatRank_top fk hI
  obtain ⟨p, hp⟩ := h.lead_ex hb
  have top : X - 1 / 3 ≤ (x p).2 - v := SevenLastBadInside.reach_ge (hI.2.2 β hp.1 _ (SevenLastBadInside.Shown.mem p) hp.2)
  have lp := low β p hp
  have call : ∀ j, c j = col j → Foll n (x j).1 → Own β (x j).1 → Z - 1 < (x j).2 ∧ (x j).2 < Z → x p = signalFor col x β (X + v) j := fun j cj fj oj zj => by
    have rj := rowOf_le col (X + v) j
    rcases svc_foll cj fj hI with h1 | h1 | ⟨γ, p', hp', o', h1, -⟩
    · linarith [zj.2]
    · linarith [zj.1]
    · obtain rfl := own_unique hp'.1 hb (h.onCol fj) o' oj
      rwa [h.lead_one hp hp']
  exact ne (h.foll_inj ff fg (SevenLowWide.sig_tells hb (h.onCol ff) of ff (rk_pos (mem_palette col f)) (rk_le _ _) (h.onCol fg) og fg (rk_pos (mem_palette col g)) (rk_le _ _)
    (congrArg Prod.fst ((call f cf ff of zf).symm.trans (call g cg fg og zg)))).1)

end static

/-! ## 2. A follower on its way above the home line -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p : Fin w.1.n}
  {s t u T T' T₁ N J : ℕ} {H B Z Y β : ℝ} {F : Finset (Fin w.1.n)}

/-- `j` is a follower of the half of `b`, and not nearer to the base than `f`. -/
def FlatRankPast (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (f j : Fin w.1.n) : Prop :=
  Fo r α c j ∧ Own b (plc r α c 0 j).1 ∧ |(plc r α c 0 f).1 - b| ≤ |(plc r α c 0 j).1 - b|

/-- **The state while the follower `f` has its target above `Z`**, before and after it leaves `Z`.  The follower `g` of its half is further from the base and not above `Z`.  Besides each robot there are a follower `d` of the second colour, not nearer to this base than `f`, and one `a` of the first colour, in any half,
such that `a` and its target are always less than `3/4` above `d` and its target.  No follower and no target is more than `3` below `Z`; no leader and no target of one is more than `1/10` above it. -/
structure FlatRankRise (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' f g : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  up : (Fo r α c f ∧ Own b (plc r α c 0 f).1) ∧ Z ≤ (plc r α c t f).2 ∧ Z < (tgt r α c t f).2
  far : (Fo r α c g ∧ Own b (plc r α c 0 g).1 ∧ |(plc r α c 0 f).1 - b| < |(plc r α c 0 g).1 - b|) ∧ ((plc r α c t g).2 ≤ Z ∧ (tgt r α c t g).2 ≤ Z) ∧ Z - 1 / 2 < (plc r α c t g).2 ∧ Z - 1 / 2 < (tgt r α c t g).2
  near : ∀ i, ∃ d a, ∃ A E : ℝ, (d ≠ i ∧ FlatRankPast r α c b f d ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2 ∧ E ≤ (plc r α c t d).2 ∧ E ≤ (tgt r α c t d).2) ∧
    (a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1 ∧ (plc r α c t a).2 ≤ A ∧ (tgt r α c t a).2 ≤ A) ∧ A < E + 3 / 4
  band : ∀ j, Fo r α c j → Z - 3 ≤ (plc r α c t j).2 ∧ Z - 3 ≤ (tgt r α c t j).2
  lead : ((plc r α c t l).2 ≤ Z + 1 / 10 ∧ (tgt r α c t l).2 ≤ Z + 1 / 10) ∧ (plc r α c t l').2 ≤ Z + 1 / 10 ∧ (tgt r α c t l').2 ≤ Z + 1 / 10

/-- **No final phase is read by the robot `i`.** -/
theorem FlatRankRise.no_pat (G : FlatRankRise r α c b l l' f g Z t) (D : Duo r α c e b b' l l') {d : Fin w.1.n → Fin w.1.m} {X : ℝ} {U : Fin w.1.n → Prop}
    (hU : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → U j) : ¬ Pat w.1.col (plc r α c t) U d X := fun P => by
  obtain ⟨q, a, A, E, ⟨q1, ⟨q2, -⟩, q3, q4, -⟩, ⟨a1, a2, a3, a4, -⟩, lt⟩ := G.near i
  have fa := (D.inner t a2).foll
  have fq := (D.inner t q2).foll
  linarith [flatStill_pat P (hU a a1 fa) fa a3 (hU q q1 fq) fq q3]

theorem FlatRankRise.low (G : FlatRankRise r α c b l l' f g Z t) (D : Duo r α c e b b' l l') : ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z + 1 / 10 := fun γ p hp => by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact G.lead.1.1
  · exact G.lead.2.1

/-- A homecoming can only be to `Z`, with `f` on it. -/
theorem FlatRankRise.home (G : FlatRankRise r α c b l l' f g Z t) (D : Duo r α c e b b' l l') {X : ℝ} (h : HomeX (plc r α c t) X) : X = Z ∧ (plc r α c t f).2 = Z := by
  have h1 := h.1 f (D.inner t G.up.1.1)
  have h2 := h.1 g (D.inner t G.far.1.1)
  have h3 := G.up.2.1
  have h4 := G.far.2.1.1
  constructor <;> linarith

/-- **What a good view of a leader is**: a service on `Z` with `f` on it, and the leader gets no target above `Z`. -/
theorem FlatRankRise.good (G : FlatRankRise r α c b l l' f g Z t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    (plc r α c t f).2 = Z ∧ ∀ ρ z, Turn w.1.col (plc r α c t) p ρ z → z.2 ≤ Z := by
  have z1 := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 p hS
  have z2 := not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' p hS
  have tm := SevenLastMono.team_in D z1 z2
  obtain ⟨Ξ, S, Q, hz⟩ := flatRank_look tm hp hS fun X c => G.no_pat D (i := p) fun _ h _ => h
  obtain ⟨⟨f1, f2⟩, f3, -⟩ := G.up
  obtain ⟨⟨g1, g2, g3⟩, ⟨g4, -⟩, g5, -⟩ := G.far
  obtain ⟨e1, e2⟩ := flatRank_level tm S Q (D.lead t).1 (G.low D) (D.inner t f1).foll (by rwa [D.column t f1]) f3 (D.inner t g1).foll (by rwa [D.column t g1]) (by rwa [D.column t f1, D.column t g1]) g4 g5
  exact ⟨e2, fun ρ z hT => e1 ▸ hz ρ z hT⟩

/-- **One look of a leader** keeps it at most `1/10` above `Z`. -/
theorem FlatRankRise.aim (G : FlatRankRise r α c b l l' f g Z t) (D : Duo r α c e b b' l l') {γ γ' : ℝ} {p p' : Fin w.1.n} (D' : Duo r α c e γ γ' p p') (hl : r.Looks t p') : (tgt r α c (t + 1) p').2 ≤ Z + 1 / 10 := by
  obtain ⟨-, -, hT⟩ := D'.look hl
  have h1 := G.low D γ' p' (D'.lead' t)
  by_cases hH : ∃ X, HomeX (plc r α c t) X
  · obtain ⟨X, hX⟩ := hH
    obtain ⟨X', hX', s, s0, s1, e1⟩ := SevenLastMono.home_look D.n5 (D'.lead' t) hX hT
    have e2 : (tgt r α c (t + 1) p').2 = (plc r α c t p').2 + s * (X' - (plc r α c t p').2) := by rw [e1]; rfl
    rw [e2]
    exact SevenLastInside.mix_le s0 s1 h1 (by linarith [(G.home D hX').1])
  by_cases hS : Snd w.1.col (plc r α c t) p'
  · linarith [(G.good D (D'.lead' t) hS).2 _ _ hT]
  · exact (D'.bad_mono hl ⟨hH, hS⟩).2.trans h1

/-- **One look of a follower `i`**: it stays, or it is nearer to the base than `f` or in the other half, and its new target is from its place down to `Z - 5/2`. -/
theorem FlatRankRise.look (G : FlatRankRise r α c b l l' f g Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (hi : r.Looks t i) (fi : Fo r α c i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (¬ FlatRankPast r α c b f i ∧ Z - 5 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have D := O.duo
  obtain ⟨idle, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hH := SevenLastMono.no_home_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ii.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, h0, h2, h3⟩
  · exact .inl h
  · rcases look_pat tm D.even ii.foll hT home with h | ⟨a, X, -, P, -⟩
    · exact .inl h
    · exact (G.no_pat D (i := i) (fun _ h _ => h) P).elim
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact .inl h
  swap
  · exact (G.no_pat D (i := i) (fun _ h h' => ⟨h, h'⟩) (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => hd j hj.1 hj.2)).elim
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := G.up
  obtain ⟨⟨g1, g2, g3⟩, ⟨g4, -⟩, g5, -⟩ := G.far
  have hb0 : β ≠ 0 := SevenRowGroups.ne_zero D.n5 D.even hp.1
  have top := (flatRank_sig tm hp.1 ii.foll o q1 q2 hs).trans (G.low D β p hp)
  have rf := rowOf_le w.1.col Ξ f
  have rg := rowOf_le w.1.col Ξ g
  have gf : g ≠ f := fun h => by rw [h] at g3; exact lt_irrefl _ g3
  obtain ⟨j, ji, j1, j2⟩ : ∃ j, j ≠ i ∧ Fo r α c j ∧ Own β (plc r α c 0 j).1 := by
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact C.half i
    · exact C.half' i
  obtain ⟨e1, near⟩ := flatLow_call tm D.even hc hd hb0 hp ii.foll o q1 q2 hs good ji (D.inner t j1).foll (by rw [D.column t j1]; exact j2) hI
  have not : ¬ FlatRankPast r α c b f i := by
    rintro ⟨-, i2, i3⟩
    have eb : β = b := own_unique hp.1 (D.lead 0).1 (tm.onCol ii.foll) o (by rwa [D.column t fi])
    subst eb
    by_cases hif : i = f
    · subst hif
      rw [idle] at f4
      rcases good g (D.inner t g1).foll (by rwa [D.column t g1]) gf with h | h <;> linarith
    · have := near f (D.inner t f1).foll (by rwa [D.column t f1]) (Ne.symm hif) (by rwa [D.column t f1, D.column t fi])
      rw [← e1] at this
      linarith
  have fi' : f ≠ i := fun h => not (h ▸ ⟨f1, f2, le_rfl⟩)
  have lev : Z ≤ Ξ := by
    rw [e1]
    exact f3.trans (flatRank_top (D.inner t f1).foll hI)
  refine .inr ⟨not, ?_, h3⟩
  have : (q : ℝ) ≤ 2 := by rw [C.card] at q2; exact_mod_cast q2
  unfold row at h2; linarith

/-- **One event of a follower**: no upper bound for its place and target is lost, nor the bound `Z - 3`; from `f` outwards the target does not change, and no lower bound is lost. -/
theorem FlatRankRise.foll (G : FlatRankRise r α c b l l' f g Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (hj : Fo r α c j) :
    (∀ A : ℝ, (plc r α c t j).2 ≤ A → (tgt r α c t j).2 ≤ A → (plc r α c (t + 1) j).2 ≤ A ∧ (tgt r α c (t + 1) j).2 ≤ A) ∧ (Z - 3 ≤ (plc r α c (t + 1) j).2 ∧ Z - 3 ≤ (tgt r α c (t + 1) j).2) ∧
      (FlatRankPast r α c b f j → tgt r α c (t + 1) j = tgt r α c t j ∧ (∀ A : ℝ, A ≤ (plc r α c t j).2 → A ≤ (tgt r α c t j).2 → A ≤ (plc r α c (t + 1) j).2) ∧
        (tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j)) := by
  have D := O.duo
  obtain ⟨b1, b2⟩ := G.band j hj
  rcases D.one t j with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, idle, eP, -⟩
  · have hh : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [h1]; rfl
    rw [h2, hh]
    exact ⟨fun A a1 a2 => ⟨SevenLastInside.mix_le g0 g1 a1 a2, a2⟩, ⟨mix_ge g0 g1 b1 b2, b2⟩, fun _ => ⟨rfl, fun A a1 a2 => mix_ge g0 g1 a1 a2, fun h => by rw [h1, h, mix_self]⟩⟩
  rw [eP]
  rcases G.look O ht C hl hj with h | ⟨o, h1, h2⟩
  · rw [h]; exact ⟨fun A a1 _ => ⟨a1, a1⟩, ⟨b1, b1⟩, fun _ => ⟨idle.symm, fun A a1 _ => a1, fun _ => rfl⟩⟩
  · exact ⟨fun A a1 _ => ⟨a1, h2.trans a1⟩, ⟨b1, by linarith⟩, fun o' => (o o').elim⟩

/-- **One event of a leader** keeps place and target at most `1/10` above `Z`. -/
theorem FlatRankRise.led (G : FlatRankRise r α c b l l' f g Z t) (D : Duo r α c e b b' l l') {γ γ' : ℝ} {p p' : Fin w.1.n} (D' : Duo r α c e γ γ' p p')
    (h : (plc r α c t p').2 ≤ Z + 1 / 10 ∧ (tgt r α c t p').2 ≤ Z + 1 / 10) : (plc r α c (t + 1) p').2 ≤ Z + 1 / 10 ∧ (tgt r α c (t + 1) p').2 ≤ Z + 1 / 10 := by
  rcases D.one t p' with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
  · have hh : (plc r α c (t + 1) p').2 = (plc r α c t p').2 + γ * ((tgt r α c t p').2 - (plc r α c t p').2) := by rw [h1]; rfl
    rw [h2, hh]
    exact ⟨SevenLastInside.mix_le g0 g1 h.1 h.2, h.2⟩
  · exact ⟨by rw [eP]; exact h.1, G.aim D D' hl⟩

/-- **One event keeps this state.** -/
theorem FlatRankRise.next (G : FlatRankRise r α c b l l' f g Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) : FlatRankRise r α c b l l' f g Z (t + 1) := by
  have D := O.duo
  have L := fun {j} (hj : Fo r α c j) => G.foll O ht C hj
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := G.up
  obtain ⟨⟨g1, g2, g3⟩, ⟨g4, g5⟩, g6, g7⟩ := G.far
  obtain ⟨f5, f6, -⟩ := (L f1).2.2 ⟨f1, f2, le_rfl⟩
  obtain ⟨g8, g9, -⟩ := (L g1).2.2 ⟨g1, g2, g3.le⟩
  have lo : Z - 1 / 2 < min (plc r α c t g).2 (tgt r α c t g).2 := lt_min g6 g7
  refine ⟨⟨⟨f1, f2⟩, f6 Z f3 f4.le, by rwa [f5]⟩, ⟨⟨g1, g2, g3⟩, (L g1).1 Z g4 g5, lo.trans_le (g9 _ (min_le_left _ _) (min_le_right _ _)), by rwa [g8]⟩, fun i => ?_, fun j hj => (L hj).2.1,
    G.led D D.symm G.lead.1, G.led D D G.lead.2⟩
  obtain ⟨d, a, A, E, ⟨d1, d2, d4, d5, d6⟩, ⟨a1, a2, a3, a4, a5⟩, lt⟩ := G.near i
  obtain ⟨d7, d8, -⟩ := (L d2.1).2.2 d2
  exact ⟨d, a, A, E, ⟨d1, d2, d4, d8 E d5 d6, by rwa [d7]⟩, ⟨a1, a2, a3, (L a2).1 A a4 a5⟩, lt⟩

/-- **From such a state the start is over in time.** -/
theorem FlatRankRise.ends (G : FlatRankRise r α c b l l' f g Z u) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T) : False := by
  have D := O.duo
  unfold halfWrongEpochs at hE
  obtain ⟨T₂, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add 1 hE
  have h1 : s₁ ≤ T₂ := h1
  have h2 := epochs_le E₂
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E f
  have key : ∀ τ, u ≤ τ → τ ≤ T → FlatRankRise r α c b l l' f g Z τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) C
  have pf : FlatRankPast r α c b f f := ⟨G.up.1.1, G.up.1.2, le_rfl⟩
  have rest : ∀ τ, q ≤ τ → τ ≤ T → plc r α c τ f = plc r α c q f ∧ tgt r α c τ f = plc r α c q f := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, q5.trans q4.symm⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨a1, a2⟩ := ih (by omega)
      obtain ⟨a3, -, a4⟩ := ((key τ (by omega) (by omega)).foll O (by omega) C G.up.1.1).2.2 pf
      exact ⟨(a4 (a2.trans a1.symm)).trans a1, a3.trans a2⟩
  have above : Z < (plc r α c q f).2 := by rw [q4]; exact G.up.2.2
  have off : ∀ τ, s₁ ≤ τ → τ ≤ T → (plc r α c τ f).2 ≠ Z := fun τ h3 h4 h => by rw [(rest τ (by omega) h4).1] at h; exact above.ne' h
  have dk : Dark r α c l' (Z - 3) (plc r α c q f).2 f s₁ T :=
    ⟨fun τ h3 h4 ⟨X, hX⟩ => off τ h3 h4 ((key τ (by omega) h4).home D hX).2, fun τ h3 h4 hS => off τ h3 h4 ((key τ (by omega) h4).good D (D.lead' τ) hS).1,
      fun τ h3 h4 i hi => ((key τ (by omega) h4).band i (D.inner 0 hi)).1,
      fun τ h3 h4 => ⟨by rw [(rest τ (by omega) h4).1], by rw [(rest τ (by omega) h4).2]⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ G.up.1.1 dk (by
    rw [C.card]
    obtain ⟨h5, h7⟩ := (key s₁ (by omega) (by omega)).lead.2
    have h6 := hB.1
    push_cast
    constructor <;> linarith) (epochs_earlier h1 E₂)
  exact O.opn u' hu h3

/-- **A follower pending upwards in front of one that is not**, a condition on the targets at one time, for the half of the base `β`: `f` has its target above `Z`; `g`, further from the base, has its target on `Z` or lower; and besides each robot there are a follower `d` of the second colour, in this half and not
nearer to the base than `f`, and one `a` of the first colour, in any half, with the target of `a` less than `3/4` above that of `d`. -/
def FlatRankFront (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Z : ℝ) (u : ℕ) : Prop :=
  ∃ f g, ((Fo r α c f ∧ Own β (plc r α c 0 f).1) ∧ Z < (tgt r α c u f).2) ∧ ((Fo r α c g ∧ Own β (plc r α c 0 g).1 ∧ |(plc r α c 0 f).1 - β| < |(plc r α c 0 g).1 - β|) ∧ (tgt r α c u g).2 ≤ Z) ∧
    ∀ i, ∃ d a, (d ≠ i ∧ FlatRankPast r α c β f d ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2) ∧ (a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1) ∧
      (tgt r α c u a).2 < (tgt r α c u d).2 + 3 / 4

/-- **A `Homeline` with a follower pending upwards in front of one that is not**: over in time.  Any number of followers may be pending, and the leaders may be at their targets or not, if these are at most `1/10` above the level. -/
theorem flatRank_settled (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (halfWrongEpochs J N) u T)
    (L : Homeline (plc r α c u) b b' l l' H) (low : (tgt r α c u l).2 ≤ H - 5 / 2 + 1 / 10) (low' : (tgt r α c u l').2 ≤ H - 5 / 2 + 1 / 10)
    (band : ∀ j, Fo r α c j → H - 5 / 2 - 1 / 2 < (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ H - 5 / 2 + 1 / 2) (A : FlatRankFront r α c b (H - 5 / 2) u) : False := by
  have D := O.duo
  obtain ⟨h1, h2, h3⟩ := L
  obtain ⟨f, g, ⟨f1, f2⟩, ⟨g1, g2⟩, A⟩ := A
  have on : ∀ {j}, Fo r α c j → (plc r α c u j).2 = H - 5 / 2 := fun {j} hj => h1 j (D.inner u hj)
  refine FlatRankRise.ends (f := f) (g := g) (Z := H - 5 / 2) ⟨⟨f1, (on f1.1).ge, f2⟩, ⟨g1, ⟨(on g1.1).le, g2⟩, by rw [on g1.1]; linarith, (band g g1.1).1⟩, fun i => ?_, fun j hj => ?_,
    ⟨by linarith [h2.1.2, h2.2], low⟩, by linarith [h3.1.2, h3.2], low'⟩ O C hB hN hJ hE
  · obtain ⟨d, a, ⟨d1, d2, d4⟩, ⟨a1, a2, a3⟩, lt⟩ := A i
    refine ⟨d, a, max (H - 5 / 2) (tgt r α c u a).2, min (H - 5 / 2) (tgt r α c u d).2, ⟨d1, d2, d4, by rw [on d2.1]; exact min_le_left _ _, min_le_right _ _⟩,
      ⟨a1, a2, a3, by rw [on a2]; exact le_max_left _ _, le_max_right _ _⟩, ?_⟩
    have b1 := band d d2.1
    have b2 := band a a2
    rw [max_lt_iff]
    constructor <;> rw [← sub_lt_iff_lt_add, lt_min_iff] <;> constructor <;> linarith [b1.1, b2.2]
  · have := band j hj
    rw [on hj]
    exact ⟨by linarith, by linarith [this.1]⟩

/-! ## 3. A follower that was sent to the wrong rank -/

/-- **A sunk follower**: `k` rests on `Y`, and `f`, place and target, is strictly below its own row under `Y`.  No follower and no target is more than `3` below `Y`. -/
structure FlatRankSunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (k f : Fin w.1.n) (Y : ℝ) (t : ℕ) : Prop where
  top : Fo r α c k ∧ (plc r α c t k).2 = Y ∧ tgt r α c t k = plc r α c t k
  sunk : Fo r α c f ∧ (plc r α c t f).2 < rowOf w.1.col Y f ∧ (tgt r α c t f).2 < rowOf w.1.col Y f
  band : ∀ j, Fo r α c j → Y - 3 ≤ (plc r α c t j).2 ∧ Y - 3 ≤ (tgt r α c t j).2

/-- **While a follower is sunk** there is no homecoming and no leader has a good view. -/
theorem FlatRankSunk.blind (G : FlatRankSunk r α c k f Y t) (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hp : Leads (plc r α c t) β p) :
    (¬ ∃ X, HomeX (plc r α c t) X) ∧ ¬ Snd w.1.col (plc r α c t) p := by
  obtain ⟨k1, k2, -⟩ := G.top
  obtain ⟨f1, f2, -⟩ := G.sunk
  have ik := D.inner t k1
  have jf := D.inner t f1
  constructor
  · rintro ⟨X, h, -⟩
    linarith [h k ik, h f jf, rowOf_le w.1.col Y f]
  · rintro ⟨a, ha, -, X, hX⟩
    have eS : (Finset.univ.image fun j => (plc r α c t j, if j = p then a else w.1.col j)) = Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0 := by
      unfold Shown
      refine Finset.image_congr fun j _ => ?_
      simp only [sub_zero]
    rw [eS] at hX
    have fp : f ≠ p := fun h => jf β hp.1 (h ▸ hp.2)
    rcases hX with hI | hF
    · exact flatRank_no_service (ite_eq_right fp) ik.foll k2 jf.foll f2 hI
    · exact flatRank_no_final hκ (fun j => by split_ifs; exacts [ha, mem_palette _ j]) ik.foll k2 jf.foll f2 hF

/-- **One look of a follower `i`** while `f` is sunk: it stays, or it is `f` and goes further down, not below `Y - 5/2`. -/
theorem FlatRankSunk.look (G : FlatRankSunk r α c k f Y t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) (hi : r.Looks t i) (fi : Fo r α c i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (i = f ∧ Y - 5 / 2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  obtain ⟨k1, k2, -⟩ := G.top
  obtain ⟨f1, f2, -⟩ := G.sunk
  have fk := (D.inner t k1).foll
  have ff := (D.inner t f1).foll
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastMono.out_stay O ht ii hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have hH := SevenLastMono.no_home_in D z z'
  have r1 := rowOf_le w.1.col Y f
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact .inl h
  swap
  · exact (flatRank_no_final C.card hc fk k2 ff f2 hF).elim
  by_cases hif : i = f
  swap
  · exact (flatRank_no_service (hd f (Ne.symm hif) ff) fk k2 ff f2 hI).elim
  subst hif
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ii.foll hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, h0, h2, h3⟩
  · exact .inl h
  · rcases look_pat tm D.even ii.foll hT home with h | ⟨a, X, ha, P, h1, -⟩
    · exact .inl h
    exfalso
    have ki : k ≠ i := fun h => by rw [← h, k2] at f2; rw [← h] at r1; linarith
    have h4 := abs_le.1 (P.near k ki fk)
    unfold gap at h4
    have r2 := rowOf_le w.1.col X k
    have h1 := abs_le.1 h1
    unfold row at h1
    have a2 : (rk (palette w.1.col) a : ℝ) ≤ 2 := by
      rcases two_ranks C.card ha with h | h <;> linarith
    linarith [h4.2, h1.1]
  obtain ⟨j, ji, j1, j2⟩ : ∃ j, j ≠ i ∧ Fo r α c j ∧ Own β (plc r α c 0 j).1 := by
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact C.half i
    · exact C.half' i
  obtain ⟨e1, -⟩ := flatLow_call tm D.even hc hd (SevenRowGroups.ne_zero D.n5 D.even hp.1) hp ii.foll o q1 q2 hs good ji (D.inner t j1).foll (by rw [D.column t j1]; exact j2) hI
  have lev := flatRank_top fk hI
  refine .inr ⟨rfl, ?_, h3⟩
  have : (q : ℝ) ≤ 2 := by rw [C.card] at q2; exact_mod_cast q2
  unfold row at h2; linarith

/-- **One event keeps this state**, and `k` stays. -/
theorem FlatRankSunk.next (G : FlatRankSunk r α c k f Y t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : FlatCrew r α c b b' F) : FlatRankSunk r α c k f Y (t + 1) := by
  have D := O.duo
  obtain ⟨k1, k2, k3⟩ := G.top
  obtain ⟨f1, f2, f3⟩ := G.sunk
  have kf : k ≠ f := fun h => by rw [← h, k2] at f2; linarith [rowOf_le w.1.col Y k]
  refine ⟨⟨k1, ?_⟩, ⟨f1, ?_⟩, fun j hj => ?_⟩
  · rcases D.one t k with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
    · rw [h2, h1, k3, mix_self]; exact ⟨k2, rfl⟩
    · rw [eP]; exact ⟨k2, (G.look O ht C hl k1).resolve_right fun h => kf h.1⟩
  · rcases D.one t f with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
    · have hh : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + γ * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [h1]; rfl
      rw [h2, hh]
      exact ⟨(SevenLastInside.mix_le g0 g1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt f2 f3), f3⟩
    · rw [eP]
      refine ⟨f2, ?_⟩
      rcases G.look O ht C hl f1 with h | ⟨-, -, h⟩
      · rw [h]; exact f2
      · exact h.trans_lt f2
  · obtain ⟨b1, b2⟩ := G.band j hj
    rcases D.one t j with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
    · have hh : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + γ * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [h1]; rfl
      rw [h2, hh]; exact ⟨mix_ge g0 g1 b1 b2, b2⟩
    · rw [eP]
      refine ⟨b1, ?_⟩
      rcases G.look O ht C hl hj with h | ⟨-, h, -⟩
      · rw [h]; exact b1
      · linarith

/-- **The wrong rank.**  If at some time a follower rests on `Y` and another one, place and target, is strictly below its own row under `Y`, the start is over in time, wherever the leaders are up to the height `Y + 10` and whatever the other followers do.  No `Homeline` is asked. -/
theorem flatRank_sunk (G : FlatRankSunk r α c k f Y u) (O : Opn r α c e b b' l l' T) (C : FlatCrew r α c b b' F) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) u T)
    (top : (plc r α c u l').2 ≤ Y + 10 ∧ (tgt r α c u l').2 ≤ Y + 10) : False := by
  have D := O.duo
  have key : ∀ τ, u ≤ τ → τ ≤ T → FlatRankSunk r α c k f Y τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) C
  have dk : Dark r α c l' (Y - 3) Y k u T :=
    ⟨fun τ h3 h4 => ((key τ h3 h4).blind D C.card (D.lead' τ)).1, fun τ h3 h4 => ((key τ h3 h4).blind D C.card (D.lead' τ)).2,
      fun τ h3 h4 i hi => ((key τ h3 h4).band i (D.inner 0 hi)).1,
      fun τ h3 h4 => ⟨(key τ h3 h4).top.2.1, by rw [(key τ h3 h4).top.2.2]; exact (key τ h3 h4).top.2.1⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ G.top.1 dk (by
    rw [C.card]
    have h6 := hB.1
    push_cast
    constructor <;> linarith [top.1, top.2]) hE
  exact O.opn u' hu h3

/-! ## 4. Two followers of one half that have left the home line downwards -/

/-- **Two followers `f`, `g` of the half of `b` strictly between `Z - 1` and `Z`**, place and target, while `k` rests on `Z`.  Besides each robot there are a follower `d` of the second colour and one `a` of the first, such that `a` and its target are less than `3/4` above `d` and its target.  No follower and no target
is more than `3` below `Z`; no leader and no target of one is more than `1/10` above it. -/
structure FlatRankTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l l' k f g : Fin w.1.n) (Z : ℝ) (t : ℕ) : Prop where
  top : Fo r α c k ∧ (plc r α c t k).2 = Z ∧ tgt r α c t k = plc r α c t k
  ne : f ≠ g
  one : (Fo r α c f ∧ Own b (plc r α c 0 f).1) ∧ (Z - 1 < (plc r α c t f).2 ∧ (plc r α c t f).2 < Z) ∧ Z - 1 < (tgt r α c t f).2 ∧ (tgt r α c t f).2 < Z
  two : (Fo r α c g ∧ Own b (plc r α c 0 g).1) ∧ (Z - 1 < (plc r α c t g).2 ∧ (plc r α c t g).2 < Z) ∧ Z - 1 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 < Z
  near : ∀ i, ∃ d a, ∃ A E : ℝ, (d ≠ i ∧ Fo r α c d ∧ (rk (palette w.1.col) (w.1.col d) : ℝ) = 2 ∧ E ≤ (plc r α c t d).2 ∧ E ≤ (tgt r α c t d).2) ∧
    (a ≠ i ∧ Fo r α c a ∧ (rk (palette w.1.col) (w.1.col a) : ℝ) = 1 ∧ (plc r α c t a).2 ≤ A ∧ (tgt r α c t a).2 ≤ A) ∧ A < E + 3 / 4
  band : ∀ j, Fo r α c j → Z - 3 ≤ (plc r α c t j).2 ∧ Z - 3 ≤ (tgt r α c t j).2
  lead : ((plc r α c t l).2 ≤ Z + 1 / 10 ∧ (tgt r α c t l).2 ≤ Z + 1 / 10) ∧ (plc r α c t l').2 ≤ Z + 1 / 10 ∧ (tgt r α c t l').2 ≤ Z + 1 / 10

theorem FlatRankTwo.swap (G : FlatRankTwo r α c b l l' k f g Z t) : FlatRankTwo r α c b l l' k g f Z t := ⟨G.top, G.ne.symm, G.two, G.one, G.near, G.band, G.lead⟩

theorem FlatRankTwo.no_pat (G : FlatRankTwo r α c b l l' k f g Z t) (D : Duo r α c e b b' l l') {d : Fin w.1.n → Fin w.1.m} {X : ℝ} {U : Fin w.1.n → Prop}
    (hU : ∀ j, j ≠ i → Foll w.1.n (plc r α c t j).1 → U j) : ¬ Pat w.1.col (plc r α c t) U d X := fun P => by
  obtain ⟨q, a, A, E, ⟨q1, q2, q3, q4, -⟩, ⟨a1, a2, a3, a4, -⟩, lt⟩ := G.near i
  have fa := (D.inner t a2).foll
  have fq := (D.inner t q2).foll
  linarith [flatStill_pat P (hU a a1 fa) fa a3 (hU q q1 fq) fq q3]

theorem FlatRankTwo.low (G : FlatRankTwo r α c b l l' k f g Z t) (D : Duo r α c e b b' l l') : ∀ γ p, Leads (plc r α c t) γ p → (plc r α c t p).2 ≤ Z + 1 / 10 := fun γ p hp => by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact G.lead.1.1
  · exact G.lead.2.1

/-- No robot that knows the colours of `f` and `g` reads a service. -/
theorem FlatRankTwo.no_service (G : FlatRankTwo r α c b l l' k f g Z t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {d : Fin w.1.n → Fin w.1.m} {v X : ℝ}
    (df : d f = w.1.col f) (dg : d g = w.1.col g) : ¬ InService w.1.n (palette w.1.col) (Shown (plc r α c t) d v) X := by
  obtain ⟨⟨f1, f2⟩, f3, -⟩ := G.one
  obtain ⟨⟨g1, g2⟩, g3, -⟩ := G.two
  exact flatRank_pair tm (D.lead 0).1 (G.low D) (D.inner t G.top.1).foll G.top.2.1 G.ne df (D.inner t f1).foll (by rwa [D.column t f1]) f3 dg (D.inner t g1).foll (by rwa [D.column t g1]) g3

/-- **No homecoming, and no good view of a leader.** -/
theorem FlatRankTwo.blind (G : FlatRankTwo r α c b l l' k f g Z t) (D : Duo r α c e b b' l l') (hp : Leads (plc r α c t) β p) : (¬ ∃ X, HomeX (plc r α c t) X) ∧ ¬ Snd w.1.col (plc r α c t) p := by
  constructor
  · rintro ⟨X, h, -⟩
    linarith [h k (D.inner t G.top.1), h f (D.inner t G.one.1.1), G.top.2.1, G.one.2.1.2]
  intro hS
  have tm := SevenLastMono.team_in D (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead t) z D.b0 p hS) (not_lt.1 fun z => SevenMixed.out_not_snd (D.lead' t) z D.b0' p hS)
  have ne : ∀ {j}, Fo r α c j → j ≠ p := fun {j} hj h => (D.inner t hj) β hp.1 (h ▸ hp.2)
  obtain ⟨a, -, -, X, hX⟩ := hS
  have eS : (Finset.univ.image fun j => (plc r α c t j, if j = p then a else w.1.col j)) = Shown (plc r α c t) (fun j => if j = p then a else w.1.col j) 0 := by
    unfold Shown
    refine Finset.image_congr fun j _ => ?_
    simp only [sub_zero]
  rw [eS] at hX
  rcases hX with hI | hF
  · exact G.no_service D tm (ite_eq_right (ne G.one.1.1)) (ite_eq_right (ne G.two.1.1)) hI
  · exact G.no_pat D (i := p) (fun _ h _ => h) (pat_of_final (V := (· ≠ p)) hF fun j hj => ite_eq_right hj)

/-- `f` itself is not called: `g` is neither on the level nor on its row. -/
theorem FlatRankTwo.stay (G : FlatRankTwo r α c b l l' k f g Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (tm : Team (plc r α c t) w.1.col e) (hH : ¬ ∃ X, HomeX (plc r α c t) X) {z : ℝ × ℝ} {ρ : ℝ} (hT : Turn w.1.col (plc r α c t) f ρ z)
    {d : Fin w.1.n → Fin w.1.m} {v X : ℝ} (hc : ∀ j, d j ∈ palette w.1.col) (hd : ∀ j, j ≠ f → Foll w.1.n (plc r α c t j).1 → d j = w.1.col j) (hI : InService w.1.n (palette w.1.col) (Shown (plc r α c t) d v) X) : z = plc r α c t f := by
  have D := O.duo
  obtain ⟨⟨f1, f2⟩, f3, -⟩ := G.one
  obtain ⟨⟨g1, g2⟩, g3, -⟩ := G.two
  have ff := (D.inner t f1).foll
  have fg := (D.inner t g1).foll
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH ff hT with h | home | ⟨β, p, hp, o, Ξ, q, q1, q2, hs, good, -⟩
  · exact h
  · rcases look_pat tm D.even ff hT home with h | ⟨a, X, -, P, -⟩
    · exact h
    · exact (G.no_pat D (i := f) (fun _ h _ => h) P).elim
  exfalso
  obtain rfl : β = b := own_unique hp.1 (D.lead 0).1 (tm.onCol ff) o (by rwa [D.column t f1])
  have og : Own β (plc r α c t g).1 := by rwa [D.column t g1]
  obtain ⟨e1, -⟩ := flatLow_call tm D.even hc hd D.b0 hp ff o q1 q2 hs good G.ne.symm fg og hI
  have lev := flatRank_top (D.inner t G.top.1).foll hI
  rw [← e1, G.top.2.1] at lev
  have top := (flatRank_sig tm hp.1 ff o q1 q2 hs).trans (G.low D β p hp)
  have rg := rowOf_le w.1.col Ξ g
  rcases good g fg og G.ne.symm with h | h <;> linarith [g3.1, g3.2]

/-- **Every follower stays when it looks.** -/
theorem FlatRankTwo.look (G : FlatRankTwo r α c b l l' k f g Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hi : r.Looks t i) (fi : Fo r α c i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hi
  have ii := D.inner t fi
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact SevenLastMono.out_stay O ht ii hT (D.lead t) z
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact SevenLastMono.out_stay O ht ii hT (D.lead' t) z'
  have tm := SevenLastMono.team_in D z z'
  have hH := SevenLastMono.no_home_in D z z'
  rcases gate tm (O.no_wait ht) hH ii.foll hT with h | ⟨d, hc, hd, X, hI | hF⟩
  · exact h
  swap
  · exact (G.no_pat D (i := i) (fun _ h h' => ⟨h, h'⟩) (pat_of_final (V := fun j => j ≠ i ∧ Foll w.1.n (plc r α c t j).1) hF fun j hj => hd j hj.1 hj.2)).elim
  by_cases h1 : i = f
  · subst h1; exact G.stay O ht tm hH hT hc hd hI
  by_cases h2 : i = g
  · subst h2; exact G.swap.stay O ht tm hH hT hc hd hI
  exact (G.no_service D tm (hd f (Ne.symm h1) (D.inner t G.one.1.1).foll) (hd g (Ne.symm h2) (D.inner t G.two.1.1).foll) hI).elim

/-- **One event keeps this state.** -/
theorem FlatRankTwo.next (G : FlatRankTwo r α c b l l' k f g Z t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : FlatRankTwo r α c b l l' k f g Z (t + 1) := by
  have D := O.duo
  have foll : ∀ {j}, Fo r α c j → tgt r α c (t + 1) j = tgt r α c t j ∧ ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) j = partWay (plc r α c t j) (tgt r α c t j) γ := fun {j} hj => by
    rcases D.one t j with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, idle, eP, -⟩
    · exact ⟨h2, γ, g0, g1, h1⟩
    · exact ⟨(G.look O ht hl hj).trans idle.symm, 0, le_rfl, zero_le_one, by rw [eP, idle, mix_self]⟩
  have up : ∀ {j}, Fo r α c j → ∀ A, (plc r α c t j).2 ≤ A → (tgt r α c t j).2 ≤ A → (plc r α c (t + 1) j).2 ≤ A := fun hj A a1 a2 => by
    obtain ⟨-, γ, g0, g1, h1⟩ := foll hj
    rw [h1]; exact SevenLastInside.mix_le g0 g1 a1 a2
  have dn : ∀ {j}, Fo r α c j → ∀ A, A ≤ (plc r α c t j).2 → A ≤ (tgt r α c t j).2 → A ≤ (plc r α c (t + 1) j).2 := fun hj A a1 a2 => by
    obtain ⟨-, γ, g0, g1, h1⟩ := foll hj
    rw [h1]; exact mix_ge g0 g1 a1 a2
  have mid : ∀ {j}, ((Fo r α c j ∧ Own b (plc r α c 0 j).1) ∧ (Z - 1 < (plc r α c t j).2 ∧ (plc r α c t j).2 < Z) ∧ Z - 1 < (tgt r α c t j).2 ∧ (tgt r α c t j).2 < Z) →
      (Fo r α c j ∧ Own b (plc r α c 0 j).1) ∧ (Z - 1 < (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 < Z) ∧ Z - 1 < (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 < Z := fun ⟨h1, ⟨h2, h3⟩, h4, h5⟩ => by
    rw [(foll h1.1).1]
    exact ⟨h1, ⟨(lt_min h2 h4).trans_le (dn h1.1 _ (min_le_left _ _) (min_le_right _ _)), (up h1.1 _ (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h3 h5)⟩, h4, h5⟩
  have led : ∀ {γ γ' : ℝ} {p p' : Fin w.1.n}, Duo r α c e γ γ' p p' → ((plc r α c t p').2 ≤ Z + 1 / 10 ∧ (tgt r α c t p').2 ≤ Z + 1 / 10) → (plc r α c (t + 1) p').2 ≤ Z + 1 / 10 ∧ (tgt r α c (t + 1) p').2 ≤ Z + 1 / 10 := fun {_ _ _ p'} D' h => by
    rcases D.one t p' with ⟨γ, g0, g1, h1, h2⟩ | ⟨hl, -, eP, -⟩
    · rw [h2, h1]; exact ⟨SevenLastInside.mix_le g0 g1 h.1 h.2, h.2⟩
    · rw [eP]; exact ⟨h.1, (D'.bad_mono hl (G.blind D (D'.lead' t))).2.trans h.1⟩
  obtain ⟨k1, k2, k3⟩ := G.top
  have k4 : plc r α c (t + 1) k = plc r α c t k := by
    obtain ⟨-, γ, -, -, h1⟩ := foll k1
    rw [h1, k3, mix_self]
  refine ⟨⟨k1, by rw [k4]; exact k2, by rw [(foll k1).1, k4]; exact k3⟩, G.ne, mid G.one, mid G.two, fun i => ?_, fun j hj => ?_, led D.symm G.lead.1, led D G.lead.2⟩
  · obtain ⟨d, a, A, E, ⟨d1, d2, d3, d4, d5⟩, ⟨a1, a2, a3, a4, a5⟩, lt⟩ := G.near i
    exact ⟨d, a, A, E, ⟨d1, d2, d3, dn d2 E d4 d5, by rwa [(foll d2).1]⟩, ⟨a1, a2, a3, up a2 A a4 a5, by rwa [(foll a2).1]⟩, lt⟩
  · obtain ⟨b1, b2⟩ := G.band j hj
    exact ⟨dn hj _ b1 b2, by rwa [(foll hj).1]⟩

/-- **Two followers of one half that are both off the home line, less than `1` below it, while another one rests on it**: the start is over in time.  Then nobody is called any more, and no leader has a good view. -/
theorem flatRank_two (G : FlatRankTwo r α c b l l' k f g Z u) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (darkEpochs J N) u T) : False := by
  have D := O.duo
  have key : ∀ τ, u ≤ τ → τ ≤ T → FlatRankTwo r α c b l l' k f g Z τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega)
  have dk : Dark r α c l' (Z - 3) Z k u T :=
    ⟨fun τ h3 h4 => ((key τ h3 h4).blind D (D.lead' τ)).1, fun τ h3 h4 => ((key τ h3 h4).blind D (D.lead' τ)).2, fun τ h3 h4 i hi => ((key τ h3 h4).band i (D.inner 0 hi)).1,
      fun τ h3 h4 => ⟨(key τ h3 h4).top.2.1, by rw [(key τ h3 h4).top.2.2]; exact (key τ h3 h4).top.2.1⟩⟩
  obtain ⟨u', hu, h3⟩ := dark_over D O.frame hB hN hJ G.top.1 dk (by
    obtain ⟨h5, h7⟩ := G.lead.2
    have h6 := hB.1
    have h8 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    constructor <;> linarith) hE
  exact O.opn u' hu h3

/-! ## 5. The height cap of `FlatBelow` -/

/-- **What the cap leaves out**: a target outside and below the slanted line that is not `FlatBelow` is more than `2/5` outside. -/
theorem flatRank_cap {z : ℝ × ℝ} (h0 : 0 ≤ offs β z.1) (h1 : z.2 < Z + offs β z.1 / 4) (h2 : ¬ FlatBelow β Z z) : 2 / 5 < offs β z.1 := by
  by_contra h
  exact h2 ⟨⟨h0, h1⟩, by linarith⟩

/-- **Such a target ends the start in time**, whatever the followers do. -/
theorem flatRank_uncapped (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + goneEpochs J N) u T) (h0 : 0 ≤ offs b' (tgt r α c u l').1) (h1 : (tgt r α c u l').2 < Z + offs b' (tgt r α c u l').1 / 4) : FlatBelow b' Z (tgt r α c u l') := by
  by_contra h
  exact cutsWay_far_ends O (flatRank_cap h0 h1 h) hB hN hJ hE

/-! ## 6. A smaller residual -/

/-- **What is left of `FlatStillLeft`, a condition on the state at `u`**: in no half a follower is pending upwards in front of one that is not (`FlatRankFront`), and no leader has its target more than `2/5` outside. -/
structure FlatRankLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (F : Finset (Fin w.1.n)) (H : ℝ) (f : Fin w.1.n) (u : ℕ) : Prop where
  still : FlatStillLeft r α c e b b' l l' F H f u
  front : ¬ FlatRankFront r α c b (H - 5 / 2) u
  front' : ¬ FlatRankFront r α c b' (H - 5 / 2) u
  aim : offs b (tgt r α c u l).1 ≤ 2 / 5
  aim' : offs b' (tgt r α c u l').1 ≤ 2 / 5

theorem FlatRankLeft.symm (h : FlatRankLeft r α c e b b' l l' F H f u) : FlatRankLeft r α c e b' b l' l F H f u := ⟨h.still.symm, h.front', h.front, h.aim', h.aim⟩

/-- On the home line the target of a `FlatPosed` leader is at most `1/10` above the level. -/
theorem flatRank_posed {x z : ℝ × ℝ} (L : SevenMixed.Line β Z x) (P : FlatPosed β Z x z) : z.2 ≤ Z + 1 / 10 := by
  have := L.1.2
  have := L.2
  rcases P with h | h <;> linarith [h.1, h.2]

/-- Epochs from a `FlatStillLeft` state to the end of the start, or to know that it is `FlatRankLeft`. -/
def flatRankLast (J N : ℕ) : ℕ := halfWrongEpochs J N + (1 + goneEpochs J N)

/-- **What `FlatRankLeft` takes out of `FlatStillLeft` is over in time.** -/
theorem flatRank_left (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (flatRankLast J N) u T) (h : FlatStillLeft r α c e b b' l l' F H f u) : FlatRankLeft r α c e b b' l l' F H f u := by
  have L := h.still.low
  have E₁ : r.EpochsBetween (halfWrongEpochs J N) u T := epochs_fewer hE (Nat.le_add_right _ _)
  have E₂ : r.EpochsBetween (1 + goneEpochs J N) u T := epochs_fewer hE (Nat.le_add_left _ _)
  have p := flatRank_posed L.line.2.1 L.posed
  have p' := flatRank_posed L.line.2.2 L.posed'
  exact ⟨h, fun A => flatRank_settled O L.crew hB hN hJ E₁ L.line p p' L.band A, fun A => flatRank_settled O.symm L.crew.symm hB.symm hN hJ E₁ L.line.symm p' p L.band A,
    not_lt.1 fun o => cutsWay_far_ends O.symm o hB.symm hN hJ E₂, not_lt.1 fun o => cutsWay_far_ends O o hB hN hJ E₂⟩

/-- **A follower `f` pending upwards in the residual**: every follower of its half that is further from the base is pending upwards too; or at most one follower of the half from `f` outwards has the second colour; or all followers of the first colour but one at most have their targets more than `1/4` above the level. -/
theorem FlatRankLeft.what (h : FlatRankLeft r α c e b b' l l' F H g u) (f1 : Fo r α c f) (f2 : Own b (plc r α c 0 f).1) (up : H - 5 / 2 < (tgt r α c u f).2) :
    (∀ j, Fo r α c j → Own b (plc r α c 0 j).1 → |(plc r α c 0 f).1 - b| < |(plc r α c 0 j).1 - b| → H - 5 / 2 < (tgt r α c u j).2) ∨
      (∃ i, ∀ d, FlatRankPast r α c b f d → (rk (palette w.1.col) (w.1.col d) : ℝ) = 2 → d = i) ∨
      ∃ i, ∀ a, Fo r α c a → (rk (palette w.1.col) (w.1.col a) : ℝ) = 1 → a ≠ i → H - 5 / 2 + 1 / 4 < (tgt r α c u a).2 := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨j, j1, j2, j3, j4⟩, h2, h3⟩ := hno
  refine h.front ⟨f, j, ⟨⟨f1, f2⟩, up⟩, ⟨⟨j1, j2, j3⟩, j4⟩, fun i => ?_⟩
  obtain ⟨d, d1, d2, d3⟩ := h2 i
  obtain ⟨a, a1, a2, a3, a4⟩ := h3 i
  exact ⟨d, a, ⟨d3, d1, d2⟩, ⟨a3, a1, a2⟩, by linarith [(h.still.still.low.band d d1.1).1]⟩

/-- Epochs from a `Strayed` state to the end of the start, or to a `FlatRankLeft` state. -/
def flatRankEpochs (J N : ℕ) : ℕ := flatStillEpochs J N + flatRankLast J N

/-- **A `Strayed` state at a `HalfAway`**, two colours: over in time, or `FlatRankLeft` at some later state, at which all robots of `F` but the fallen one `f` still have their old targets. -/
theorem over_or_flatRankLeft (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (A : HalfAway r α c b b' l l' H s) (L : Strayed r α c e b b' l l' F H s) (hE : r.EpochsBetween (flatRankEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ u f, s ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c s g) ∧ FlatRankLeft r α c e b b' l l' F H f u := by
  unfold flatRankEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have l2 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h h' => hO ⟨u, h, h'⟩⟩
  obtain ⟨u, f, h1, h2, h3, h4, h5⟩ := (over_or_flatStillLeft D hκ hF hB hN hJ A L hE₁).resolve_left fun ⟨u, h1, h2⟩ => hO ⟨u, h1.trans l2, h2⟩
  exact .inr ⟨u, f, h1, h2.trans l2, h3, h4, flatRank_left O hB hN hJ (epochs_earlier h2 hE₂) h5⟩

/-- **What is left of `FlatStillRest`**: every `Strayed` state at `t` leads to a `FlatRankLeft` state up to `T`. -/
structure FlatRankRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  old : FlatStillRest r α c e b b' l l' H t T
  left : ∀ F, Strayed r α c e b b' l l' F H t → ∃ u f, t ≤ u ∧ u ≤ T ∧ f ∈ F ∧ (∀ g ∈ F, g ≠ f → tgt r α c u g = tgt r α c t g) ∧ FlatRankLeft r α c e b b' l l' F H f u

/-- **What `FlatRankRest` takes out of `FlatStillRest` is over in time**, two colours. -/
theorem over_or_flatRankRest (D : Duo r α c e b b' l l') (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HalfWrong r α c b b' l l' H t) (hE : r.EpochsBetween (flatRankEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ FlatRankRest r α c e b b' l l' H t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨(over_or_flatStillRest D hκ hF hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _))).resolve_left hO, fun F L => (over_or_flatRankLeft D hκ hF hB hN hJ h.away L hE).resolve_left hO⟩

/-- `FlatStillStep` with `FlatRankRest` in place of `FlatStillRest`. -/
def FlatRankStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T T' : ℕ) : Prop :=
  ∀ H, Split r α c b' H s → AtEnd r α c b' l' H s → ∃ σ ≤ T, (HalfServed r α c b' l' H s σ ∧ Split r α c b' H σ) ∧
    (FlatRankRest r α c e b b' l l' H σ T' ∨ ∃ ρ ≤ T, SoonOld r α c b b' l l' H σ ρ ∧ HalfStuck r α c b b' l l' H ρ)

theorem FlatRankStep.flatStillStep (h : FlatRankStep r α c e b b' l l' s T T') : FlatStillStep r α c e b b' l l' s T T' := fun H S A => by
  obtain ⟨σ, h1, h2, h3⟩ := h H S A
  exact ⟨σ, h1, h2, h3.imp (fun h => h.old) id⟩

/-- **The residual of case B with both leaders home, two colours**: `HomeHalfWrong`, with `FlatRankStep` for both leaders at every state up to `T₁`. -/
structure HomeFlatRankRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t T₁ T T' : ℕ) : Prop where
  old : HomeHalfWrong r α c b b' l l' t T₁ T
  rest : ∀ s ≤ T₁, FlatRankStep r α c e b b' l l' s T T' ∧ FlatRankStep r α c e b' b l' l s T T'

/-- **`HomeFlatRankRest` is contained in `HomeFlatStillRest`.** -/
theorem HomeFlatRankRest.homeFlatStillRest (h : HomeFlatRankRest r α c e b b' l l' t T₁ T T') : HomeFlatStillRest r α c e b b' l l' t T₁ T T' :=
  ⟨h.old, fun s hs => ⟨(h.rest s hs).1.flatStillStep, (h.rest s hs).2.flatStillStep⟩⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, two colours: over in time, or `HomeFlatRankRest` for one of the leaders.  The hypotheses are those of `SevenLastHomeOutFlatLowStill.over_or_homeFlatStillRest`, with `flatRankEpochs` for the last epochs. -/
theorem over_or_homeFlatRankRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hκ : (palette w.1.col).card = 2) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (halfEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) +
      servedStepEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) (hE₃ : r.EpochsBetween (flatRankEpochs J N) T T') :
    (∃ v ≤ T', Over r α c v) ∨ HomeFlatRankRest r α c e b b' l l' t T₁ T T' ∨ HomeFlatRankRest r α c e b' b l' l t T₁ T T' := by
  by_cases hO : ∃ v ≤ T', Over r α c v
  · exact .inl hO
  have step : ∀ {b b' : ℝ} {l l' : Fin w.1.n} {s : ℕ}, Duo r α c e b b' l l' → Low r α c B l l' → FlatStillStep r α c e b b' l l' s T T' → FlatRankStep r α c e b b' l l' s T T' := fun D hB h H S A => by
    obtain ⟨σ, h1, h2, h3⟩ := h H S A
    exact ⟨σ, h1, h2, h3.imp (fun h => (over_or_flatRankRest D hκ hF hB hN hJ h.old.old.old.old.old.wrong (epochs_earlier h1 hE₃)).resolve_left hO) id⟩
  rcases (over_or_homeFlatStillRest D n8 hκ hF hB hN hJ K st first St home home' off hE₁ hE₂ (epochs_fewer hE₃ (Nat.le_add_right _ _))).resolve_left hO with h | h
  · exact .inr (.inl ⟨h.old, fun s hs => ⟨step D hB (h.rest s hs).1, step D.symm hB.symm (h.rest s hs).2⟩⟩)
  · exact .inr (.inr ⟨h.old, fun s hs => ⟨step D.symm hB.symm (h.rest s hs).1, step D hB (h.rest s hs).2⟩⟩)

end time

end SevenLastHomeOutFlatRank

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
