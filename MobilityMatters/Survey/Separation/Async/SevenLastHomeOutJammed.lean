module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutJarred

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: `Jammed` with resting followers and one leader going straight up

Hub task 7998, after 7979 (`SevenLastHomeOutJarred.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that
the paper is right or wrong, and no survey row is booked.  **Partial result** on item (1) of the task, `Jammed` with one leader at rest and the other one going straight up its base column.  If all followers rest, this is over in time, except for one flat state (`JammedFlat`): all followers are on the level `X` of the leaders, and the target is at most
`3/4` above `X`.  Items (2) and (3), a follower with an old target, are open, and so is item (1) with such a follower.

The words of `SevenLastHomeOutJarred.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`), *final view*, *service*, `Below`, `Apart`, `Free`, `Jarred`, `Jammed`.  *Inside* and *outside* mean: with a negative or positive distance `offs` outside the base column.  A robot *rests* if its target is its place.  The *row* of a follower under `X` is `rowOf X f`; it is at least `3/2` under `X`.

## Results

1. **`jammed_rise_ends`**: `l'` stands at `(b', X)` with an old target `(b', Y)`, `X < Y`; with the target `(b', X)` instead the state were in order under `X`; and some follower rests on its row, or `Y > X + 3/4`.  Then the start is over in time.
2. **`jammed_left`**: in an open run a `Jammed` state is over in time, or it is `JammedLeft`: some follower has an old target, or the state is `JammedFlat` for one of the leaders.
3. **The residual** (`over_or_homeJammedLeft`, for case B with both leaders home): `HomeJammedLeft` is `HomeJammed` of 7979 (a field), and from each state up to `T₁` with leaders that are `Apart`, neither inside, there comes a `JammedLeft` state up to `T`.

`JammedLeft` has `Jammed` as a field, so it is contained in it.  What it takes out, `Jammed` states with resting followers that are not flat, is over in time.

## Why

* The good look that `Jarred` has is one of the resting leader `l`, and it is a service view of level `X` (`jammed_up`).  So the state is in order but for the target of `l'`.  This lasts as long as `l'` does not move (`JammedRise.next`), and `l'` looks within one epoch, so it moves by then.
* When it has left, `l'` is on its base column above `X`, and all followers but at most one, `d`, rest on `X` or on their rows (`jammed_read`); `l` is not above `X`.  Now no leader has a good view (`jammed_blind`): the level of a service would be the place of `l'`, and no follower is that high; and a final view needs two followers of different colours near their rows
  under a level that is not under `l'`.  Nor is there a homecoming.
* A follower other than `d` that looks keeps its height (`jammed_stay`): for a signal of `l` the gate gives a level `Y` with `X < Y ≤ X + 1/3`, and the followers on the side of `l'` are neither on `Y` nor on their rows under `Y`.
* So the first look of `l'` at `(b', Y)` is a look without a good view, more than `3/4` above some follower: `l'` goes out level (`break_level`).  From then on it stays outside (`JammedAir.next`), and a leader without a good view for some epochs beside a resting follower is over (`blind_over`).  In one case, with all followers on `X`, both leaders may be outside at exactly `2/5`; then `gone_ends` applies.
* **Why `JammedFlat` stays open**: there no follower is more than `3/4` under `Y`, so the look at `(b', Y)` sends `l'` down its base column and not out.  It can come to `(b', X)` once more, and this proof has nothing that goes down.  This is a remark, not a theorem.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`);
*Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Apart* is `A : Apart` (no follower has the colour of a leader), *Hues* is `hu : Hues` (followers of two colours), *Now* is `ht : t ≤ T`, *Up* is `XY : X < Y`.
`hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeJammedLeft`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeJammedLeft` for one of the two leaders; `allEpochs`, then `homeJammedLeftEpochs` |
| **`apart_jammedLeft`** | Open, Eight, Low, Apart, `F : Free` at `s`, `hE` from `s` | PROVED: a `JammedLeft` state from `s` to `T`; `jammedLeftEpochs` |
| **`jammed_left`** | Open, Eight, Low, `h : Jammed` at `s`, `hE` from `s` | PROVED: `JammedLeft` at `s`; `jammedRiseEpochs` |
| **`jammed_rise_ends`** | Open, Eight, Low, Apart, Hues, Up, `S : JammedRise` at `s`, `hE` from `s` | PROVED: contradiction; `jammedRiseEpochs` |
| **`jammed_air_ends`** | Open, Eight, Low, Apart, Hues, Up, `S : JammedAir` at `s`, `hE` from `s` | PROVED: contradiction; `jammedAirEpochs` |
| `jammed_up` | Open, `h : Jammed` at `t`, `rest` (all followers rest), `tl` (`l` rests), `o`, `up` (the target of `l'` is on its base column, above `X`) | PROVED: `JammedRise` or `JammedFlat` at `t` |
| `JammedRise.next` | `S : JammedRise` at `t`, Duo, Apart, Up | PROVED: the same at `t + 1`, or `JammedAir` there for some `d` |
| `jammed_read` | Duo, Apart, `tm : Team`, `pl` (`l'` is at `(b', X)`), `od` (in order under `X`, with the target `(b', X)` for `l'`) | PROVED: `l` is not outside and not above `X`, place and target; and all followers rest on `X` or their rows, or all but one, which goes down, and then `l` is under `X` |
| `JammedAir.next` | `S : JammedAir` at `t`, Open, Now, Eight, Apart, Hues, Up | PROVED: the same at `t + 1`, or all followers rest on `X` and `l` is outside, place and target |
| `JammedAir.look` | `S : JammedAir` at `t`, Open, Now, Apart, Hues, `hl` (`l'` looks) | PROVED: its new target is outside; and, if `Y > X + 3/4`, all followers rest on `X` and `l'` was `High` if its target was outside, then it is `High`, or `l` is at `2/5` outside |
| `JammedAir.no_home`, `JammedAir.blind` | `S : JammedAir` at `t`, Duo, Apart, Hues; for the second `hp` (`p` is a leader) | PROVED: no homecoming; no good view of `p` |
| `jammed_stay` | `R : JammedRest`, Open, Now, Eight, Apart, `o` (`l'` is not inside), `up` (if it is on its base column, it is above `X`), `lo` (`l` is not above `X`), `hi`, `id'` (`i ≠ d` is a follower), `hl` (it looks) | PROVED: the height of `i` stays |
| `jammed_blind` | `R : JammedRest`, Duo, Apart, Hues, `home'` (`l'` is on its base column), `up` (above `X`), `lo` (`l` is not above `X`), `hp` (`p` is a leader) | PROVED: `p` has no good view |
| `jammed_gate` | Duo, `tm : Team`, `nw` (no complete break), `hi`, `hl` (the follower `i` looks), `hz` (it gets a new target), `h0` (`l` is inside), `h1` (`l'` is on its base column) | PROVED: a height `Y` as in the docstring |
| `JammedRest.le`, `JammedLeft.symm` | `JammedRest`, a follower `f ≠ d`; `JammedLeft` | PROVED |
| `JammedRest`, `JammedAir`, `JammedRise`, `JammedFlat`, `JammedLeft`, `HomeJammedLeft`, and the numbers of epochs `jammedAirEpochs`, `jammedRiseEpochs`, `jammedLeftEpochs`, `homeJammedLeftEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **`JammedFlat`**, what is left of item (1) with resting followers: one leader rests, all followers rest on `X`, the other leader goes straight up by at most `3/4`.  Nothing is proved from there on, and it is not shown that it occurs.
* **`Jammed` with one leader at rest, the other one going straight up, and a follower that has an old target**: the rest of item (1).  Nothing is proved from there on.
* **`Jammed` with both leaders at rest and a follower that has an old target**, item (2), and **with one leader at rest, the target of the other `Below` its home line (or above its end), and such a follower**, item (3): not attempted.
* **Leaders that are `Apart` with one of them inside and followers of two colours or more** (so three colours or more in all): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends` of the earlier files.
* **Leaders that are not `Apart`** (then every colour occurs among the followers): nothing new.
* **Whether a `Dip` occurs at all**: not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`**, **`GoodOld`**, **`Swing`**: taken over as they are.
* **`Meets`** with followers of two colours or more, as it is left open in `SevenLastHomeOutAjar.lean`: too few followers at rest on `H`; the leader `l` inside, or above `H`, or with a target above `H`; `l` going down on its base column or outside with a half that does not hold `H`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour, but not all followers.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeJammedLeft` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns), for followers of two colours or more; **`n = 6`**, odd teams, case A2.1.
* Whether `JammedLeft` or `HomeJammedLeft` occurs, and whether an admitted run reaches a `Jarred` state again and again, is not proved.  `HomeJammedLeft`, like `HomeJammed`, speaks of all states up to `T₁`; only `JammedLeft` is a condition on one state.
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

namespace SevenLastHomeOutJammed

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenSeenInside (seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (goneEpochs gone_ends)
open SevenLastHomeOutCalled (At AllAt)
open SevenLastHomeOutHalfway (InHalf Apart out_mix)
open SevenLastHomeOutServed (allEpochs)
open SevenLastHomeOutRegained (signal_one)
open SevenLastHomeOutStale (own_at sig_facts foll_of tgt_line rk_one)
open SevenLastHomeOutSkewed (order_next lead_ne foll_ne)
open SevenLastHomeOutHalf (Free leadRow leadRow_far view_exact rowOf_sub off_one rest_next apart_symm lead_col steepMoves third_foll)
open SevenLastHomeOutReunion (pos_mix)
open SevenLastHomeOutAjar
open SevenLastHomeOutJarred

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' d f g i j p : Fin w.1.n}
  {s t T T₁ N J : ℕ} {B X Y β y : ℝ}

/-! ## 1. What a follower and a leader see beside a leader above the level -/

/-- **The gate of a follower that moves while `l` is inside and `l'` on its base column**: a height `Y` at most `1/3` away from `l` and not under `l'`, and the followers of the half of `l'` are on `Y` or on their rows under it. -/
theorem jammed_gate (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (nw : ¬ ∃ h, WaitX (plc r α c t) h) (hi : Fo r α c i) (hl : r.Looks t i)
    (hz : tgt r α c (t + 1) i ≠ plc r α c t i) (h0 : offs b (plc r α c t l).1 < 0) (h1 : (plc r α c t l').1 = b') :
    ∃ Y, |(plc r α c t l).2 - Y| ≤ 1 / 3 ∧ (plc r α c t l').2 ≤ Y ∧ ∀ g, InHalf r α c b' g → g ≠ i → (plc r α c t g).2 = Y ∨ (plc r α c t g).2 = rowOf w.1.col Y g := by
  obtain ⟨-, -, Q, σ, β, z, -, hQ, hs, b0, b1, ez, -⟩ := D.look hl
  have hi' := D.inner t hi
  by_cases hG : Gate w.1.n (palette w.1.col) Q (plc r α c t i).1
  swap
  · exfalso
    rcases SevenCalls.closed_rule hG hQ hs hi' with rfl | ⟨h, hW', -⟩
    · exact hz (ez.trans (SevenSpan.way_self (plc r α c t i) β))
    · exact nw ⟨h, hW'⟩
  obtain ⟨S, hV, ⟨-, Y, hX⟩, hP⟩ := SevenPoor.gate_shows hQ hG
  obtain ⟨v1, v2⟩ := SevenPoor.view_half D.b0 (D.lead t) h0 hV hX
  have er : ∀ j, row (Y + (plc r α c t i).2) j = row Y j + (plc r α c t i).2 := fun j => by unfold row; ring
  have off : ∀ q ∈ S, Foll w.1.n q.1.1 → Own b' q.1.1 → (sigOf w.1.n (palette w.1.col) b' Y q).1 ≠ b' := fun q hq hf ho => by
    obtain ⟨j, ej, -⟩ := hV.back q hq
    refine SevenMixed.sig_off (D.lead' t).1 ?_ ho hf (rk_pos (hP q hq)) (rk_le _ _)
    rw [ej] at hf ⊢
    exact tm.onCol hf
  have ray : Reach w.1.n (palette w.1.col) S b' Y ((plc r α c t l').1, (plc r α c t l').2 - (plc r α c t i).2) → (plc r α c t l').2 - (plc r α c t i).2 = Y := fun h => by
    rcases h with h | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
    · exact congrArg Prod.snd h
    · have e1 : (plc r α c t l').1 - b' = s * ((sigOf w.1.n (palette w.1.col) b' Y q).1 - b') := e1
      have e2 : (plc r α c t l').2 - (plc r α c t i).2 - Y = s * ((sigOf w.1.n (palette w.1.col) b' Y q).2 - Y) := e2
      rw [h1, sub_self] at e1
      rcases mul_eq_zero.1 e1.symm with h | h
      · rw [h, zero_mul] at e2; linarith
      · exact absurd (sub_eq_zero.1 h) (off q hq hf ho)
  refine ⟨Y + (plc r α c t i).2, by rw [show (plc r α c t l).2 - (Y + (plc r α c t i).2) = (plc r α c t l).2 - (plc r α c t i).2 - Y by ring]; exact v1, ?_, ?_⟩
  · obtain ⟨a, ha, -⟩ := hV.all l'
    rcases hX with hX | hX
    · linarith [ray (hX.2.2 b' (D.lead' t).1 _ ha (D.lead' t).2)]
    · rcases hX.2 b' (D.lead' t).1 _ ha (D.lead' t).2 with ⟨-, -, h⟩ | h | ⟨-, -, h, -⟩ | ⟨-, h | ⟨-, -, -, h⟩⟩
      · have h : (plc r α c t l').2 - (plc r α c t i).2 = row Y _ := h
        have := Service.row_card_le Y (rk (palette w.1.col) a)
        linarith
      · have h : (plc r α c t l').2 - (plc r α c t i).2 = Y := congrArg Prod.snd h
        linarith
      · have h : (plc r α c t l').2 - (plc r α c t i).2 ≤ Y := h
        linarith
      · linarith [ray h]
      · have h : (plc r α c t l').2 - (plc r α c t i).2 ≤ Y := h
        linarith
  · intro g hg gi
    obtain ⟨a, ha, ha'⟩ := hV.all g
    rw [ha' (D.inner t hg.1) gi] at ha
    have fg := (D.inner t hg.1).foll
    rcases v2 _ ha fg with h | ⟨β', hβ, ho, -, q, hq, hw, h⟩
    · rcases h with h | h
      · left; have h : (plc r α c t g).2 - (plc r α c t i).2 = Y := h; linarith
      · right; have h : (plc r α c t g).2 - (plc r α c t i).2 = row Y _ := h
        unfold rowOf; rw [er]; linarith
    · exfalso
      obtain rfl := own_unique hβ (D.lead' t).1 (tm.onCol fg) ho (own_at D hg)
      obtain ⟨j, ej, -⟩ := hV.back q hq
      rw [ej] at hw h
      rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨h', -⟩ | ⟨-, rfl⟩
      · exact D.ne h'.symm
      · exact off _ ha fg ho ((congrArg Prod.fst h).symm.trans h1)

/-- All followers but `d` rest on `X` or on their rows under it. -/
def JammedRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  ∀ f, Fo r α c f → f ≠ d → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f

theorem JammedRest.le (R : JammedRest r α c X d t) (hf : Fo r α c f) (fd : f ≠ d) : (plc r α c t f).2 ≤ X := by
  rcases R f hf fd with h | h
  · exact h.1.le
  · have := rowOf_le w.1.col X f
    rw [h.1]; linarith

/-- **No leader has a good view** while `l'` is on its base column above `X`, `l` is not above `X`, and all followers but one rest on `X` or on their rows. -/
theorem jammed_blind (R : JammedRest r α c X d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) (home' : (plc r α c t l').1 = b') (up : X < (plc r α c t l').2)
    (lo : (plc r α c t l).2 ≤ X) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu d
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have key : ∀ f, Fo r α c f → f ≠ d → rowOf w.1.col Y f = X ∨ (InHalf r α c b f ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b Y f) := fun f hf fd => by
      have le := R.le hf fd
      rcases (Sv.foll f (D.inner t hf).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
      · linarith
      · left
        rcases R f hf fd with k | k
        · rw [← h, k.1]
        · have := rowOf_sub (w := w) Y X f
          rw [k.1] at h; linarith
      · exact .inr (caller_in D home' hf hp ho hs)
    have near : ∀ {f}, InHalf r α c b f → plc r α c t l = signalFor w.1.col (plc r α c t) b Y f → Y ≤ X + 1 / 3 := fun {f} hf h => by
      rw [SevenLastHomeOutStale.sig_eq D hf.1] at h
      have := (sig_facts (H := Y) D hf).2.2.1
      rw [← h] at this; linarith
    have r1 := rowOf_le w.1.col Y f
    have r2 := rowOf_le w.1.col Y f'
    rcases key f hf fd with h | ⟨h1, h2⟩ <;> rcases key f' hf' fd' with h' | ⟨h1', h2'⟩
    · exact nc (col_of_row (h.trans h'.symm))
    · linarith [near h1' h2']
    · linarith [near h1 h2]
    · exact nc (by rw [signal_one tm (D.lead t).1 (D.inner t hf).foll (own_at D h1) (D.inner t hf').foll (own_at D h1') h2 h2'])
  · have le : (plc r α c t l').2 ≤ Y := by
      rcases SevenSeenOver.home_place tm (fun f hf => SevenLooseHalt.ne_of tm hf hp) hF (D.lead' t) home' with ⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, -, h⟩
      · exact h.trans_le (Service.row_card_le _ _)
      · exact h.le
      · exact h
      · exact h
    have key : ∀ f, Fo r α c f → f ≠ d → (plc r α c t f).2 = X ∨ ((plc r α c t f).2 = rowOf w.1.col X f ∧ Y ≤ X + 1 / 4) := fun f hf fd => by
      have n := SevenLastHomeOutHalf.near_final D hp hF hf
      rcases R f hf fd with k | k
      · exact .inl k.1
      · rw [k.1, rowOf_sub] at n
        exact .inr ⟨k.1, by linarith [(abs_le.1 n).1]⟩
    have n := SevenLastHomeOutHalf.near_final D hp hF hf
    have n' := SevenLastHomeOutHalf.near_final D hp hF hf'
    have r1 := rowOf_le w.1.col Y f
    have r2 := rowOf_le w.1.col Y f'
    rcases key f hf fd with h | ⟨h, h1⟩ <;> rcases key f' hf' fd' with h' | ⟨h', h1'⟩
    · rw [h] at n
      rw [h'] at n'
      have far := SevenLastHomeOutHalf.rk_far (mem_palette w.1.col f) (mem_palette w.1.col f') nc
      have : (rk (palette w.1.col) (w.1.col f) : ℝ) - rk (palette w.1.col) (w.1.col f') = (X - rowOf w.1.col Y f) - (X - rowOf w.1.col Y f') := by unfold rowOf row; ring
      rw [this] at far
      obtain ⟨a1, a2⟩ := abs_le.1 n
      obtain ⟨a3, a4⟩ := abs_le.1 n'
      rcases le_abs.1 far with k | k <;> linarith
    · rw [h] at n; linarith [(abs_le.1 n).2]
    · rw [h'] at n'; linarith [(abs_le.1 n').2]
    · have ne : ∀ {f}, (plc r α c t f).2 = rowOf w.1.col X f → (plc r α c t f).2 ≠ rowOf w.1.col Y f := fun {f} h k => by
        have := rowOf_sub (w := w) X Y f
        rw [h] at k; linarith
      exact nc (by rw [off_one D A tm hp hF hf (ne h) hf' (ne h')])

/-- **Such a follower that looks stays**, if `l'` is outside, or on its base column above `X`, and `l` is not above `X`. -/
theorem jammed_stay (R : JammedRest r α c X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (o : 0 ≤ offs b' (plc r α c t l').1)
    (up : offs b' (plc r α c t l').1 = 0 → X < (plc r α c t l').2) (lo : (plc r α c t l).2 ≤ X) (hi : Fo r α c i) (id' : i ≠ d) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  have hi' := D.inner t hi
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z]
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']
  have o' := le_antisymm z' o
  have up := up o'
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o'.trans (offs_base D.b0').symm)
  by_contra mv
  have mv' : tgt r α c (t + 1) i ≠ plc r α c t i := fun h => mv (by rw [h])
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z z') hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, -⟩
  · exact mv' h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, W, V, γ, σ, g0, g1, ez, hs, hs0⟩
    · exact mv' h
    by_cases ha : a = w.1.col l
    · subst ha
      obtain ⟨j, hj, ji, jd⟩ := third_foll D n8 i d
      have e1 := view_exact D A V hj ji
      have ow := V.own.1
      change |(plc r α c t i).2 - leadRow w l W| ≤ 1 / 4 at ow
      have rl := rk_one (w := w) l
      rcases R j hj jd with k | k <;> rw [k.1] at e1 <;> rcases R i hi id' with k' | k' <;> rw [k'.1] at ow
      · have := leadRow_far A hj W
        rw [← e1] at this; linarith
      · have : rowOf w.1.col X i - leadRow w l W = (((rk (palette w.1.col) (w.1.col l) : ℤ) - rk (palette w.1.col) (w.1.col j) - rk (palette w.1.col) (w.1.col i) : ℤ) : ℝ) - 1 / 2 := by
          rw [e1]; unfold leadRow rowOf row; push_cast; ring
        rw [this] at ow
        generalize ((rk (palette w.1.col) (w.1.col l) : ℤ) - rk (palette w.1.col) (w.1.col j) - rk (palette w.1.col) (w.1.col i) : ℤ) = m at ow
        obtain ⟨a1, a2⟩ := abs_le.1 ow
        rcases le_or_gt m 0 with h | h
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
          linarith
        · have : (1 : ℝ) ≤ m := by exact_mod_cast h
          linarith
      · have := rowOf_sub (w := w) X W j
        have e3 : X - leadRow w l W = (X - W) + rk (palette w.1.col) (w.1.col l) + 1 / 2 := by unfold leadRow row; ring
        rw [e3] at ow
        linarith [(abs_le.1 ow).2]
      · have := rowOf_sub (w := w) X W j
        obtain rfl : X = W := by linarith
        linarith [leadRow_far A hi X]
    · have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have k1 : σ = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have k2 : (plc r α c t i).2 - row W (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      exact mv (by rw [ez, k1]; linear_combination -γ * k2)
  · have s1 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at s1
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    swap
    · linarith
    obtain ⟨Y, hY, le, rows⟩ := jammed_gate D tm (O.no_wait ht) hi hl mv' s1 home'
    obtain ⟨g, hg, gi, gd⟩ := third_in D.symm n8 i d
    have near := (abs_le.1 hY).1
    have r1 := rowOf_le w.1.col Y g
    have r2 := rowOf_le w.1.col X g
    have e2 := rowOf_sub (w := w) X Y g
    rcases R g hg.1 gd with k | k <;> rcases rows g hg gi with h | h <;> rw [k.1] at h <;> linarith

/-! ## 2. `l'` in the air: from its base column above `X` it goes out level, for good -/

/-- **`l'` is on its base column above `X` on its way to `(b', Y)`, or it goes out or is outside**; `l` is not above `X`; all followers but `d` rest on `X` or on their rows.  And one of three: some follower rests on its row; or `Y` is more than `3/4` above `X`
and `l` is under `X`; or `Y` is so high, all followers are on `X`, and `l'` is `High` if it goes out. -/
structure JammedAir (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X Y : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  rest : JammedRest r α c X d t
  lead : (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X
  air : 0 ≤ offs b' (plc r α c t l').1 ∧ (offs b' (plc r α c t l').1 = 0 → X < (plc r α c t l').2)
  aim : (offs b' (plc r α c t l').1 = 0 ∧ tgt r α c t l' = (b', Y)) ∨ 0 < offs b' (tgt r α c t l').1
  why : (∃ g, Fo r α c g ∧ g ≠ d ∧ At r α c (rowOf w.1.col X g) t g) ∨ (X + 3 / 4 < Y ∧ (((plc r α c t l).2 < X ∧ (tgt r α c t l).2 < X) ∨
    (¬ Fo r α c d ∧ AllAt r α c X t ∧ (0 < offs b' (tgt r α c t l').1 → SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')) ∧ (0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1))))

theorem JammedAir.no_home (S : JammedAir r α c b b' l l' X Y d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu d
  have h1 := hH.1 f (D.inner t hf)
  have h2 := hH.1 f' (D.inner t hf')
  have q1 := rowOf_le w.1.col X f
  have q2 := rowOf_le w.1.col X f'
  obtain rfl : H = X := by
    rcases S.rest f hf fd with k | k
    · rw [← h1, k.1]
    rcases S.rest f' hf' fd' with k' | k'
    · rw [← h2, k'.1]
    · exact absurd (col_of_row (by rw [← k.1, ← k'.1, h1, h2])) nc
  have h3 := (hH.2.1 b' l' (D.lead' t)).2
  have h4 := hH.2.1 b l (D.lead t)
  rcases S.why with ⟨g, hg, -, h⟩ | ⟨-, h | ⟨-, F, h, -⟩⟩
  · have := hH.1 g (D.inner t hg)
    have q := rowOf_le w.1.col H g
    rw [h.1] at this; linarith
  · linarith [h.1, h4.1.1]
  · rcases S.aim with ⟨o, -⟩ | o
    · have := S.air.2 o
      rw [o] at h3; linarith
    · exact (h o).no_home D.symm F ⟨H, hH⟩

theorem JammedAir.blind (S : JammedAir r α c b b' l l' X Y d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  rcases S.air.1.eq_or_lt with o | o
  · exact jammed_blind S.rest D A hu (offs_inj D.b0' (o.symm.trans (offs_base D.b0').symm)) (S.air.2 o.symm) S.lead.1 hp
  · exact SevenMixed.out_not_snd (D.lead' t) o D.b0' p

/-- **A look of `l'` in the air**: it goes out or stays outside; and beside followers on `X` it is `High`, or `l` stands exactly at `2/5` outside. -/
theorem JammedAir.look (S : JammedAir r α c b b' l l' X Y d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (hl : r.Looks t l') :
    0 < offs b' (tgt r α c (t + 1) l').1 ∧ (X + 3 / 4 < Y → AllAt r α c X t → (0 < offs b' (tgt r α c t l').1 → SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')) →
      SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c (t + 1) l') ∨ offs b (plc r α c t l).1 = 2 / 5) := by
  have D := O.duo
  obtain ⟨e0, -, hT⟩ := D.look hl
  have hH := S.no_home D A hu
  have hS := S.blind D A hu (D.lead' t)
  rcases S.air.1.eq_or_lt with o | o
  swap
  · exact ⟨(lt_min (by norm_num) o).trans_le (D.bad_mono hl ⟨hH, hS⟩).1, fun _ F h => (h (by rw [e0]; exact o)).look O ht F hl⟩
  have eY : plc r α c t l' = (b', Y) := by
    rcases S.aim with ⟨-, h⟩ | h
    · rw [← e0]; exact h
    · rw [e0, ← o] at h; exact absurd h (lt_irrefl _)
  obtain ⟨g, hg, low⟩ : ∃ g, Fo r α c g ∧ (plc r α c t g).2 + 3 / 4 < (plc r α c t l').2 := by
    have up := S.air.2 o.symm
    rcases S.why with ⟨g, hg, -, h⟩ | ⟨h, -⟩
    · have := rowOf_le w.1.col X g
      exact ⟨g, hg, by rw [h.1]; linarith⟩
    · obtain ⟨f, -, ⟨hf, fd⟩, -⟩ := two_but D A hu d
      have := S.rest.le hf fd
      refine ⟨f, hf, ?_⟩
      rw [eY]; show _ < Y; linarith
  obtain ⟨β, b0, b1, h1, h2, h3⟩ := break_level D.n5 (D.lead' t) D.b0' hT hH (O.no_wait ht) hS (D.inner t hg) low (by rw [← o]; norm_num)
  rw [← o] at h1
  have out : 0 < offs b' (tgt r α c (t + 1) l').1 := by
    rcases b0.eq_or_lt with rfl | b0
    · exfalso
      have e1 : tgt r α c (t + 1) l' = plc r α c t l' := Prod.ext (offs_inj D.b0' (by rw [h1, ← o]; ring)) h2
      have ρ0 := D.step_pos
      rcases h3 with h3 | h3
      · norm_num at h3
      · rw [e1] at h3
        unfold Service.sqDist at h3
        nlinarith
    · rw [h1]; linarith
  refine ⟨out, fun hY _ _ => .inl (.inl ⟨h2, ?_, o.le, out⟩)⟩
  rw [eY]; exact hY

/-- **One event in the air**: it stays so, or all followers are on `X` and `l` is outside, place and target, and not above `X`. -/
theorem JammedAir.next (S : JammedAir r α c b b' l l' X Y d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) (XY : X < Y) :
    JammedAir r α c b b' l l' X Y d (t + 1) ∨ (AllAt r α c X t ∧ 0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) := by
  have D := O.duo
  have hH := S.no_home D A hu
  have stay : ∀ {f}, Fo r α c f → f ≠ d → r.Looks t f → (tgt r α c (t + 1) f).2 = (plc r α c t f).2 := fun hf fd hl => jammed_stay S.rest O ht n8 A S.air.1 S.air.2 S.lead.1 hf fd hl
  have keep : ∀ {f y}, Fo r α c f → f ≠ d → At r α c y t f → At r α c y (t + 1) f := fun hf fd h => rest_next D h (stay hf fd)
  have rest : JammedRest r α c X d (t + 1) := fun f hf fd => (S.rest f hf fd).imp (keep hf fd) (keep hf fd)
  -- the leader `l`
  have lead : ((plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X) ∧ (((plc r α c t l).2 < X ∧ (tgt r α c t l).2 < X) → (plc r α c (t + 1) l).2 < X ∧ (tgt r α c (t + 1) l).2 < X) ∧
      ((0 < offs b (plc r α c t l).1 → 0 < offs b (tgt r α c t l).1) → 0 < offs b (plc r α c (t + 1) l).1 → 0 < offs b (tgt r α c (t + 1) l).1) := by
    obtain ⟨u1, u2⟩ := S.lead
    rcases D.one t l with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e1, e2]
      refine ⟨⟨?_, u2⟩, fun h => ⟨SevenLastBadInside.mix_lt b0 b1 h.1 h.2, h.2⟩, fun h => out_mix D.b0 b0 b1 h⟩
      show (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) ≤ X
      nlinarith [mul_nonneg b0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1)]
    · rw [e1]
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, S.blind D A hu (D.lead t)⟩
      exact ⟨⟨u1, m2.trans u1⟩, fun h => ⟨h.1, m2.trans_lt h.1⟩, fun _ h => (lt_min (by norm_num) h).trans_le m1⟩
  -- the leader `l'`
  have lead' : ((0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (offs b' (plc r α c (t + 1) l').1 = 0 → X < (plc r α c (t + 1) l').2)) ∧
      ((offs b' (plc r α c (t + 1) l').1 = 0 ∧ tgt r α c (t + 1) l' = (b', Y)) ∨ 0 < offs b' (tgt r α c (t + 1) l').1)) ∧
      (X + 3 / 4 < Y → AllAt r α c X t → (0 < offs b' (tgt r α c t l').1 → SevenLastHomeOutReunion.High b' X (plc r α c t l') (tgt r α c t l')) →
        (0 < offs b' (tgt r α c (t + 1) l').1 → SevenLastHomeOutReunion.High b' X (plc r α c (t + 1) l') (tgt r α c (t + 1) l')) ∨ offs b (plc r α c t l).1 = 2 / 5) := by
    rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have q : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
        rw [e1]; exact offs_mix D.b0' _ _ _
      refine ⟨?_, fun _ _ h => .inl fun o => ?_⟩
      · rcases S.aim with ⟨o, h⟩ | h
        · have o' : offs b' (plc r α c (t + 1) l').1 = 0 := by
            rw [q, h, o]; show 0 + γ * (offs b' b' - 0) = 0
            rw [offs_base D.b0']; ring
          refine ⟨⟨o'.ge, fun _ => ?_⟩, .inl ⟨o', e2.trans h⟩⟩
          rw [e1, h]
          exact pos_mix b0 b1 (S.air.2 o) XY
        · refine ⟨⟨by rw [q]; nlinarith [mul_nonneg b0 h.le, mul_nonneg (sub_nonneg.2 b1) S.air.1], fun k => ?_⟩, .inr (by rw [e2]; exact h)⟩
          rw [q] at k
          have k1 := mul_nonneg b0 h.le
          have k2 := mul_nonneg (sub_nonneg.2 b1) S.air.1
          have k3 : γ * offs b' (tgt r α c t l').1 = 0 := by linarith
          obtain rfl : γ = 0 := (mul_eq_zero.1 k3).resolve_right h.ne'
          rw [e1, SevenRowGroups.part_zero]
          exact S.air.2 (by linarith)
      · rw [e2] at o ⊢
        rw [e1]
        exact (h o).mix D.b0' b0 b1
    · obtain ⟨m1, m2⟩ := S.look O ht A hu hl
      rw [e1]
      exact ⟨⟨S.air, .inr m1⟩, fun a1 a2 a3 => (m2 a1 a2 a3).imp_left fun h _ => h⟩
  rcases S.why with ⟨g, hg, gd, h⟩ | ⟨hY, h | ⟨hd, F, h, o⟩⟩
  · exact .inl ⟨rest, lead.1, lead'.1.1, lead'.1.2, .inl ⟨g, hg, gd, keep hg gd h⟩⟩
  · exact .inl ⟨rest, lead.1, lead'.1.1, lead'.1.2, .inr ⟨hY, .inl (lead.2.1 h)⟩⟩
  · rcases lead'.2 hY F h with k | k
    · exact .inl ⟨rest, lead.1, lead'.1.1, lead'.1.2, .inr ⟨hY, .inr ⟨hd, fun f hf => keep hf (fun h => hd (h ▸ hf)) (F f hf), k, lead.2.2 o⟩⟩⟩
    · have k : 0 < offs b (plc r α c t l).1 := by rw [k]; norm_num
      exact .inr ⟨F, k, o k⟩

/-- The epochs of `jammed_air_ends`. -/
def jammedAirEpochs (J N : ℕ) : ℕ := (J + (N + 2 + 1) + 1) + goneEpochs J N

/-- **`l'` in the air: over in time.** -/
theorem jammed_air_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (XY : X < Y) (S : JammedAir r α c b b' l l' X Y d s)
    (hE : r.EpochsBetween (jammedAirEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨g, -, ⟨hg, gd⟩, -⟩ := two_but D A hu d
  obtain ⟨y, hy⟩ : ∃ y, At r α c y s g := (S.rest g hg gd).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  have run : ∀ t, s ≤ t → t ≤ T₁ → JammedAir r α c b b' l l' X Y d t ∧ At r α c y t g := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨S, hy⟩
    | succ t ht ih =>
      intro h
      obtain ⟨K, k⟩ := ih (by omega)
      rcases K.next O (by omega) n8 A hu XY with K' | ⟨F, o, o'⟩
      · exact ⟨K', rest_next D k fun hl => jammed_stay K.rest O (by omega) n8 A K.air.1 K.air.2 K.lead.1 hg gd hl⟩
      · exfalso
        have m : 0 < min (2 / 5) (offs b (plc r α c t l).1) := lt_min (by norm_num) o
        have m' : 0 < min (2 / 5) (offs b (tgt r α c t l).1) := lt_min (by norm_num) o'
        exact gone_ends O.symm hB.symm hN hJ (H := X) ⟨o, by linarith [K.lead.1]⟩ ⟨o', .inl (by linarith [K.lead.2])⟩ hg (F g hg) (epochs_earlier (by omega) E₂)
  exact SevenLastHomeAlone.blind_over (O.mono hT) hB hN hJ hg (fun τ a1 a2 => (run τ a1 a2).1.no_home D A hu) (fun τ a1 a2 _ => (run τ a1 a2).1.blind D A hu (D.lead' τ))
    (fun τ a1 a2 => (run τ a1 a2).2) E₁

/-! ## 3. `l'` still at `(b', X)`, the state in order but for its target -/

/-- `l'` is at `(b', X)` with the old target `(b', Y)`; with the target `(b', X)` for it the state were in order under `X`; and some follower rests on its row, or `Y` is more than `3/4` above `X`. -/
structure JammedRise (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (X Y : ℝ) (t : ℕ) : Prop where
  place : plc r α c t l' = (b', X)
  aim : tgt r α c t l' = (b', Y)
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', X)) X
  tall : (∃ g, Fo r α c g ∧ At r α c (rowOf w.1.col X g) t g) ∨ X + 3 / 4 < Y

/-- **What a state looks like that is in order under `X` but for the target of `l'`**, which is at `(b', X)`: `l` is not outside and not above `X`; and all followers rest on `X` or on their rows, or one, `d`, is on its way down, and then `l` is under `X`. -/
theorem jammed_read (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) (pl : plc r α c t l' = (b', X))
    (od : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', X)) X) :
    ((offs b (plc r α c t l).1 ≤ 0 ∧ offs b (tgt r α c t l).1 ≤ 0) ∧ (plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X) ∧
      ((∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f) ∨ ∃ d, ((plc r α c t l).2 < X ∧ (tgt r α c t l).2 < X) ∧
        (rowOf w.1.col X d ≤ (tgt r α c t d).2 ∧ (tgt r α c t d).2 ≤ (plc r α c t d).2 ∧ ¬ At r α c (rowOf w.1.col X d) t d) ∧ JammedRest r α c X d t) := by
  have home' : (plc r α c t l').1 = b' := by rw [pl]
  have yl : Function.update (tgt r α c t) l' (b', X) l = tgt r α c t l := Function.update_of_ne (lead_ne D) _ _
  have yf : ∀ {f}, Fo r α c f → Function.update (tgt r α c t) l' (b', X) f = tgt r α c t f := fun hf => Function.update_of_ne (foll_ne D hf).2 _ _
  have ray : ∀ {f s} {z : ℝ × ℝ}, Foll w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → 0 ≤ s → s ≤ 1 → z = onWay b X (signalFor w.1.col (plc r α c t) b X f) s →
      offs b z.1 ≤ 0 ∧ z.2 ≤ X := fun {f s z} hf ho s0 s1 h => by
    have hf0 : Fo r α c f := D.inner 0 (SevenLooseHalt.inner_of tm hf)
    obtain ⟨p1, p2, -, -⟩ := sig_facts (H := X) D (f := f) ⟨hf0, by rwa [D.column t hf0] at ho⟩
    rw [SevenLastHomeOutStale.sig_eq D hf0] at h
    refine ⟨?_, by rw [h]; exact (Box.ray D.b0 p1.le p2.le s0 s1).2.2⟩
    rw [h]
    show offs b (b + s * (_ - b)) ≤ 0
    rw [offs_mix D.b0, offs_base D.b0]
    nlinarith [mul_nonneg s0 (neg_nonneg.2 p1.le)]
  have base : ∀ {z : ℝ × ℝ}, z.1 = b → z.2 ≤ X → offs b z.1 ≤ 0 ∧ z.2 ≤ X := fun h h' => ⟨by rw [h, offs_base D.b0], h'⟩
  rcases od.1 with ⟨Sv, -⟩ | F
  · constructor
    · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, -, -⟩ := Sv.lead b l (D.lead t)
      rw [yl] at e2
      obtain ⟨a1, a2⟩ := ray hf ho s0 s1 e1
      obtain ⟨a3, a4⟩ := ray hf ho s0' s1' e2
      exact ⟨⟨a1, a3⟩, a2, a4⟩
    have key : ∀ f, Fo r α c f → (At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f) ∨
        (InHalf r α c b f ∧ (rowOf w.1.col X f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2) ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b X f ∧ tgt r α c t l = plc r α c t l) := by
      intro f hf
      have h := (Sv.foll f (D.inner t hf).foll).2
      rw [yf hf] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2, -, β, p, hp, ho, hs, hy⟩
      · exact .inl (h2.imp (fun h => ⟨h, by rw [h1]; exact h⟩) fun h => ⟨h, by rw [h1]; exact h⟩)
      · obtain ⟨k1, k2⟩ := caller_in D home' hf hp ho hs
        have pe : p = l := by
          rcases D.third hp with ⟨-, h⟩ | ⟨rfl, -⟩
          · exact h
          · rw [D.column t hf] at ho
            exact absurd (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf⟩ k1.2 ho) D.ne
        rw [pe, yl] at hy
        exact .inr ⟨k1, ⟨h1, h2⟩, k2, hy⟩
    by_cases h : ∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f
    · exact .inl h
    push Not at h
    obtain ⟨d, hd, nd⟩ := h
    obtain ⟨k1, k2, k3, k4⟩ := (key d hd).resolve_left (by push Not; exact nd)
    have low : (plc r α c t l).2 < X := by
      have := (sig_facts (H := X) D k1).2.1
      rwa [← SevenLastHomeOutStale.sig_eq D hd (t := t), ← k3] at this
    refine .inr ⟨d, ⟨low, by rw [k4]; exact low⟩, ⟨k2.1, k2.2, nd.2⟩, fun f hf fd => (key f hf).resolve_right fun k => ?_⟩
    exact fd (signal_one tm (D.lead t).1 (D.inner t hf).foll (own_at D k.1) (D.inner t hd).foll (own_at D k1) k.2.2.1 k3)
  · have no : ∀ {f β p}, Foll w.1.n (plc r α c t f).1 → Leads (plc r α c t) β p → w.1.col f = w.1.col p → False := fun {f β p} hf hp h =>
      A.2 f (D.inner 0 (SevenLooseHalt.inner_of tm hf)) (h.trans (lead_col D A hp))
    constructor
    · have both : (offs b (plc r α c t l).1 ≤ 0 ∧ (plc r α c t l).2 ≤ X) ∧ (offs b (tgt r α c t l).1 ≤ 0 ∧ (tgt r α c t l).2 ≤ X) := by
        rcases F.lead b l (D.lead t) with ⟨⟨f, hf, h⟩, -⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, f, hf, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0, s1, s2, e1, e2⟩ | ⟨-, h1, h2, h3, h4⟩⟩
        · exact (no hf (D.lead t) h).elim
        · rw [yl] at h2
          rw [h2, h1]; exact ⟨base rfl le_rfl, base rfl le_rfl⟩
        · exact (no hf.1 (D.lead t) hf.2.1).elim
        · rw [yl] at e2
          exact ⟨ray hf ho (s0.trans s1) s2 e1, ray hf ho s0 (s1.trans s2) e2⟩
        · rw [yl] at h2 h3 h4
          exact ⟨base h1 (h3.trans h4), base h2 h4⟩
      exact ⟨⟨both.1.1, both.2.1⟩, both.1.2, both.2.2⟩
    · refine .inl fun f hf => .inr ⟨?_, ?_⟩
      · by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := F.back f (D.inner t hf).foll (sub_ne_zero.2 h)
        exact no hc.1 hp hc.2.1
      · by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := F.out f (D.inner t hf).foll (by unfold gap; rw [yf hf]; exact sub_ne_zero.2 h)
        exact no hc.1 hp hc.2.1

/-- **One event from such a state**: it lasts, or `l'` has left and is in the air. -/
theorem JammedRise.next (S : JammedRise r α c b' e l' X Y t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (XY : X < Y) :
    JammedRise r α c b' e l' X Y (t + 1) ∨ ∃ d, JammedAir r α c b b' l l' X Y d (t + 1) := by
  have ne : tgt r α c t l' ≠ (b', X) := fun h => XY.ne' (congrArg Prod.snd (S.aim.symm.trans h))
  rcases order_next D S.place ne S.team S.order with ⟨h1, h2, h3, h4⟩ | ⟨nl, h2, a, a0, a1, h3⟩
  · refine .inl ⟨h1, h2.trans S.aim, h3, h4, S.tall.imp_left fun ⟨g, hg, k1, k2⟩ => ⟨g, hg, ?_⟩⟩
    have pg : (plc r α c (t + 1) g).2 = rowOf w.1.col X g := by
      rcases D.one t g with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]
        show (plc r α c t g).2 + γ * ((tgt r α c t g).2 - (plc r α c t g).2) = _
        rw [k1, k2]; ring
      · rw [e1]; exact k1
    have lt := rowOf_le w.1.col X g
    have rest : ∀ {P : Prop}, (At r α c X (t + 1) g ∨ At r α c (rowOf w.1.col X g) (t + 1) g) → (At r α c X (t + 1) g → P) → At r α c (rowOf w.1.col X g) (t + 1) g := fun h _ =>
      h.resolve_left fun k => by rw [k.1] at pg; linarith
    rcases (jammed_read D A h3 h1 h4).2 with h | ⟨d, -, ⟨q1, q2, q3⟩, h⟩
    · exact rest (h g hg) id
    · by_cases gd : g = d
      · subst gd
        exact ⟨pg, le_antisymm (q2.trans pg.le) q1⟩
      · exact rest (h g hg gd) id
  right
  obtain ⟨⟨⟨o1, o2⟩, u1, u2⟩, hf⟩ := jammed_read D A S.team S.place S.order
  have go : ∀ i, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) γ ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => nl i h.1
  have keep : ∀ {f y}, At r α c y t f → At r α c y (t + 1) f := fun h => rest_next D h fun hl => absurd hl (nl _)
  have o : offs b' (plc r α c (t + 1) l').1 = 0 := by
    rw [h3, S.aim]; show offs b' (b' + a * (b' - b')) = _
    rw [offs_mix D.b0', offs_base D.b0']; ring
  have air : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ (offs b' (plc r α c (t + 1) l').1 = 0 → X < (plc r α c (t + 1) l').2) := by
    refine ⟨o.ge, fun _ => ?_⟩
    rw [h3, S.aim]
    show X < X + a * (Y - X)
    nlinarith [mul_pos a0 (sub_pos.2 XY)]
  have aim : (offs b' (plc r α c (t + 1) l').1 = 0 ∧ tgt r α c (t + 1) l' = (b', Y)) ∨ 0 < offs b' (tgt r α c (t + 1) l').1 := .inl ⟨o, h2.trans S.aim⟩
  obtain ⟨γ, b0, b1, e1, e2⟩ := go l
  have lead : (plc r α c (t + 1) l).2 ≤ X ∧ (tgt r α c (t + 1) l).2 ≤ X := by
    rw [e2, e1]
    refine ⟨?_, u2⟩
    show (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) ≤ X
    nlinarith [mul_nonneg b0 (sub_nonneg.2 u2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1)]
  rcases hf with h | ⟨d, low, ⟨-, -, nd⟩, h⟩
  · have nl' : ¬ Fo r α c l := fun h => (foll_ne D h).1 rfl
    refine ⟨l, fun f hf _ => (h f hf).imp keep keep, lead, air, aim, ?_⟩
    by_cases hg : ∃ g, Fo r α c g ∧ At r α c (rowOf w.1.col X g) t g
    · obtain ⟨g, hg, k⟩ := hg
      exact .inl ⟨g, hg, (foll_ne D hg).1, keep k⟩
    · refine .inr ⟨S.tall.resolve_left hg, .inr ⟨nl', fun f hf => keep ((h f hf).resolve_right fun k => hg ⟨f, hf, k⟩), fun k => ?_, fun k => ?_⟩⟩
      · rw [h2, S.aim] at k
        exact absurd (offs_base D.b0') k.ne'
      · exfalso
        rw [e1] at k
        have k : 0 < offs b ((plc r α c t l).1 + γ * ((tgt r α c t l).1 - (plc r α c t l).1)) := k
        rw [offs_mix D.b0] at k
        nlinarith [mul_nonneg b0 (neg_nonneg.2 o2), mul_nonneg (sub_nonneg.2 b1) (neg_nonneg.2 o1)]
  · refine ⟨d, fun f hf fd => (h f hf fd).imp keep keep, lead, air, aim, ?_⟩
    rcases S.tall with ⟨g, hg, k⟩ | hY
    · exact .inl ⟨g, hg, fun gd => nd (gd ▸ k), keep k⟩
    · refine .inr ⟨hY, .inl ?_⟩
      rw [e2, e1]
      exact ⟨SevenLastBadInside.mix_lt b0 b1 low.1 low.2, low.2⟩

/-- The epochs of `jammed_rise_ends`. -/
def jammedRiseEpochs (J N : ℕ) : ℕ := 1 + jammedAirEpochs J N

/-- **`l'` at `(b', X)` with an old target straight above, the state in order else, and a follower on its row or a target more than `3/4` above: over in time.** -/
theorem jammed_rise_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (XY : X < Y) (S : JammedRise r α c b' e l' X Y s)
    (hE : r.EpochsBetween (jammedRiseEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have run : ∀ t, s ≤ t → JammedRise r α c b' e l' X Y t ∨ ∃ v, s ≤ v ∧ v ≤ t ∧ ∃ d, JammedAir r α c b b' l l' X Y d v := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact .inl S
    | succ t ht ih =>
      rcases ih with h | ⟨v, h1, h2, h3⟩
      · exact (h.next D A XY).imp_right fun k => ⟨t + 1, by omega, le_rfl, k⟩
      · exact .inr ⟨v, h1, by omega, h3⟩
  obtain ⟨v, v1, v2, -, v3, -⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 with h | ⟨τ, h1, h2, d, K⟩
  · exact XY.ne (congrArg Prod.snd ((h.place.symm.trans v3).trans S.aim))
  · exact jammed_air_ends O n8 hB hN hJ A hu XY K (epochs_earlier (by omega) hE)

/-! ## 4. What is left of `Jammed` -/

/-- One leader rests at its end, all followers rest on `X`, and the target of the other leader is on its base column, above `X` by at most `3/4`. -/
def JammedFlat (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  AllAt r α c X t ∧ tgt r α c t l = (b, X) ∧ (tgt r α c t l').1 = b' ∧ X < (tgt r α c t l').2 ∧ (tgt r α c t l').2 ≤ X + 3 / 4

/-- **What is left of `Jammed`**, a condition on one state: some follower has an old target; or the state is `JammedFlat` for one of the leaders. -/
structure JammedLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  jammed : Jammed r α c b b' l l' X t
  left : (∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ (plc r α c t f).2) ∨ JammedFlat r α c b b' l l' X t ∨ JammedFlat r α c b' b l' l X t

theorem JammedLeft.symm (h : JammedLeft r α c b b' l l' X t) : JammedLeft r α c b' b l' l X t := ⟨h.jammed.symm, h.left.imp_right Or.symm⟩

/-- **A `Jammed` state with all followers at rest, `l` at rest and `l'` on its way straight up** is a `JammedRise`, or it is `JammedFlat`. -/
theorem jammed_up (O : Opn r α c e b b' l l' T) (h : Jammed r α c b b' l l' X t) (rest : ∀ f, Fo r α c f → (tgt r α c t f).2 = (plc r α c t f).2) (tl : tgt r α c t l = (b, X))
    (o : offs b' (tgt r α c t l').1 = 0) (up : X < (tgt r α c t l').2) : JammedRise r α c b' e l' X (tgt r α c t l').2 t ∨ JammedFlat r α c b b' l l' X t := by
  have D := O.duo
  have R := h.jarred.ajar.rejoin
  obtain ⟨p1, p2⟩ := R.ends
  have home' : (plc r α c t l').1 = b' := by rw [p2]
  have t1 : (tgt r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  have at' : ∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f := fun f hf => (R.rows f hf).imp (fun k => ⟨k, (rest f hf).trans k⟩) fun k => ⟨k, (rest f hf).trans k⟩
  by_cases tall : (∃ g, Fo r α c g ∧ At r α c (rowOf w.1.col X g) t g) ∨ X + 3 / 4 < (tgt r α c t l').2
  swap
  · push Not at tall
    exact .inr ⟨fun f hf => (at' f hf).resolve_right (tall.1 f hf), tl, t1, up, tall.2⟩
  left
  obtain ⟨β, p, hp, hl, hS, hF⟩ := R.view
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
  swap
  · have := (D.look hl).1
    rw [this, p2] at up
    exact absurd up (lt_irrefl _)
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  obtain ⟨a, ha, -, Y, hI | hF'⟩ := id hS
  swap
  · exact absurd ⟨a, ha, Y, hF'⟩ hF
  have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
  rw [p2] at top
  obtain rfl : X = Y := top
  have hs := SevenSeenService.serve_of tm hp hI
  have od : Service.InOrder w.1.col (plc r α c t) (plc r α c t) X := ⟨.inl hs, SevenSeenService.serve_notLow tm hs.1⟩
  refine ⟨p2, Prod.ext t1 rfl, tm, ?_, tall⟩
  convert od using 1
  funext j
  by_cases jl' : j = l'
  · subst jl'; rw [Function.update_self, p2]
  rw [Function.update_of_ne jl']
  by_cases jl : j = p
  · subst jl; rw [tl, p1]
  have hj := foll_of D jl jl'
  exact Prod.ext (tgt_line D hj) (rest j hj)

/-- **A `Jammed` state: over in time, or `JammedLeft`.** -/
theorem jammed_left (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Jammed r α c b b' l l' X s) (hE : r.EpochsBetween (jammedRiseEpochs J N) s T) : JammedLeft r α c b b' l l' X s := by
  refine ⟨h, ?_⟩
  by_cases mv : ∃ f, Fo r α c f ∧ (tgt r α c s f).2 ≠ (plc r α c s f).2
  · exact .inl mv
  have R := h.jarred.ajar.rejoin
  right
  rcases h.moves with k | ⟨k, o, up⟩ | ⟨k, o, up⟩
  · exact absurd k mv
  · push Not at mv
    exact .inl ((jammed_up O h mv k o up).resolve_left fun S => jammed_rise_ends O n8 hB hN hJ R.apart R.hues up S hE)
  · push Not at mv
    exact .inr ((jammed_up O.symm h.symm mv k o up).resolve_left fun S => jammed_rise_ends O.symm n8 hB.symm hN hJ (apart_symm R.apart) R.hues up S hE)

/-! ## 5. Case B with both leaders home -/

/-- **`HomeJammed`, and**: from every state up to `T₁` with the leaders `Apart` and neither inside there comes a `JammedLeft` state. -/
structure HomeJammedLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  jammed : HomeJammed r α c b b' e l l' t T₁ T
  left : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ JammedLeft r α c b b' l l' X v

/-- The epochs of `apart_jammedLeft`. -/
def jammedLeftEpochs (J N S m : ℕ) : ℕ := jarredEpochs J N S m + jammedRiseEpochs J N

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `JammedLeft` state. -/
theorem apart_jammedLeft (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (jammedLeftEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : ∃ X t, s ≤ t ∧ t ≤ T ∧ JammedLeft r α c b b' l l' X t := by
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, t, h1, h2, h⟩ := apart_jarred (O.mono hT) n8 hB hN hJ A F E₁
  exact ⟨X, t, h1, h2.trans hT, jammed_left O n8 hB hN hJ (jarred_jammed O (h2.trans hT) h) (epochs_earlier h2 E₂)⟩

/-- The epochs of `over_or_homeJammedLeft` after `T₁`, for `n` robots. -/
@[irreducible] def homeJammedLeftEpochs (n J N S m k : ℕ) : ℕ := homeJammedEpochs n J N S m k + jammedLeftEpochs J N S k

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeJammedLeft` for one of the leaders. -/
theorem over_or_homeJammedLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeJammedLeftEpochs w.1.n J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeJammedLeft r α c b b' e l l' t T₁ T ∨ HomeJammedLeft r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold homeJammedLeftEpochs at hE₂
  have E := epochs_fewer hE₂ (Nat.le_add_left _ _)
  rcases over_or_homeJammed D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun s hs A F => apart_jammedLeft O n8 hB hN hJ A F (epochs_earlier hs E)⟩)
  · exact .inr (.inr ⟨h, fun s hs A F => apart_jammedLeft O.symm n8 hB.symm hN hJ A F (epochs_earlier hs E)⟩)

end time

end SevenLastHomeOutJammed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
