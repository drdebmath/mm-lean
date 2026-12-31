module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPithMeets

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Cord`, old targets when no follower has to rest on `H`

Hub task 8066, after 8045 (`SevenLastHomeOutPithMeets.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, on item (2) of the task**: old targets of followers of the half of `l` that are *not nearer to the base than `f`*, or in a half where no follower rests on `H`, with leaders that are `Apart`.  They are settled if two other followers of this half rest on their rows with different colours,
and the old targets are more than `1/4` over the own rows.  **No item of the task is closed in full.**  The new residual `Splice` is contained in `Cord`; its new condition is on one state.

The words of `SevenLastHomeOutPithMeets.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase), *over in time*, the *row* of a follower under the height `y` (`rowOf`), a *pair* of a half (`Pair`: `f` rests on `H`, `g` on its row under `H`), *stranded*, *tied*.
`Apart`: the leaders have one colour, and no follower has it.  The *signal point* for a follower is the place of the leader that calls it down (`point`, which is `SevenLastHomeOutPithMeets.pt`).

A state is **hitched** (`Hitched`) if both leaders rest at their ends `(b, H)`, `(b', H)`; two followers `i`, `g` of the half of `l` with different colours rest on their rows; the places fit the service on `H`; the followers of the half of `l'` are on their rows; and every old target of a follower is that of one in the half of `l` that is still on `H`, and is under `H` and more than `1/4` over its own row.
Any number of followers may have such a target, at any distance from the base.  All of this is said about one state.  `Tied` of 8045 asks for a follower `f` at rest on `H`, farther from the base than all of these; here nobody has to rest on `H`, but a second follower has to be on its row, and the targets are not in the lowest quarter.  Neither condition contains the other.

## Results

1. **`hitched_ends`**: `n ≥ 5` even, leaders `Apart`.  From a `Hitched` state: over in time, `4 + goneEpochs` epochs.
2. **`Hitched.not_tied`**: if no follower of the half of `l` rests on `H`, a `Hitched` state is not `Tied`, for either order of the leaders.  So these states were left by 8045.
3. **`serves_hitched`**: if `l'` reads a service from its end and `l` rests at its end, the state is hitched if `i`, `g`, the half of `l'` and the old targets are as above; a pair is not needed.
4. **`cord_splice`**: from any `Cord`, over in time, or a **`Splice`** at the same time: `Cord`, and the state is not hitched, for either order of the leaders.  **`Splice.why`** says what is left, with or without a pair; **`Splice.why_pair`** says it beside a pair.  `over_or_homeSplice` puts it into case B with both leaders home.

## Why

* **The number that falls** is again the number of followers that wait (`W`).  Put back on `H`, they give an orderly state at every time (`Berth.ord`).
* **What `f` did in 8045 is done by `i` and `g`.**  They give the level `H` of every view: only one of them could be called, or be off its row in a final phase.  Their heights differ, so there is no homecoming.  And they are the companions of a stranded follower.
* **The first new point: a final phase.**  With `f` on `H` nobody can read one.  Without `f`, all other followers may be on their rows when a waiting follower `q` has left `H`.  If `q` is at most `1/4` over its row, `l'` can take it for its own caller, while `l` is still at its end, and go down.  This is by hand, with no Lean statement; it is why the old targets have to be more than `1/4` over the rows.
* **The second new point: `q` can turn up.**  `q` does not know its colour.  Near the row of the leaders it can read a final phase, and its new target is near that row, perhaps higher than its place (`Berth.turns`).  So `l` can arrive at the signal point for `q` while `q` goes up, and this does not fit a service with its targets.
  Then `q` goes on waiting.  The places are orderly (`Berth.placed`), so `l` stays, and nobody else is called; `q` obeys when it looks next.  This costs one more epoch.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds
for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.  *Twain* is `P : Twain` (`i`, `g` are followers of the half of `b` with different colours).  *Team* is `Team` for the places at `t`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeSplice`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T₃`, `hE₄` from `T₃` to `T` | PROVED: over in time, or `HomeSplice` for one of the two leaders; the epochs of `over_or_homeCord`, then `4 + goneEpochs` |
| `HomeSplice.homeCord`; `OutSplice.outCord`; `SpliceLeft.left`; **`Splice.cord`** (a field) | `h`, the smaller residual | PROVED: the residual of 8045, at the same times |
| `outSplice_of`; `spliceLeft_of` | Open, Low, `h : OutCord` up to `σ`; `h : CordLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutSplice`; `SpliceLeft`; `4 + goneEpochs` |
| **`cord_splice`** | `h : Cord` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `Splice` at the same time; `4 + goneEpochs` |
| **`Splice.why`** | `h : Splice`, Duo, Apart, `R : Serves` (`l'` looks at its end and has a service), `z` (`l` rests at its end), Twain, `rest` (`i`, `g` rest on their rows) | PROVED: a follower of the half of `l'` is off its row, or an old target is not as in `Hitched`, one state |
| **`Splice.why_pair`** | `h : Splice`, Open, `ht`, Apart, `P : Pair`, `h0`, `z0` (`l` is not inside, place and target), `hi`, `oi`, `ri`, `hue` (`i` is a follower of the half of `b`, rests on its row, and has another colour than `g`) | PROVED: the same, one state |
| **`serves_hitched`** | Duo, `R : Serves`, `z`, Twain, `rest`, `far` (the followers of the half of `l'` are on their rows), `old` (the old targets are as in `Hitched`) | PROVED: `Hitched`, one state |
| **`hitched_ends`** | Open, Low, Apart, `S : Hitched` at `s`, `hE` | PROVED: contradiction; `4 + goneEpochs` |
| **`Hitched.not_tied`** | `S : Hitched`, `no` (no follower of the half of `b` rests on `H`) | PROVED: not `Tied`, for any followers and height and both orders of the leaders, one state |
| `Hitched.berth` | `S : Hitched`, Duo | PROVED: `Berth`, where those with an old target wait, one state |
| **`berth_ends`** | Open, Low, Apart, Twain, `M : Berth` at `s`, `hE` | PROVED: contradiction; `4 + goneEpochs` |
| **`Berth.next`** | `M : Berth` at `t`, Open, `ht`, Apart, Twain | PROVED: at `t + 1` `Berth` with the same waiting followers or fewer, where who has left `H` stays off it and `l` stays at its signal point if it is there; or `Gone`; or somebody is stranded; one event |
| `Berth.look` | `M`, Open, `ht`, Apart, Twain, `hp` (`p` looks), `hoth` (the other targets stay) | PROVED: `Berth` with the same waiting followers, one look |
| `Berth.move` | `M`, Open, Apart, Twain, `hβ`, `hx`, `hy` (everybody goes a part of its way) | PROVED: as `Berth.next`, one move |
| `Berth.same`; `Berth.other` | `M`, `hx` (the places stay), `ty` (the targets stay); `M`, Duo, `hx`, `hoth`, `z` (the new target of `l'` is its end or straight outside) | PROVED: `Berth` at `t + 1` |
| **`Berth.turns`** | `M`, Open, `ht`, Apart, Twain, `hq` (`q` waits), `dr` (it has left `H`), `ne` (`l` is not at its signal point), `hl` (`q` looks) | PROVED: its new target is under `H` and more than `1/4` over its row, one event |
| **`Berth.stays`** | `M`, Open, `ht`, Apart, Twain, `hq`, `dr`, `hp`, `pq` (`p ≠ q` is a follower), `hl` (it looks) | PROVED: it stays, one event |
| **`Berth.dark`** | `M`, Duo, Apart, Twain, `hq`, `dr`, `ne` | PROVED: `l'` has no good view, one state |
| **`Berth.placed`** | `M`, Duo, `hq`, `dr`, `ex` (`l` is at the signal point for `q`) | PROVED: the places are orderly, with `q` at rest at its place, one state |
| `Berth.level` | `M`, Duo, Twain, `hq`, `m2`, `m3`, `oth` (what a follower `p` reads in a signal of `l` for the level `X`) | PROVED: `X = H`, one state |
| `Berth.one` | `M`, Duo, `hq`, `dr`, `hj`, `dj` (`q`, `j` wait and have left `H`) | PROVED: `j = q`, one state |
| `Berth.serve`; `Berth.no_home`; `Berth.team`; `Berth.lows` | `M`, and Duo, `hq`; Duo, Twain; Duo; `h` (`j` is `i` or `g`) | PROVED: the state put back is a service; no homecoming; `Team`; `j` is on its row, one state |
| `Berth.rests` | `M`, Duo, Apart, `hj` (`j` is a follower), `hr` (on its row) | PROVED: `j` rests, one state |
| `held_between` | Duo, Team, `S : Serve` for the places and any targets, `hq`, `oq` (`q` is a follower of the half of `b`), `v1`, `v2` (strictly between its row and `H`) | PROVED: `l` is at its signal point, and its target is its place |
| `end_not_pt` | Duo, `hj`, `oj` (`j` is a follower of the half of `b`) | PROVED: the end is not its signal point |
| `serve_gap` | `C : InOrder` for any places and targets, `hq` (`q` is a follower), `r` (more than `1/4` over its row) | PROVED: the state is a service |
| `band_mix`; `Twain.foll`; `Twain.other` | as written | PROVED: arithmetic, and reading off the definition |
| `Twain`, `Berth`, `Hitched`, `Splice`, `SpliceLeft`, `OutSplice`, `HomeSplice` | | DEFINED |

There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Splice`**, its cases.  Neither a run with it is given, nor a proof that there is none:
  * **(i), an old target strictly between the own row and `H`**, what is left:
    * **a follower of the half of `l'` is off its row (item (1) of the task)**.  Untouched here: neither a number that falls is proved, nor a run in which `l'` leaves its end and comes back for ever is given;
    * an old target of a follower not nearer to the base than `f`, or with no such `f` at rest on `H`, if there are not two followers of the half of `l` at rest on their rows with different colours (so, for `n = 8`, beside a pair `f`, `g` and a third follower that waits farther out), or if some old target is at most `1/4` over the own row;
    * an old target of a follower of the half of `l'`; one beside an old target of one of the kinds below;
    * all of this if the leaders are not `Apart` (item (3));
  * **(i), a target under the own row** (item (4)), before the follower has landed, and after it as in 8029; a target exactly on the own row; a target above `H` as in 8029.  Untouched here;
  * **(i), if the half of `l` has no pair**: only `Hitched` states are taken out, which ask that `l` rests at its end;
  * **(i) with `l` inside, with its place or its target, and `l` that `Enters`**; (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 8029.
* **The condition `Pulp.met` is on a later state**, and is still a part of `Splice`, through `Cord`.  `Cord.free` and `Splice.free` are on the state at `t`.
* **Strictness**: `Splice` is contained in `Cord`, and what is taken out is over in time; that a `Cord` with a hitched state occurs in a run is not proved.  `Hitched.not_tied` is about states only.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8045 as they are.  Later files on some of them are not joined here.
* Whether `OutSplice` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeSplice` is stated for one only.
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

namespace SevenLastHomeOutPithCord

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (At SomeFalse OldFoll AllAt)
open SevenLastHomeOutArrived (Rising)
open SevenLastHomeOutHalfway (Lift Apart)
open SevenLastHomeOutHalf (steepMoves rowOf_sub near_final off_one)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust
open SevenLastHomeOutCore
open SevenLastHomeOutPith
open SevenLastHomeOutPithMeets
open SevenLastHomeOutPithMeets renaming pt → point, end_stays → stays_home, on_way → strictly_in

/-! ## 1. An orderly state with a follower more than `1/4` over its row -/

section state

variable {n m : ℕ} {X Y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {H : ℝ} {q : Fin n}

/-- With a follower more than `1/4` over its row, an orderly state for `H` is a service. -/
theorem serve_gap (C : Service.InOrder col X Y H) (hq : Foll n (X q).1) (r : rowOf col H q + 1 / 4 < (X q).2) : Serve col X Y H ∧ Ord col X Y H := by
  rcases C.1 with h | F
  · exact h
  · have h := (abs_le.1 (F.foll q hq).2.1).2
    unfold gap at h
    linarith

end state

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q : Fin w.1.n}
  {s t u v σ T N J τ : ℕ} {H B X β y : ℝ} {W : Fin w.1.n → Prop}

/-- An end is not a signal point for a follower of its half. -/
theorem end_not_pt (D : Duo r α c e b b' l l') (hj : Fo r α c j) (oj : Own b (plc r α c 0 j).1) : ((b, H) : ℝ × ℝ) ≠ point r α c b H j := fun k => by
  have h := (SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead 0).1 ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells 0) hj⟩ oj hj.foll (rk_pos (mem_palette w.1.col j)) (rk_le (palette w.1.col) (w.1.col j))).1
  have k' : (b, H) = sig w.1.n (palette w.1.col).card b H (plc r α c 0 j).1 (rk (palette w.1.col) (w.1.col j)) := k
  rw [← k'] at h
  exact h.ne (offs_base D.b0)

/-- **In a service, a follower of the half of `l` strictly between its row and the level** has its leader at rest at its signal point. -/
theorem held_between (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {Y : Fin w.1.n → ℝ × ℝ} (S : Serve w.1.col (plc r α c t) Y H) (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1)
    (v1 : rowOf w.1.col H q < (plc r α c t q).2) (v2 : (plc r α c t q).2 < H) : plc r α c t l = point r α c b H q ∧ Y l = plc r α c t l := by
  obtain ⟨-, ⟨-, k | k⟩ | ⟨-, -, -, β, p, hp, o, hs, hy⟩⟩ := S.foll q (D.inner t hq).foll
  · exact absurd k v2.ne
  · exact absurd k v1.ne'
  · obtain rfl : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol (D.inner t hq).foll) o (by rw [D.column t hq]; exact oq)
    obtain rfl : p = l := by
      rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h D.ne
    exact ⟨hs.trans (pt_eq D hq rfl), hy⟩

/-! ## 2. Two followers on their rows, and the followers that wait -/

/-- **Two followers `i`, `g` of the half of `b`** with different colours. -/
structure Twain (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (i g : Fin w.1.n) : Prop where
  two : Two r α c b i g
  hue : w.1.col i ≠ w.1.col g

/-- **`l'` is at its berth**: the state fits the service on `H`, but for the old targets of the followers in `W`, and `l'` rests at its end or has just been sent outside.
`old`: a follower in `W` is of the half of `b`; its target is more than `1/4` over its row and under `H`; its place is more than `1/4` over its row and not above `H`; and if it has left `H`, then `l` is sent to its signal point, and while `l` is there, the follower is still under its target.
`low`: `i` and `g` are on their rows.  `off`: as long as somebody waits, `l` is not at the signal point for `i` or `g`.  `far`: all followers of the half of `b'` are on their rows.  Nobody has to rest on `H`. -/
structure Berth (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g : Fin w.1.n) (H : ℝ) (W : Fin w.1.n → Prop) (t : ℕ) : Prop where
  ord : Service.InOrder w.1.col (up r α c H W t) (aim r α c H l' W t) H
  old : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1) ∧ (rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) ∧
    (rowOf w.1.col H q + 1 / 4 < (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H) ∧
    ((plc r α c t q).2 < H → tgt r α c t l = point r α c b H q ∧ (plc r α c t l = point r α c b H q → (plc r α c t q).2 < (tgt r α c t q).2))
  low : (plc r α c t i).2 = rowOf w.1.col H i ∧ (plc r α c t g).2 = rowOf w.1.col H g
  off : ∀ q, W q → ∀ j, j = i ∨ j = g → plc r α c t l ≠ point r α c b H j ∧ tgt r α c t l ≠ point r α c b H j
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c t q).2 = rowOf w.1.col H q
  home : plc r α c t l' = (b', H) ∧ (tgt r α c t l' = (b', H) ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = H))
  band : (offs b (plc r α c t l).1 ≤ 0 ∧ offs b (tgt r α c t l).1 ≤ 0) ∧ H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c t l).2

theorem Twain.foll (P : Twain r α c b i g) (h : j = i ∨ j = g) : Fo r α c j ∧ Own b (plc r α c 0 j).1 := by
  rcases h with rfl | rfl
  exacts [⟨P.two.foll.1, P.two.own.1⟩, ⟨P.two.foll.2, P.two.own.2⟩]

/-- One of the two is not `p`. -/
theorem Twain.other (P : Twain r α c b i g) (p : Fin w.1.n) : ∃ j, (j = i ∨ j = g) ∧ j ≠ p := by
  by_cases h : i = p
  · exact ⟨g, .inr rfl, fun k => P.two.ne (h.trans k.symm)⟩
  · exact ⟨i, .inl rfl, h⟩

theorem Berth.lows (M : Berth r α c b b' l l' i g H W t) (h : j = i ∨ j = g) : (plc r α c t j).2 = rowOf w.1.col H j := by
  rcases h with rfl | rfl
  exacts [M.low.1, M.low.2]

theorem Berth.team (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e :=
  SevenLastMono.team_in D M.band.1.1 (by rw [M.home.1]; exact (offs_base D.b0').le)

/-- **What a waiting follower gives**: put back, the state is a service. -/
theorem Berth.serve (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (hq : W q) :
    (Team (up r α c H W t) w.1.col e ∧ Serve w.1.col (up r α c H W t) (aim r α c H l' W t) H ∧ Ord w.1.col (up r α c H W t) (aim r α c H l' W t) H) ∧
    (Leads (up r α c H W t) b l ∧ up r α c H W t l = plc r α c t l ∧ aim r α c H l' W t l = tgt r α c t l) := by
  have hW := fun q h => (M.old q h).1.1
  have nl : ¬ W l := lead_not hW (D.lead t) D
  exact ⟨⟨up_team D M.band.1.1 (by rw [M.home.1]; exact (offs_base D.b0').le), serve_high M.ord (by rw [up_one]; exact (D.inner t (hW q hq)).foll) (by rw [up_at hq])⟩,
    ⟨(D.lead t).1, by rw [up_one]; exact (D.lead t).2⟩, up_of nl, aim_of nl (lead_ne D)⟩

/-- `i` and `g` have two heights: there is no homecoming. -/
theorem Berth.no_home (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (P : Twain r α c b i g) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  exact rows_ne P.hue (H := H) (by linarith [hX.1 i (D.inner t P.two.foll.1), hX.1 g (D.inner t P.two.foll.2), M.low.1, M.low.2])

/-- **While `l` is on the way to the signal point of a follower that has left `H`, `l'` has no good view.** -/
theorem Berth.dark (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (P : Twain r α c b i g) (hq : W q) (dr : (plc r α c t q).2 < H)
    (ne : plc r α c t l ≠ point r α c b H q) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  have tm := M.team D
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [M.home.1])).1
    rw [M.home.1] at top
    have top : H = X := top
    subst top
    exact ne (held_between D tm (SevenSeenService.serve_of tm (D.lead' t) hI).1 fq oq (by linarith) dr).1
  · have hX : X = H := by
      by_contra hX
      have k : ∀ {j : Fin w.1.n}, (plc r α c t j).2 = rowOf w.1.col H j → (plc r α c t j).2 ≠ rowOf w.1.col X j := fun {j} k k' => hX (by linarith [rowOf_sub (w := w) H X j])
      exact P.two.ne (off_one D A tm (D.lead' t) hF P.two.foll.1 (k M.low.1) P.two.foll.2 (k M.low.2))
    have h := near_final D (D.lead' t) hF fq
    rw [hX] at h
    linarith [(abs_le.1 h).2]

/-- A level that `l` signals is within `1/3` of `H`, so it is `H`: some other follower is on its row under `H`. -/
theorem Berth.level (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (P : Twain r α c b i g) (hq : W q) (m2 : (plc r α c t l).2 < X) (m3 : X - 1 / 3 ≤ (plc r α c t l).2)
    (oth : ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → f ≠ p → (plc r α c t f).2 = X ∨ (plc r α c t f).2 = rowOf w.1.col X f) : X = H := by
  obtain ⟨⟨tm', S, -⟩, hl', ul, -⟩ := M.serve D hq
  have top := (in_disc tm' S hl' D.b0 (.inl rfl)).2.1
  rw [ul] at top
  obtain ⟨j, hj, jp⟩ := P.other p
  exact level_eq (.inr (M.lows hj)) (oth j (P.foll hj).1 (P.foll hj).2 jp) (by linarith [M.band.2.1]) (by linarith)

/-- **While a follower `q` is off `H` and off its row, every other follower that looks stays.** -/
theorem Berth.stays (M : Berth r α c b b' l l' i g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) (hq : W q) (dr : (plc r α c t q).2 < H)
    (hp : Fo r α c p) (pq : p ≠ q) (hl : r.Looks t p) : tgt r α c (t + 1) p = plc r α c t p := by
  have D := O.duo
  have tm := M.team D
  obtain ⟨-, hx, -⟩ := D.look hl
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  have noX : ∀ X, (∀ f, f ≠ p → Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) → False := fun X oth => by
    obtain ⟨j, hj, jp⟩ := P.other p
    have hX : X = H := by linarith [rowOf_sub (w := w) H X j, oth j jp (P.foll hj).1, M.lows hj]
    subst hX
    linarith [oth q pq.symm fq]
  suffices h : (tgt r α c (t + 1) p).2 = (plc r α c t p).2 from Prod.ext (by rw [aim_col D hp, hx]) h
  rcases SevenLevels.own_or (D.lead 0).1 D.b0 (D.lead' 0).1 D.ne.symm (plc r α c 0 p).1 with op | op
  · rcases foll_read O ht A hp op (M.no_home D P) hl with h | ⟨Ξ, k, -, -, -, ⟨-, m2, m3⟩, oth⟩ | ⟨X, oth, -⟩
    · exact h
    · exfalso
      have hX := M.level D P hq m2 m3 oth
      subst hX
      rcases oth q fq oq pq.symm with h | h <;> linarith
    · exact (noX X oth).elim
  · rcases foll_read O.symm ht (SevenLastHomeOutHalf.apart_symm A) hp op (M.no_home D P) hl with h | ⟨Ξ, k, -, -, -, ⟨m1, -⟩, -⟩ | ⟨X, oth, -⟩
    · exact h
    · rw [M.home.1, offs_base D.b0'] at m1
      exact absurd m1 (lt_irrefl _)
    · exact (noX X oth).elim

/-- **A follower `q` off `H` that looks while `l` is on the way to it**: its new target is more than `1/4` over its row and under `H` again.  It may be higher than its place: `q` can read a final phase. -/
theorem Berth.turns (M : Berth r α c b b' l l' i g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) (hq : W q) (dr : (plc r α c t q).2 < H)
    (ne : plc r α c t l ≠ point r α c b H q) (hl : r.Looks t q) : rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H := by
  have D := O.duo
  have tm := M.team D
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, a3⟩ := M.old q hq
  rcases foll_read O ht A fq oq (M.no_home D P) hl with h | ⟨Ξ, k, k1, k2, hs, ⟨-, m2, m3⟩, oth⟩ | ⟨X, oth, h1, h2⟩
  · rw [h]; exact ⟨a2, dr⟩
  · exfalso
    have hX := M.level D P hq m2 m3 oth
    subst hX
    obtain ⟨⟨tm', S, -⟩, hl', ul, al⟩ := M.serve D hq
    have way := strictly_in tm' S hl' (by rw [up_one]; exact (D.inner t fq).foll) (by rw [up_one, D.column t fq]; exact oq) (by rw [al, pt_eq D fq up_one]; exact (a3 dr).1)
      (by rw [ul, pt_eq D fq up_one]; exact ne)
    have m4 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 ⟨e q, (e q).isLt, Settle.inner_at D.n5 (D.cells 0) fq⟩ oq fq.foll k1 k2).2.2.2
    rw [ul, hs, m4] at way
    exact lt_irrefl _ way
  · obtain ⟨j, hj, jq⟩ := P.other q
    have hX : X = H := by linarith [rowOf_sub (w := w) H X j, oth j jq (P.foll hj).1, M.lows hj]
    subst hX
    have a1 := (abs_le.1 h1).2
    have b1 := (abs_le.1 h2).1
    have b2 := (abs_le.1 h2).2
    have lo := rowOf_le w.1.col X l
    unfold rowOf row at *
    have h4 : (rk (palette w.1.col) (w.1.col l) : ℝ) < rk (palette w.1.col) (w.1.col q) := by linarith
    have h6 : ((rk (palette w.1.col) (w.1.col l) + 1 : ℕ) : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := Nat.cast_le.2 (Nat.cast_lt.1 h4)
    push_cast at h6
    exact ⟨by linarith, by linarith⟩

/-- A follower on its row rests. -/
theorem Berth.rests (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hj : Fo r α c j) (hr : (plc r α c t j).2 = rowOf w.1.col H j) :
    tgt r α c t j = plc r α c t j := by
  have nj : ¬ W j := fun h => by linarith [(M.old j h).2.2.1.1]
  have h := row_rests M.ord (hueless D A (M.team D) fun _ => up_one) (q := j) (by rw [up_one]; exact (D.inner t hj).foll) (by rw [up_of nj]; exact hr)
  rwa [up_of nj, aim_of nj fun k => hj b' (D.lead' 0).1 (k ▸ (D.lead' 0).2)] at h

/-! ## 3. One look -/

/-- Nothing changes. -/
theorem Berth.same (M : Berth r α c b b' l l' i g H W t) (hx : plc r α c (t + 1) = plc r α c t) (ty : tgt r α c (t + 1) = tgt r α c t) : Berth r α c b b' l l' i g H W (t + 1) := by
  have ux : up r α c H W (t + 1) = up r α c H W t := funext fun j => by unfold up; rw [hx]
  have uy : aim r α c H l' W (t + 1) = aim r α c H l' W t := funext fun j => by unfold aim; rw [hx, ty]
  exact ⟨by rw [ux, uy]; exact M.ord, by rw [hx, ty]; exact M.old, by rw [hx]; exact M.low, by rw [hx, ty]; exact M.off, by rw [hx]; exact M.far, by rw [hx, ty]; exact M.home, by rw [hx, ty]; exact M.band⟩

/-- Only the target of `l'` changes: it is its end, or straight outside. -/
theorem Berth.other (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (hx : plc r α c (t + 1) = plc r α c t) (hoth : ∀ j, j ≠ l' → tgt r α c (t + 1) j = tgt r α c t j)
    (z : tgt r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = H)) : Berth r α c b b' l l' i g H W (t + 1) := by
  have nl' : ¬ W l' := lead_not (fun q h => (M.old q h).1.1) (D.lead' t) D
  have ux : up r α c H W (t + 1) = up r α c H W t := funext fun j => by unfold up; rw [hx]
  have uy : aim r α c H l' W (t + 1) = aim r α c H l' W t := funext fun j => by
    unfold aim
    by_cases hj : j = l'
    · rw [ite_eq_left hj, ite_eq_left hj, hx]
    · rw [ite_eq_right hj, ite_eq_right hj, hx, hoth j hj]
  have ll := lead_ne D
  refine ⟨by rw [ux, uy]; exact M.ord, fun q h => ?_, by rw [hx]; exact M.low, by rw [hx, hoth l ll]; exact M.off, by rw [hx]; exact M.far, by rw [hx]; exact ⟨M.home.1, z⟩, by rw [hx, hoth l ll]; exact M.band⟩
  rw [hx, hoth l ll, hoth q fun k => nl' (k ▸ h)]; exact M.old q h

/-- Two waiting followers that have left `H` are the same. -/
theorem Berth.one (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (hq : W q) (dr : (plc r α c t q).2 < H) (hj : W j) (dj : (plc r α c t j).2 < H) : j = q :=
  pt_inj D (M.team D) (M.old j hj).1.1 (M.old j hj).1.2 (M.old q hq).1.1 (M.old q hq).1.2 (((M.old j hj).2.2.2 dj).1.symm.trans ((M.old q hq).2.2.2 dr).1)

/-- **`l` is at the signal point of `q`, and `q` is off `H`**: the places are orderly, also if `q` is on its way up. -/
theorem Berth.placed (M : Berth r α c b b' l l' i g H W t) (D : Duo r α c e b b' l l') (hq : W q) (dr : (plc r α c t q).2 < H) (ex : plc r α c t l = point r α c b H q) :
    Service.InOrder w.1.col (plc r α c t) (Function.update (aim r α c H l' W t) q (plc r α c t q)) H := by
  obtain ⟨⟨tm', S, Od⟩, hl', ul, -⟩ := M.serve D hq
  obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, -⟩ := M.old q hq
  have h := release (v := (plc r α c t q).2) (z := (plc r α c t q).2) tm' S Od hl' (by rw [up_one]; exact (D.inner t fq).foll) (by rw [up_one, D.column t fq]; exact oq) (by rw [up_at hq])
    (by rw [ul, pt_eq D fq up_one]; exact ex) (by linarith) dr.le (by linarith) le_rfl
  have ux : Function.update (up r α c H W t) q ((up r α c H W t q).1, (plc r α c t q).2) = plc r α c t := funext fun j => by
    by_cases hj : j = q
    · subst hj; rw [Function.update_self, up_one]
    · rw [Function.update_of_ne hj]
      by_cases k : W j
      · rw [up_at k]
        exact Prod.ext rfl (le_antisymm (not_lt.1 fun d => hj (M.one D hq dr k d)) (M.old j k).2.2.1.2)
      · exact up_of k
  rw [ux, up_one] at h
  exact h

/-- **One look.**  The same followers wait, and `l'` stays at its end, or is sent outside. -/
theorem Berth.look (M : Berth r α c b b' l l' i g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) (hp : r.Looks t p)
    (hoth : ∀ j, j ≠ p → tgt r α c (t + 1) j = tgt r α c t j) : Berth r α c b b' l l' i g H W (t + 1) := by
  have D := O.duo
  have tm := M.team D
  obtain ⟨hy, hx, hT⟩ := D.look hp
  have hW := fun q h => (M.old q h).1.1
  have nl : ¬ W l := lead_not hW (D.lead t) D
  have nl' : ¬ W l' := lead_not hW (D.lead' t) D
  have ll := lead_ne D
  have hh := hueless D A tm (x := plc r α c t) fun _ => rfl
  have still : tgt r α c (t + 1) p = plc r α c t p → Berth r α c b b' l l' i g H W (t + 1) := fun z => M.same hx (funext fun j => by
    by_cases hj : j = p
    · rw [hj, z, hy]
    · exact hoth j hj)
  have rows' : ∀ q, Foll w.1.n (plc r α c t q).1 → Own b' (plc r α c t q).1 → (plc r α c t q).2 = rowOf w.1.col H q := fun q hq oq => by
    have fq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm hq)
    exact M.far q fq (by rw [← D.column t fq]; exact oq)
  -- who waits and looks has left `H`
  have wd : W p → (plc r α c t p).2 < H := fun h => by rw [← hy]; exact (M.old p h).2.1.2
  by_cases dr : ∃ q, W q ∧ (plc r α c t q).2 < H
  · obtain ⟨q, hq, dr⟩ := dr
    obtain ⟨⟨fq, oq⟩, -, ⟨a2, -⟩, a3⟩ := M.old q hq
    by_cases ex : plc r α c t l = point r α c b H q
    · -- `l` is at the signal point for `q`, and `q` goes up
      have C := M.placed D hq dr ex
      have pq : p ≠ q := fun k => by
        have h := (a3 dr).2 ex
        rw [← k, hy] at h
        exact lt_irrefl _ h
      have np : ¬ W p := fun h => pq (M.one D hq dr h (wd h))
      have hu : Function.update (aim r α c H l' W t) q (plc r α c t q) p = plc r α c t p := by
        rw [Function.update_of_ne pq]
        by_cases k : p = l'
        · rw [k]; exact aim_end nl'
        · rw [aim_of np k, hy]
      have Cn := SevenLastHeld.order_look tm C hT hu
      by_cases pl' : p = l'
      · subst pl'
        have z := stays_home tm Cn hh (D.lead' t) M.home.1 rows'
        rw [Function.update_self] at z
        exact M.other D hx hoth (.inl z)
      refine still ?_
      have S := (serve_gap Cn (D.inner t fq).foll a2).1
      by_cases pl : p = l
      · subst pl
        have z := (held_between D tm S fq oq (by linarith) dr).2
        rwa [Function.update_self] at z
      · have fp := foll_of D pl pl'
        obtain ⟨-, ⟨h, -⟩ | ⟨-, -, -, β, u, hu, o, hs, -⟩⟩ := S.foll p (D.inner t fp).foll
        · rwa [Function.update_self] at h
        · exfalso
          rw [D.column t fp] at o
          rcases D.third hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact pq (pt_inj D tm fp o fq oq ((hs.trans (pt_eq D fp rfl)).symm.trans ex))
          · exact end_not_pt D.symm fp o (M.home.1.symm.trans (hs.trans (pt_eq D.symm fp rfl)))
    -- `l` is on the way to `q`
    by_cases pl' : p = l'
    · subst pl'
      have dk := M.dark D A P hq dr ex
      have nh := M.no_home D P
      have hgi := D.inner t P.two.foll.2
      have hx' := M.home.1
      have gl : (plc r α c t g).2 + 3 / 4 < (plc r α c t p).2 := by rw [hx', M.low.2]; linarith [rowOf_le w.1.col H g]
      have o0 : offs b' (plc r α c t p).1 = 0 := by rw [hx']; exact offs_base D.b0'
      have k1 := high_out D.n5 (D.lead' t) D.b0' D.step_pos hT nh (O.no_wait ht) dk o0 hgi gl
      have k2 := (bad_level D.n5 (D.lead' t) D.b0' hT nh (O.no_wait ht) dk (by rw [o0]; norm_num) hgi gl).2
      exact M.other D hx hoth (.inr ⟨k1, by rw [k2, hx']⟩)
    have pl : p ≠ l := fun k => by subst k; exact ex (hy.symm.trans (a3 dr).1)
    have fp := foll_of D pl pl'
    by_cases pq : p = q
    · subst pq
      have z := M.turns O ht A P hq dr ex hp
      have ux : up r α c H W (t + 1) = up r α c H W t := funext fun j => by unfold up; rw [hx]
      have uy : aim r α c H l' W (t + 1) = aim r α c H l' W t := funext fun j => by
        by_cases k : W j
        · rw [aim_at k, aim_at k, hx]
        · unfold aim; rw [hx, hoth j fun h => k (h ▸ hq)]
      have e1 : tgt r α c (t + 1) l = tgt r α c t l := hoth l pl.symm
      refine ⟨by rw [ux, uy]; exact M.ord, fun j hj => ?_, by rw [hx]; exact M.low, by rw [hx, e1]; exact M.off, by rw [hx]; exact M.far, by rw [hx, hoth l' (Ne.symm pl')]; exact M.home, by rw [hx, e1]; exact M.band⟩
      by_cases jp : j = p
      · subst jp
        rw [hx, e1]
        exact ⟨⟨fq, oq⟩, z, (M.old j hq).2.2.1, fun d => ⟨(a3 d).1, fun k => absurd k ex⟩⟩
      · rw [hx, e1, hoth j jp]; exact M.old j hj
    · exact still (M.stays O ht A P hq dr fp pq hp)
  -- all who wait are still on `H`
  push Not at dr
  have ex : up r α c H W t = plc r α c t := funext fun j => by
    by_cases hj : W j
    · rw [up_at hj]; exact Prod.ext rfl (le_antisymm (dr j hj) (M.old j hj).2.2.1.2)
    · exact up_of hj
  have np : ¬ W p := fun h => absurd (wd h) (not_lt.2 (dr p h))
  have hu : aim r α c H l' W t p = plc r α c t p := by
    by_cases k : p = l'
    · subst k; exact aim_end nl'
    · rw [aim_of np k, hy]
  have Cx := M.ord
  rw [ex] at Cx
  have Cn := SevenLastHeld.order_look tm Cx hT hu
  by_cases pl' : p = l'
  · subst pl'
    have z := stays_home tm Cn hh (D.lead' t) M.home.1 rows'
    rw [Function.update_self] at z
    exact M.other D hx hoth (.inl z)
  have ux : up r α c H W (t + 1) = up r α c H W t := funext fun j => by unfold up; rw [hx]
  have uy : aim r α c H l' W (t + 1) = Function.update (aim r α c H l' W t) p (tgt r α c (t + 1) p) := funext fun j => by
    by_cases hj : j = p
    · subst hj; rw [Function.update_self, aim_of np pl']
    · rw [Function.update_of_ne hj]; unfold aim; rw [hx, hoth j hj]
  have ord' : Service.InOrder w.1.col (up r α c H W (t + 1)) (aim r α c H l' W (t + 1)) H := by rw [ux, ex, uy]; exact Cn
  have old' : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1) ∧ (rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H) ∧
      (rowOf w.1.col H q + 1 / 4 < (plc r α c (t + 1) q).2 ∧ (plc r α c (t + 1) q).2 ≤ H) ∧
      ((plc r α c (t + 1) q).2 < H → tgt r α c (t + 1) l = point r α c b H q ∧ (plc r α c (t + 1) l = point r α c b H q → (plc r α c (t + 1) q).2 < (tgt r α c (t + 1) q).2)) := fun q h => by
    obtain ⟨a1, a2, a3, -⟩ := M.old q h
    rw [hx, hoth q fun k => np (k ▸ h)]
    exact ⟨a1, a2, a3, fun k => absurd k (not_lt.2 (dr q h))⟩
  have hm : plc r α c (t + 1) l' = (b', H) ∧ (tgt r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = H)) := by
    rw [hx, hoth l' (Ne.symm pl')]; exact M.home
  by_cases pl : p = l
  · subst pl
    have k := lead_in tm Cn hh (D.lead t) D.b0 M.band.2.1
    rw [Function.update_self] at k
    refine ⟨ord', old', by rw [hx]; exact M.low, fun q hq j hj => ?_, by rw [hx]; exact M.far, hm, by rw [hx]; exact ⟨⟨M.band.1.1, k.1⟩, M.band.2.1, k.2⟩⟩
    obtain ⟨n1, -⟩ := M.off q hq j hj
    have S := (serve_high Cn (D.inner t (hW q hq)).foll ((M.old q hq).2.2.1.2.antisymm (dr q hq))).1
    obtain ⟨fj, oj⟩ := P.foll hj
    have k3 := not_sent tm S (D.lead t) (D.inner t fj).foll (by rw [D.column t fj]; exact oj) (M.lows hj) (by rw [pt_eq D fj rfl]; exact n1)
    rw [Function.update_self, pt_eq D fj rfl] at k3
    rw [hx]; exact ⟨n1, k3⟩
  · have e1 : tgt r α c (t + 1) l = tgt r α c t l := hoth l (Ne.symm pl)
    exact ⟨ord', old', by rw [hx]; exact M.low, by rw [hx, e1]; exact M.off, by rw [hx]; exact M.far, hm, by rw [hx, e1]; exact M.band⟩

/-! ## 4. One move, and the epochs -/

/-- A part of the way between a height above `A` and not above `C` and one strictly between them. -/
theorem band_mix {A C x z γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : A < x ∧ x ≤ C) (h2 : A < z ∧ z < C) : (A < x + γ * (z - x) ∧ x + γ * (z - x) ≤ C) ∧ (x < C → x + γ * (z - x) < C) := by
  have m := lt_min h1.1 h2.1
  have k := mix_ge g0 g1 (min_le_left x z) (min_le_right x z)
  exact ⟨⟨m.trans_le k, by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1.2), mul_nonneg g0 (sub_nonneg.2 h2.2.le)]⟩, fun h => (between g0 g1 ⟨h1.1, h⟩ h2).2⟩

/-- **One move.**  The same followers wait, or one fewer; or `l'` is outside; or somebody is stranded.  Who has left `H` and still waits stays off `H`, and `l` stays at its signal point if it is there. -/
theorem Berth.move (M : Berth r α c b b' l l' i g H W t) (O : Opn r α c e b b' l l' T) (A : Apart r α c l l') (P : Twain r α c b i g) {β : Fin w.1.n → ℝ} (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (hx : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (β j)) (hy : tgt r α c (t + 1) = tgt r α c t) :
    (∃ W' : Fin w.1.n → Prop, Berth r α c b b' l l' i g H W' (t + 1) ∧ ∀ q, W' q → W q ∧
      ((plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H ∧ (plc r α c t l = point r α c b H q → plc r α c (t + 1) l = point r α c b H q))) ∨
      Gone r α c b b' l l' g H (t + 1) ∨ ∃ q, Strand r α c b H l i g q (t + 1) := by
  have D := O.duo
  have tm := M.team D
  have hW := fun q h => (M.old q h).1.1
  have nl : ¬ W l := lead_not hW (D.lead t) D
  have nl' : ¬ W l' := lead_not hW (D.lead' t) D
  have ll := lead_ne D
  have hx1 : ∀ j, (plc r α c (t + 1) j).1 = (plc r α c t j).1 + β j * ((tgt r α c t j).1 - (plc r α c t j).1) := fun j => by rw [hx]; rfl
  have hx2 : ∀ j, (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β j * ((tgt r α c t j).2 - (plc r α c t j).2) := fun j => by rw [hx]; rfl
  have stay : ∀ {j}, tgt r α c t j = plc r α c t j → plc r α c (t + 1) j = plc r α c t j := fun {j} h =>
    Prod.ext (by rw [hx1, h]; ring) (by rw [hx2, h]; ring)
  have rj : ∀ {j}, j = i ∨ j = g → tgt r α c t j = plc r α c t j := fun h => M.rests D A (P.foll h).1 (M.lows h)
  have lj : ∀ {j}, j = i ∨ j = g → At r α c (rowOf w.1.col H j) (t + 1) j := fun {j} h => ⟨by rw [stay (rj h)]; exact M.lows h, by rw [hy, rj h]; exact M.lows h⟩
  have low' : (plc r α c (t + 1) i).2 = rowOf w.1.col H i ∧ (plc r α c (t + 1) g).2 = rowOf w.1.col H g := ⟨(lj (.inl rfl)).1, (lj (.inr rfl)).1⟩
  have band' : (offs b (plc r α c (t + 1) l).1 ≤ 0 ∧ offs b (tgt r α c (t + 1) l).1 ≤ 0) ∧ H - 1 / 3 ≤ (plc r α c (t + 1) l).2 ∧ H - 1 / 3 ≤ (tgt r α c (t + 1) l).2 := by
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := M.band
    obtain ⟨g0, g1⟩ := hβ l
    rw [hy]
    refine ⟨⟨?_, m2⟩, by rw [hx2]; exact mix_ge g0 g1 m3 m4, m4⟩
    have h := offs_mix D.b0 (plc r α c t l).1 (tgt r α c t l).1 (β l)
    rw [hx1, h]
    nlinarith
  by_cases h' : plc r α c (t + 1) l' = plc r α c t l'
  swap
  · -- `l'` has left its end, outwards
    right; left
    rcases M.home with ⟨e1, e2 | ⟨e2, e3⟩⟩
    · exact absurd (stay (by rw [e1, e2])) h'
    have pos : 0 < β l' := lt_of_le_of_ne (hβ l').1 fun k => h' (Prod.ext (by rw [hx1, ← k]; ring) (by rw [hx2, ← k]; ring))
    have h := offs_mix D.b0' (plc r α c t l').1 (tgt r α c t l').1 (β l')
    have o0 : offs b' (plc r α c t l').1 = 0 := by rw [e1]; exact offs_base D.b0'
    have y0 : (plc r α c t l').2 = H := by rw [e1]
    refine ⟨⟨?_, by rw [hy]; exact e2⟩, ⟨.inl band'.2, .inl ⟨?_, by rw [hy, e3]; linarith⟩⟩, lj (.inr rfl)⟩
    · rw [hx1, h, o0]
      nlinarith [mul_pos pos e2]
    · rw [hx2, e3, y0]; linarith
  -- `l'` is still at its end
  have col : ∀ {j}, Fo r α c j → (plc r α c (t + 1) j).1 = (plc r α c t j).1 := fun {j} h => (D.column (t + 1) h).trans (D.column t h).symm
  have ux : up r α c H W (t + 1) = fun j => partWay (up r α c H W t j) (aim r α c H l' W t j) (β j) := funext fun j => by
    by_cases hj : W j
    · rw [up_at hj, up_at hj, aim_at hj, col (hW j hj)]
      exact Prod.ext (by unfold partWay; simp) (by unfold partWay; simp)
    · rw [up_of hj, up_of hj]
      by_cases k : j = l'
      · subst k
        rw [aim_end hj, h']
        exact Prod.ext (by unfold partWay; simp) (by unfold partWay; simp)
      · rw [aim_of hj k, hx]
  have uy : aim r α c H l' W (t + 1) = aim r α c H l' W t := funext fun j => by
    by_cases hj : W j
    · rw [aim_at hj, aim_at hj, col (hW j hj)]
    · by_cases k : j = l'
      · subst k; rw [aim_end hj, aim_end hj, h']
      · rw [aim_of hj k, aim_of hj k, hy]
  have ord' : Service.InOrder w.1.col (up r α c H W (t + 1)) (aim r α c H l' W (t + 1)) H := by
    rw [ux, uy]
    exact (Service.inOrder_stop (up_team D M.band.1.1 (by rw [M.home.1]; exact (offs_base D.b0').le)) M.ord hβ).2
  have home' : plc r α c (t + 1) l' = (b', H) ∧ (tgt r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = H)) := by rw [h', hy]; exact M.home
  have tn : Team (up r α c H W (t + 1)) w.1.col e := up_team D band'.1.1 (by rw [home'.1]; exact (offs_base D.b0').le)
  have far' : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c (t + 1) q).2 = rowOf w.1.col H q := fun q hq oq => by
    rw [stay (M.rests D A hq (M.far q hq oq))]; exact M.far q hq oq
  have old' : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1) ∧ (rowOf w.1.col H q + 1 / 4 < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H) ∧
      (rowOf w.1.col H q + 1 / 4 < (plc r α c (t + 1) q).2 ∧ (plc r α c (t + 1) q).2 ≤ H) := fun q hq => by
    obtain ⟨a1, a2, a3, -⟩ := M.old q hq
    rw [hy, hx2]
    exact ⟨a1, a2, (band_mix (hβ q).1 (hβ q).2 a3 a2).1⟩
  have keep : ∀ q, W q → (plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H ∧ (plc r α c t l = point r α c b H q → plc r α c (t + 1) l = point r α c b H q) := fun q hq dr => by
    obtain ⟨-, a2, a3, a4⟩ := M.old q hq
    refine ⟨by rw [hx2]; exact (band_mix (hβ q).1 (hβ q).2 a3 a2).2 dr, fun k => ?_⟩
    rw [stay ((a4 dr).1.trans k.symm)]; exact k
  have C : ∀ {s i}, Fo r α c i → (up r α c H W s i).1 = (plc r α c 0 i).1 := fun h => up_one.trans (D.column _ h)
  have F : ∀ {s i}, Fo r α c i → Foll w.1.n (up r α c H W s i).1 := fun {s i} h => by rw [up_one]; exact (D.inner s h).foll
  have L : Leads (up r α c H W (t + 1)) b l := ⟨(D.lead t).1, by rw [up_one]; exact (D.lead (t + 1)).2⟩
  have ul : up r α c H W (t + 1) l = plc r α c (t + 1) l := up_of nl
  have al : aim r α c H l' W (t + 1) l = tgt r α c t l := by rw [aim_of nl ll, hy]
  have off' : ∀ q, W q → ∀ j, j = i ∨ j = g → plc r α c (t + 1) l ≠ point r α c b H j ∧ tgt r α c (t + 1) l ≠ point r α c b H j := fun q hq j hj => by
    obtain ⟨⟨t1, S, -⟩, hl, u1, a1⟩ := M.serve D hq
    obtain ⟨n1, n2⟩ := M.off q hq j hj
    obtain ⟨fj, oj⟩ := P.foll hj
    have h := not_met t1 S hl (F fj) (by rw [C fj]; exact oj) (by rw [u1, pt_eq D fj up_one]; exact n1) (by rw [a1, pt_eq D fj up_one]; exact n2) (hβ l).1 (hβ l).2
    rw [u1, a1, pt_eq D fj up_one] at h
    exact ⟨by rw [hx]; exact h, by rw [hy]; exact n2⟩
  by_cases str : ∃ q, W q ∧ (plc r α c (t + 1) q).2 < H ∧ tgt r α c t l ≠ point r α c b H q
  · -- a follower leaves `H` that `l` is not sent to
    obtain ⟨q, hq, dr, ne⟩ := str
    right; right
    obtain ⟨⟨fq, oq⟩, ⟨a1, a2⟩, a3, -⟩ := old' q hq
    obtain ⟨⟨t1, S1, -⟩, hl1, u1, w1⟩ := M.serve D hq
    obtain ⟨S, -⟩ := serve_high ord' (F fq) (by rw [up_at hq])
    have nq : plc r α c (t + 1) l ≠ point r α c b H q := by
      have n1 : up r α c H W t l ≠ signalFor w.1.col (up r α c H W t) b H q := fun k => by
        have h := held t1 S1 hl1 (F fq) (by rw [C fq]; exact oq) (by rw [up_at hq]) k
        rw [k, w1, pt_eq D fq up_one] at h
        exact ne h
      have h := not_met t1 S1 hl1 (F fq) (by rw [C fq]; exact oq) n1 (by rw [w1, pt_eq D fq up_one]; exact ne) (hβ l).1 (hβ l).2
      rw [u1, w1, pt_eq D fq up_one] at h
      rw [hx]; exact h
    have disc : ∀ z, (z = up r α c H W (t + 1) l ∨ z = aim r α c H l' W (t + 1) l) → z ≠ point r α c b H i → z ≠ point r α c b H g → z ≠ point r α c b H q →
        Disc w.1.n (palette w.1.col).card b H (Barred r α c i g q) z := by
      intro z hz ni ng nq'
      obtain ⟨d1, d2, d3⟩ := in_disc tn S L D.b0 hz
      have key : ∀ {u}, Fo r α c u → Own b (plc r α c 0 u).1 → z ≠ point r α c b H u → ∀ k, 1 ≤ k → k ≤ (palette w.1.col).card → z ≠ sig w.1.n (palette w.1.col).card b H (plc r α c 0 u).1 k :=
        fun {u} hu ou nu k k1 k2 he => nu ((sig_right tn S L (F hu) (by rw [C hu]; exact ou) k1 k2 hz (by rw [C hu]; exact he)).trans (pt_eq D hu ((C hu).trans (D.column (t + 1) hu).symm)))
      refine ⟨d1, d2, d3, ?_⟩
      rintro u (rfl | rfl | rfl)
      exacts [key P.two.foll.1 P.two.own.1 ni, key P.two.foll.2 P.two.own.2 ng, key fq oq nq']
    have qi : q ≠ i := fun k => by rw [k, low'.1] at a3; linarith
    have qg : q ≠ g := fun k => by rw [k, low'.2] at a3; linarith
    have oi := off' q hq i (.inl rfl)
    have og := off' q hq g (.inr rfl)
    exact ⟨q, ⟨⟨P.two.foll.1, P.two.foll.2, fq⟩, ⟨P.two.own.1, P.two.own.2, oq⟩, ⟨qi, qg⟩, P.two.ne⟩, lj (.inr rfl), .inr ⟨lj (.inl rfl), P.hue⟩, ⟨⟨by linarith, dr⟩, by linarith, a2⟩,
      .inr ⟨disc _ (.inl ul.symm) oi.1 og.1 nq, .inl (disc _ (.inr (by rw [al, hy])) oi.2 og.2 (by rw [hy]; exact ne))⟩⟩
  push Not at str
  left
  by_cases rel : ∃ q, W q ∧ (plc r α c (t + 1) q).2 < H ∧ plc r α c (t + 1) l = point r α c b H q ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c (t + 1) q).2
  · -- `l` is at the signal point for `q`, and `q` does not go up: it waits no more
    obtain ⟨q, hq, dr, ar, dn⟩ := rel
    obtain ⟨⟨fq, oq⟩, ⟨a1, a2⟩, a3, a4⟩ := old' q hq
    obtain ⟨S, Od⟩ := serve_high ord' (F fq) (by rw [up_at hq])
    have h := release tn S Od L (F fq) (by rw [C fq]; exact oq) (by rw [up_at hq]) (by rw [ul, pt_eq D fq ((C fq).trans (D.column (t + 1) fq).symm)]; exact ar) (by linarith) a4 (by linarith) dn
    have ql' : q ≠ l' := fun k => nl' (k ▸ hq)
    have vx : up r α c H (fun j => W j ∧ j ≠ q) (t + 1) = Function.update (up r α c H W (t + 1)) q ((up r α c H W (t + 1) q).1, (plc r α c (t + 1) q).2) := funext fun j => by
      by_cases hj : j = q
      · subst hj; rw [Function.update_self, up_of (fun k => k.2 rfl), up_one]
      · rw [Function.update_of_ne hj]
        by_cases k : W j
        · rw [up_at ⟨k, hj⟩, up_at k]
        · rw [up_of (fun h => k h.1), up_of k]
    have vy : aim r α c H l' (fun j => W j ∧ j ≠ q) (t + 1) = Function.update (aim r α c H l' W (t + 1)) q ((up r α c H W (t + 1) q).1, (tgt r α c (t + 1) q).2) := funext fun j => by
      by_cases hj : j = q
      · subst hj; rw [Function.update_self, aim_of (fun k => k.2 rfl) ql', up_one, ← aim_col D fq]
      · rw [Function.update_of_ne hj]
        by_cases k : W j
        · rw [aim_at ⟨k, hj⟩, aim_at k]
        · by_cases k' : j = l'
          · subst k'; rw [aim_end (fun h => k h.1), aim_end k]
          · rw [aim_of (fun h => k h.1) k', aim_of k k']
    refine ⟨fun j => W j ∧ j ≠ q, ⟨by rw [vx, vy]; exact h, fun j hj => ⟨(old' j hj.1).1, (old' j hj.1).2.1, (old' j hj.1).2.2, fun dj => ?_⟩, low', fun j hj => off' j hj.1, far', home', band'⟩, fun j hj => ⟨hj.1, keep j hj.1⟩⟩
    exact absurd (pt_inj D tm (old' j hj.1).1.1 (old' j hj.1).1.2 fq oq ((str j hj.1 dj).symm.trans (str q hq dr))) hj.2
  push Not at rel
  exact ⟨W, ⟨ord', fun q hq => ⟨(old' q hq).1, (old' q hq).2.1, (old' q hq).2.2, fun d => ⟨by rw [hy]; exact str q hq d, rel q hq d⟩⟩, low', off', far', home', band'⟩, fun q hq => ⟨hq, keep q hq⟩⟩

/-- **One event.** -/
theorem Berth.next (M : Berth r α c b b' l l' i g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Twain r α c b i g) :
    (∃ W' : Fin w.1.n → Prop, Berth r α c b b' l l' i g H W' (t + 1) ∧ ∀ q, W' q → W q ∧
      ((plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H ∧ (plc r α c t l = point r α c b H q → plc r α c (t + 1) l = point r α c b H q))) ∨
      Gone r α c b b' l l' g H (t + 1) ∨ ∃ q, Strand r α c b H l i g q (t + 1) := by
  rcases SevenLastCaseOne.event O.duo t with ⟨p, hp, -, hx, hoth⟩ | ⟨β, hβ, hx, hy⟩
  · exact .inl ⟨W, M.look O ht A P hp hoth, fun q hq => ⟨hq, fun h => by rw [hx]; exact ⟨h, id⟩⟩⟩
  · exact M.move O A P hβ hx hy

/-- **`Berth` is over in time**: `4 + goneEpochs` epochs. -/
theorem berth_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Twain r α c b i g) (M : Berth r α c b b' l l' i g H W s)
    (hE : r.EpochsBetween (4 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨v₄, E, hE⟩ := epochs_add 4 hE
  obtain ⟨v₁, E₁, E⟩ := epochs_add 1 (b := 3) E
  obtain ⟨v₂, E₂, E⟩ := epochs_add 1 (b := 2) E
  obtain ⟨v₃, E₃, E₄⟩ := epochs_add 1 (b := 1) E
  obtain ⟨u₁, E₁, k₁⟩ := E₁
  obtain ⟨u₂, E₂, k₂⟩ := E₂
  obtain ⟨u₃, E₃, k₃⟩ := E₃
  obtain ⟨u₄, E₄, k₄⟩ := E₄
  have k₁ : u₁ ≤ v₁ := k₁
  have k₂ : u₂ ≤ v₂ := k₂
  have k₃ : u₃ ≤ v₃ := k₃
  have k₄ : u₄ ≤ v₄ := k₄
  have s1 := E₁.1.trans k₁
  have s2 := E₂.1.trans k₂
  have s3 := E₃.1.trans k₃
  have s4 := E₄.1.trans k₄
  have vT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ v₄ → ∃ W' : Fin w.1.n → Prop, Berth r α c b b' l l' i g H W' τ ∧ (∀ q, W' q → ∀ a, s ≤ a → a < τ → r.Looks a q → (plc r α c τ q).2 < H) ∧
      (∀ a, v₁ ≤ a → a < τ → r.Looks a l → ∀ q, W' q → (plc r α c τ q).2 < H ∧ plc r α c τ l = point r α c b H q) ∧ ∀ q, W' q → ∀ a, v₂ ≤ a → a < τ → ¬ r.Looks a q := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨W, M, fun _ _ a h1 h2 => absurd h2 (not_lt.2 h1), fun a h1 h2 => absurd h2 (not_lt.2 (s1.trans h1)), fun _ _ a h1 h2 => absurd h2 (not_lt.2 (s1.trans (s2.trans h1)))⟩
    | succ τ h1 ih =>
      intro hv
      obtain ⟨V, K, d1, d2, d3⟩ := ih (by omega)
      rcases K.next O (by omega) A P with ⟨V', K', h⟩ | G | ⟨q, S⟩
      · refine ⟨V', K', fun q hq a a1 a2 ha => ((h q hq).2 ?_).1, fun a a1 a2 ha q hq => ?_, fun q hq a a1 a2 ha => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
          · exact d1 q (h q hq).1 a a1 a2 ha
          · rw [← (D.look ha).1]; exact (K.old q (h q hq).1).2.1.2
        · have k : (plc r α c τ q).2 < H ∧ plc r α c τ l = point r α c b H q := by
            rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
            · exact d2 a a1 a2 ha q (h q hq).1
            · obtain ⟨v, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₁ q
              have dq := d1 q (h q hq).1 v x1 (by omega) x3
              exact ⟨dq, (D.look ha).1.symm.trans ((K.old q (h q hq).1).2.2.2 dq).1⟩
          obtain ⟨h1, h2⟩ := (h q hq).2 k.1
          exact ⟨h1, h2 k.2⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
          · exact d3 q (h q hq).1 a a1 a2 ha
          · obtain ⟨v, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₂ l
            obtain ⟨dq, k⟩ := d2 v x1 (by omega) x3 q (h q hq).1
            have h := ((K.old q (h q hq).1).2.2.2 dq).2 k
            rw [(D.look ha).1] at h
            exact lt_irrefl _ h
      · exact (gone_ends O hB hN hJ P.two.foll.2 G (epochs_earlier hv hE)).elim
      · exact (strand_ends O hB hN hJ A S (epochs_earlier hv hE)).elim
  obtain ⟨v, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E₄ l'
  obtain ⟨V, K, -, -, d3⟩ := all v (by omega) (y2.le.trans k₄)
  have no : ∀ q, ¬ V q := fun q hq => by
    obtain ⟨u, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₃ q
    exact d3 q hq u x1 (by omega) x3
  have ex : up r α c H V v = plc r α c v := funext fun j => up_of (no j)
  have ey : aim r α c H l' V v = tgt r α c v := funext fun j => by
    by_cases h : j = l'
    · subst h; rw [aim_end (no _), (D.look y3).1]
    · exact aim_of (no j) h
  have h := K.ord
  rw [ex, ey] at h
  exact O.opn v (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay v).framed, fun _ _ hp => (K.team D).lead_near hp, H, h⟩))

/-! ## 5. The condition on one state -/

/-- **Hitched**: both leaders rest at their ends at the height `H`; `i`, `g` are followers of the half of `l` with different colours that rest on their rows; the places fit the service on `H`; the followers of the half of `l'` are on their rows; and every old target
is that of a follower of the half of `l` that is still on `H`, and is under `H` and more than `1/4` over its own row.  Any number of followers may have such a target, at any distance from the base, and nobody has to rest on `H`. -/
structure Hitched (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i g : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  mates : Twain r α c b i g
  rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g
  ends : (plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) ∧ plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)
  fits : Serve w.1.col (plc r α c t) (plc r α c t) H ∧ Ord w.1.col (plc r α c t) (plc r α c t) H
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c t q).2 = rowOf w.1.col H q
  old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H

theorem Hitched.berth (S : Hitched r α c b b' l l' i g H t) (D : Duo r α c e b b' l l') : Berth r α c b b' l l' i g H (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) t := by
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := S.ends
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [e1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  have ex : up r α c H (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) t = plc r α c t := funext fun j => by
    by_cases h : Fo r α c j ∧ tgt r α c t j ≠ plc r α c t j
    · rw [up_at h]; exact Prod.ext rfl (S.old j h.1 h.2).2.1.symm
    · exact up_of h
  have ey : aim r α c H l' (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) t = plc r α c t := funext fun j => by
    by_cases h : Fo r α c j ∧ tgt r α c t j ≠ plc r α c t j
    · rw [aim_at h]; exact Prod.ext rfl (S.old j h.1 h.2).2.1.symm
    · by_cases k : j = l'
      · subst k; exact aim_end h
      · rw [aim_of h k]
        by_cases k' : j = l
        · rw [k', e1, e2]
        · by_contra no
          exact h ⟨foll_of D k' k, no⟩
  refine ⟨by rw [ex, ey]; exact ⟨.inl S.fits, SevenSeenService.serve_notLow tm S.fits.1⟩, fun q hq => ?_, ⟨S.rest.1.1, S.rest.2.1⟩, fun _ _ j hj => ?_, S.far, ⟨e3, .inl e4⟩, ?_⟩
  · obtain ⟨o, x, y1, y2⟩ := S.old q hq.1 hq.2
    exact ⟨⟨hq.1, o⟩, ⟨y1, y2⟩, ⟨by linarith, x.le⟩, fun h => absurd x h.ne⟩
  · have ng := end_not_pt (H := H) D (S.mates.foll hj).1 (S.mates.foll hj).2
    rw [e1, e2]; exact ⟨ng, ng⟩
  · rw [e1, e2]
    exact ⟨⟨(offs_base D.b0).le, (offs_base D.b0).le⟩, by simp, by simp⟩

/-- **A `Hitched` state is over in time**: `4 + goneEpochs` epochs, the leaders `Apart`. -/
theorem hitched_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Hitched r α c b b' l l' i g H s) (hE : r.EpochsBetween (4 + goneEpochs J N) s T) : False :=
  berth_ends O hB hN hJ A S.mates (S.berth O.duo) hE

/-- **A state is not `Tied`, for either order of the leaders, if nobody of the half of `l` rests on `H`**: so `Hitched` takes out states that 8045 leaves. -/
theorem Hitched.not_tied (S : Hitched r α c b b' l l' i g H t) (no : ∀ f, Fo r α c f → Own b (plc r α c 0 f).1 → ¬ At r α c H t f) (f k : Fin w.1.n) (y : ℝ) :
    ¬ Tied r α c b b' l l' f k y t ∧ ¬ Tied r α c b' b l' l f k y t := by
  obtain ⟨⟨e1, -⟩, e3, -⟩ := S.ends
  refine ⟨fun K => ?_, fun K => ?_⟩
  · have hy : H = y := congrArg Prod.snd (e1.symm.trans K.ends.1.1)
    subst hy
    exact no f K.pair.foll.1 K.pair.own.1 K.pair.rest.1
  · have hy : H = y := congrArg Prod.snd (e3.symm.trans K.ends.1.1)
    subst hy
    have h1 := S.far f K.pair.foll.1 K.pair.own.1
    rw [K.pair.rest.1.1] at h1
    linarith [rowOf_le w.1.col H f]

/-- **`l'` reads a service from its end, and `l` rests at its end**: `Hitched`, if two followers of the half of `l` rest on their rows with different colours, those of the half of `l'` are on their rows, and the old targets are as `Hitched` says. -/
theorem serves_hitched (D : Duo r α c e b b' l l') (R : Serves r α c b' l' H t) (z : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Twain r α c b i g)
    (rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g) (far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c t q).2 = rowOf w.1.col H q)
    (old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) :
    Hitched r α c b b' l l' i g H t := by
  obtain ⟨⟨hl, hS⟩, e3, nf⟩ := R
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [z.1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  refine ⟨P, rest, ⟨z, e3, (D.look hl).1.trans e3⟩, ?_, far, old⟩
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [e3])).1
    rw [e3] at top
    have top : H = X := top
    subst top
    exact SevenSeenService.serve_of tm (D.lead' t) hI
  · exact absurd ⟨a, ha, X, hF⟩ nf

/-! ## 6. The residual -/

/-- **`Cord` without `Hitched` states**: the new part `free` is a condition on the state at `t` alone. -/
structure Splice (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  cord : Cord r α c b b' l l' H t T
  free : Apart r α c l l' → ∀ y i g, ¬ Hitched r α c b b' l l' i g y t ∧ ¬ Hitched r α c b' b l' l i g y t

/-- **From `Cord`**: over in time, or `Splice` at the same time. -/
theorem cord_splice (h : Cord r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (4 + goneEpochs J N) t T) : Splice r α c b b' l l' H t T :=
  ⟨⟨pulp_later h.pulp σT, h.free⟩, fun A _ _ _ => ⟨fun S => hitched_ends O hB hN hJ A S hE, fun S => hitched_ends O.symm hB.symm hN hJ (SevenLastHomeOutHalf.apart_symm A) S hE⟩⟩

/-- **What a `Splice` with two followers on their rows is**, the leaders `Apart`, `l'` with a service from its end, `l` at rest at its end, pair or no pair: some follower of the half of `l'` is off its row, or some old target is not one of a
follower of the half of `l` that waits on `H`, with the target under `H` and more than `1/4` over its row. -/
theorem Splice.why (h : Splice r α c b b' l l' H t T) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (R : Serves r α c b' l' H t) (z : plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) (P : Twain r α c b i g)
    (rest : At r α c (rowOf w.1.col H i) t i ∧ At r α c (rowOf w.1.col H g) t g) :
    (∃ q, Fo r α c q ∧ Own b' (plc r α c 0 q).1 ∧ (plc r α c t q).2 ≠ rowOf w.1.col H q) ∨
    ∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ¬ (Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) := by
  by_contra no
  rw [not_or] at no
  refine (h.free A H i g).1 (serves_hitched D R z P rest (fun q hq oq => ?_) fun q hq hne => ?_)
  · by_contra k; exact no.1 ⟨q, hq, oq, k⟩
  · by_contra k; exact no.2 ⟨q, hq, hne, k⟩

/-- **The same beside a pair `f`, `g`, `l` not inside**, if a second follower `i` of the half of `l` rests on its row with another colour than `g`: a follower of the half of `l'` is off its row, or some old target is not of the kind in `Hitched` (a follower of the half of `l` on `H`, the target under `H` and more than `1/4` over its row).  An old target at most `1/4` over the row is not excluded, also for a follower farther from the base than `f`. -/
theorem Splice.why_pair (h : Splice r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (hi : Fo r α c i) (oi : Own b (plc r α c 0 i).1) (ri : At r α c (rowOf w.1.col H i) t i) (hue : w.1.col i ≠ w.1.col g) :
    (∃ q, Fo r α c q ∧ Own b' (plc r α c 0 q).1 ∧ (plc r α c t q).2 ≠ rowOf w.1.col H q) ∨
    ∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ¬ (Own b (plc r α c 0 q).1 ∧ (plc r α c t q).2 = H ∧ rowOf w.1.col H q + 1 / 4 < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) := by
  obtain ⟨z, R, -⟩ := h.cord.pulp.pith.core.pending O ht P h0 z0
  exact h.why O.duo A R z ⟨⟨⟨hi, P.foll.2⟩, ⟨oi, P.own.2⟩, fun k => hue (by rw [k])⟩, hue⟩ ⟨ri, P.rest.2⟩

/-- `CordLeft` with `Splice` in place of `Cord`. -/
def SpliceLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Splice r α c b b' l l' H τ T)

theorem SpliceLeft.left (h : SpliceLeft r α c b b' l l' H s T) : CordLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Splice.cord⟩

theorem spliceLeft_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : CordLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (4 + goneEpochs J N) σ T) : SpliceLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (cord_splice h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutCord` with `Splice` in place of `Cord`.** -/
structure OutSplice (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ SpliceLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutSplice` is contained in `OutCord`.** -/
theorem OutSplice.outCord (h : OutSplice r α c b b' l l' X t T) : OutCord r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outSplice_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutCord r α c b b' l l' X t σ) (hE : r.EpochsBetween (4 + goneEpochs J N) σ T) : OutSplice r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, spliceLeft_of O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutSplice`, or `InLess` as it is. -/
def HomeSplice (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutSplice r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeSplice` is contained in `HomeCord`.** -/
theorem HomeSplice.homeCord (h : HomeSplice r α c b b' l l' t T) : HomeCord r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutSplice.outCord id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeSplice` for one of the leaders.  Up to `T₃` as in `over_or_homeCord`, then `4 + goneEpochs` epochs. -/
theorem over_or_homeSplice {T₁ T₂ T₃ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T₃) (hE₄ : r.EpochsBetween (4 + goneEpochs J N) T₃ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeSplice r α c b b' l l' t T ∨ HomeSplice r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCord D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ hE₃ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₄), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outSplice_of O hB hN hJ h hE₄) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outSplice_of O.symm hB.symm hN hJ h hE₄) id⟩)

end SevenLastHomeOutPithCord

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
