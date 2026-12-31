module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutPith

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `Pulp`, what follows when `l` is sent to a follower with an old target

Hub task 8045, after 8029 (`SevenLastHomeOutPith.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, on item (1) of the task**: what follows a `Meets`, with leaders that are `Apart`, is settled if the followers of the half of `l'` are on their rows and every old target is of the kind of item (1).
**No item of the task is closed in full.**  The new residual `Cord` is contained in `Pulp`; its new condition is on one state.

The words of `SevenLastHomeOutPith.lean` are used: *homecoming* (`HomeX`), *good view* (`Snd`: a service or a final phase), *over in time*, the *row* of a follower under the height `y` (`rowOf`), a *pair* of a half (`Pair`: `f` rests on `H`, `g` on its row under `H`), *loose*, *stranded*, `Meets`.
`Apart`: the leaders have one colour, and no follower has it.  The *signal point* for a follower is the place of the leader that calls it down (`pt`).

A state is **tied** (`Tied`) if both leaders rest at their ends `(b, H)`, `(b', H)`; the half of `l` has a pair `f`, `g`; the places fit the service on `H`; the followers of the half of `l'` are on their rows; and every old target of a follower is that of one in the half of `l`, nearer to the base than `f`, that is still on `H`, and is strictly between its own row and `H`.
Any number of followers may have such a target.  All of this is said about one state.

## Results

1. **`tied_ends`**: `n ≥ 5` even, leaders `Apart`.  From a `Tied` state: over in time, `3 + goneEpochs` epochs.
2. **`core_tied`**: beside a pair, `l` not inside, a `Core` is tied if the followers of the half of `l'` are on their rows and the old targets are as above.  The rest of `Tied` is proved, not assumed.
3. **`pulp_cord`**: from any `Pulp`, over in time, or a **`Cord`** at the same time: `Pulp`, and the state is not tied, for either order of the leaders.  **`Cord.why`** says what is left beside a pair.  `over_or_homeCord` puts it into case B with both leaders home.

## Why

* **The number that falls** is the number of followers that wait (`W`): those with an old target for which `l` has not yet been at the signal point since they left `H`.  Put them back on `H`, and let `l'` stay where it is: this state is orderly at every time (`Moor.ord`), and the followers that do not wait and the leader `l` act as in it.
* **A follower `q` that waits leaves `H`.**  If `l` is not on the way to its signal point and not there, `q` is stranded, and `strand_ends` ends the run.  If `l` is there, `q` obeys, and waits no more (`release`).  If `l` is on the way to it, `q` waits until `l` arrives.
* **While `l` is on this way** no leader has a good view, and every follower that looks stays (`Moor.dark`, `Moor.stays`).  If `l'` looks now, it is sent straight outwards.  Once it has left its end, both leaders are without a good view for ever, there is no homecoming beside `g` at rest, and the run is over in time (`Gone`, `gone_ends`).
* **While nobody is under way**, `l'` stays when it looks, since its followers are on their rows (`end_stays`).
* **Three epochs are enough**: in the first one each waiting follower looks, so it has left `H` before; in the second one `l` looks, so it is not on a way, and nobody waits; in the third one `l'` looks, and the state is clean.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where "`ht`" is written.  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds
for `N`, `J`).  *Apart* is `A : Apart r α c l l'`.  *Two* is `P : Two` (`f ≠ g`, followers of the half of `b`).  *Team* is `Team` for the places in question.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.
In section 1, `X`, `Y` are the places and targets of any state; *Order* is `C : InOrder col X Y H`, *Serve* and *Ord* are its two parts in a service, *Hueless* is `A` (no follower has the colour of a leader).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeCord`** | Duo, Eight, Low, `hF : IsFrame`, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), `hE₁` up to `T₁`, `hE₂` from `T₁` to `T₂`, `hE₃` from `T₂` to `T` | PROVED: over in time, or `HomeCord` for one of the two leaders; the epochs of `over_or_homePulp`, then `3 + goneEpochs` |
| `HomeCord.homePulp`; `OutCord.outPulp`; `CordLeft.left`; **`Cord.pulp`** (a field) | `h`, the smaller residual | PROVED: the residual of 8029, at the same times |
| `outCord_of`; `cordLeft_of` | Open, Low, `h : OutPulp` up to `σ`; `h : PulpLeft` up to `σ`; `hE` from `σ` on | PROVED: `OutCord`; `CordLeft`; `3 + goneEpochs` |
| **`pulp_cord`** | `h : Pulp` from `t` up to `σ`, `σT : σ ≤ T`, Open, Low, `hE` from `t` to `T` | PROVED: `Cord` at the same time; `3 + goneEpochs` |
| `pulp_later` | `h : Pulp` up to `σ`, `σT` | PROVED: `Pulp` up to `T` |
| **`Cord.why`** | `h : Cord`, Open, `ht`, Apart, `P : Pair`, `h0`, `z0` (`l` is not inside, place and target) | PROVED: a follower of the half of `l'` is off its row, or an old target is not as in `Tied`, one state |
| **`core_tied`** | `h : Core`, Open, `ht`, `P : Pair`, `h0`, `z0`, `far` (the followers of the half of `l'` are on their rows), `old` (the old targets are as in `Tied`) | PROVED: `Tied`, one state |
| **`tied_ends`** | Open, Low, Apart, `S : Tied` at `s`, `hE` | PROVED: contradiction; `3 + goneEpochs` |
| `Tied.moor`; `pair_two` | `S : Tied`, Duo; `P : Pair` | PROVED: `Moor`, where those with an old target wait; `f ≠ g`, one state |
| **`moor_ends`** | Open, Low, Apart, Two, `M : Moor` at `s`, `hE` | PROVED: contradiction; `3 + goneEpochs` |
| **`Moor.next`** | `M : Moor` at `t`, Open, `ht`, Apart, Two | PROVED: at `t + 1` `Moor` with the same waiting followers or fewer, and who has left `H` stays below it; or `Gone`; or somebody is stranded; one event |
| `Moor.look` | `M`, Open, `ht`, Apart, Two, `hi` (`i` looks), `hoth` (the other targets stay) | PROVED: `Moor` with the same waiting followers, one look |
| `Moor.move` | `M`, Open, Apart, Two, `hβ`, `hx`, `hy` (everybody goes a part of its way) | PROVED: as `Moor.next`, one move |
| `Moor.serve` | `M`, Duo, Two, `hq` (`q` waits) | PROVED: the state put back is a service, and `f` rests on `H`, one state |
| **`Moor.dark`**; `Moor.no_home` | `M`, Duo, Two, `hq`, and for the first `dr` (`q` has left `H`) | PROVED: `l'` has no good view; no homecoming, one state |
| **`Moor.stays`** | `M`, Open, `ht`, Two, `gt` (`g` rests), `hq`, `dr`, `hi` (`i` is a follower), `hl` (it looks) | PROVED: it stays, one event |
| `Moor.g_rests`; `Moor.team` | `M`, Duo, and for the first Apart, `hj` (`j` is a follower), `hr` (on its row) | PROVED: `j` rests; `Team`, one state |
| **`gone_ends`** | Open, Low, `hg` (`g` is a follower), `G : Gone` at `s`, `hE` | PROVED: contradiction; `goneEpochs` |
| `Gone.next`; `Gone.no_home`; `Gone.dark` | `G : Gone`, Open, `ht`, `hg`; the same; `G`, Duo | PROVED: `Gone` at `t + 1`; no homecoming; no good view |
| `High.next` | `K : High`, Open, `ht`, `hH`, `hS` (no homecoming, no good view), `hg`, `gl` (a follower `g` is `3/2` or more under `H`) | PROVED: `High` at `t + 1`, one event |
| `release` | Team, Serve, Ord, `hl` (`l` leads), `hq`, `oq` (`q` is a follower of its half), `r` (on `H`), `ex` (`l` is at its signal point), `v1`, `v2`, `z1`, `z2` (new place and target between its row and `H`, the target not higher) | PROVED: `q` may be put there, and the state is still orderly, one state |
| `end_stays` | Team, Order, Hueless, `hp` (`p` leads), `ex` (it is at its end), `rows` (its followers are on their rows) | PROVED: its target is its end, one state |
| `lead_in` | Team, Order, Hueless, `hp`, `b0 : β ≠ 0`, `hi` (not `1/3` under `H`) | PROVED: its target is not outside and not `1/3` under `H`, one state |
| `row_rests`; `serve_high` | Order, `hq` (`q` is a follower), `r` (it is on its row; on `H`), and Hueless for the first | PROVED: it rests; the state is a service, one state |
| `far_rests` | Team, Serve, Ord, `hb : Base`, `hf`, `of`, `hq`, `oq` (`f`, `q` are of one half), `lt` (`q` is nearer), `r` (`q` is on `H`) | PROVED: `f` rests, one state |
| `not_far` | Ord, `hl`, `hf`, `of`, `hq`, `oq`, `lt`, `r`, `hz` (`z` is the place or target of `l`) | PROVED: `z` is not the signal point for `f`, one state |
| `sig_right`; `in_disc` | Team, Serve, `hl`, `hz`, and `hu`, `ou`, `k1`, `k2`, `he` (`z` is a signal point in the column of `u`); `b0` | PROVED: `z` is the signal point for `u`; `z` is in the disc of radius `1/3` under the end, one state |
| `held`; `on_way`; `not_sent`; `not_met` | Team, Serve, `hl`, a follower of the half (`hq`, `oq` or `hg`, `og`), and `r`, `ex`; `ey`, `ne`; `r`, `ne`; `n1`, `n2`, `g0`, `g1` | PROVED: `l` rests at the signal point for one on `H`; on the way it is strictly in the disc; it is not newly sent to one on its row; it does not pass a signal point that is not its place or target, one state |
| `pt_inj`; `pt_eq` | Duo, `hp`, `op`, `hq`, `oq`, `h`, Team; Duo, `hq`, `h` (same column) | PROVED: different followers of a half have different signal points; they do not depend on the time |
| `mix_ge`; `aim_col`; `up_one`; `up_team`; `foll_of`; `hueless`; `lead_not`; `up_of`; `up_at`; `aim_of`; `aim_at`; `aim_end`; `lead_ne` | as written | PROVED: arithmetic, and reading off the definitions |
| `Hueless`, `High`, `Gone`, `up`, `aim`, `pt`, `Moor`, `Two`, `Tied`, `Cord`, `CordLeft`, `OutCord`, `HomeCord` | | DEFINED |

There is no computation behind this file: no program was run for it.

**Not covered here.**

* **`Cord`**, its cases.  Neither a run with it is given, nor a proof that there is none:
  * **(i), an old target strictly between the own row and `H` (item (1) of the task)**: what follows after a `Meets` if **a follower of the half of `l'` is off its row** (then `l'` may be away from its end, look while `l` is on its way, and come back; that this comes again and again is **not excluded**, and there is no number that falls);
    or if beside it there is an old target that is not as in `Tied`: of a follower of the half of `l'`, of one not nearer to the base than `f`, or of one of the other kinds below; and all of this if the leaders are not `Apart`;
  * **(i), a target under the own row (item (2))**, before the follower has landed, and after it as in 8029; a target exactly on the own row; a target above `H` as in 8029.  Untouched here;
  * **(i), if the half of `l` has no pair (item (3))**: a companion `i` or `g` is missing.  Untouched here;
  * **(i) with `l` inside, with its place or its target, and `l` that `Enters`**; (ii) `l'` rests at its end and has a final view itself, or a follower reads a final phase, beside a follower that is not `Near` `H`; (iv) `l` on its base column that `Enters`, the leaders `Apart`: left as in 8029.
* **The condition `Pulp.met` is on a later state**, and is still a part of `Cord`.  Only `Cord.free` is new, and it is on the state at `t`.
* **Strictness**: `Cord` is contained in `Pulp`, and what is taken out is over in time; that a `Pulp` with a tied state occurs in a run is not proved.
* **`Lift`** with the leaders exchanged; **`Rising`**; **a false start** (`SomeFalse`, `Falsely`); **`OldFoll`**, an old target of a follower: taken over from 8029 as they are.  Later files on some of them are not joined here.
* Whether `OutCord` occurs at a first last step.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `HomeCord` is stated for one only.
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

namespace SevenLastHomeOutPithMeets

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
open SevenLastHomeOutHalf (steepMoves near_final rest_next)
open SevenLastHomeOutBlot (ripeEpochs)
open SevenLastHomeOutRipe
open SevenLastHomeOutRind
open SevenLastHomeOutCrust
open SevenLastHomeOutCore
open SevenLastHomeOutPith

/-! ## 1. An orderly state in which some follower is on `H` -/

section state

variable {n m : ℕ} {X Y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β H v z : ℝ} {f g i l p q u : Fin n} {k : ℕ}

/-- No follower has the colour of a leader. -/
def Hueless (col : Fin n → Fin m) (X : Fin n → ℝ × ℝ) : Prop := ∀ f, Foll n (X f).1 → ∀ β p, Leads X β p → col f ≠ col p

/-- **In an orderly state a follower on its row rests**, if no follower has the colour of a leader. -/
theorem row_rests (C : Service.InOrder col X Y H) (A : Hueless col X) (hq : Foll n (X q).1) (r : (X q).2 = rowOf col H q) : Y q = X q := by
  rcases C.1 with ⟨S, -⟩ | F
  · obtain ⟨c, ⟨h, -⟩ | ⟨h1, h2, -⟩⟩ := S.foll q hq
    · exact h
    · exact Prod.ext c (le_antisymm h2 (by rw [r]; exact h1))
  · refine Prod.ext (F.foll q hq).1 ?_
    by_contra ne
    obtain ⟨β, p, hp, hc, -⟩ := F.out q hq (by unfold gap; rw [← r]; exact sub_ne_zero.2 ne)
    exact A q hq β p hp hc.2.1

/-- With a follower on `H`, an orderly state for `H` is a service. -/
theorem serve_high (C : Service.InOrder col X Y H) (hq : Foll n (X q).1) (r : (X q).2 = H) : Serve col X Y H ∧ Ord col X Y H := by
  rcases C.1 with h | F
  · exact h
  · have h := (abs_le.1 (F.foll q hq).2.1).2
    unfold gap at h
    linarith [rowOf_le col H q]

/-- The new target of a leader that is not `1/3` under `H` is not outside, and not `1/3` under `H`. -/
theorem lead_in (h : Team X col e) (C : Service.InOrder col X Y H) (A : Hueless col X) (hp : Leads X β p) (b0 : β ≠ 0) (hi : H - 1 / 3 ≤ (X p).2) :
    offs β (Y p).1 ≤ 0 ∧ H - 1 / 3 ≤ (Y p).2 := by
  have ray : ∀ {f s}, Foll n (X f).1 → Own β (X f).1 → 0 ≤ s → s ≤ 1 → Y p = onWay β H (signalFor col X β H f) s → offs β (Y p).1 ≤ 0 ∧ H - 1 / 3 ≤ (Y p).2 := by
    intro f s hf of s0 s1 ey
    obtain ⟨-, n2, -, n4, -⟩ := h.way_facts (col := col) (Ξ := H) hp.1 hf of s0 s1
    rw [← ey] at n2 n4
    exact ⟨not_lt.1 fun k => n2 (SevenSeen.out_offs.2 (.inr ⟨b0, k⟩)), n4.le⟩
  rcases C.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, s, s', -, -, s0, s1, -, ey, -⟩ := S.lead β p hp
    exact ray hf of s0 s1 ey
  · rcases F.lead β p hp with ⟨⟨f, hf, c⟩, -⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, s2, -, ey⟩ | ⟨-, -, h2, h3, -⟩⟩
    · exact absurd c (A f hf β p hp)
    · rw [h2, h1]; exact ⟨(offs_base b0).le, by simp⟩
    · exact absurd hc.2.1 (A f hc.1 β p hp)
    · exact ray hf of s0 (s1.trans s2) ey
    · rw [h2]; exact ⟨(offs_base b0).le, hi.trans h3⟩

/-- **A leader at its end stays there** in an orderly state, if all followers of its half are on their rows. -/
theorem end_stays (h : Team X col e) (C : Service.InOrder col X Y H) (A : Hueless col X) (hp : Leads X β p) (ex : X p = (β, H))
    (rows : ∀ q, Foll n (X q).1 → Own β (X q).1 → (X q).2 = rowOf col H q) : Y p = (β, H) := by
  have base : ∀ S : ℝ × ℝ, onWay β H S 0 = (β, H) := fun S => by unfold onWay; simp
  have zero : ∀ {f s}, Foll n (X f).1 → Own β (X f).1 → 0 ≤ s → s ≤ 1 → X p = onWay β H (signalFor col X β H f) s → s = 0 := by
    intro f s hf of s0 s1 e1
    obtain ⟨-, -, -, -, -, -, n7⟩ := h.way_facts (col := col) (Ξ := H) hp.1 hf of s0 s1
    exact n7 (by rw [← e1, ex])
  rcases C.1 with ⟨S, -⟩ | F
  · obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, h1, -⟩ := S.lead β p hp
    obtain rfl := zero hf of s0 s1 e1
    have : s' = 0 := le_antisymm (not_lt.1 fun k => h1 k (rows f hf of)) s0'
    rw [ey, this, base]
  · rcases F.lead β p hp with ⟨⟨f, hf, c⟩, -⟩ | ⟨h1, h2⟩ | ⟨-, -, -, -, -, f, hc, -⟩ | ⟨-, ⟨f, hf, of, s, s', s0, s1, s2, e1, ey⟩ | ⟨-, -, h2, h3, h4⟩⟩
    · exact absurd c (A f hf β p hp)
    · rw [h2, h1]
    · exact absurd hc.2.1 (A f hc.1 β p hp)
    · obtain rfl := zero hf of (s0.trans s1) s2 e1
      rw [ey, le_antisymm s1 s0, base]
    · exact Prod.ext h2 (le_antisymm h4 (by rw [ex] at h3; exact h3))

/-- A place or target of a leader in a service that is a signal point for a follower `u` of its half is the right one for `u`. -/
theorem sig_right (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (hu : Foll n (X u).1) (ou : Own b (X u).1) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card) {z : ℝ × ℝ}
    (hz : z = X l ∨ z = Y l) (he : z = sig n (palette col).card b H (X u).1 k) : z = signalFor col X b H u := by
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, -⟩ := S.lead b l hl
  have key : ∀ {s}, 0 ≤ s → s ≤ 1 → z = onWay b H (signalFor col X b H f) s → z = signalFor col X b H u := by
    intro s s0 s1 ez
    obtain ⟨-, d2, d3⟩ := h.way_decode hl.1 hf of hu ou s0 s1 k1 k2 (ez.symm.trans he)
    subst d2; rw [he, d3]; rfl
  rcases hz with rfl | rfl
  exacts [key s0 s1 e1, key s0' s1' ey]

/-- With a nearer follower on `H`, the leader is not at the signal point for `f`, with place or target. -/
theorem not_far (O : Ord col X Y H) (hl : Leads X b l) (hf : Foll n (X f).1) (of : Own b (X f).1) (hq : Foll n (X q).1) (oq : Own b (X q).1) (lt : |(X q).1 - b| < |(X f).1 - b|)
    (r : (X q).2 = H) {z : ℝ × ℝ} (hz : z = X l ∨ z = Y l) : z ≠ signalFor col X b H f := by
  intro he
  have k : Clear col X b H f := by
    rcases hz with rfl | rfl
    · exact (O b l hl).1 f hf of 1 one_pos le_rfl (by rw [onWay_one]; exact he)
    · exact (O b l hl).2 f hf of 1 one_pos le_rfl (by rw [onWay_one]; exact he)
  linarith [k q hq oq lt, rowOf_le col H q]

/-- With a nearer follower of its half on `H`, the follower `f` rests. -/
theorem far_rests (h : Team X col e) (S : Serve col X Y H) (O : Ord col X Y H) (hb : Base n b) (hf : Foll n (X f).1) (of : Own b (X f).1) (hq : Foll n (X q).1) (oq : Own b (X q).1)
    (lt : |(X q).1 - b| < |(X f).1 - b|) (r : (X q).2 = H) : Y f = X f := by
  obtain ⟨-, ⟨k, -⟩ | ⟨-, -, -, β, p, hp, o, hs, -⟩⟩ := S.foll f hf
  · exact k
  · obtain rfl := own_unique hp.1 hb (h.onCol hf) o of
    exact absurd hs (not_far O hp hf of hq oq lt r (.inl rfl))

/-- A leader at the signal point for a follower on `H` rests there. -/
theorem held (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (hq : Foll n (X q).1) (oq : Own b (X q).1) (r : (X q).2 = H) (ex : X l = signalFor col X b H q) : Y l = X l := by
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, -, h2⟩ := S.lead b l hl
  obtain ⟨d1, d2⟩ := h.signal_inj hl.1 hf of hq oq s0 s1 (e1.symm.trans ex)
  subst d1 d2
  have : s' = 1 := le_antisymm s1' (not_lt.1 fun k => by linarith [h2 k, rowOf_le col H f])
  rw [ey, this, e1]

/-- The leader is in the closed disc of radius `1/3` about its end, with place and target. -/
theorem in_disc (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (b0 : b ≠ 0) {z : ℝ × ℝ} (hz : z = X l ∨ z = Y l) :
    offs b z.1 ≤ 0 ∧ z.2 ≤ H ∧ offs b z.1 ^ 2 + (H - z.2) ^ 2 ≤ 1 / 9 := by
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, -⟩ := S.lead b l hl
  have key : ∀ {s}, 0 ≤ s → s ≤ 1 → z = onWay b H (signalFor col X b H f) s → offs b z.1 ≤ 0 ∧ z.2 ≤ H ∧ offs b z.1 ^ 2 + (H - z.2) ^ 2 ≤ 1 / 9 := by
    intro s s0 s1 ez
    obtain ⟨-, n2, n3, -, n5, -⟩ := h.way_facts (col := col) (Ξ := H) hl.1 hf of s0 s1
    rw [← ez] at n2 n3 n5
    refine ⟨not_lt.1 fun k => n2 (SevenSeen.out_offs.2 (.inr ⟨b0, k⟩)), n3, ?_⟩
    have h2 : offs b z.1 ^ 2 = |z.1 - b| ^ 2 := by rw [← SevenOver.offs_abs, sq_abs]
    rw [h2]; nlinarith
  rcases hz with rfl | rfl
  exacts [key s0 s1 e1, key s0' s1' ey]

/-- **A leader that goes to the signal point for `q` and is not there** is on the ray to it, less than `1/3` from its end. -/
theorem on_way (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (hq : Foll n (X q).1) (oq : Own b (X q).1) (ey : Y l = signalFor col X b H q) (ne : X l ≠ signalFor col X b H q) :
    offs b (X l).1 ^ 2 + (H - (X l).2) ^ 2 < 1 / 9 := by
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey', -⟩ := S.lead b l hl
  obtain ⟨-, d2⟩ := h.signal_inj hl.1 hf of hq oq s0' s1' (ey'.symm.trans ey)
  subst d2
  have lt : s < 1 := lt_of_le_of_ne s1 fun k => ne (by rw [e1, k, onWay_one])
  obtain ⟨-, -, -, -, n5, -⟩ := h.way_facts (col := col) (Ξ := H) hl.1 hf of s0 s1
  rw [← e1] at n5
  have h2 : offs b (X l).1 ^ 2 = |(X l).1 - b| ^ 2 := by rw [← SevenOver.offs_abs, sq_abs]
  rw [h2]; nlinarith

/-- A leader that is not at the signal point for a follower on its row is not sent there. -/
theorem not_sent (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (hg : Foll n (X g).1) (og : Own b (X g).1) (r : (X g).2 = rowOf col H g) (ne : X l ≠ signalFor col X b H g) :
    Y l ≠ signalFor col X b H g := by
  intro ey
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey', h1, -⟩ := S.lead b l hl
  obtain ⟨d1, d2⟩ := h.signal_inj hl.1 hf of hg og s0' s1' (ey'.symm.trans ey)
  subst d1 d2
  exact h1 (lt_of_le_of_ne s1 fun k => ne (by rw [e1, k, onWay_one])) r

/-- On the way, a leader does not meet a signal point that is neither its place nor its target. -/
theorem not_met (h : Team X col e) (S : Serve col X Y H) (hl : Leads X b l) (hg : Foll n (X g).1) (og : Own b (X g).1) (n1 : X l ≠ signalFor col X b H g) (n2 : Y l ≠ signalFor col X b H g)
    {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : partWay (X l) (Y l) γ ≠ signalFor col X b H g := by
  intro he
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, -⟩ := S.lead b l hl
  have em : partWay (X l) (Y l) γ = onWay b H (signalFor col X b H f) (s + γ * (s' - s)) := by
    rw [e1, ey]; unfold partWay onWay; exact Prod.ext (by ring) (by ring)
  have m0 : 0 ≤ (1 - γ) * (1 - s) := mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 s1)
  have m1 : 0 ≤ γ * (1 - s') := mul_nonneg g0 (sub_nonneg.2 s1')
  obtain ⟨d1, d2⟩ := h.signal_inj hl.1 hf of hg og (by nlinarith [mul_nonneg (sub_nonneg.2 g1) s0, mul_nonneg g0 s0']) (by nlinarith) (em.symm.trans he)
  subst d2
  have m2 : (1 - γ) * (1 - s) = 0 := by nlinarith
  have m3 : γ * (1 - s') = 0 := by nlinarith
  rcases mul_eq_zero.1 m2 with k | k
  · have : s' = 1 := by rcases mul_eq_zero.1 m3 with k' | k' <;> linarith
    exact n2 (by rw [ey, this, onWay_one])
  · exact n1 (by rw [e1, show s = 1 by linarith, onWay_one])

/-- **The release**: in a service with the leader at the signal point for a follower `q` on `H`, the state stays orderly if `q` is put lower, but over its row, with any target from its row up to its new place. -/
theorem release (h : Team X col e) (S : Serve col X Y H) (O : Ord col X Y H) (hl : Leads X b l) (hq : Foll n (X q).1) (oq : Own b (X q).1) (r : (X q).2 = H) (ex : X l = signalFor col X b H q)
    (v1 : rowOf col H q < v) (v2 : v ≤ H) (z1 : rowOf col H q ≤ z) (z2 : z ≤ v) :
    Service.InOrder col (Function.update X q ((X q).1, v)) (Function.update Y q ((X q).1, z)) H := by
  have hr := rowOf_le col H q
  have hy := held h S hl hq oq r ex
  set X' := Function.update X q ((X q).1, v) with hX'
  set Y' := Function.update Y q ((X q).1, z) with hY'
  have xq : X' q = ((X q).1, v) := Function.update_self ..
  have yq : Y' q = ((X q).1, z) := Function.update_self ..
  have xo : ∀ {i}, i ≠ q → X' i = X i := fun hi => Function.update_of_ne hi ..
  have yo : ∀ {i}, i ≠ q → Y' i = Y i := fun hi => Function.update_of_ne hi ..
  have x1 : ∀ i, (X' i).1 = (X i).1 := fun i => by
    by_cases hi : i = q
    · rw [hi, xq]
    · rw [xo hi]
  have sg : ∀ β f, signalFor col X' β H f = signalFor col X β H f := fun β f => by unfold signalFor; rw [x1]
  have ld : ∀ {β p}, Leads X' β p → Leads X β p := fun {β p} hp => ⟨hp.1, by rw [← x1]; exact hp.2⟩
  have ld' : ∀ {β p}, Leads X β p → Leads X' β p := fun {β p} hp => ⟨hp.1, by rw [x1]; exact hp.2⟩
  have nq : ∀ {β p}, Leads X β p → p ≠ q := fun {β p} hp k => h.not_foll hp (k ▸ hq)
  have h' : Team X' col e := ⟨h.n5, fun j => by rw [x1]; exact h.cell j, h.two, h.twice⟩
  have S' : Serve col X' Y' H := by
    refine ⟨?_, fun f hf => ?_, fun β p hp => ?_⟩
    · obtain ⟨f, f', hf, hf', hc⟩ := S.two
      exact ⟨f, f', by rw [x1]; exact hf, by rw [x1]; exact hf', hc⟩
    · by_cases fq : f = q
      · subst fq
        rw [xq, yq]
        refine ⟨rfl, .inr ⟨z1, z2, v2, b, l, ld' hl, oq, ?_, ?_⟩⟩
        · rw [xo (nq hl), sg, ex]
        · rw [xo (nq hl), yo (nq hl), hy]
      · rw [x1] at hf
        rw [xo fq, yo fq]
        obtain ⟨c, h1 | ⟨h1, h2, h3, β, p, hp, o, hs, hs'⟩⟩ := S.foll f hf
        · exact ⟨c, .inl h1⟩
        · exact ⟨c, .inr ⟨h1, h2, h3, β, p, ld' hp, o, by rw [xo (nq hp), sg, hs], by rw [xo (nq hp), yo (nq hp), hs']⟩⟩
    · have hp := ld hp
      obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, ey, c1, c2⟩ := S.lead β p hp
      refine ⟨f, by rw [x1]; exact hf, by rw [x1]; exact of, s, s', s0, s1, s0', s1', by rw [xo (nq hp), sg]; exact e1, by rw [yo (nq hp), sg]; exact ey, fun k => ?_, fun k => ?_⟩
      · by_cases fq : f = q
        · subst fq; rw [xq]; exact v1.ne'
        · rw [xo fq]; exact c1 k
      · by_cases fq : f = q
        · subst fq; linarith [c2 k]
        · rw [xo fq]; exact c2 k
  refine ⟨.inl ⟨S', fun β p hp => ?_⟩, SevenSeenService.serve_notLow h' S'⟩
  have hp := ld hp
  have key : ∀ {w : ℝ × ℝ}, OrdAt col X β H w → OrdAt col X' β H w := by
    intro w k f hf of s s0 s1 hw f' hf' of' lt
    rw [x1] at hf of hf' of'
    rw [x1, x1] at lt
    have h1 := k f hf of s s0 s1 (by rw [← sg]; exact hw) f' hf' of' lt
    by_cases fq : f' = q
    · subst fq; linarith
    · rw [xo fq]; exact h1
  rw [xo (nq hp), yo (nq hp)]
  exact ⟨key (O β p hp).1, key (O β p hp).2⟩

end state

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f i j p q : Fin w.1.n}
  {s t u v σ T N J τ : ℕ} {H B X β y : ℝ} {W : Fin w.1.n → Prop}

/-! ## 2. The other leader is outside: over in time -/

/-- **A leader is high**: place and target not `1/3` under `H`, or both `2/5` outside at least. -/
def High (b H : ℝ) (p z : ℝ × ℝ) : Prop := (H - 1 / 3 ≤ p.2 ∧ H - 1 / 3 ≤ z.2) ∨ (2 / 5 ≤ offs b p.1 ∧ 2 / 5 ≤ offs b z.1)

/-- A part of the way between two values that are at least `A`. -/
theorem mix_ge {A x y γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : A ≤ x) (h2 : A ≤ y) : A ≤ x + γ * (y - x) := by
  nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h1), mul_nonneg g0 (sub_nonneg.2 h2)]

/-- **One event of a leader without a good view, beside a follower `3/2` under `H`**: it stays high. -/
theorem High.next (K : High b H (plc r α c t l) (tgt r α c t l)) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hH : ¬ ∃ X, HomeX (plc r α c t) X) (hS : ¬ Snd w.1.col (plc r α c t) l)
    (hg : Fo r α c g) (gl : (plc r α c t g).2 ≤ H - 3 / 2) : High b H (plc r α c (t + 1) l) (tgt r α c (t + 1) l) := by
  have D := O.duo
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, hT⟩
  · rw [e1, e2]
    refine K.imp (fun h => ⟨mix_ge g0 g1 h.1 h.2, h.2⟩) fun h => ⟨?_, h.2⟩
    show 2 / 5 ≤ offs b ((plc r α c t l).1 + γ * ((tgt r α c t l).1 - (plc r α c t l).1))
    rw [offs_mix D.b0]; exact mix_ge g0 g1 h.1 h.2
  · rw [e1]
    rcases lt_or_ge (offs b (plc r α c t l).1) (2 / 5) with o | o
    · have h := (K.resolve_right fun h => absurd h.1 (not_le.2 o)).1
      have k := (bad_level D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) hS o (D.inner t hg) (by linarith)).2
      exact .inl ⟨h, by rw [k]; exact h⟩
    · have k := (D.symm.bad_mono hl ⟨hH, hS⟩).1
      rw [min_eq_left o] at k
      exact .inr ⟨o, k⟩

/-- **`l'` is outside**, place and target, both leaders are high, and the follower `g` rests on its row under `H`. -/
structure Gone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  high : High b H (plc r α c t l) (tgt r α c t l) ∧ High b' H (plc r α c t l') (tgt r α c t l')
  low : At r α c (rowOf w.1.col H g) t g

/-- No leader has a good view. -/
theorem Gone.dark (G : Gone r α c b b' l l' g H t) (D : Duo r α c e b b' l l') : ¬ Snd w.1.col (plc r α c t) p := fun h => absurd G.out.1 (not_lt.2 (in_of_snd D h).2)

/-- **No homecoming**: it would have both leaders exactly `2/5` outside, and this is a complete break. -/
theorem Gone.no_home (G : Gone r α c b b' l l' g H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : ¬ ∃ X, HomeX (plc r α c t) X := by
  have D := O.duo
  rintro ⟨X, h1, h2, -⟩
  have hX := h1 g (D.inner t hg)
  rw [G.low.1] at hX
  have low := rowOf_le w.1.col H g
  have key : ∀ {β p}, Leads (plc r α c t) β p → High β H (plc r α c t p) (tgt r α c t p) → offs β (plc r α c t p).1 = 2 / 5 ∧ (plc r α c t p).2 = X + 1 / 10 := by
    intro β p hp K
    obtain ⟨⟨-, a2⟩, a3⟩ := h2 β p hp
    rcases K with ⟨k, -⟩ | ⟨k, -⟩
    · linarith
    · have := le_antisymm a2 k
      exact ⟨this, by rw [a3, this]; norm_num⟩
  refine O.no_wait ht ⟨X + 1 / 10, fun β p hp => ?_, fun f hf => by rw [h1 f hf]; linarith⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [key hp G.high.1, key hp G.high.2]

/-- **One event with `l'` outside**. -/
theorem Gone.next (G : Gone r α c b b' l l' g H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hg : Fo r α c g) : Gone r α c b b' l l' g H (t + 1) := by
  have D := O.duo
  have nh := G.no_home O ht hg
  have gl : (plc r α c t g).2 ≤ H - 3 / 2 := by rw [G.low.1]; exact rowOf_le _ _ _
  refine ⟨?_, ⟨G.high.1.next O ht nh (G.dark D) hg gl, G.high.2.next O.symm ht nh (G.dark D) hg gl⟩,
    rest_next D G.low fun hl => by rw [SevenLastInsideOld.out_still O ht (D.inner t hg) (D.look hl).2.2 (D.lead' t) G.out.1]⟩
  obtain ⟨o1, o2⟩ := G.out
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e1, e2]
    refine ⟨?_, o2⟩
    show 0 < offs b' ((plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1))
    rw [offs_mix D.b0']
    have m := mix_ge g0 g1 (min_le_left (offs b' (plc r α c t l').1) (offs b' (tgt r α c t l').1)) (min_le_right _ _)
    exact (lt_min o1 o2).trans_le m
  · rw [e1]; exact ⟨o1, (lt_min (by norm_num) o1).trans_le (D.bad_mono hl ⟨nh, G.dark D⟩).1⟩

/-- **From a time with `l'` outside**: over in time. -/
theorem gone_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hg : Fo r α c g) (G : Gone r α c b b' l l' g H s) (hE : r.EpochsBetween (goneEpochs J N) s T) : False := by
  have D := O.duo
  have all : ∀ τ, s ≤ τ → τ ≤ T → Gone r α c b b' l l' g H τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => G
    | succ τ _ ih => exact fun a => (ih (by omega)).next O (by omega) hg
  unfold goneEpochs at hE
  exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col H g) O hB hN hJ hg (fun τ h1 h2 => (all τ h1 h2).no_home O h2 hg)
    (fun τ h1 h2 _ => (all τ h1 h2).dark D) (fun τ h1 h2 => (all τ h1 h2).low) (epochs_fewer hE (by omega))

/-! ## 3. The state with the old targets put back -/

/-- The places, with the waiting followers `W` put back on `H`. -/
def up (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (W : Fin w.1.n → Prop) (t : ℕ) (i : Fin w.1.n) : ℝ × ℝ :=
  if W i then ((plc r α c t i).1, H) else plc r α c t i

/-- The targets, with the waiting followers `W` at rest on `H`, and `l'` at rest at its place. -/
def aim (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (l' : Fin w.1.n) (W : Fin w.1.n → Prop) (t : ℕ) (i : Fin w.1.n) : ℝ × ℝ :=
  if W i then ((plc r α c t i).1, H) else if i = l' then plc r α c t i else tgt r α c t i

/-- The right signal point for the follower `q` of the half of `b`, for the level `H`. -/
def pt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (q : Fin w.1.n) : ℝ × ℝ := signalFor w.1.col (plc r α c 0) b H q

/-- **`l'` is moored**: the state fits the service on `H`, but for the old targets of the followers in `W`, and `l'` rests at its end or has just been sent outside.
`old`: a follower in `W` is of the half of `b`, nearer to the base than `f`, its place and target are strictly between its row and `H` or its place is on `H`, and if it has left `H`, then `l` is on the way to its signal point.
`top`, `low`: as long as somebody waits, `f` is on `H`; `g` is on its row.  `off`: `l` is not at the signal point for `g`.  `far`: all followers of the half of `b'` are on their rows. -/
structure Moor (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (H : ℝ) (W : Fin w.1.n → Prop) (t : ℕ) : Prop where
  ord : Service.InOrder w.1.col (up r α c H W t) (aim r α c H l' W t) H
  old : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1 ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 f).1 - b|) ∧
    ((rowOf w.1.col H q < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) ∧ (tgt r α c t q).2 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ H) ∧
    ((plc r α c t q).2 < H → tgt r α c t l = pt r α c b H q ∧ plc r α c t l ≠ pt r α c b H q)
  top : ∀ q, W q → (plc r α c t f).2 = H
  low : (plc r α c t g).2 = rowOf w.1.col H g
  off : ∀ q, W q → plc r α c t l ≠ pt r α c b H g ∧ tgt r α c t l ≠ pt r α c b H g
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c t q).2 = rowOf w.1.col H q
  home : plc r α c t l' = (b', H) ∧ (tgt r α c t l' = (b', H) ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = H))
  band : (offs b (plc r α c t l).1 ≤ 0 ∧ offs b (tgt r α c t l).1 ≤ 0) ∧ H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c t l).2

/-- **The pair** of the half of `b`: two different followers. -/
structure Two (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (f g : Fin w.1.n) : Prop where
  foll : Fo r α c f ∧ Fo r α c g
  own : Own b (plc r α c 0 f).1 ∧ Own b (plc r α c 0 g).1
  ne : f ≠ g

/-- The target of a follower is in its column. -/
theorem aim_col (D : Duo r α c e b b' l l') (hj : Fo r α c j) : (tgt r α c t j).1 = (plc r α c t j).1 := by
  have hi := D.inner t hj
  have hc : Settle.Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
  rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]

theorem pt_eq (D : Duo r α c e b b' l l') (hq : Fo r α c q) {x : Fin w.1.n → ℝ × ℝ} (h : (x q).1 = (plc r α c t q).1) : signalFor w.1.col x b H q = pt r α c b H q := by
  unfold pt signalFor; rw [h, D.column t hq]

theorem up_one : (up r α c H W t i).1 = (plc r α c t i).1 := by unfold up; split_ifs <;> rfl

theorem up_team (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) : Team (up r α c H W t) w.1.col e := by
  have h := SevenLastMono.team_in D z z'
  exact ⟨h.n5, fun j => by rw [up_one]; exact h.cell j, h.two, h.twice⟩

/-- Who is not a leader is a follower. -/
theorem foll_of (D : Duo r α c e b b' l l') (h : i ≠ l) (h' : i ≠ l') : Fo r α c i := by
  intro β hβ hw
  rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, k⟩ | ⟨-, k⟩
  exacts [h k, h' k]

theorem hueless (D : Duo r α c e b b' l l') (A : Apart r α c l l') (tm : Team (plc r α c t) w.1.col e) {x : Fin w.1.n → ℝ × ℝ} (h : ∀ i, (x i).1 = (plc r α c t i).1) :
    Hueless w.1.col x := by
  intro f hf β p hp hc
  have hp' : Leads (plc r α c t) β p := ⟨hp.1, by rw [← h]; exact hp.2⟩
  have hf' : Foll w.1.n (plc r α c t f).1 := by rw [← h]; exact hf
  exact A.2 f (D.inner 0 (SevenLooseHalt.inner_of tm hf')) (hc.trans (SevenLastHomeOutHalf.lead_col D A hp'))

/-! ## 4. One event, and the epochs -/

theorem Moor.team (M : Moor r α c b b' l l' f g H W t) (D : Duo r α c e b b' l l') : Team (plc r α c t) w.1.col e :=
  SevenLastMono.team_in D M.band.1.1 (by rw [M.home.1]; exact (offs_base D.b0').le)

/-- `l` at time `t`, seen in the state with the old targets put back. -/
theorem lead_not (hW : ∀ q, W q → Fo r α c q) (hp : Leads (plc r α c t) β p) (D : Duo r α c e b b' l l') : ¬ W p := fun h => D.inner t (hW p h) β hp.1 hp.2

theorem up_of (h : ¬ W i) : up r α c H W t i = plc r α c t i := ite_eq_right h

theorem up_at (h : W i) : up r α c H W t i = ((plc r α c t i).1, H) := ite_eq_left h

theorem aim_of (h : ¬ W i) (h' : i ≠ l') : aim r α c H l' W t i = tgt r α c t i := by unfold aim; rw [ite_eq_right h, ite_eq_right h']

theorem aim_at (h : W i) : aim r α c H l' W t i = ((plc r α c t i).1, H) := ite_eq_left h

theorem aim_end (h : ¬ W l') : aim r α c H l' W t l' = plc r α c t l' := by unfold aim; rw [ite_eq_right h, ite_eq_left rfl]

/-- **What a waiting follower gives**: a service, `f` rests on `H`, and the facts about `l`. -/
theorem Moor.serve (M : Moor r α c b b' l l' f g H W t) (D : Duo r α c e b b' l l') (P : Two r α c b f g) (hq : W q) :
    (Team (up r α c H W t) w.1.col e ∧ Serve w.1.col (up r α c H W t) (aim r α c H l' W t) H ∧ Ord w.1.col (up r α c H W t) (aim r α c H l' W t) H) ∧
    (Leads (up r α c H W t) b l ∧ up r α c H W t l = plc r α c t l ∧ aim r α c H l' W t l = tgt r α c t l) ∧ At r α c H t f := by
  have hW := fun q h => (M.old q h).1.1
  have nl : ¬ W l := lead_not hW (D.lead t) D
  have tm : Team (up r α c H W t) w.1.col e := up_team D M.band.1.1 (by rw [M.home.1]; exact (offs_base D.b0').le)
  have F : ∀ {i}, Fo r α c i → Foll w.1.n (up r α c H W t i).1 := fun {i} h => by rw [up_one]; exact (D.inner t h).foll
  obtain ⟨⟨fq, oq, lt⟩, -⟩ := M.old q hq
  have C : ∀ {i}, Fo r α c i → (up r α c H W t i).1 = (plc r α c 0 i).1 := fun h => up_one.trans (D.column t h)
  have hl : Leads (up r α c H W t) b l := ⟨(D.lead t).1, by rw [up_one]; exact (D.lead t).2⟩
  obtain ⟨S, Od⟩ := serve_high M.ord (F fq) (by rw [up_at hq])
  have nf : ¬ W f := fun h => lt_irrefl _ (M.old f h).1.2.2
  have h1 := far_rests tm S Od hl.1 (F P.foll.1) (by rw [C P.foll.1]; exact P.own.1) (F fq) (by rw [C fq]; exact oq) (by rw [C fq, C P.foll.1]; exact lt) (by rw [up_at hq])
  rw [up_of nf, aim_of nf (fun k => P.foll.1 b' (D.lead' 0).1 (k ▸ (D.lead' 0).2))] at h1
  exact ⟨⟨tm, S, Od⟩, ⟨hl, up_of nl, aim_of nl fun k => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (k ▸ (D.lead' t).2))⟩, M.top q hq, by rw [h1]; exact M.top q hq⟩

/-- **While `l` is on the way to the signal point of a follower that has left `H`, no leader has a good view.** -/
theorem Moor.dark (M : Moor r α c b b' l l' f g H W t) (D : Duo r α c e b b' l l') (P : Two r α c b f g) (hq : W q) (dr : (plc r α c t q).2 < H) : ¬ Snd w.1.col (plc r α c t) l' := by
  intro hS
  have tm := M.team D
  obtain ⟨⟨fq, oq, -⟩, ⟨⟨a1, -⟩, a2, -⟩, a3⟩ := M.old q hq
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [M.home.1])).1
    rw [M.home.1] at top
    have top : H = X := top
    subst top
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
    obtain ⟨-, ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, o, hs, -⟩⟩ := Sv.foll q (D.inner t fq).foll
    · linarith
    · linarith
    · obtain rfl : β = b := own_unique hp.1 (D.lead t).1 (tm.onCol (D.inner t fq).foll) o (by rw [D.column t fq]; exact oq)
      obtain rfl : p = l := by
        rcases D.third hp with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h D.ne
      exact (a3 dr).2 (hs.trans (pt_eq D fq rfl))
  · have h1 := near_final D (D.lead' t) hF P.foll.1
    have h2 := near_final D (D.lead' t) hF P.foll.2
    rw [M.top q hq] at h1
    rw [M.low] at h2
    exact pair_clash h1 h2

/-- `f` and `g` have two heights: there is no homecoming. -/
theorem Moor.no_home (M : Moor r α c b b' l l' f g H W t) (D : Duo r α c e b b' l l') (P : Two r α c b f g) (hq : W q) : ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, hX⟩
  linarith [hX.1 f (D.inner t P.foll.1), hX.1 g (D.inner t P.foll.2), M.top q hq, M.low, rowOf_le w.1.col H g]

/-- **While `l` is on this way, every follower that looks stays.** -/
theorem Moor.stays (M : Moor r α c b b' l l' f g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P : Two r α c b f g) (gt : tgt r α c t g = plc r α c t g) (hq : W q)
    (dr : (plc r α c t q).2 < H) (hi : Fo r α c i) (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have tm := M.team D
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi
  obtain ⟨⟨fq, oq, -⟩, -, a3⟩ := M.old q hq
  obtain ⟨⟨tm', S, Od⟩, ⟨hl', ul, al⟩, af⟩ := M.serve D P hq
  have PP : Pair r α c b H t f g := ⟨P.foll, P.own, af, M.low, by rw [gt]; exact M.low⟩
  have way := on_way tm' S hl' (by rw [up_one]; exact (D.inner t fq).foll) (by rw [up_one, D.column t fq]; exact oq) (by rw [al, pt_eq D fq up_one]; exact (a3 dr).1)
    (by rw [ul, pt_eq D fq up_one]; exact (a3 dr).2)
  rw [ul] at way
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (M.no_home D P hq) hi'.foll hT with h | home | ⟨β, p, hp, hoβ, Ξ, k, k1, k2, hs, oth, -⟩
  · exact h
  · by_cases hfg : i = f ∨ i = g
    · exact PP.stays O ht (by rw [home b l (D.lead t)]; exact (offs_base D.b0).ge) hfg hl
    push Not at hfg
    refine (crust_read tm hi'.foll hT home).resolve_right ?_
    rintro ⟨a, ha, X, -, h2⟩
    have h3 := (h2 f hfg.1.symm (D.inner t P.foll.1).foll).1
    have h4 := (h2 g hfg.2.symm (D.inner t P.foll.2).foll).1
    unfold gap at h3 h4
    rw [af.1] at h3
    rw [M.low] at h4
    exact pair_clash h3 h4
  · exfalso
    obtain ⟨m1, m2, m3, m4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) hoβ hi'.foll k1 k2
    rw [← hs] at m1 m2 m3 m4
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have band := M.band.2.1
      have top := (in_disc tm' S hl' D.b0 (.inl rfl)).2.1
      rw [ul] at top
      have ow : ∀ {j}, Fo r α c j → Own β (plc r α c 0 j).1 → Own β (plc r α c t j).1 := fun h o => by rw [D.column t h]; exact o
      have hX : Ξ = H := by
        by_cases h : i = g
        · exact level_eq (.inl af.1) (oth f (D.inner t P.foll.1).foll (ow P.foll.1 P.own.1) (by rw [h]; exact P.ne)) (by linarith) (by linarith)
        · exact level_eq (.inr M.low) (oth g (D.inner t P.foll.2).foll (ow P.foll.2 P.own.2) (Ne.symm h)) (by linarith) (by linarith)
      rw [hX] at m4
      linarith
    · rw [M.home.1, offs_base D.b0'] at m1
      exact lt_irrefl _ m1

/-- The follower `g` rests. -/
theorem Moor.g_rests (M : Moor r α c b b' l l' f g H W t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hj : Fo r α c j) (hr : (plc r α c t j).2 = rowOf w.1.col H j) :
    tgt r α c t j = plc r α c t j := by
  have nj : ¬ W j := fun h => by
    obtain ⟨-, ⟨⟨h1, -⟩, h2, -⟩, -⟩ := M.old j h
    linarith
  have h := row_rests M.ord (hueless D A (M.team D) fun _ => up_one) (q := j) (by rw [up_one]; exact (D.inner t hj).foll) (by rw [up_of nj]; exact hr)
  rwa [up_of nj, aim_of nj fun k => hj b' (D.lead' 0).1 (k ▸ (D.lead' 0).2)] at h

theorem lead_ne (D : Duo r α c e b b' l l') : l ≠ l' := fun k => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (k ▸ (D.lead' 0).2))

/-- **One look.**  The same followers wait, and `l'` stays at its end, or is sent outside. -/
theorem Moor.look (M : Moor r α c b b' l l' f g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Two r α c b f g) (hi : r.Looks t i)
    (hoth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j) : Moor r α c b b' l l' f g H W (t + 1) := by
  have D := O.duo
  have tm := M.team D
  obtain ⟨hy, hx, hT⟩ := D.look hi
  have hW := fun q h => (M.old q h).1.1
  have nl : ¬ W l := lead_not hW (D.lead t) D
  have nl' : ¬ W l' := lead_not hW (D.lead' t) D
  have ll := lead_ne D
  have ux : up r α c H W (t + 1) = up r α c H W t := funext fun j => by unfold up; rw [hx]
  by_cases dr : ∃ q, W q ∧ (plc r α c t q).2 < H
  · obtain ⟨q, hq, dr⟩ := dr
    obtain ⟨-, -, a3⟩ := M.old q hq
    have il : i ≠ l := fun k => by subst k; exact (a3 dr).2 (hy.symm.trans (a3 dr).1)
    by_cases il' : i = l'
    · subst il'
      -- `l'` has no good view and goes outside
      have dk := M.dark D P hq dr
      have nh := M.no_home D P hq
      have hgi := D.inner t P.foll.2
      have hx' := M.home.1
      have gl : (plc r α c t g).2 + 3 / 4 < (plc r α c t i).2 := by rw [hx', M.low]; linarith [rowOf_le w.1.col H g]
      have o0 : offs b' (plc r α c t i).1 = 0 := by rw [hx']; exact offs_base D.b0'
      have k1 := high_out D.n5 (D.lead' t) D.b0' D.step_pos hT nh (O.no_wait ht) dk o0 hgi gl
      have k2 := (bad_level D.n5 (D.lead' t) D.b0' hT nh (O.no_wait ht) dk (by rw [o0]; norm_num) hgi gl).2
      have uy : aim r α c H i W (t + 1) = aim r α c H i W t := funext fun j => by
        unfold aim
        by_cases hj : j = i
        · rw [ite_eq_left hj, ite_eq_left hj, hx]
        · rw [ite_eq_right hj, ite_eq_right hj, hx, hoth j hj]
      refine ⟨by rw [ux, uy]; exact M.ord, fun q h => ?_, by rw [hx]; exact M.top, by rw [hx]; exact M.low, by rw [hx, hoth l ll]; exact M.off, by rw [hx]; exact M.far,
        ⟨by rw [hx]; exact hx', .inr ⟨k1, by rw [k2, hx']⟩⟩, by rw [hx, hoth l ll]; exact M.band⟩
      rw [hx, hoth l ll, hoth q fun k => nl' (k ▸ h)]; exact M.old q h
    · -- a follower looks and stays
      have hi' := foll_of D il il'
      have hz := M.stays O ht P (M.g_rests D A P.foll.2 M.low) hq dr hi' hi
      have ty : tgt r α c (t + 1) = tgt r α c t := funext fun j => by
        by_cases hj : j = i
        · rw [hj, hz, hy]
        · exact hoth j hj
      have uy : aim r α c H l' W (t + 1) = aim r α c H l' W t := funext fun j => by unfold aim; rw [hx, ty]
      exact ⟨by rw [ux, uy]; exact M.ord, by rw [hx, ty]; exact M.old, by rw [hx]; exact M.top, by rw [hx]; exact M.low, by rw [hx, ty]; exact M.off, by rw [hx]; exact M.far,
        by rw [hx, ty]; exact M.home, by rw [hx, ty]; exact M.band⟩
  -- all who wait are still on `H`
  push Not at dr
  have ex : up r α c H W t = plc r α c t := funext fun j => by
    by_cases hj : W j
    · rw [up_at hj]; exact Prod.ext rfl (le_antisymm (dr j hj) (M.old j hj).2.1.2.2)
    · exact up_of hj
  have ni : ¬ W i := fun h => by
    obtain ⟨-, ⟨⟨-, h1⟩, -⟩, -⟩ := M.old i h
    rw [hy] at h1
    exact absurd h1 (not_lt.2 (dr i h))
  have hu : aim r α c H l' W t i = plc r α c t i := by
    by_cases k : i = l'
    · subst k; exact aim_end nl'
    · rw [aim_of ni k, hy]
  have Cx := M.ord
  rw [ex] at Cx
  have Cn := SevenLastHeld.order_look tm Cx hT hu
  have hh := hueless D A tm (x := plc r α c t) fun _ => rfl
  have old' : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1 ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 f).1 - b|) ∧
      ((rowOf w.1.col H q < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H) ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c (t + 1) q).2 ∧ (plc r α c (t + 1) q).2 ≤ H) ∧
      ((plc r α c (t + 1) q).2 < H → tgt r α c (t + 1) l = pt r α c b H q ∧ plc r α c (t + 1) l ≠ pt r α c b H q) := fun q h => by
    obtain ⟨a1, a2, -⟩ := M.old q h
    rw [hx, hoth q fun k => ni (k ▸ h)]
    exact ⟨a1, a2, fun k => absurd k (not_lt.2 (dr q h))⟩
  by_cases il' : i = l'
  · subst il'
    have z := end_stays tm Cn hh (D.lead' t) M.home.1 fun q hq oq => by
      have fq : Fo r α c q := D.inner 0 (SevenLooseHalt.inner_of tm hq)
      exact M.far q fq (by rw [← D.column t fq]; exact oq)
    rw [Function.update_self] at z
    have uy : aim r α c H i W (t + 1) = aim r α c H i W t := funext fun j => by
      unfold aim
      by_cases hj : j = i
      · rw [ite_eq_left hj, ite_eq_left hj, hx]
      · rw [ite_eq_right hj, ite_eq_right hj, hx, hoth j hj]
    exact ⟨by rw [ux, uy]; exact M.ord, old', by rw [hx]; exact M.top, by rw [hx]; exact M.low, by rw [hx, hoth l ll]; exact M.off, by rw [hx]; exact M.far,
      by rw [hx]; exact ⟨M.home.1, .inl z⟩, by rw [hx, hoth l ll]; exact M.band⟩
  have uy : aim r α c H l' W (t + 1) = Function.update (aim r α c H l' W t) i (tgt r α c (t + 1) i) := funext fun j => by
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, aim_of ni il']
    · rw [Function.update_of_ne hj]; unfold aim; rw [hx, hoth j hj]
  have ord' : Service.InOrder w.1.col (up r α c H W (t + 1)) (aim r α c H l' W (t + 1)) H := by rw [ux, ex, uy]; exact Cn
  have hm : plc r α c (t + 1) l' = (b', H) ∧ (tgt r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 = H)) := by
    rw [hx, hoth l' (Ne.symm il')]; exact M.home
  by_cases il : i = l
  · subst il
    have k := lead_in tm Cn hh (D.lead t) D.b0 M.band.2.1
    rw [Function.update_self] at k
    refine ⟨ord', old', by rw [hx]; exact M.top, by rw [hx]; exact M.low, fun q hq => ?_, by rw [hx]; exact M.far, hm, by rw [hx]; exact ⟨⟨M.band.1.1, k.1⟩, M.band.2.1, k.2⟩⟩
    obtain ⟨n1, -⟩ := M.off q hq
    have fq := (D.inner t (hW q hq)).foll
    have S := (serve_high Cn fq (M.old q hq |>.2.1.2.2.antisymm (dr q hq))).1
    have fg := P.foll.2
    have k3 := not_sent tm S (D.lead t) (D.inner t fg).foll (by rw [D.column t fg]; exact P.own.2) M.low (by rw [pt_eq D fg rfl]; exact n1)
    rw [Function.update_self, pt_eq D fg rfl] at k3
    rw [hx]; exact ⟨n1, k3⟩
  · have e1 : tgt r α c (t + 1) l = tgt r α c t l := hoth l (Ne.symm il)
    exact ⟨ord', old', by rw [hx]; exact M.top, by rw [hx]; exact M.low, by rw [hx, e1]; exact M.off, by rw [hx]; exact M.far, hm, by rw [hx, e1]; exact M.band⟩

/-- The signal points for two followers of the half of `b` are different. -/
theorem pt_inj (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Fo r α c p) (op : Own b (plc r α c 0 p).1) (hq : Fo r α c q) (oq : Own b (plc r α c 0 q).1)
    (h : pt r α c b H p = pt r α c b H q) : p = q := by
  rw [← pt_eq D hp (x := plc r α c t) rfl, ← pt_eq D hq (x := plc r α c t) rfl] at h
  exact (tm.signal_inj (D.lead t).1 (D.inner t hp).foll (by rw [D.column t hp]; exact op) (D.inner t hq).foll (by rw [D.column t hq]; exact oq) zero_le_one le_rfl (by rw [onWay_one]; exact h)).2

/-- **One move.**  The same followers wait, or one fewer; or `l'` is outside; or somebody is stranded. -/
theorem Moor.move (M : Moor r α c b b' l l' f g H W t) (O : Opn r α c e b b' l l' T) (A : Apart r α c l l') (P : Two r α c b f g) {β : Fin w.1.n → ℝ} (hβ : ∀ i, 0 ≤ β i ∧ β i ≤ 1)
    (hx : plc r α c (t + 1) = fun j => partWay (plc r α c t j) (tgt r α c t j) (β j)) (hy : tgt r α c (t + 1) = tgt r α c t) :
    (∃ W' : Fin w.1.n → Prop, Moor r α c b b' l l' f g H W' (t + 1) ∧ ∀ q, W' q → W q) ∨ Gone r α c b b' l l' g H (t + 1) ∨ ∃ q, Strand r α c b H l f g q (t + 1) := by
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
  have rg := M.g_rests D A P.foll.2 M.low
  have low' : (plc r α c (t + 1) g).2 = rowOf w.1.col H g := by rw [stay rg]; exact M.low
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
    refine ⟨⟨?_, by rw [hy]; exact e2⟩, ⟨.inl band'.2, .inl ⟨?_, by rw [hy, e3]; linarith⟩⟩, low', by rw [hy, rg]; exact M.low⟩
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
    rw [stay (M.g_rests D A hq (M.far q hq oq))]; exact M.far q hq oq
  have top' : ∀ q, W q → (plc r α c (t + 1) f).2 = H := fun q hq => by
    obtain ⟨-, -, h1, h2⟩ := M.serve D P hq
    rw [hx2, h2, h1]; ring
  have old' : ∀ q, W q → (Fo r α c q ∧ Own b (plc r α c 0 q).1 ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 f).1 - b|) ∧
      ((rowOf w.1.col H q < (tgt r α c (t + 1) q).2 ∧ (tgt r α c (t + 1) q).2 < H) ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c (t + 1) q).2 ∧ (plc r α c (t + 1) q).2 ≤ H) := fun q hq => by
    obtain ⟨a1, ⟨a2, a3, a4⟩, -⟩ := M.old q hq
    obtain ⟨g0, g1⟩ := hβ q
    rw [hy]
    exact ⟨a1, a2, by rw [hx2]; exact mix_ge g0 g1 a3 le_rfl, by rw [hx2]; nlinarith⟩
  have C : ∀ {s i}, Fo r α c i → (up r α c H W s i).1 = (plc r α c 0 i).1 := fun h => up_one.trans (D.column _ h)
  have F : ∀ {s i}, Fo r α c i → Foll w.1.n (up r α c H W s i).1 := fun {s i} h => by rw [up_one]; exact (D.inner s h).foll
  have L : Leads (up r α c H W (t + 1)) b l := ⟨(D.lead t).1, by rw [up_one]; exact (D.lead (t + 1)).2⟩
  have ul : up r α c H W (t + 1) l = plc r α c (t + 1) l := up_of nl
  have al : aim r α c H l' W (t + 1) l = tgt r α c t l := by rw [aim_of nl ll, hy]
  have off' : ∀ q, W q → plc r α c (t + 1) l ≠ pt r α c b H g ∧ tgt r α c (t + 1) l ≠ pt r α c b H g := fun q hq => by
    obtain ⟨⟨t1, S, -⟩, ⟨hl, u1, a1⟩, -⟩ := M.serve D P hq
    obtain ⟨n1, n2⟩ := M.off q hq
    have h := not_met t1 S hl (F P.foll.2) (by rw [C P.foll.2]; exact P.own.2) (by rw [u1, pt_eq D P.foll.2 up_one]; exact n1) (by rw [a1, pt_eq D P.foll.2 up_one]; exact n2) (hβ l).1 (hβ l).2
    rw [u1, a1, pt_eq D P.foll.2 up_one] at h
    exact ⟨by rw [hx]; exact h, by rw [hy]; exact n2⟩
  by_cases str : ∃ q, W q ∧ (plc r α c (t + 1) q).2 < H ∧ tgt r α c t l ≠ pt r α c b H q
  · -- a follower leaves `H` that `l` is not sent to
    obtain ⟨q, hq, dr, ne⟩ := str
    right; right
    obtain ⟨⟨fq, oq, lt⟩, ⟨⟨a1, a2⟩, a3, -⟩⟩ := old' q hq
    obtain ⟨⟨t1, S1, -⟩, ⟨hl1, u1, w1⟩, -⟩ := M.serve D P hq
    obtain ⟨S, Od⟩ := serve_high ord' (F fq) (by rw [up_at hq])
    have nq : plc r α c (t + 1) l ≠ pt r α c b H q := by
      have n1 : up r α c H W t l ≠ signalFor w.1.col (up r α c H W t) b H q := fun k => by
        have h := held t1 S1 hl1 (F fq) (by rw [C fq]; exact oq) (by rw [up_at hq]) k
        rw [k, w1, pt_eq D fq up_one] at h
        exact ne h
      have h := not_met t1 S1 hl1 (F fq) (by rw [C fq]; exact oq) n1 (by rw [w1, pt_eq D fq up_one]; exact ne) (hβ l).1 (hβ l).2
      rw [u1, w1, pt_eq D fq up_one] at h
      rw [hx]; exact h
    have disc : ∀ z, (z = up r α c H W (t + 1) l ∨ z = aim r α c H l' W (t + 1) l) → z ≠ pt r α c b H g → z ≠ pt r α c b H q → Disc w.1.n (palette w.1.col).card b H (Barred r α c f g q) z := by
      intro z hz ng nq'
      obtain ⟨d1, d2, d3⟩ := in_disc tn S L D.b0 hz
      have key : ∀ {u}, Fo r α c u → Own b (plc r α c 0 u).1 → z ≠ pt r α c b H u → ∀ k, 1 ≤ k → k ≤ (palette w.1.col).card → z ≠ sig w.1.n (palette w.1.col).card b H (plc r α c 0 u).1 k :=
        fun {u} hu ou nu k k1 k2 he => nu ((sig_right tn S L (F hu) (by rw [C hu]; exact ou) k1 k2 hz (by rw [C hu]; exact he)).trans (pt_eq D hu ((C hu).trans (D.column (t + 1) hu).symm)))
      have nf : z ≠ pt r α c b H f := by
        have h := not_far Od L (F P.foll.1) (by rw [C P.foll.1]; exact P.own.1) (F fq) (by rw [C fq]; exact oq) (by rw [C fq, C P.foll.1]; exact lt) (by rw [up_at hq]) hz
        rwa [pt_eq D P.foll.1 ((C P.foll.1).trans (D.column (t + 1) P.foll.1).symm)] at h
      refine ⟨d1, d2, d3, ?_⟩
      rintro u (rfl | rfl | rfl)
      exacts [key P.foll.1 P.own.1 nf, key P.foll.2 P.own.2 ng, key fq oq nq']
    have rest : At r α c H (t + 1) f := ⟨top' q hq, by rw [hy]; exact (M.serve D P hq).2.2.2⟩
    have qf : q ≠ f := fun k => by subst k; exact lt_irrefl _ lt
    have qg : q ≠ g := fun k => by subst k; linarith
    refine ⟨q, ⟨⟨P.foll.1, P.foll.2, fq⟩, ⟨P.own.1, P.own.2, oq⟩, ⟨qf, qg⟩, P.ne⟩, ⟨low', by rw [hy, rg]; exact M.low⟩, .inl rest, ⟨⟨by linarith, dr⟩, a1, a2⟩,
      .inr ⟨disc _ (.inl ul.symm) (off' q hq).1 nq, .inl (disc _ (.inr (by rw [al, hy])) (off' q hq).2 (by rw [hy]; exact ne))⟩⟩
  push Not at str
  left
  by_cases rel : ∃ q, W q ∧ (plc r α c (t + 1) q).2 < H ∧ plc r α c (t + 1) l = pt r α c b H q
  · -- `l` has arrived at the signal point for `q`: `q` waits no more
    obtain ⟨q, hq, dr, ar⟩ := rel
    obtain ⟨⟨fq, oq, lt⟩, ⟨⟨a1, a2⟩, a3, a4⟩⟩ := old' q hq
    obtain ⟨S, Od⟩ := serve_high ord' (F fq) (by rw [up_at hq])
    have h := release tn S Od L (F fq) (by rw [C fq]; exact oq) (by rw [up_at hq]) (by rw [ul, pt_eq D fq ((C fq).trans (D.column (t + 1) fq).symm)]; exact ar) (a1.trans_le a3) a4 a1.le a3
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
    refine ⟨fun j => W j ∧ j ≠ q, ⟨by rw [vx, vy]; exact h, fun j hj => ⟨(old' j hj.1).1, (old' j hj.1).2, fun dj => ?_⟩, fun j hj => top' j hj.1, low', fun j hj => off' j hj.1, far', home', band'⟩, fun j hj => hj.1⟩
    exact absurd (pt_inj D tm (old' j hj.1).1.1 (old' j hj.1).1.2.1 fq oq ((str j hj.1 dj).symm.trans (str q hq dr))) hj.2
  push Not at rel
  exact ⟨W, ⟨ord', fun q hq => ⟨(old' q hq).1, (old' q hq).2, fun d => ⟨by rw [hy]; exact str q hq d, rel q hq d⟩⟩, top', low', off', far', home', band'⟩, fun _ h => h⟩

/-- **One event.** -/
theorem Moor.next (M : Moor r α c b b' l l' f g H W t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Two r α c b f g) :
    (∃ W' : Fin w.1.n → Prop, Moor r α c b b' l l' f g H W' (t + 1) ∧ ∀ q, W' q → W q ∧ ((plc r α c t q).2 < H → (plc r α c (t + 1) q).2 < H)) ∨
      Gone r α c b b' l l' g H (t + 1) ∨ ∃ q, Strand r α c b H l f g q (t + 1) := by
  rcases SevenLastCaseOne.event O.duo t with ⟨i, hi, -, hx, hoth⟩ | ⟨β, hβ, hx, hy⟩
  · exact .inl ⟨W, M.look O ht A P hi hoth, fun q hq => ⟨hq, fun h => by rw [hx]; exact h⟩⟩
  · refine (M.move O A P hβ hx hy).imp (fun ⟨W', M', h⟩ => ⟨W', M', fun q hq => ⟨h q hq, fun dr => ?_⟩⟩) id
    obtain ⟨-, ⟨-, a3, -⟩, -⟩ := M.old q (h q hq)
    have k : (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β q * ((tgt r α c t q).2 - (plc r α c t q).2) := by rw [hx]; rfl
    rw [k]; nlinarith [(hβ q).1]

/-- **`Moor` is over in time**: `3 + goneEpochs` epochs. -/
theorem moor_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (P : Two r α c b f g) (M : Moor r α c b b' l l' f g H W s)
    (hE : r.EpochsBetween (3 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨v₃, E, hE⟩ := epochs_add 3 hE
  obtain ⟨v₁, E₁, E⟩ := epochs_add 1 (b := 2) E
  obtain ⟨v₂, E₂, E₃⟩ := epochs_add 1 (b := 1) E
  obtain ⟨u₁, E₁, k₁⟩ := E₁
  obtain ⟨u₂, E₂, k₂⟩ := E₂
  obtain ⟨u₃, E₃, k₃⟩ := E₃
  have k₁ : u₁ ≤ v₁ := k₁
  have k₂ : u₂ ≤ v₂ := k₂
  have k₃ : u₃ ≤ v₃ := k₃
  have s1 := E₁.1.trans k₁
  have s2 := E₂.1.trans k₂
  have s3 := E₃.1.trans k₃
  have vT := epochs_le hE
  have all : ∀ τ, s ≤ τ → τ ≤ v₃ → ∃ W' : Fin w.1.n → Prop, Moor r α c b b' l l' f g H W' τ ∧ (∀ q, W' q → ∀ a, s ≤ a → a < τ → r.Looks a q → (plc r α c τ q).2 < H) ∧
      ∀ a, v₁ ≤ a → a < τ → r.Looks a l → ∀ q, ¬ W' q := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨W, M, fun _ _ a h1 h2 => absurd h2 (not_lt.2 h1), fun a h1 h2 => absurd h2 (not_lt.2 (s1.trans h1))⟩
    | succ τ h1 ih =>
      intro hv
      obtain ⟨V, K, d1, d2⟩ := ih (by omega)
      rcases K.next O (by omega) A P with ⟨V', K', h⟩ | G | ⟨q, S⟩
      · refine ⟨V', K', fun q hq a a1 a2 ha => (h q hq).2 ?_, fun a a1 a2 ha q hq => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
          · exact d1 q (h q hq).1 a a1 a2 ha
          · rw [← (D.look ha).1]; exact (K.old q (h q hq).1).2.1.1.2
        · rcases Nat.lt_succ_iff_lt_or_eq.1 a2 with a2 | rfl
          · exact d2 a a1 a2 ha q (h q hq).1
          · obtain ⟨v, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₁ q
            obtain ⟨k1, k2⟩ := (K.old q (h q hq).1).2.2 (d1 q (h q hq).1 v x1 (by omega) x3)
            exact k2 ((D.look ha).1.symm.trans k1)
      · exact (gone_ends O hB hN hJ P.foll.2 G (epochs_earlier hv hE)).elim
      · exact (strand_ends O hB hN hJ A S (epochs_earlier hv hE)).elim
  obtain ⟨u, x1, x2, x3, -⟩ := SevenLooseCut.next_look D E₂ l
  obtain ⟨v, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E₃ l'
  obtain ⟨V, K, -, d2⟩ := all v (by omega) (y2.le.trans k₃)
  have no := d2 u x1 (by omega) x3
  have ex : up r α c H V v = plc r α c v := funext fun j => up_of (no j)
  have ey : aim r α c H l' V v = tgt r α c v := funext fun j => by
    by_cases h : j = l'
    · subst h; rw [aim_end (no _), (D.look y3).1]
    · exact aim_of (no j) h
  have h := K.ord
  rw [ex, ey] at h
  exact O.opn v (by omega) (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay v).framed, fun _ _ hp => (K.team D).lead_near hp, H, h⟩))

/-! ## 5. The condition on one state -/

/-- **Tied**: both leaders rest at their ends at the height `H`; `f`, `g` are a pair of the half of `l`; the places fit the service on `H`; the followers of the half of `l'` are on their rows; and every old target
is that of a follower of the half of `l`, nearer to the base than `f`, that is still on `H`, and is strictly between its row and `H`.  Any number of followers may have such a target. -/
structure Tied (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f g : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  pair : Pair r α c b H t f g
  ends : (plc r α c t l = (b, H) ∧ tgt r α c t l = (b, H)) ∧ plc r α c t l' = (b', H) ∧ tgt r α c t l' = (b', H)
  fits : Serve w.1.col (plc r α c t) (plc r α c t) H ∧ Ord w.1.col (plc r α c t) (plc r α c t) H
  far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c t q).2 = rowOf w.1.col H q
  old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → (Own b (plc r α c 0 q).1 ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 f).1 - b|) ∧
    (plc r α c t q).2 = H ∧ rowOf w.1.col H q < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H

theorem pair_two (P : Pair r α c b H t f g) : Two r α c b f g := by
  refine ⟨P.foll, P.own, fun k => ?_⟩
  have h1 := P.rest.1.1
  have h2 := P.rest.2.1
  rw [k] at h1
  linarith [rowOf_le w.1.col H g]

theorem Tied.moor (S : Tied r α c b b' l l' f g H t) (D : Duo r α c e b b' l l') : Moor r α c b b' l l' f g H (fun q => Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q) t := by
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
  have ng : ((b, H) : ℝ × ℝ) ≠ pt r α c b H g := fun k => by
    have h := (SevenRowGroups.sig_point (Ξ := H) D.n5 D.even (D.lead 0).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells 0) S.pair.foll.2⟩ S.pair.own.2 S.pair.foll.2.foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) (w.1.col g))).1
    have k' : (b, H) = sig w.1.n (palette w.1.col).card b H (plc r α c 0 g).1 (rk (palette w.1.col) (w.1.col g)) := k
    rw [← k'] at h
    exact h.ne (offs_base D.b0)
  refine ⟨by rw [ex, ey]; exact ⟨.inl S.fits, SevenSeenService.serve_notLow tm S.fits.1⟩, fun q hq => ?_, fun _ _ => S.pair.rest.1.1, S.pair.rest.2.1, fun _ _ => by rw [e1, e2]; exact ⟨ng, ng⟩, S.far, ⟨e3, .inl e4⟩, ?_⟩
  · obtain ⟨⟨o, lt⟩, x, y1, y2⟩ := S.old q hq.1 hq.2
    exact ⟨⟨hq.1, o, lt⟩, ⟨⟨y1, y2⟩, by rw [x]; exact y2.le, x.le⟩, fun h => absurd x h.ne⟩
  · rw [e1, e2]
    exact ⟨⟨(offs_base D.b0).le, (offs_base D.b0).le⟩, by simp, by simp⟩

/-- **A `Tied` state is over in time**: `3 + goneEpochs` epochs, the leaders `Apart`. -/
theorem tied_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Tied r α c b b' l l' f g H s) (hE : r.EpochsBetween (3 + goneEpochs J N) s T) : False :=
  moor_ends O hB hN hJ A (pair_two S.pair) (S.moor O.duo) hE

/-- **`Core` with a pair, `l` not inside**: `Tied`, if the followers of the half of `l'` are on their rows and the old targets are as `Tied` says. -/
theorem core_tied (h : Core r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1)
    (far : ∀ q, Fo r α c q → Own b' (plc r α c 0 q).1 → (plc r α c t q).2 = rowOf w.1.col H q)
    (old : ∀ q, Fo r α c q → tgt r α c t q ≠ plc r α c t q → (Own b (plc r α c 0 q).1 ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 f).1 - b|) ∧
      (plc r α c t q).2 = H ∧ rowOf w.1.col H q < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) : Tied r α c b b' l l' f g H t := by
  have D := O.duo
  obtain ⟨⟨e1, e2⟩, ⟨⟨hl, hS⟩, e3, -⟩, -⟩ := h.pending O ht P h0 z0
  have tm : Team (plc r α c t) w.1.col e := SevenLastMono.team_in D (by rw [e1]; exact (offs_base D.b0).le) (by rw [e3]; exact (offs_base D.b0').le)
  refine ⟨P, ⟨⟨e1, e2⟩, e3, (D.look hl).1.trans e3⟩, ?_, far, old⟩
  obtain ⟨a, ha, -, X, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) (by rw [e3])).1
    rw [e3] at top
    have top : H = X := top
    subst top
    exact SevenSeenService.serve_of tm (D.lead' t) hI
  · have h1 := near_final D (D.lead' t) hF P.foll.1
    have h2 := near_final D (D.lead' t) hF P.foll.2
    rw [P.rest.1.1] at h1
    rw [P.rest.2.1] at h2
    exact (pair_clash h1 h2).elim

/-! ## 6. The residual -/

/-- **`Pulp` without `Tied` states**: the new part `free` is a condition on the state at `t` alone. -/
structure Cord (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t T : ℕ) : Prop where
  pulp : Pulp r α c b b' l l' H t T
  free : Apart r α c l l' → ∀ y f g, ¬ Tied r α c b b' l l' f g y t ∧ ¬ Tied r α c b' b l' l f g y t

theorem pulp_later (h : Pulp r α c b b' l l' H t σ) (σT : σ ≤ T) : Pulp r α c b b' l l' H t T :=
  ⟨h.pith, h.clear, fun A y i g j => ⟨fun S => (h.met A y i g j).1 S |>.imp fun _ k => ⟨k.1, k.2.1.trans σT, k.2.2⟩, fun S => (h.met A y i g j).2 S |>.imp fun _ k => ⟨k.1, k.2.1.trans σT, k.2.2⟩⟩⟩

/-- **From `Pulp`**: over in time, or `Cord` at the same time. -/
theorem pulp_cord (h : Pulp r α c b b' l l' H t σ) (σT : σ ≤ T) (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (3 + goneEpochs J N) t T) : Cord r α c b b' l l' H t T :=
  ⟨pulp_later h σT, fun A _ _ _ => ⟨fun S => tied_ends O hB hN hJ A S hE, fun S => tied_ends O.symm hB.symm hN hJ (SevenLastHomeOutHalf.apart_symm A) S hE⟩⟩

/-- **What a `Cord` with a pair is**, the leaders `Apart`, `l` not inside: some follower of the half of `l'` is off its row, or some old target is not one of a follower of the half of `l` that waits on `H`, nearer to
the base than `f`, with the target strictly between its row and `H`. -/
theorem Cord.why (h : Cord r α c b b' l l' H t T) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (P : Pair r α c b H t f g) (h0 : 0 ≤ offs b (plc r α c t l).1) (z0 : 0 ≤ offs b (tgt r α c t l).1) :
    (∃ q, Fo r α c q ∧ Own b' (plc r α c 0 q).1 ∧ (plc r α c t q).2 ≠ rowOf w.1.col H q) ∨
    ∃ q, Fo r α c q ∧ tgt r α c t q ≠ plc r α c t q ∧ ¬ ((Own b (plc r α c 0 q).1 ∧ |(plc r α c 0 q).1 - b| < |(plc r α c 0 f).1 - b|) ∧
      (plc r α c t q).2 = H ∧ rowOf w.1.col H q < (tgt r α c t q).2 ∧ (tgt r α c t q).2 < H) := by
  by_contra no
  rw [not_or] at no
  refine (h.free A H f g).1 (core_tied h.pulp.pith.core O ht P h0 z0 (fun q hq oq => ?_) fun q hq hne => ?_)
  · by_contra k; exact no.1 ⟨q, hq, oq, k⟩
  · by_contra k; exact no.2 ⟨q, hq, hne, k⟩

/-- `PulpLeft` with `Cord` in place of `Pulp`. -/
def CordLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧ (Rising r α c b b' l l' H τ ∨ Lift r α c b' b l' l H τ ∨ Cord r α c b b' l l' H τ T)

theorem CordLeft.left (h : CordLeft r α c b b' l l' H s T) : PulpLeft r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun h => h.imp id Cord.pulp⟩

theorem cordLeft_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : PulpLeft r α c b b' l l' H s σ) (hE : r.EpochsBetween (3 + goneEpochs J N) σ T) : CordLeft r α c b b' l l' H s T := by
  have σT := epochs_le hE
  rcases h with ⟨τ, h1, h2, h3⟩ | ⟨τ, h1, h2, h3 | h3 | h3⟩
  · exact .inl ⟨τ, h1, h2.trans σT, h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inl h3⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inl h3)⟩
  · exact .inr ⟨τ, h1, h2.trans σT, .inr (.inr (pulp_cord h3 σT O hB hN hJ (epochs_earlier h2 hE)))⟩

/-- **`OutPulp` with `Cord` in place of `Pulp`.** -/
structure OutCord (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CordLeft r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T)

/-- **`OutCord` is contained in `OutPulp`.** -/
theorem OutCord.outPulp (h : OutCord r α c b b' l l' X t T) : OutPulp r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, k3.left⟩⟩, h4⟩) id⟩

theorem outCord_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : OutPulp r α c b b' l l' X t σ) (hE : r.EpochsBetween (3 + goneEpochs J N) σ T) : OutCord r α c b b' l l' X t T := by
  have σT := epochs_le hE
  obtain ⟨u, ρ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, ρ, ⟨h1, h2, h3.trans σT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, cordLeft_of O hB hN hJ k3 hE⟩⟩, h6⟩
  · exact .inr ⟨H, h5, h6, τ, h7, h8.trans σT, h9⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutCord`, or `InLess` as it is. -/
def HomeCord (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutCord r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`HomeCord` is contained in `HomePulp`.** -/
theorem HomeCord.homePulp (h : HomeCord r α c b b' l l' t T) : HomePulp r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp OutCord.outPulp id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeCord` for one of the leaders.  Up to `T₂` as in `over_or_homePulp`, then `3 + goneEpochs` epochs. -/
theorem over_or_homeCord {T₁ T₂ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween ((((((SevenLastHomeOutSpoilt.allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1) +
      SevenLastHomeOutStain.lateEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) +
      ripeEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + SevenLastHomeOutRipe.rindEpochs J N (SevenStartEnds.size δ w.1)) + crustEpochs J N (SevenStartEnds.size δ w.1)) + coreEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α))) + goneEpochs J N) t T₁)
    (hE₂ : r.EpochsBetween (1 + goneEpochs J N) T₁ T₂) (hE₃ : r.EpochsBetween (3 + goneEpochs J N) T₂ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCord r α c b b' l l' t T ∨ HomeCord r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homePulp D n8 hF hB hN hJ K st first St home home' off hE₁ hE₂ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₃), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => outCord_of O hB hN hJ h hE₃) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => outCord_of O.symm hB.symm hN hJ h hE₃) id⟩)

end SevenLastHomeOutPithMeets

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
