module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsAfter

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: old targets of followers, and leaders that are `Apart`, once `l'` has been at its end for one or two epochs

Hub task 8145, after 8130 (`SevenLastHomeOutMeetsAfter.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: no item of 8130 is closed.**  Item (3), the leaders `Apart` with `l` inside, is cut to one state, `NearMeetsColoursHalt`, or a later `Jammed` state (7979), **if two epochs are over since `l'` came to its end**.
In items (1) and (2), the service views, the old targets of the followers are bounded, **if one epoch is over since then**.  Items (4) and (5) are not touched.

`l'` rests at its end `(b', H)` (`AtEnd`), and its half holds `H` (`HalfHolds`), from `s` on.  `Apart`: the leaders have one colour, and no follower has it.  *Inside*: with a negative distance `offs` outside the base column.  `Free`: neither leader is inside, place and target.  `κ` is the number of colours.
*Stand*: the half of `l'` holds `H` and `l'` is `Beneath` its home line (`NearMeetsColoursStand`); so `l'` is not inside.

## Results

1. **`nearMeetsColours_pend`, for items (1) and (2)**, any number of colours, leaders `Apart` or not: `l'` is at its end and its half holds `H` from `s` to `v`, and an epoch is over from `s` to `v`.  Then every follower has at `v` a target at most `1/2` from its place;
   or it is one of the half of `l`, and its target is not above its place and not more than `κ + 5/6` below `H` (`NearMeetsColoursPend`).  In the half of `l'` only the first occurs (`NearMeetsColoursPend.near`).
2. **`nearMeetsColours_rows`**: the leaders are `Apart`, *Stand* holds from `s` to `u`, and two epochs are over.  If a leader has a final view at `u` and `l` is strictly inside, all followers rest on their rows and `l` is `Held`.  In an open run this does not occur (`rows_end`, 7939).
3. **`nearMeetsColours_final`**: so with any final view at such a look neither leader is inside, or the state is **`NearMeetsColoursHalt`**: `l'` looks with this view from its base column, not above `H`; `l` is on its base column, not above `H`, with its target strictly inside and not above `H`.
4. **`nearMeetsColours_sunk`**: if after two epochs the target of `l'` is `Below` its home line, then some time later neither leader is inside, or the state is `NearMeetsColoursHalt`.
5. **`nearMeetsColours_apart`, item (3)**: `l'` leaves its end at `v`, the leaders `Apart`, and two epochs are over since it is there.  Then a `Jammed` state comes in time, or a `NearMeetsColoursHalt` state, at `v` or later.
6. **The residual** (`nearMeetsColours_over_or_out`, and `nearMeetsColours_over_or_home` for case B with both leaders home): over in time, or `NearMeetsColoursOut`: `NearMeetsAfterOut` (a field), and `l'` leaves its end only as in **`NearMeetsColoursLeaves`**: as in 8130, with results 1 and 5 at the first look at which it leaves.
   It is contained in the one of 8130.  The start is asked to be open for `nearMeetsColoursEpochs` epochs after `T₁`, which is more than in 8130.

## Why

* **Old targets.**  After one epoch every follower has looked while `l'` was at `(b', H)`.  If the leader of its half is not inside, the follower goes home or to a row at most `1/4` away (`look_half`, 7844).  If `l` is strictly inside and calls it, the level of the service is not below `H` (`gate_in`, 7939), and the follower goes down to its row under this level at most.
* **`l` strictly inside at a final view.**  `H` is the row of a follower of the half of `l'`, so the level of the final phase is at least `3/2` above `H`, and `l` is above `H`.  After its first look `l` is not above `H`, or not inside, or goes outwards and not down (`Lane`, `High`); so it has been strictly inside and above `H` for one epoch, and in this time no follower gets a new height (`nearMeetsColours_still`).
* **`l'` below its line.**  While no final view helps, `l'` sees no home line for `H` and no service (`nearMeetsColours_top`), so it stays below its line by bad views; `l` too has only bad views then, and comes out by them (`good_or_column`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with the time of the statement up to `T`.
*Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Frame* is `hF : IsFrame` at the start.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Apart* is `A : Apart` and *Hues* is `hu : Hues` (followers of two colours).  *Trio* is `C : Trio` (three followers `g`, `k`, `q` of the half of `l'`) and *Holds* is `F : Holds` (they hold `H`).  *Lead* is `hp : Leads` (`p` is a leader), *Final* is `hI : InFinal` (`p` sees a final phase of level `X`).
*Stand* is `S` (as above, at `t`, or at all times from `s` on up to the time of the statement).
*Epochs* is `hE₁` (`nearMeetsLeftAll` epochs from `t` to `T₁`) and `hE₂` (`nearMeetsColoursEpochs` from `T₁` to `T`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsColours_over_or_home`** | Duo, Eight, Frame, Low, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Epochs | PROVED: over up to `T`, or `NearMeetsColoursHome` for one of the two leaders |
| **`nearMeetsColours_over_or_out`** | Duo, Eight, Frame, Low, Rooted, Epochs, Home, Read, `h : OutLeft` | PROVED: over up to `T`, or `NearMeetsColoursOut` |
| `nearMeetsColours_out_of`, `nearMeetsColours_home_of` | Open, Eight, Low, `h` (`NearMeetsAfterOut`, `NearMeetsAfterHome`), `hE` (`nearMeetsColoursEpochs` from `T₁` to `T`) | PROVED: `NearMeetsColoursOut`, `NearMeetsColoursHome` |
| `NearMeetsColoursOut.after` (a field); `NearMeetsColoursHome.nearMeetsAfterHome` | the residual `h` | PROVED: the one of 8130 |
| **`nearMeetsColours_leaves`** | Open, Eight, Low, `h : NearMeetsAfterOut`, `h1 : AtEnd` and `h2 : HalfHolds` at `s`, `hx : x ≤ T₁`, `k : NearMeetsAfterLeaves` from `s` on before `x`, `hE` (`nearMeetsColoursEpochs` from `T₁` to `T`) | PROVED: `NearMeetsColoursLeaves` |
| `NearMeetsColoursLeaves.nearMeetsAfterLeaves` | `h : NearMeetsColoursLeaves` | PROVED: the one of 8130 |
| **`nearMeetsColours_apart`** | Open, Eight, Low, Hues, `hl` (`l'` looks at `v`), `S : HalfHolds` at `s`, `stay` (`AtEnd` from `s` to `v`), `E` (two epochs from `s` to `v`), `A : NearMeetsServedApart` at `v`, `hv : v + 1 ≤ T₁`, `hE` (`nearMeetsColoursOutEpochs` from `v + 1` to `T₁`), `hE₁`, `hE₂` (`rowsEpochs`, `jarredEpochs` from `T₁` to `T`) | PROVED: a `Jammed` state from `v` on up to `T`, or `NearMeetsColoursHalt` from `v` on up to `T₁` |
| `nearMeetsColours_served_low` | Duo, `hl` (`l'` looks at `v`), `h : AtEnd` at `v`, `hS : Snd` (a good view), `no` (not one of a final phase), `h1` (the new target is on the base column) | PROVED: the new target is at the height `H` |
| **`nearMeetsColours_sunk`** | Open, Eight, Low, Apart, Hues, Trio, Stand up to `v`, `E` (two epochs from `s` to `v`), `low` (the target of `l'` at `v` is `Below`), `hE` (`nearMeetsColoursOutEpochs` from `v` to `T₁`), `hE₁` (`rowsEpochs` from `T₁` to `T`) | PROVED: `Free` or `NearMeetsColoursHalt` at some time from `v` to `T₁` |
| **`nearMeetsColours_final`** | Open, Eight, Low, Apart, Hues, Trio, Stand up to `u`, `E` (two epochs from `s` to `u`), `out` (the target of `l'` is not inside), Lead, `hl` (`p` looks at `u`), `hS : Snd`, `ha` (`a` is a colour of the team), Final, `hE` (`rowsEpochs` from `u` to `T`) | PROVED: `Free` or `NearMeetsColoursHalt` at `u` |
| **`nearMeetsColours_rows`** | Open, Eight, Apart, Hues, Trio, Stand up to `u`, `E` (two epochs from `s` to `u`), `out`, Lead, `z'` (`l'` is not inside), Final, `z` (`l` is strictly inside) | PROVED: `Rows` under `X` at `u` |
| **`nearMeetsColours_pend`** | Open, Trio, `S` (Holds and `l'` at `(b', H)`, from `s` to `v`), `E` (one epoch from `s` to `v`), `hi` (`i` is a follower) | PROVED: `NearMeetsColoursPend` at `v` |
| `NearMeetsColoursPend.near` | Duo, `h : NearMeetsColoursPend`, `hf` (the follower is one of the half of `l'`) | PROVED: at most `1/2` |
| `nearMeetsColours_pend_look`, `nearMeetsColours_pend_next` | Open, Trio, Holds and `h` (`l'` at `(b', H)`) at `t`, `hi` (a follower); the first: `hl` (it looks at `t`); the second: `P : NearMeetsColoursPend` at `t` | PROVED: `NearMeetsColoursPend` at `t + 1` |
| `nearMeetsColours_still` | Open, Eight, Stand at `t`, `z`, `up` (`l` strictly inside and above `H`), `hi`, `hl` (a follower looks at `t`) | PROVED: its new target has the height of its place |
| `nearMeetsColours_look` | Open, Apart, Hues, Trio, Stand at `t`, `hl` (`l` looks at `t`) | PROVED: `Lane` or `High` at `t + 1` |
| `nearMeetsColours_lane`, `nearMeetsColours_track` | Open, Apart, Hues, Trio, Stand at `t`, `L` (`Lane`; `Lane` or `High`, at `t`) | PROVED: the same at `t + 1` |
| `nearMeetsColours_top` | Duo, `tm : Team` at `t`, `hg`, `gH` (a follower at the height `H`), Lead, `hI : InService` of level `X`, `home'` (`l'` on its base column) | PROVED: `l'` is at the height `X`, and `H ≤ X` |
| `nearMeetsColours_inside` | Duo, `tm : Team` at `t`, Lead, Final, `z` (`l` strictly inside) | PROVED: all followers are on their rows, and `l` is in the box of a signal point |
| `nearMeetsColours_row` | Duo, Trio, Holds at `t`, Lead, Final | PROVED: `H` is the row of `g` under `X` |
| `nearMeetsColours_top_eq`, `nearMeetsColours_top_ge`, `nearMeetsColours_mix`, `nearMeetsColours_mix'` | as stated | PROVED: arithmetic |
| `NearMeetsColoursStand`, `NearMeetsColoursLane`, `NearMeetsColoursHigh`, `nearMeetsColoursTop`, `NearMeetsColoursPend`, `NearMeetsColoursHalt`, `nearMeetsColoursOutEpochs`, `nearMeetsColoursEpochs`, `NearMeetsColoursLeaves`, `NearMeetsColoursOut`, `NearMeetsColoursHome` | | DEFINED |

No theorem is only stated.  All of this is proof; no simulation, no search and no other computation was run for this file.  The accepted files are not changed.

**Not covered.**

* **Leaving soon.**  If `l'` leaves its end before one epoch is over since `s`, result 1 says nothing, and before two epochs are over result 5 says nothing; then all is as in 8130.
* **Items (1) and (2), what follows `NearMeetsAfterServed`**: it is not shown to be over in time, neither for three colours or more nor for two colours with a state that is not `Strayed` with `Kin`.  After one epoch the targets are bounded by result 1, no more: they may still be wrong, in both halves, for any number of followers, and the way of `l` is not bounded.
  With two colours open are, as in 8130: more than `n - 6` wrong targets; a wrong target of a follower that is not on its own row; one above the place, or less than `1/2` below it, or `3/2` or more (with the bounds of result 1); the leader of its half has its colour; `Kin` fails; the leader `l` with a way that is no `RightLead`, but for the target `Below` its line while its half holds `H`.
* **Item (3), the leaders `Apart` with three colours or more**: **`NearMeetsColoursHalt`**, neither excluded nor reached by a run; and **`Jammed`**, which is not shown to be over in time.  The later reductions of `Jammed` (7998, 8022, 8042, 8061, 8081, 8100) are not joined, because of the bound on the imports.
* **Item (4), `l'` rests at its end for ever**: nothing new.  A homecoming on `H` seen from the end is part of this case.
* **Item (5), `n = 8` with an old target at `t`** (`NearMeetsViewOld`) without `HalfHolds` at `σ`: nothing new; `LowReads` is not excluded there.
* **`NearMeetsEnd`**, `l'` going straight down: only up to the `Jammed` state of 8130.  It is not known whether `NearMeetsServedAt` or `NearMeetsAfterServed` arises at `NearMeetsCome`.
* The later reductions of `HalfAway` beyond `Strayed`, of `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** are taken over as they are.
* **Strictness is not proved**: the new residuals are contained in the old ones, and what they take out does not occur in an open run; but no run is given that has the old residual and not the new one.
* `NearMeetsColoursPend` and `NearMeetsColoursHalt` are conditions on one state.  `NearMeetsColoursLeaves` names the time from `s` to `v` and later states, and it keeps all of `NearMeetsAfterLeaves`, `NearMeetsAfterApart` at `v + 1` too; so `NearMeetsColoursOut` as a whole is not a condition on one state.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsColoursHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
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

namespace SevenLastHomeOutMeetsColours

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenRowGroups (offs_base sig_point)
open SevenReturns (offs_mix offs_inj)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenInside (seenBy mem_seenBy)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutBack (look_out look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds AtEnd)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalf (Free rest_after)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutStale (half_or own_at)
open SevenLastHomeOutHalfWrong (tgt_keep)
open SevenLastHomeOutAjar (Pt Rows Held rows_end rows_look break_level snd_no_home third_in pt_at gate_in rowsEpochs)
open SevenLastHomeOutJarred (Jammed)
open SevenLastHomeOutNearMeetsLeft (nearMeetsLeftAll)
open SevenLastHomeOutMeetsServed
open SevenLastHomeOutMeetsAfter

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g k q i p : Fin w.1.n}
  {s t u v x T T₁ N J : ℕ} {H B X β : ℝ} {a : Fin w.1.m}

/-! ## 1. Views while a follower rests on `H` -/

/-- The trio of the half of `b'` holds `H`, and `l'` is `Beneath` its home line. -/
def NearMeetsColoursStand (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (g k q l' : Fin w.1.n) (t : ℕ) : Prop :=
  Holds r α c H g k q t ∧ Beneath b' H (plc r α c t l')

/-- **In a final view of any leader `H` is exactly a row**, that of `g`. -/
theorem nearMeetsColours_row (D : Duo r α c e b b' l l') (C : Trio r α c b' g k q) (F : Holds r α c H g k q t) (hp : Leads (plc r α c t) β p)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) : H = row X (rk (palette w.1.col) (w.1.col g)) := by
  have near : ∀ f, Fo r α c f → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := fun f hf => SevenLastHomeOutFalse.gap_final D hp hI hf
  have cq : w.1.col q = w.1.col g := by_contra fun ne => by
    have M := mark_of C F ne
    exact M.2.2.1 (SevenLastHomeOutLess.one_hue (near _ M.1) (near _ M.2.1) M.2.2.2)
  obtain ⟨⟨ck, -⟩, d1, d2⟩ := C.kind.resolve_left fun h' => h'.1 cq
  obtain ⟨hg, hk, hq⟩ := C.foll
  have nl : ∀ {i}, Fo r α c i → i ≠ p := fun hi h' => D.inner t hi β hp.1 (h' ▸ hp.2)
  refine F.1.1.symm.trans ?_
  by_contra hne
  have hne' : SevenSeenInside.lev w.1.col (plc r α c t) g ≠ X := fun h' => hne (by unfold SevenSeenInside.lev at h'; unfold row; linarith)
  obtain ⟨γ, j, hj, -, cl, -⟩ := SevenSeenInside.final_off hI (D.inner t hg) (nl hg) hne'
  have col : ∀ {i}, Fo r α c i → (plc r α c t i).1 = (plc r α c 0 i).1 := fun hi => D.column t hi
  rcases D.third hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have h1 := cl q (nl hq) (D.inner t hq) cq
    rw [col hg, col hq] at h1
    exact absurd (SevenLastHomeOutCalled.farther D hg hq d2) (not_lt.2 h1)
  · have h1 := cl k (nl hk) (D.inner t hk) ck
    rw [col hg, col hk] at h1
    exact absurd d1 (not_lt.2 h1)

/-- **A final view of any leader with `l` strictly inside**: all followers are exactly on their rows, and `l` is in the box of the signal point for a follower of its half. -/
theorem nearMeetsColours_inside (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (z : offs b (plc r α c t l).1 < 0) :
    (∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f) ∧ ∃ d, InHalf r α c b d ∧ SevenLastHomeOutAjar.Box b X (Pt r α c b X d) (plc r α c t l) := by
  have off : (plc r α c t l).1 ≠ b := fun k => by rw [k, offs_base D.b0] at z; exact lt_irrefl _ z
  have nl : ∀ {i}, Fo r α c i → i ≠ p := fun hi h' => D.inner t hi β hp.1 (h' ▸ hp.2)
  rcases hI.2 b (D.lead t).1 _ (Finset.mem_image_of_mem (fun j => (plc r α c t j, if j = p then a else w.1.col j)) (Finset.mem_univ l)) (D.lead t).2 with
    ⟨-, k, -⟩ | k | ⟨k, -⟩ | ⟨k, R⟩
  · exact absurd k off
  · exact absurd (congrArg Prod.fst k) off
  · exact absurd k off
  refine ⟨fun f hf => k _ (mem_seenBy (nl hf)) (D.inner t hf).foll, ?_⟩
  rcases R with (h | ⟨q, hq, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩) | ⟨-, h, -⟩
  · exact absurd (congrArg Prod.fst h) off
  swap
  · exact absurd h off
  obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hq
  have hd := nearMeetsServed_fo D tm hf
  have hdb : InHalf r α c b d := ⟨hd, by rw [← D.column t hd]; exact ho⟩
  refine ⟨d, hdb, ?_⟩
  obtain ⟨p1, p2, -, -⟩ := SevenLastHomeOutStale.sig_facts (H := X) D hdb
  have e3 : sigOf w.1.n (palette w.1.col) b X (plc r α c t d, if d = p then a else w.1.col d) = Pt r α c b X d := by
    rw [ite_eq_right (nl hd), ← pt_at D hd (t := t)]; rfl
  have e1 : (plc r α c t l).1 - b = s * ((sigOf w.1.n (palette w.1.col) b X (plc r α c t d, if d = p then a else w.1.col d)).1 - b) := e1
  have e2 : (plc r α c t l).2 - X = s * ((sigOf w.1.n (palette w.1.col) b X (plc r α c t d, if d = p then a else w.1.col d)).2 - X) := e2
  rw [e3] at e1 e2
  have : plc r α c t l = onWay b X (Pt r α c b X d) s := Prod.ext (by show _ = b + _; linarith) (by show _ = X + _; linarith)
  rw [this]
  exact SevenLastHomeOutAjar.Box.ray D.b0 p1.le p2.le s0 s1

/-- A service view is one of a level that no resting follower is above; so `l'` on its base column is not below `H`. -/
theorem nearMeetsColours_top (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hg : Fo r α c g) (gH : (plc r α c t g).2 = H) (hp : Leads (plc r α c t) β p)
    (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) (home' : (plc r α c t l').1 = b') : (plc r α c t l').2 = X ∧ H ≤ X := by
  refine ⟨(SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1, ?_⟩
  rw [← gH]
  rcases ((SevenSeenService.serve_of tm hp hI).1.foll g (D.inner t hg).foll).2 with ⟨-, h | h⟩ | ⟨-, -, h, -⟩
  · exact h.le
  · rw [h]; linarith [rowOf_le w.1.col X g]
  · exact h

/-! ## 2. The heights of `l` -/

/-- **`l` has place and target not above `H`, or neither of them inside.** -/
def NearMeetsColoursLane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).2 ≤ H ∧ (tgt r α c t l).2 ≤ H) ∨ (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1)

/-- **`l` is strictly inside and above `H`**, and its target is outwards from its place and not lower, level with it or at most at `Y`; or both are at most `3/4` above `H`. -/
def NearMeetsColoursHigh (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H Y : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  offs b (plc r α c t l).1 < 0 ∧ H < (plc r α c t l).2 ∧
    ((offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1 ∧ (plc r α c t l).2 ≤ (tgt r α c t l).2 ∧ ((tgt r α c t l).2 = (plc r α c t l).2 ∨ (tgt r α c t l).2 ≤ Y)) ∨
      ((plc r α c t l).2 ≤ H + 3 / 4 ∧ (tgt r α c t l).2 ≤ H + 3 / 4))

/-- The height `X` under which `H` is the row of `g`. -/
def nearMeetsColoursTop (w : SepWorld) (g : Fin w.1.n) (H : ℝ) : ℝ := H + (rk (palette w.1.col) (w.1.col g) + 1 / 2)

theorem nearMeetsColours_top_eq (h : H = row X (rk (palette w.1.col) (w.1.col g))) : X = nearMeetsColoursTop w g H := by
  unfold nearMeetsColoursTop; unfold row at h; linarith

theorem nearMeetsColours_top_ge (H : ℝ) (g : Fin w.1.n) : H + 3 / 2 ≤ nearMeetsColoursTop w g H := by
  have h : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
  unfold nearMeetsColoursTop; linarith

/-- **A look of `l`.** -/
theorem nearMeetsColours_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : NearMeetsColoursStand r α c b' H g k q l' t) (hl : r.Looks t l) :
    NearMeetsColoursLane r α c b H l (t + 1) ∨ NearMeetsColoursHigh r α c b H (nearMeetsColoursTop w g H) l (t + 1) := by
  have D := O.duo
  have hg := C.foll.1
  have gH := S.1.1.1
  have eP : plc r α c (t + 1) = plc r α c t := (D.look hl).2.1
  have hT := (D.look hl).2.2
  unfold NearMeetsColoursLane NearMeetsColoursHigh
  rw [eP]
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H', hH⟩ := hH
    exact .inl (.inr ⟨(hH.2.1 b l (D.lead t)).1.1, (look_home D.symm hl hH).1.1.1⟩)
  by_cases hS : Snd w.1.col (plc r α c t) l
  swap
  · obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
    rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
    · exact .inl (.inr ⟨z, (le_min (by norm_num) z).trans m1⟩)
    rcases le_or_gt (plc r α c t l).2 H with y | y
    · exact .inl (.inl ⟨y, m2.trans y⟩)
    refine .inr ⟨z, y, ?_⟩
    rcases le_or_gt (plc r α c t l).2 (H + 3 / 4) with y' | y'
    · exact .inr ⟨y', m2.trans y'⟩
    obtain ⟨γ, g0, -, o, o2, -⟩ := break_level D.n5 (D.lead t) D.b0 hT hH (O.no_wait ht) hS (D.inner t hg) (by rw [gH]; exact y') (by linarith)
    refine .inl ⟨?_, o2.ge, .inl o2⟩
    rw [o]; linarith [mul_nonneg g0 (by linarith : 0 ≤ 1 / 2 - offs b (plc r α c t l).1)]
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.2.1).trans (offs_base D.b0').symm)
  by_cases hF : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) X
  · obtain ⟨a, ha, X, hI⟩ := hF
    have hr := nearMeetsColours_row D C S.1 (D.lead t) hI
    have eX := nearMeetsColours_top_eq hr
    have top := nearMeetsColours_top_ge H g
    rcases z.lt_or_eq with z | z
    · obtain ⟨rows, d, hd, bx⟩ := nearMeetsColours_inside D tm (D.lead t) hI z
      obtain ⟨p1, -, p3, -⟩ := SevenLastHomeOutStale.sig_facts (H := X) D hd
      have b2 : (Pt r α c b X d).2 ≤ _ := bx.2.1
      change X - 1 / 3 ≤ (Pt r α c b X d).2 at p3
      obtain ⟨-, zt, γ, g0, g1, ez, -, h⟩ := rows_look O ht A hu rows S.2.1 (D.lead t) hl hS
      have ne : (plc r α c t l).1 ≠ b := fun h => by rw [h, offs_base D.b0] at z; exact lt_irrefl _ z
      obtain rfl := (h.resolve_right fun h => ne h.1).2
      have o : offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (0 - offs b (plc r α c t l).1) := by
        rw [ez]; show offs b (_ + γ * (b - _)) = _
        rw [offs_mix D.b0, offs_base D.b0]
      have o2 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + γ * (X - (plc r α c t l).2) := by rw [ez]; rfl
      have up := bx.2.2
      refine .inr ⟨z, by linarith, .inl ⟨?_, ?_, .inr ?_⟩⟩
      · rw [o]; linarith [mul_nonneg g0 (by linarith : 0 ≤ 0 - offs b (plc r α c t l).1)]
      · rw [o2]; linarith [mul_nonneg g0 (sub_nonneg.2 up)]
      · rw [o2, ← eX]; linarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 up)]
    · have hb : (plc r α c t l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
      obtain ⟨zt, γ, g0, g1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) hT hH (O.no_wait ht) (fun γ q hq => by
        rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [SevenLastHomeOld.not_out D.b0 z.le, SevenLastHomeOld.not_out D.b0' z']) ha hI
        ⟨g, (D.inner t hg).foll, by unfold gap rowOf; rw [gH, ← hr, sub_self]⟩
      have h1 : zt.1 = b := by
        rcases h with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      refine .inl (.inr ⟨z.ge, ?_⟩)
      rw [ez]; show 0 ≤ offs b (_ + γ * (zt.1 - _))
      rw [h1, hb, sub_self, mul_zero, add_zero, offs_base D.b0]
  · obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
    swap
    · exact absurd ⟨a, ha, X, hI⟩ hF
    obtain ⟨h1, -⟩ := nearMeetsColours_top D tm hg gH (D.lead t) hI home'
    have h2 : X ≤ H := by rw [← h1]; exact beneath_le S.2 (by rw [home']; exact offs_base D.b0')
    have h3 := (SevenLastHomeOutRest.serve_top tm (D.lead t) hI (D.lead' t) home').2
    obtain ⟨S', -⟩ := SevenSeenService.lead_look tm (D.lead t) hT hI hF
    obtain ⟨f, hf, ho, s, s', -, -, s0', s1', -, ey, -⟩ := S'.lead b l (D.lead t)
    rw [Function.update_self] at ey
    have hff := nearMeetsServed_fo D tm hf
    obtain ⟨-, p2, -⟩ := SevenLastHomeOutStale.sig_facts (H := X) D (f := f) ⟨hff, by rw [← D.column t hff]; exact ho⟩
    rw [← SevenLastHomeOutStale.sig_eq D hff (t := t)] at p2
    refine .inl (.inl ⟨h3.trans h2, ?_⟩)
    rw [ey]; show X + s' * (_ - X) ≤ H
    linarith [mul_nonneg s0' (sub_nonneg.2 p2.le)]

/-- A move between two numbers not above `y`. -/
theorem nearMeetsColours_mix {u v y : ℝ} (hu : u ≤ y) (hv : v ≤ y) (b0 : 0 ≤ β) (b1 : β ≤ 1) : u + β * (v - u) ≤ y := by
  linarith [mul_nonneg b0 (sub_nonneg.2 hv), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hu)]

/-- A move between two numbers not below `y`. -/
theorem nearMeetsColours_mix' {u v y : ℝ} (hu : y ≤ u) (hv : y ≤ v) (b0 : 0 ≤ β) (b1 : β ≤ 1) : y ≤ u + β * (v - u) := by
  linarith [mul_nonneg b0 (sub_nonneg.2 hv), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hu)]

/-- **`Lane` lasts.** -/
theorem nearMeetsColours_lane (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : NearMeetsColoursStand r α c b' H g k q l' t) (L : NearMeetsColoursLane r α c b H l t) : NearMeetsColoursLane r α c b H l (t + 1) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, eP, -⟩
  · unfold NearMeetsColoursLane
    rw [e2, e1]
    rcases L with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨nearMeetsColours_mix h1 h2 b0 b1, h2⟩
    · refine .inr ⟨?_, h2⟩
      show 0 ≤ offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]; exact nearMeetsColours_mix' h1 h2 b0 b1
  · refine (nearMeetsColours_look O ht A hu C S hl).resolve_right fun h => ?_
    have h1 := h.1
    have h2 := h.2.1
    rw [eP] at h1 h2
    rcases L with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith

/-- **`Lane` or `High` lasts.** -/
theorem nearMeetsColours_track (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : NearMeetsColoursStand r α c b' H g k q l' t) (L : NearMeetsColoursLane r α c b H l t ∨ NearMeetsColoursHigh r α c b H (nearMeetsColoursTop w g H) l t) :
    NearMeetsColoursLane r α c b H l (t + 1) ∨ NearMeetsColoursHigh r α c b H (nearMeetsColoursTop w g H) l (t + 1) := by
  have D := O.duo
  rcases L with L | ⟨h1, h2, h3⟩
  · exact .inl (nearMeetsColours_lane O ht A hu C S L)
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
  swap
  · exact nearMeetsColours_look O ht A hu C S hl
  have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
  have o2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
  unfold NearMeetsColoursLane NearMeetsColoursHigh
  rw [e2]
  rcases le_or_gt 0 (offs b (plc r α c (t + 1) l).1) with z | z
  · refine .inl (.inr ⟨z, not_lt.1 fun h => ?_⟩)
    rw [o1] at z
    rcases b1.lt_or_eq with b1 | rfl
    · nlinarith [mul_pos (sub_pos.2 b1) (neg_pos.2 h1), mul_nonneg b0 (neg_pos.2 h).le]
    · linarith
  rcases le_or_gt (plc r α c (t + 1) l).2 H with y | y
  · refine .inl (.inl ⟨y, not_lt.1 fun h => ?_⟩)
    rw [o2] at y
    rcases b1.lt_or_eq with b1 | rfl
    · nlinarith [mul_pos (sub_pos.2 b1) (sub_pos.2 h2), mul_nonneg b0 (sub_pos.2 h).le]
    · linarith
  refine .inr ⟨z, y, ?_⟩
  rcases h3 with ⟨h3, h4, h5⟩ | ⟨h3, h4⟩
  · refine .inl ⟨by rw [o1]; exact nearMeetsColours_mix h3 le_rfl b0 b1, by rw [o2]; exact nearMeetsColours_mix h4 le_rfl b0 b1, h5.imp_left fun h => ?_⟩
    rw [o2, h]; ring
  · exact .inr ⟨by rw [o2]; exact nearMeetsColours_mix h3 h4 b0 b1, h4⟩

/-- **While `l` is strictly inside and above `H` no follower gets a new target.** -/
theorem nearMeetsColours_still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (S : NearMeetsColoursStand r α c b' H g k q l' t)
    (z : offs b (plc r α c t l).1 < 0) (up : H < (plc r α c t l).2) (hi : Fo r α c i) (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  by_contra mv
  have D := O.duo
  have hi' := D.inner t hi
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact mv (by rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z'])
  have tm := SevenLastMono.team_in D z.le z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.2.1).trans (offs_base D.b0').symm)
  have off : (plc r α c t l).1 ≠ b := fun k => by rw [k, offs_base D.b0] at z; exact lt_irrefl _ z
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z.le z') hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, good, -, z1, z2⟩
  · exact mv (by rw [h])
  · exact off (home b l (D.lead t))
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2 ((congrArg Prod.fst hs).symm.trans home')
  obtain ⟨Q, σ, γ, zz, -, hQ, hst, -, -, ez, -⟩ := hT
  by_cases hG : Gate w.1.n (palette w.1.col) Q (plc r α c t i).1
  swap
  · rcases SevenCalls.closed_rule hG hQ hst hi' with rfl | ⟨h, hW', -⟩
    · exact mv (by rw [ez, SevenSpan.way_self (plc r α c t i) γ])
    · exact O.no_wait ht ⟨h, hW'⟩
  obtain ⟨S', hV, ⟨-, Y, hX⟩, hP⟩ := SevenPoor.gate_shows hQ hG
  obtain ⟨a, ha, -⟩ := hV.all p
  -- `l` is on a ray of the view
  have R : Reach w.1.n (palette w.1.col) S' β Y ((plc r α c t p).1, (plc r α c t p).2 - (plc r α c t i).2) := by
    rcases hX with hX | hX
    · exact hX.2.2 β hp.1 _ ha hp.2
    · rcases hX.2 β hp.1 _ ha hp.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
      · exact absurd h off
      · exact absurd (congrArg Prod.fst h) off
      · exact absurd h off
      · exact h
      · exact absurd h off
  rcases R with h | ⟨q', hq, hf, ho, ⟨s, s0, s1, e1, e2⟩, -⟩
  · exact off (congrArg Prod.fst h)
  obtain ⟨j, ej, -⟩ := hV.back q' hq
  have ej1 : q'.1.1 = (plc r α c t j).1 := by rw [ej]
  have ej2 : q'.1.2 = (plc r α c t j).2 - (plc r α c t i).2 := by rw [ej]
  have hf' := hf
  rw [ej1] at hf ho
  have r1 := rk_pos (hP q' hq)
  have r2 := rk_le (palette w.1.col) q'.2
  obtain ⟨a1, a2, a3, a4⟩ := sig_point (Ξ := Y) D.n5 D.even hp.1 (tm.onCol hf) ho hf r1 r2
  have es : sigOf w.1.n (palette w.1.col) β Y q' = sig w.1.n (palette w.1.col).card β Y (plc r α c t j).1 (rk (palette w.1.col) q'.2) := by unfold sigOf; rw [ej1]
  have e1 : (plc r α c t p).1 - β = s * ((sigOf w.1.n (palette w.1.col) β Y q').1 - β) := e1
  have e2 : (plc r α c t p).2 - (plc r α c t i).2 - Y = s * ((sigOf w.1.n (palette w.1.col) β Y q').2 - Y) := e2
  rw [es] at e1 e2
  obtain ⟨P, eP⟩ : ∃ P, P = sig w.1.n (palette w.1.col).card β Y (plc r α c t j).1 (rk (palette w.1.col) q'.2) := ⟨_, rfl⟩
  rw [← eP] at e1 e2 a1 a2 a3 a4
  have top : (plc r α c t p).2 ≤ Y + (plc r α c t i).2 := by linarith [mul_nonneg s0 (sub_nonneg.2 a2.le)]
  rcases hX with hX | hX
  · -- the view of a service: its level is not above `H`
    obtain ⟨a', ha', -⟩ := hV.all l'
    have h2 : (plc r α c t l').2 - (plc r α c t i).2 = Y := by
      rcases hX.2.2 b' (D.lead' t).1 _ ha' (D.lead' t).2 with h | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
      · exact congrArg Prod.snd h
      · have e1 : (plc r α c t l').1 - b' = s * ((sigOf w.1.n (palette w.1.col) b' Y q).1 - b') := e1
        have e2 : (plc r α c t l').2 - (plc r α c t i).2 - Y = s * ((sigOf w.1.n (palette w.1.col) b' Y q).2 - Y) := e2
        rw [home', sub_self] at e1
        rcases mul_eq_zero.1 e1.symm with h | h
        · rw [h, zero_mul] at e2; linarith
        · obtain ⟨j, ej, -⟩ := hV.back q hq
          refine absurd (sub_eq_zero.1 h) (SevenMixed.sig_off (D.lead' t).1 ?_ ho hf (rk_pos (hP q hq)) (rk_le _ _))
          rw [ej] at hf ⊢
          exact tm.onCol hf
    have := beneath_le S.2 (by rw [home']; exact offs_base D.b0')
    linarith
  have R := SevenRowsNear.sig_right D.b0 hV hX (D.lead t) z
  have er : ∀ j, row (Y + (plc r α c t i).2) j = row Y j + (plc r α c t i).2 := fun j => by unfold row; ring
  obtain ⟨f, hff, fi, -⟩ := third_in D n8 i i
  have rf : (plc r α c t f).2 = rowOf w.1.col (Y + (plc r α c t i).2) f := by
    obtain ⟨a, ha, ha'⟩ := hV.all f
    rw [ha' (D.inner t hff.1) fi] at ha
    have h : (plc r α c t f).2 - (plc r α c t i).2 = row Y _ := R _ ha (D.inner t hff.1).foll
    unfold rowOf; rw [er]; linarith
  have gf := good f (D.inner t hff.1).foll (own_at D hff) fi
  rw [rf] at gf
  obtain ⟨c1, c2, c3, c4⟩ := sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
  rw [← hs] at c1 c2 c3 c4
  have hr : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
  have low : Y + (plc r α c t i).2 - 1 / 3 ≤ (plc r α c t p).2 := by
    linarith [mul_nonneg s0 (by linarith : 0 ≤ P.2 - (Y - 1 / 3)), mul_nonneg (sub_nonneg.2 s1) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have eΞ : Ξ = Y + (plc r α c t i).2 := by
    unfold rowOf row at gf
    rcases gf with h | h <;> linarith
  -- both points are on one circle, so `l` is at the end of the ray
  have o : offs β (plc r α c t p).1 = s * offs β P.1 := by
    have : (plc r α c t p).1 = β + s * (P.1 - β) := by linarith
    rw [this, offs_mix D.b0, offs_base D.b0]; ring
  have o2 : Ξ - (plc r α c t p).2 = s * (Y - P.2) := by rw [eΞ]; linarith
  have s1' : s = 1 := by
    rw [o, o2] at c4
    have : s ^ 2 * (1 / 9) = 1 / 9 := by rw [← a4] at c4 ⊢; linarith
    nlinarith
  rw [s1', one_mul] at e1 e2
  have hs' : plc r α c t p = sig w.1.n (palette w.1.col).card β Ξ (plc r α c t j).1 (rk (palette w.1.col) q'.2) := by
    refine Prod.ext ?_ ?_
    · have : (sig w.1.n (palette w.1.col).card β Ξ (plc r α c t j).1 (rk (palette w.1.col) q'.2)).1 = P.1 := by rw [eP]; rfl
      rw [this]; linarith
    · have : (sig w.1.n (palette w.1.col).card β Ξ (plc r α c t j).1 (rk (palette w.1.col) q'.2)).2 = P.2 + (Ξ - Y) := by rw [eP]; unfold sig; ring
      rw [this, eΞ]; linarith
  obtain ⟨-, d1, d2⟩ := signals_decode (K := palette w.1.col) (Q := ∅) (Q' := ∅) (T := ((plc r α c t i).1, 0)) (T' := ((plc r α c t j).1, 0)) hp.1
    (tm.onCol hi'.foll) (tm.onCol hf) ⟨hs, k1, k2, own, hi'.foll, by simp⟩ ⟨hs', r1, r2, ho, hf, by simp⟩
  obtain rfl := SevenLastHomeOutSkewed.same_col D hi (nearMeetsServed_fo D tm hf) d1
  have h : q'.1.2 = row Y (rk (palette w.1.col) q'.2) := R _ hq hf'
  refine mv (le_antisymm z2 (le_trans (le_of_eq ?_) z1))
  rw [d2, eΞ, er, ← h, ej2]; ring

/-- **A final view with `l` strictly inside, two epochs after the half of `b'` began to hold `H`**, `l'` never inside or above its home line since: all followers rest on their rows, and `l` is `Held`. -/
theorem nearMeetsColours_rows (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hT : u ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : ∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) (E : r.EpochsBetween 2 s u) (out : 0 ≤ offs b' (tgt r α c u l').1)
    (hp : Leads (plc r α c u) β p) (z' : offs b' (plc r α c u l').1 ≤ 0) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) p a) X)
    (z : offs b (plc r α c u l).1 < 0) : Rows r α c b b' l l' X u := by
  have D := O.duo
  obtain ⟨s₁, ⟨s', E₁, hs'⟩, E₂⟩ := epochs_add 1 (b := 1) E
  have hs' : s' ≤ s₁ := hs'
  have su := epochs_le E₂
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E₁ l
  have Su := S u (epochs_le E) le_rfl
  obtain ⟨rows, d, hd, bx⟩ := nearMeetsColours_inside D (SevenLastMono.team_in D z.le z') hp hI z
  obtain ⟨-, -, p3, -⟩ := SevenLastHomeOutStale.sig_facts (H := X) D hd
  change X - 1 / 3 ≤ (Pt r α c b X d).2 at p3
  have b2 := bx.2.1
  have eX := nearMeetsColours_top_eq (nearMeetsColours_row D C Su.1 hp hI)
  have top := nearMeetsColours_top_ge H g
  -- `Lane` did not hold before
  have noL : ∀ t, s ≤ t → t ≤ u → ¬ NearMeetsColoursLane r α c b H l t := by
    intro t h1 h2 L
    have : ∀ τ, t ≤ τ → τ ≤ u → NearMeetsColoursLane r α c b H l τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => L
      | succ τ hτ ih => exact fun h => nearMeetsColours_lane O (by omega) A hu C (S τ (by omega) (by omega)) (ih (by omega))
    rcases this u h2 le_rfl with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have high : ∀ τ, v + 1 ≤ τ → τ ≤ u → NearMeetsColoursHigh r α c b H (nearMeetsColoursTop w g H) l τ := by
    have : ∀ τ, v + 1 ≤ τ → τ ≤ u → NearMeetsColoursLane r α c b H l τ ∨ NearMeetsColoursHigh r α c b H (nearMeetsColoursTop w g H) l τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun h => nearMeetsColours_look O (by omega) A hu C (S v v1 (by omega)) v3
      | succ τ hτ ih => exact fun h => nearMeetsColours_track O (by omega) A hu C (S τ (by omega) (by omega)) (ih (by omega))
    exact fun τ h1 h2 => (this τ h1 h2).resolve_left (noL τ (by omega) h2)
  refine ⟨fun f hf => ?_, ⟨Su.2.1, out⟩, .inr ⟨d, hd, bx, ?_⟩⟩
  · obtain ⟨y, hy⟩ := rest_after (T := u) D E₂ (f := f) fun τ h1 h2 h3 => by
      obtain ⟨h4, h5, -⟩ := high τ (by omega) h2
      exact nearMeetsColours_still O (by omega) n8 (S τ (by omega) h2) h4 h5 hf h3
    have := hy u le_rfl le_rfl
    exact ⟨rows f hf, this.2.trans (this.1.symm.trans (rows f hf))⟩
  · obtain ⟨-, -, ⟨h1, h2, h3⟩ | ⟨h1, -⟩⟩ := high u (by omega) le_rfl
    · exact ⟨bx.1.trans h1, b2.trans h2, h3.elim (fun h => h.le.trans bx.2.2) fun h => h.trans eX.ge⟩
    · linarith

/-! ## 3. Old targets after one epoch -/

/-- **What a target can be that a follower got while `l'` was at its end**: at most `1/2` from the place; or the follower is one of the half of `l`, and its target is not above its place and at most `κ + 5/6` below `H`. -/
def NearMeetsColoursPend (r : SepERun (axesAt δ) program w.1 w.junk) (α c b H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  |(tgt r α c t f).2 - (plc r α c t f).2| ≤ 1 / 2 ∨
    (InHalf r α c b f ∧ H - (palette w.1.col).card - 5 / 6 ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2)

/-- **In the half of `b'` such a target is at most `1/2` from the place.** -/
theorem NearMeetsColoursPend.near (h : NearMeetsColoursPend r α c b H t f) (D : Duo r α c e b b' l l') (hf : InHalf r α c b' f) : |(tgt r α c t f).2 - (plc r α c t f).2| ≤ 1 / 2 :=
  h.resolve_right fun k => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf.1⟩ k.1.2 hf.2)

/-- One look of a follower while `l'` is at its end and its half holds `H`. -/
theorem nearMeetsColours_pend_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Trio r α c b' g k q) (F : Holds r α c H g k q t) (h : plc r α c t l' = (b', H))
    (hi : Fo r α c i) (hl : r.Looks t i) : NearMeetsColoursPend r α c b H (t + 1) i := by
  have D := O.duo
  have o' : offs b' (plc r α c t l').1 = 0 := by rw [h]; exact offs_base D.b0'
  have eP : plc r α c (t + 1) = plc r α c t := (D.look hl).2.1
  unfold NearMeetsColoursPend
  rw [eP]
  have stay : tgt r α c (t + 1) i = plc r α c t i → |(tgt r α c (t + 1) i).2 - (plc r α c t i).2| ≤ 1 / 2 := fun h => by rw [h, sub_self, abs_zero]; norm_num
  have near : ∀ {R β s : ℝ}, 0 ≤ β → β ≤ 1 → |(plc r α c t i).2 - R| ≤ 1 / 4 → |s| ≤ 1 / 4 → (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + β * (R + s - (plc r α c t i).2) →
      |(tgt r α c (t + 1) i).2 - (plc r α c t i).2| ≤ 1 / 2 := fun {R β s} b0 b1 h1 h2 h3 => by
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    rw [h3, add_sub_cancel_left]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rcases half_or D hi with hb | hb
  swap
  · refine .inl ?_
    rcases look_half O ht o'.ge hi hb.2 hl with h | ⟨a, X, V, β, s, b0, b1, ez, hs, -⟩
    · exact stay h
    · exact near b0 b1 V.own.1 hs ez
  rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
  · refine .inl ?_
    rcases look_half O.symm ht z hi hb.2 hl with h | ⟨a, X, V, β, s, b0, b1, ez, hs, -⟩
    · exact stay h
    · exact near b0 b1 V.own.1 hs ez
  by_cases mv : tgt r α c (t + 1) i = plc r α c t i
  · exact .inl (stay mv)
  have tm := SevenLastMono.team_in D z.le o'.le
  have home' : (plc r α c t l').1 = b' := by rw [h]
  have hi' := D.inner t hi
  obtain ⟨Y, hY, hG⟩ := gate_in D tm (O.no_wait ht) hi hl mv z home'
  have YH : H ≤ Y := by
    rcases hG with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h] at h1; exact (congrArg Prod.snd h1).le
    · have gi : g ≠ i := by
        rintro rfl
        exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e g, (e g).2, Settle.inner_at D.n5 (D.cells 0) hi⟩ hb.2 C.own.1)
      have := h1 g C.foll.1 gi
      rw [F.1.1] at this
      linarith [rowOf_le w.1.col Y g]
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z.le o'.le) hi'.foll (D.look hl).2.2 with h1 | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, -, -, z1, z2⟩
  · exact absurd h1 mv
  · exact absurd z (by rw [home b l (D.lead t), offs_base D.b0]; exact lt_irrefl _)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  swap
  · exact absurd ((congrArg Prod.fst hs).symm.trans home') (SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2)
  refine .inr ⟨hb, ?_, z2⟩
  obtain ⟨-, c2, -⟩ := sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2
  rw [← hs] at c2
  have hκ : (κ : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
  have := (abs_le.1 hY).1
  unfold row at z1
  linarith

/-- One event. -/
theorem nearMeetsColours_pend_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Trio r α c b' g k q) (F : Holds r α c H g k q t) (h : plc r α c t l' = (b', H))
    (hi : Fo r α c i) (P : NearMeetsColoursPend r α c b H t i) : NearMeetsColoursPend r α c b H (t + 1) i := by
  rcases O.duo.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
  swap
  · exact nearMeetsColours_pend_look O ht C F h hi hl
  have o2 : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [e1]; rfl
  unfold NearMeetsColoursPend
  rw [e2, o2]
  refine P.imp (fun h => ?_) fun ⟨h1, h2, h3⟩ => ⟨h1, h2, nearMeetsColours_mix' h3 le_rfl b0 b1⟩
  rw [show (tgt r α c t i).2 - ((plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2)) = (1 - β) * ((tgt r α c t i).2 - (plc r α c t i).2) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
  nlinarith [abs_nonneg ((tgt r α c t i).2 - (plc r α c t i).2)]

/-- **After one epoch with `l'` at its end and its half holding `H`, every follower has only such a target**, for any number of colours; whatever `l` does. -/
theorem nearMeetsColours_pend (O : Opn r α c e b b' l l' T) (vT : v ≤ T) (C : Trio r α c b' g k q) (S : ∀ t, s ≤ t → t ≤ v → Holds r α c H g k q t ∧ plc r α c t l' = (b', H))
    (E : r.EpochsBetween 1 s v) (hi : Fo r α c i) : NearMeetsColoursPend r α c b H v i := by
  obtain ⟨s', E, hs'⟩ := E
  have hs' : s' ≤ v := hs'
  obtain ⟨u, u1, u2, u3, -⟩ := SevenLooseCut.next_look O.duo E i
  have : ∀ τ, u + 1 ≤ τ → τ ≤ v → NearMeetsColoursPend r α c b H τ i := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h => nearMeetsColours_pend_look O (by omega) C (S u u1 (by omega)).1 (S u u1 (by omega)).2 hi u3
    | succ τ hτ ih => exact fun h => nearMeetsColours_pend_next O (by omega) C (S τ (by omega) (by omega)).1 (S τ (by omega) (by omega)).2 hi (ih (by omega))
  exact this v (by omega) le_rfl

/-! ## 4. Leaders that are `Apart` -/

/-- **What two epochs at the end leave of the leaders `Apart`**, a condition on the state at `u`: `l'` looks from its base column, not above `H`, while its half holds `H`, and it sees a final phase, in which `H` is a row;
and `l` is on its base column, not above `H`, with its target strictly inside and not above `H`. -/
structure NearMeetsColoursHalt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (u : ℕ) : Prop where
  apart : Apart r α c l l'
  hues : Hues r α c
  look : r.Looks u l'
  place : (plc r α c u l').1 = b' ∧ (plc r α c u l').2 ≤ H
  half : HalfHolds r α c b' H u
  view : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) l' a) X ∧ ∃ g, Fo r α c g ∧ (plc r α c u g).2 = H ∧ H = row X (rk (palette w.1.col) (w.1.col g))
  base : (plc r α c u l).1 = b ∧ (plc r α c u l).2 ≤ H
  aim : offs b (tgt r α c u l).1 < 0 ∧ (tgt r α c u l).2 ≤ H

/-- **A final view after two epochs**, `l'` not inside, place and target: in an open run neither leader is inside, or the state is `Halt`. -/
theorem nearMeetsColours_final (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : ∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) (E : r.EpochsBetween 2 s u) (out : 0 ≤ offs b' (tgt r α c u l').1)
    (hp : Leads (plc r α c u) β p) (hl : r.Looks u p) (hS : Snd w.1.col (plc r α c u) p) (ha : a ∈ palette w.1.col) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c u) p a) X)
    (hE : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (SevenLastHomeOutAjar.climbMoves (δ / α))) u T) :
    Free r α c b b' l l' u ∨ NearMeetsColoursHalt r α c b b' l l' H u := by
  have D := O.duo
  have uT := epochs_le hE
  have Su := S u (epochs_le E) le_rfl
  obtain ⟨z, z'⟩ := in_of_snd D hS
  rcases z.lt_or_eq with z | z
  · exact absurd hE fun hE => rows_end O n8 hB hN hJ A hu (nearMeetsColours_rows O n8 uT A hu C S E out hp z' hI z) hE
  rcases le_or_gt 0 (offs b (tgt r α c u l).1) with y | y
  · exact .inl ⟨⟨z.ge, y⟩, Su.2.1, out⟩
  right
  have hb : (plc r α c u l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
  have hb' : (plc r α c u l').1 = b' := offs_inj D.b0' ((le_antisymm z' Su.2.1).trans (offs_base D.b0').symm)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(D.look hl).1, z] at y; exact absurd y (lt_irrefl _)
  -- `l` has looked since `s`, so it is in its lane
  obtain ⟨s₁, ⟨s', E₁, hs'⟩, E₂⟩ := epochs_add 1 (b := 1) E
  have hs' : s' ≤ s₁ := hs'
  have su := epochs_le E₂
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E₁ l
  have track : ∀ τ, v + 1 ≤ τ → τ ≤ u → NearMeetsColoursLane r α c b H l τ ∨ NearMeetsColoursHigh r α c b H (nearMeetsColoursTop w g H) l τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun h => nearMeetsColours_look O (by omega) A hu C (S v v1 (by omega)) v3
    | succ τ hτ ih => exact fun h => nearMeetsColours_track O (by omega) A hu C (S τ (by omega) (by omega)) (ih (by omega))
  rcases track u (by omega) le_rfl with (⟨h1, h2⟩ | ⟨-, h2⟩) | ⟨h1, -⟩
  · exact ⟨A, hu, hl, ⟨hb', beneath_le Su.2 (by rw [hb']; exact offs_base D.b0')⟩, ⟨g, k, q, C, Su.1⟩, ⟨a, ha, X, hI, g, C.foll.1, Su.1.1.1, nearMeetsColours_row D C Su.1 hp hI⟩, ⟨hb, h1⟩, y, h2⟩
  · exact absurd h2 (not_le.2 y)
  · rw [z] at h1; exact absurd h1 (lt_irrefl _)

/-- The epochs in which a leader comes out by bad views. -/
def nearMeetsColoursOutEpochs (J N : ℕ) : ℕ := 1 + (1 + (J * (J + N + 5) + (N + 3) + 1))

/-- **`l'` goes `Below` its home line after two epochs at its end**: some time later neither leader is inside, or the state is `Halt`. -/
theorem nearMeetsColours_sunk (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (C : Trio r α c b' g k q)
    (S : ∀ t, s ≤ t → t ≤ v → NearMeetsColoursStand r α c b' H g k q l' t) (E : r.EpochsBetween 2 s v) (low : Below b' H (tgt r α c v l'))
    (hE : r.EpochsBetween (nearMeetsColoursOutEpochs J N) v T₁) (hE₁ : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (SevenLastHomeOutAjar.climbMoves (δ / α))) T₁ T) :
    ∃ u, v ≤ u ∧ u ≤ T₁ ∧ (Free r α c b b' l l' u ∨ NearMeetsColoursHalt r α c b b' l l' H u) := by
  by_contra no
  push Not at no
  have D := O.duo
  have hT := epochs_le hE₁
  have sv := epochs_le E
  have hg := C.foll.1
  -- no good view while `l'` is below its line
  have blind : ∀ u, v ≤ u → u ≤ T₁ → (∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) → Below b' H (plc r α c u l') → Below b' H (tgt r α c u l') →
      ∀ β p, Leads (plc r α c u) β p → r.Looks u p → ¬ Snd w.1.col (plc r α c u) p := by
    intro u u1 u2 Su h1 h2 β p hp hl hS
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have hb' : (plc r α c u l').1 = b' := offs_inj D.b0' ((le_antisymm z' h1.1).trans (offs_base D.b0').symm)
    obtain ⟨a, ha, -, X, hI | hI⟩ := id hS
    · obtain ⟨h3, h4⟩ := nearMeetsColours_top D (SevenLastMono.team_in D z z') hg (Su u (by omega) le_rfl).1.1.1 hp hI hb'
      have := h1.lt (by rw [hb']; exact offs_base D.b0')
      linarith
    · rcases nearMeetsColours_final O n8 hB hN hJ A hu C Su (epochs_later E u1) h2.1 hp hl hS ha hI (epochs_earlier u2 hE₁) with h | h
      exacts [(no u u1 u2).1 h, (no u u1 u2).2 h]
  have noHome : ∀ {u}, NearMeetsColoursStand r α c b' H g k q l' u → Below b' H (plc r α c u l') → ¬ ∃ H, HomeX (plc r α c u) H := fun Su h => h.no_home D hg Su.1.1.1
  -- `l'` stays below its line
  have run : ∀ u, v ≤ u → u ≤ T₁ → (∀ t, s ≤ t → t ≤ u → NearMeetsColoursStand r α c b' H g k q l' t) ∧ Below b' H (tgt r α c u l') := by
    intro u hu'
    induction u, hu' using Nat.le_induction with
    | base => exact fun _ => ⟨S, low⟩
    | succ u hvu ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      have Su := i1 u (by omega) le_rfl
      have F := Su.1.next C O (by omega) Su.2.1
      have key : Beneath b' H (plc r α c (u + 1) l') ∧ Below b' H (tgt r α c (u + 1) l') := by
        rcases D.one u l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · rw [e1, e2]; exact ⟨Su.2.mix D.b0' i2.beneath b0 b1, i2⟩
        have pB : Below b' H (plc r α c u l') := by rw [← e0]; exact i2
        rw [e1]
        refine ⟨Su.2, ?_⟩
        rcases look_out O (by omega) hl (noHome Su pB) (blind u hvu (by omega) i1 pB i2 b' l' (D.lead' u) hl) hg Su.1.1.1 Su.2.1 Su.2.2 with h | ⟨h1, h2, -⟩
        · exact .of_past h
        · refine ⟨h1 ▸ pB.1, ?_⟩
          rw [h1]
          exact pB.2.imp (fun h => h2.trans_lt h) fun h => ⟨h.1, h2.trans h.2⟩
      refine ⟨fun t t1 t2 => ?_, key.2⟩
      rcases t2.lt_or_eq with t2 | rfl
      · exact i1 t t1 (by omega)
      · exact ⟨F, key.1⟩
  unfold nearMeetsColoursOutEpochs at hE
  obtain ⟨u₁, ⟨v', E₁, hv'⟩, hE⟩ := epochs_add 1 hE
  have hv' : v' ≤ u₁ := hv'
  obtain ⟨u₂, ⟨v₂, E₂, hv₂⟩, E₃⟩ := epochs_add 1 hE
  have hv₂ : v₂ ≤ u₂ := hv₂
  have k1 := epochs_le E₃
  obtain ⟨x, x1, x2, x3, x4, -⟩ := SevenLooseCut.next_look D E₁ l'
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := SevenLooseCut.next_look D E₂ l
  have down : ∀ u, x ≤ u → u ≤ T₁ → Below b' H (plc r α c u l') := by
    intro u hu'
    induction u, hu' using Nat.le_induction with
    | base => exact fun _ => by rw [x4]; exact low
    | succ u hxu ih =>
      intro h
      rcases D.one u l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1]; exact (ih (by omega)).mix D.b0' (run u (by omega) (by omega)).2 b0 b1
      · rw [e1]; exact ih (by omega)
  have dark : ∀ u, x ≤ u → u ≤ T₁ → ∀ β p, Leads (plc r α c u) β p → r.Looks u p → ¬ Snd w.1.col (plc r α c u) p := fun u h1 h2 =>
    blind u (by omega) h2 (run u (by omega) h2).1 (down u h1 h2) (run u (by omega) h2).2
  have free : ∀ u, x ≤ u → u ≤ T₁ → 0 ≤ offs b (plc r α c u l).1 → ¬ 0 ≤ offs b (tgt r α c u l).1 := fun u h1 h2 h3 h4 =>
    (no u (by omega) h2).1 ⟨⟨h3, h4⟩, (down u h1 h2).1, (run u (by omega) h2).2.1⟩
  -- from its look at `y` on `l` is inside only on its way out
  have way : ∀ u, y ≤ u → u ≤ T₁ → 0 ≤ offs b (plc r α c u l).1 → 0 ≤ offs b (tgt r α c u l).1 := by
    intro u hu'
    induction u, hu' using Nat.le_induction with
    | base => exact fun _ h => by rw [(D.look y3).1]; exact h
    | succ u hyu ih =>
      intro h
      rcases D.one u l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · rw [e2, e1]
        intro h1
        have h1 : 0 ≤ offs b ((plc r α c u l).1 + β * ((tgt r α c u l).1 - (plc r α c u l).1)) := h1
        rw [offs_mix D.b0] at h1
        by_contra h2
        have h2 := not_le.1 h2
        have h3 : offs b (plc r α c u l).1 < 0 := not_le.1 fun h3 => h2.not_ge (ih (by omega) h3)
        rcases b1.lt_or_eq with b1 | rfl
        · nlinarith [mul_pos (sub_pos.2 b1) (neg_pos.2 h3), mul_nonneg b0 (neg_pos.2 h2).le]
        · linarith
      · rw [e1]
        intro h1
        have R := run u (by omega) (by omega)
        exact (le_min (by norm_num) h1).trans (D.symm.bad_mono hl ⟨noHome (R.1 u (by omega) le_rfl) (down u (by omega) (by omega)), dark u (by omega) (by omega) b l (D.lead u) hl⟩).1
  obtain ⟨B0, -⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  rcases SevenLooseBreak.good_or_column (N₁ := J) (K := J) D.symm O.frame hB.symm hN (by linarith) (by linarith) (epochs_earlier (by omega : y ≤ u₂) E₃) with ⟨u, h1, h2⟩ | ⟨u, h1, h2, h3, h4⟩ | ⟨u, h1, h2, h3⟩
  · exact O.opn u (by omega) h2
  · exact dark u (by omega) (by omega) b l (D.lead u) h3 h4
  · exact free u (by omega) h2 h3 (way u h1 h2 h3)

/-- With no final view the new target of `l'` is not straight above its end. -/
theorem nearMeetsColours_served_low (D : Duo r α c e b b' l l') (hl : r.Looks v l') (h : AtEnd r α c b' l' H v) (hS : Snd w.1.col (plc r α c v) l')
    (no : ¬ ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c v) l' a) X) (h1 : (tgt r α c (v + 1) l').1 = b') : (tgt r α c (v + 1) l').2 = H := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  obtain ⟨f, f1, f2, s₁, s₂, -, -, k1, k2, -, k3, -⟩ := (nearMeetsServed_goes D hl h hS no).1.lead b' l' (D.lead' v)
  rw [Function.update_self] at k3
  rw [k3] at h1 ⊢
  rw [Service.onWay_col (SevenLastMono.team_in D z z') (D.lead' v).1 f1 f2 k1 k2 h1]

/-- **`l'` leaves its end after two epochs there, the leaders `Apart`**: a `Jammed` state comes in time, or the state is `Halt` at some time. -/
theorem nearMeetsColours_apart (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hu : Hues r α c) (hl : r.Looks v l') (S : HalfHolds r α c b' H s) (stay : ∀ t, s ≤ t → t ≤ v → AtEnd r α c b' l' H t)
    (E : r.EpochsBetween 2 s v) (A : NearMeetsServedApart r α c b' l l' H v) (hv : v + 1 ≤ T₁) (hE : r.EpochsBetween (nearMeetsColoursOutEpochs J N) (v + 1) T₁)
    (hE₁ : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (SevenLastHomeOutAjar.climbMoves (δ / α))) T₁ T)
    (hE₂ : r.EpochsBetween (SevenLastHomeOutAjar.jarredEpochs J N (SevenStartEnds.size δ w.1) (SevenLastHomeOutAjar.climbMoves (δ / α))) T₁ T) :
    (∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) ∨ ∃ u, v ≤ u ∧ u ≤ T₁ ∧ NearMeetsColoursHalt r α c b b' l l' H u := by
  have D := O.duo
  have hT := epochs_le hE₁
  have sv := epochs_le E
  obtain ⟨g, k, q, C, F⟩ := S
  have o' : ∀ t, s ≤ t → t ≤ v → offs b' (plc r α c t l').1 = 0 := fun t h1 h2 => by rw [(stay t h1 h2).1]; exact offs_base D.b0'
  have hold : ∀ t, s ≤ t → t ≤ v + 1 → Holds r α c H g k q t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => F
    | succ t ht ih => exact fun h => (ih (by omega)).next C O (by omega) (o' t ht (by omega)).ge
  have eP : plc r α c (v + 1) = plc r α c v := (D.look hl).2.1
  have stand : ∀ t, s ≤ t → t ≤ v + 1 → NearMeetsColoursStand r α c b' H g k q l' t := fun t h1 h2 => ⟨hold t h1 h2, by
    rcases h2.lt_or_eq with h2 | rfl
    · rw [(stay t h1 (by omega)).1]; exact beneath_end b' H D.b0'
    · rw [eP, (stay v sv le_rfl).1]; exact beneath_end b' H D.b0'⟩
  have done : ∀ u, v ≤ u → u ≤ T₁ → Free r α c b b' l l' u ∨ NearMeetsColoursHalt r α c b b' l l' H u →
      (∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) ∨ ∃ u, v ≤ u ∧ u ≤ T₁ ∧ NearMeetsColoursHalt r α c b b' l l' H u := by
    rintro u h1 h2 (h | h)
    · obtain ⟨X, y, y1, y2, y3⟩ := nearMeetsAfter_jammed O n8 hB hN hJ A.1 h (epochs_earlier h2 hE₂)
      exact .inl ⟨X, y, by omega, y2, y3⟩
    · exact .inr ⟨u, h1, h2, h⟩
  have h0 := stay v sv le_rfl
  rcases A.2 with ⟨hS, a1, a2⟩ | ⟨-, low⟩
  · by_cases hF : ∃ a ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c v) l' a) X
    · obtain ⟨a, ha, X, hI⟩ := hF
      exact done v le_rfl (by omega) (nearMeetsColours_final O n8 hB hN hJ A.1 hu C (fun t h1 h2 => stand t h1 (by omega)) E (by rw [h0.2]; exact (offs_base D.b0').ge) (D.lead' v) hl hS ha hI (epochs_earlier (by omega) hE₁))
    · exact absurd (nearMeetsColours_served_low D hl h0 hS hF a1) a2.ne'
  · obtain ⟨u, h1, h2, h⟩ := nearMeetsColours_sunk O n8 hB hN hJ A.1 hu C stand (epochs_later E (Nat.le_succ v)) low hE hE₁
    exact done u (by omega) h2 h

/-! ## 5. The residual -/

/-- The epochs for which the start is asked to stay open after `T₁`: those of 8130, and those in which a leader comes out by bad views. -/
def nearMeetsColoursEpochs (n κ : ℕ) (ρ : ℝ) (J N S : ℕ) : ℕ := nearMeetsColoursOutEpochs J N + nearMeetsAfterEpochs n κ ρ J N S

/-- **How `l'` leaves its end**, from `s` on before `x`, looking on up to `T`: at `v` as in `NearMeetsAfterLeaves` (stated there for the one look at `v`), and `l'` was at its end and its half held `H` all the time from `s` to `v`.
If an epoch is over from `s` to `v`, every follower has at `v` a target as in `NearMeetsColoursPend`.  If two epochs are over and the leaders leave `Apart`, a `Jammed` state comes, or a `Halt` state. -/
def NearMeetsColoursLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (H : ℝ) (s x T : ℕ) : Prop :=
  ∃ v, (s ≤ v ∧ v < x) ∧ NearMeetsAfterLeaves r α c b b' e l l' H v (v + 1) T ∧ (∀ t, s ≤ t → t ≤ v → AtEnd r α c b' l' H t ∧ HalfHolds r α c b' H t) ∧
    (r.EpochsBetween 1 s v → ∀ f, Fo r α c f → NearMeetsColoursPend r α c b H v f) ∧
    (r.EpochsBetween 2 s v → NearMeetsServedApart r α c b' l l' H v →
      (∃ X u, v ≤ u ∧ u ≤ T ∧ Jammed r α c b b' l l' X u) ∨ ∃ u, v ≤ u ∧ u ≤ T ∧ NearMeetsColoursHalt r α c b b' l l' H u)

/-- **It is contained in `NearMeetsAfterLeaves`.** -/
theorem NearMeetsColoursLeaves.nearMeetsAfterLeaves {x : ℕ} (h : NearMeetsColoursLeaves r α c b b' e l l' H s x T) : NearMeetsAfterLeaves r α c b b' e l l' H s x T := by
  obtain ⟨v, h1, ⟨v', h2, h3⟩, -⟩ := h
  obtain rfl : v' = v := by omega
  exact ⟨v', h1, h3⟩

/-- **In an open run the leaving of 8130 is `NearMeetsColoursLeaves`**: take the first time at which `l'` leaves. -/
theorem nearMeetsColours_leaves {x : ℕ} (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsAfterOut r α c b b' e l l' X t T₁ T) (h1 : AtEnd r α c b' l' H s) (h2 : HalfHolds r α c b' H s) (hx : x ≤ T₁)
    (k : NearMeetsAfterLeaves r α c b b' e l l' H s x T)
    (hE : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsColoursLeaves r α c b b' e l l' H s x T := by
  have D := O.duo
  have ex : ∃ v, s ≤ v ∧ v < x ∧ NearMeetsAfterLeaves r α c b b' e l l' H v (v + 1) T := by
    obtain ⟨v, k1, k2⟩ := k
    exact ⟨v, k1.1, k1.2, v, ⟨le_rfl, Nat.lt_succ_self v⟩, k2⟩
  obtain ⟨sv, vx, K⟩ := Nat.find_spec ex
  have least := fun y => Nat.find_min (H := ex) (m := y)
  generalize Nat.find ex = v at sv vx K least
  have stay : ∀ t, s ≤ t → t ≤ v → AtEnd r α c b' l' H t ∧ HalfHolds r α c b' H t := by
    intro t t1 t2
    rcases h.rests H s t t1 (by omega) h1 h2 with h | ⟨v', k1, k2⟩
    · exact h
    · exact absurd ⟨k1.1, by omega, v', ⟨le_rfl, Nat.lt_succ_self v'⟩, k2⟩ (least v' (by omega))
  obtain ⟨T₂, E₁, E₂⟩ := epochs_add _ (show r.EpochsBetween (nearMeetsColoursOutEpochs J N + _) T₁ T from hE)
  have hT₂ := epochs_le E₂
  have hT₁ := epochs_le E₁
  refine ⟨v, ⟨sv, vx⟩, K, stay, fun E f hf => ?_, fun E A => ?_⟩
  · obtain ⟨g, k, q, C, F⟩ := h2
    have hold : ∀ t, s ≤ t → t ≤ v → Holds r α c H g k q t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => F
      | succ t ht ih => exact fun h => (ih (by omega)).next C O (by omega) (by rw [(stay t ht (by omega)).1.1]; exact (offs_base D.b0').ge)
    exact nearMeetsColours_pend O (by omega) C (fun t t1 t2 => ⟨hold t t1 t2, (stay t t1 t2).1.1⟩) E hf
  · have hl : r.Looks v l' := by
      obtain ⟨v', k1, k2, -⟩ := K
      obtain rfl : v' = v := by omega
      exact k2
    unfold nearMeetsAfterEpochs at E₂
    exact (nearMeetsColours_apart O n8 hB hN hJ h.hues hl h2 (fun t t1 t2 => (stay t t1 t2).1) E A (by omega) (epochs_earlier (by omega) E₁) (epochs_fewer E₂ (by omega)) (epochs_fewer E₂ (by omega))).imp id
      fun ⟨u, u1, u2, u3⟩ => ⟨u, u1, by omega, u3⟩

/-- **What is left of `NearMeetsAfterOut`**: the same, and `l'` leaves its end only as in `NearMeetsColoursLeaves`. -/
structure NearMeetsColoursOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (X : ℝ) (t T₁ T : ℕ) : Prop where
  after : NearMeetsAfterOut r α c b b' e l l' X t T₁ T
  rests : ∀ H s x, s ≤ x → x ≤ T₁ → AtEnd r α c b' l' H s → HalfHolds r α c b' H s → (AtEnd r α c b' l' H x ∧ HalfHolds r α c b' H x) ∨ NearMeetsColoursLeaves r α c b b' e l l' H s x T

/-- `NearMeetsAfterOut` in a run that is open for `nearMeetsColoursEpochs` after `T₁`: `NearMeetsColoursOut`. -/
theorem nearMeetsColours_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsAfterOut r α c b b' e l l' X t T₁ T)
    (hE : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsColoursOut r α c b b' e l l' X t T₁ T :=
  ⟨h, fun H s x h1 h2 h3 h4 => (h.rests H s x h1 h2 h3 h4).imp id fun k => nearMeetsColours_leaves O n8 hB hN hJ h h3 h4 h2 k hE⟩

/-- **`OutLeft` at the first last step: over in time or `NearMeetsColoursOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsColours_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsColoursOut r α c b b' e l l' X t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsAfter_over_or_out D n8 hF hB hN hJ K st first hE₁ (epochs_fewer hE₂ (Nat.le_add_left _ _)) home home' R h).imp id fun h => nearMeetsColours_out_of O n8 hB hN hJ h hE₂

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsColoursOut`, or `InLess` as it is. -/
def NearMeetsColoursHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsColoursOut r α c b b' e l l' X t T₁ T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsColoursHome` is contained in `NearMeetsAfterHome`.** -/
theorem NearMeetsColoursHome.nearMeetsAfterHome (h : NearMeetsColoursHome r α c b b' e l l' t T₁ T) : NearMeetsAfterHome r α c b b' e l l' t T₁ T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => h.after) id⟩

/-- `NearMeetsAfterHome` in a run that is open for `nearMeetsColoursEpochs` after `T₁`: `NearMeetsColoursHome`. -/
theorem nearMeetsColours_home_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : NearMeetsAfterHome r α c b b' e l l' t T₁ T)
    (hE : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsColoursHome r α c b b' e l l' t T₁ T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun h => nearMeetsColours_out_of O n8 hB hN hJ h hE) id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsColoursHome` for one of the leaders. -/
theorem nearMeetsColours_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (nearMeetsColoursEpochs w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsColoursHome r α c b b' e l l' t T₁ T ∨ NearMeetsColoursHome r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (nearMeetsAfter_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_left _ _))).imp id
    (.imp (fun h => nearMeetsColours_home_of O n8 hB hN hJ h hE₂) fun h => nearMeetsColours_home_of O.symm n8 hB.symm hN hJ h hE₂)

end SevenLastHomeOutMeetsColours
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
