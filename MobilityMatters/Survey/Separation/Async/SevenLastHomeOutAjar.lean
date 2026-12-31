module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRejoin
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSkewed

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `Ajar`

Hub task 7939, after 7922 (`SevenLastHomeOutRejoin.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that
the paper is right or wrong, and no survey row is booked.  **Partial result**: item (1) of the task, `Ajar`, is reduced to a smaller condition on one state, `Jarred`; it is not closed.  All `Ajar` states with the followers at rest and the target of a leader `Below` its home line are over in time.
Item (2), leaders `Apart` with one of them inside, is closed for the `Old` states if there are followers of two colours, so for three or more colours in all; the rest is open, with two colours in all the whole item.  Item (3), whether a `Dip` occurs: not settled.

The words of `SevenLastHomeOutRejoin.lean` are used: *homecoming* (`HomeX`), *home line*, *good view* (`Snd`), *final view* (`SeesFinal`), *service*, `Below`, `Mixed`, `Split`, `Apart`, `Free`, `Seated`.  The *signal point* of `l` for a follower `d` of its half is `Pt r α c b X d`: there `l` calls `d` to its row under `X`.

## Results

1. **`still_ends`**: the leaders are `Apart`, neither is inside, there are followers of two colours, every follower rests on `X` or on its row under `X`, and `l'` is at `(b', X)` with a target `Below` the home line for `X` (`Still`).  Then the start is over in time.  The other leader may be anywhere else, with any target that is not inside.
2. **`old_ends`**: the leaders are `Apart`, there are followers of two colours, `l'` is at `(b', X)` with a target `Below` the home line, and with the target `(b', X)` for `l'` the state were in order (`Service.InOrder`) under `X` (`Old`).  Then the start is over in time.  Here `l` may be **inside**, on the ray of a signal, and one follower may be on its way down.
3. **`left_ends`**: the same from the state in which `l'` has left `(b', X)` (`Left`).
4. **`ajar_jarred`**: an `Ajar` state is over in time, or it is **`Jarred`**: an `Ajar` state (the field `Jarred.ajar`, so it is not larger) in which each leader is `Bound`.  A leader is `Bound` if its target is not `Below` its home line; or if some follower does not rest and the state is not in order even with the target `(b', X)` for this leader.
   So all shapes of `Ajar.calm` are taken out (`calm_out`).  In an open run such a state is not over at that time; the proof shows that the start is over some epochs later.
5. **`apart_jarred`**: the leaders are `Apart` and `Free`.  Then the start is over in time, or a `Jarred` state comes.
6. **The residual** (`over_or_homeJarred`, for case B with both leaders home): `HomeJarred` is `HomeAjar` of 7922 (a field) with 5 added at every state up to `T₁`, and with: no `Old` state with `Apart` leaders and followers of two colours up to `T₁`.

## Why

* **`l'` leaves within one epoch**, since it is not at its target.  Till then the followers stay, or `l` sees a service; the state is then `Old`, and it stays so (`order_next` of `SevenLastHomeOutSkewed.lean`).  When `l'` has left, all followers rest on `X` or on their rows, but at most one, `d`, that is on its way down while `l` holds its signal (`Old.read`, `Left`).
* **The half of `l'` holds `X`, or both `X` and a row**: `mixed_ends`, `low_ends`; or it has one colour.  Then, and also if this half is on its rows and another follower on `X`, there is a **stuck** follower (`Stuck`, `stuck_ends`): three followers rest on their rows under a height `Z`, and the stuck one rests more than `1/4` away from its own row under `Z`.  So no
  leader has a final view; there is no service, as `l'` is under a follower; and the stuck one never has an open gate for a signal (`gate_in`).
* **All on their rows but `d`** (`Last`, `last_ends`): no leader has a good view while `d` is above its row.  `d` is above its row in the half of `l`, so no final view of `l` allows it; and in a final view of `l'` the leader `l` would have to be at `(b, X)`.  So the start is over, or `d` comes to its row.  A bad look of `l` from inside goes level, towards `1/2` outside (`break_level`).
* **All on their rows** (`Rows`, `rows_end`): the followers stay, as `l` in the box between the signal point for `d` and the height `X` (`Box`) can only call `d`, and to the row on which it is.  Every good view is a final one under `X`.  Each look of `l` from inside brings it nearer to its base column or up by a step (`held_look`), so after at most `climbMoves` epochs it
  aims to a point that is not inside, and one epoch later neither leader is inside.  Then `plain_ends` of 7905 applies.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Eight* is `n8 : 8 ≤ n`.  *Low* is `hB : Low` (at the start no leader is more
than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`); *Bounds* is Low and `hF : IsFrame`.  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns
at `t`).  *Apart* is `A : Apart`, *Two* is `hu : Hues` (followers of two colours), *Free* is `F : Free`.  *Now* is `ht : t ≤ T`.  `hE` gives the number of epochs in the last column.  "Contradiction" means: over in time, as the run is open.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeJarred`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE₁` (from `t` to `T₁`), `hE₂` (from `T₁` to `T`) | PROVED: over in time, or `HomeJarred` for one of the two leaders; `allEpochs`, then `homeJarredEpochs` |
| **`apart_jarred`** | Open, Eight, Low, Apart, Free at `s`, `hE` | PROVED: a `Jarred` state; `jarredEpochs` |
| **`ajar_jarred`** | Open, Eight, Low, `h : Ajar` at `s`, `hE` | PROVED: `Jarred` at `s`; `stillEpochs` |
| `loose_ends` | Open, Eight, Low, `h : Ajar` at `s`, `nb` (`l'` is not `Bound`), `hE` | PROVED: contradiction; `stillEpochs` |
| **`still_ends`** | Open, Eight, Low, Apart, Two, `S : Still` at `s`, `hE` | PROVED: contradiction; `stillEpochs` |
| **`old_ends`** | Open, Eight, Low, Apart, Two, `S : Old` at `s`, `hE` | PROVED: contradiction; `oldEpochs` |
| **`left_ends`** | Open, Eight, Low, Apart, Two, `L : Left` at `s`, `hE` | PROVED: contradiction; `leftEpochs` |
| `last_ends` | Open, Eight, Low, Apart, Two, `S : Last` at `s`, `hE` | PROVED: contradiction; `lastEpochs` |
| `rows_end` | Open, Eight, Low, Apart, Two, `R : Rows` at `s`, `hE` | PROVED: contradiction; `rowsEpochs` |
| `stuck_ends` | Open, Low, Apart, `S : Stuck` at `s`, `hE` | PROVED: contradiction; `J + (N + 2 + 1) + 1` |
| `calm_out` | `rest` (each follower has its target at the height of its place), `hz : Below` (target of `l'`) | PROVED: not `Jarred` |
| `Jarred.moves` | `h : Jarred` | PROVED: some follower does not rest, or the target of neither leader is `Below` its home line |
| `jarred_upto`, `old_none` | as `apart_jarred`, `old_ends`, with `hE` from `T₁` and `hs : s ≤ T₁` | PROVED: the same at every `s ≤ T₁` |
| `few_jarred` | `hE` (`homeJarredEpochs`) | PROVED: also the epochs of its parts |
| `Still.next`, `Still.stay` | `S : Still` at `t`, Open, Now, Apart, Two; the first with Eight, the second with `hi`, `hl` (the follower `i` looks) | PROVED: `Still` with the same target of `l'`, or `Left`, or `Old`, at `t + 1`; and `i` stays at its height |
| `Old.read`, `Old.next` | `S : Old` at `t`, Duo, Apart | PROVED: `l` is `Held`, and at most one follower does not rest; and `Old` or `Left` at `t + 1` |
| `Last.next` | `S : Last` at `t`, Open, Now, Eight, Apart, Two, `up` (`d` is off its row) | PROVED: `Last` at `t + 1` |
| `Last.blind`, `Last.no_home`, `Last.rows` | `S : Last` at `t`; the first two with Duo, Apart, Two; the first with `up` and `hp` (`p` is a leader); the third with `h` (`d` is on its row) | PROVED: no good view; no homecoming; `Rows` |
| `Last.stay`, `Last.down` | `S : Last` at `t`, Open, Now, Eight, Apart, `hl` (the follower looks); the first with `hi`, `id'` (a follower other than `d`) | PROVED: it stays at its height; `d` does not aim under its row |
| `Stuck.next`, `Stuck.stay`, `Stuck.blind` | `S : Stuck` at `t`, Apart; Open and Now for the first two, Duo for the third; `hl` (`f` looks) for the second, `hp` (`p` is a leader) for the third | PROVED: `Stuck` at `t + 1`; `f` stays at its height; no good view |
| `Stuck.ne`, `Stuck.high` | `S : Stuck` | PROVED: `f` is not `g`; some follower is on `X` |
| `Rows.next`, `Rows.lasts` | `R : Rows` at `t` (at `s`), Open, Eight, Apart, Two; Now for the first | PROVED: `Rows` at `t + 1`; at all times from `s` to `T + 1` |
| `Rows.climb` | Open, Eight, Apart, Two, `Rows` at `s`, `u ≤ T`, `m` epochs from `s` to `u`, and the target of `l` is not inside or its `lack` is at most `m` steps | PROVED: at `u` the target of `l` is not inside |
| `held_look` | Open, Now, Apart, Two, `R : Rows` at `t`, `hd` (`d` is a follower of the half of `l`), `bx` (`l` is in the box for `d`), `h0` (it is inside), `hl` (it looks) | PROVED: the new target is in the box, and not inside or nearer by a step |
| `rows_look` | Open, Now, Apart, Two, `R` (every follower is on its row under `X`), `h0` (`l'` is not inside), `hp`, `hl`, `hS` (the leader `p` looks with a good view) | PROVED: a final view, and the target is on the way to `(β, X)` or on the base column |
| `free_look` | Open, Now, Apart, Two, `R`, `h0` as before, `hl` (`l'` looks) | PROVED: the new target of `l'` is not inside |
| `rows_serve` | Duo, Apart, Two, `tm : Team`, `R` as before, `home'` (`l'` is on its base column), `Sv` (a service under `Y`) | PROVED: `X = Y` |
| **`gate_in`** | Duo, `tm : Team`, `nw` (no complete break), `hi`, `hl` (the follower `i` looks), `hz` (it gets a new target), `h0` (`l` is inside), `h1` (`l'` is on its base column) | PROVED: a height `Y` as in the docstring |
| `call_read` | Duo, Eight, `hd`, `bx` as in `held_look`, `hj` (`j` is of the half of `l`), `rows` (the others of this half are on their rows, `d` left out), `k1`, `k2`, `hs` (`l` is at a signal point for `j` under `Ξ`), `good` (the others are on `Ξ` or on their rows under it) | PROVED: `Ξ = X`, `j = d`, and the signal is for the row of `d` |
| `caller_in` | Duo, `home'`, `hf`, `hp`, `ho`, `hs` (a leader with the base of the half of `f` is at the signal point for `f`) | PROVED: this leader is `l` |
| `break_level` | `hn : 5 ≤ n`, `hl : Leads`, `hb`, `hT : Turn` (a look), `hH`, `hWt`, `hS` (no homecoming, no complete break, no good view), `hg`, `low` (some follower is more than `3/4` lower), `hi` (less than `2/5` outside) | PROVED: a level move towards `1/2` outside, all the way or by a step |
| `third_in`, `twin`, `two_but` | Duo; Eight for the first, Apart for the others, Two for the third, `hf` (`f` is a follower) for the second | PROVED: a third follower of the half of `l`; another follower of the same colour; two followers other than `d` of different colours |
| `snd_no_home` | Duo, `z`, `z'` (neither leader is outside) | PROVED: no homecoming |
| `Box.mix`, `Box.ray`, `Box.point`, `below_way`, `mix_out`, `sq_offs` | `hb : b ≠ 0`, and the points and numbers as stated | PROVED: plane geometry |
| `pt_at`, `col_of_row`, `Held.kept`, `Jarred.symm` | as stated | PROVED |
| `Pt`, `Box`, `Held`, `Rows`, `lack`, `climbMoves`, `Kept`, `Stuck`, `Last`, `Left`, `Old`, `Still`, `Bound`, `Jarred`, `HomeJarred`, and the numbers of epochs `rowsEpochs`, `lastEpochs`, `leftEpochs`, `oldEpochs`, `stillEpochs`, `jarredEpochs`, `homeJarredEpochs` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.  The accepted files are not changed.

**Not covered here.**

* **`Jarred`**, what is left of `Ajar`: nothing is proved from there on; it is not shown that it occurs, nor that it does not come again and again.  Left are, by `Jarred.moves`: a follower with an old target, in a state that is not in order for a leader with a target `Below` its home line; or two leaders whose targets are both not `Below` their home lines
  (on `X` or above it on the base column, or outside and too high).
* **Leaders that are `Apart` with one of them inside**, item (2): closed only by `old_ends`, `left_ends`, `last_ends`, `rows_end`, `stuck_ends`, `shut_ends`, `mixed_ends` and `low_ends`, so also for two colours open.
* **Whether a `Dip` occurs at all**, item (3): not settled.  A `Dip` that does not come from `HalfHolds`, `Beneath` and `Below` is not treated by itself.
* **`HalfServed`** (another task): taken over as it is.
* **`GoodOld`** and **`Swing`**: taken over; the results here apply at such a state only if their hypotheses hold there.
* **`Meets` with too few followers at rest on `H`**: two colours or more, and neither `Split` for the half of `l'` nor `Firm` holds; or one colour without a `Pair`.
* **`Meets` with the leader `l` inside, or above `H`, or with a target above `H`**, but for what `pair_ends` closes.
* **`Meets` with `l` going down on its base column, or outside**, if its half does not hold `H`, and neither `Firm` nor `pair_ends` applies, and the half of `l'` is not `Split`.
* **`Back`** with no follower at rest on `H`; **`Ended`** (`Arrived`, and a false start of either leader); **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is; `rest_over` closes `Arrived` and a false start only for `Apart`, `Free` leaders.
* **The target of `l'` strictly inside**: `InLess` is taken over.  If the targets of both leaders are off their base columns, `HomeJarred` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* Whether `Jarred` or `HomeJarred` occurs, and whether they are strictly smaller than `Ajar` and `HomeAjar` (an admitted run that reaches an `Ajar` state that is not `Jarred`), is not proved.  `HomeJarred`, like `HomeAjar`, speaks of all states up to `T₁`; only `Jarred` is a condition on one state.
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

namespace SevenLastHomeOutAjar

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenSeenInside (seenBy mem_seenBy)
open SevenSeenService (SeesFinal)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (ne_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (goneEpochs look_out look_home)
open SevenLastHomeOutCalled
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutServed
open SevenLastHomeOutRegained (Gone look_order no_signal_home signal_one)
open SevenLastHomeOutStale (half_or own_at sig_facts)
open SevenLastHomeOutSkewed (order_next)
open SevenLastHomeOutHalf (Free leadRow leadRow_far view_exact rowOf_sub off_one off_lead near_final rest_next floor floor_le apart_symm lead_col steepMoves third_foll look_apart blindEpochs)
open SevenLastHomeOutReunion (Mixed Rejoin plain_ends mixed_ends plainEpochs Plain free_next look_column)
open SevenLastHomeOutRejoin

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i g : Fin n} {b ρ : ℝ} {z : ℝ × ℝ}

/-- **A bad look of a leader that is less than `2/5` outside and more than `3/4` above some follower**: it goes level, towards `1/2` outside. -/
theorem break_level (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i)
    (hg : Inner n (x g).1) (low : (x g).2 + 3 / 4 < (x i).2) (hi : offs b (x i).1 < 2 / 5) :
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ offs b z.1 = offs b (x i).1 + β * (1 / 2 - offs b (x i).1) ∧ z.2 = (x i).2 ∧ (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) := by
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
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
  have hw : w ≤ (x g).2 - (x i).2 := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h6, -⟩⟩⟩
  · linarith
  · linarith
  · refine ⟨β, b0, b1, ?_, ?_, hd⟩
    · rw [hz]; unfold partWay; simp only; rw [offs_mix hb, half]
    · rw [hz]; unfold partWay; simp
  · exact absurd ⟨hi, by linarith⟩ h6

end look

section box

variable {b X β : ℝ} {S p z : ℝ × ℝ}

/-- **The box of the point `S`**: not further inside than `S`, not lower than `S`, and not above `X`. -/
def Box (b X : ℝ) (S z : ℝ × ℝ) : Prop := offs b S.1 ≤ offs b z.1 ∧ S.2 ≤ z.2 ∧ z.2 ≤ X

theorem Box.mix (hb : b ≠ 0) (h : Box b X S p) (h' : Box b X S z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Box b X S (partWay p z β) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5, h6⟩ := h'
  have e1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p z β).2 = p.2 + β * (z.2 - p.2) := rfl
  refine ⟨by rw [e1]; nlinarith, by rw [e2]; nlinarith, by rw [e2]; nlinarith⟩

/-- On the ray from `(b, X)` to `S` all points are in the box. -/
theorem Box.ray (hb : b ≠ 0) (h1 : offs b S.1 ≤ 0) (h2 : S.2 ≤ X) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Box b X S (onWay b X S β) := by
  have e1 : offs b (onWay b X S β).1 = offs b b + β * (offs b S.1 - offs b b) := offs_mix hb _ _ _
  have e2 : (onWay b X S β).2 = X + β * (S.2 - X) := rfl
  rw [offs_base hb] at e1
  refine ⟨by rw [e1]; nlinarith, by rw [e2]; nlinarith, by rw [e2]; nlinarith⟩

/-- **On the circle of the signal points, inside, the box holds only `S`.** -/
theorem Box.point (hb : b ≠ 0) (h : Box b X S z) (hS : offs b S.1 ^ 2 + (X - S.2) ^ 2 = 1 / 9) (hz : offs b z.1 ^ 2 + (X - z.2) ^ 2 = 1 / 9) (h0 : offs b z.1 < 0) : z = S := by
  obtain ⟨h1, h2, h3⟩ := h
  have k1 : offs b z.1 ^ 2 ≤ offs b S.1 ^ 2 := by nlinarith
  have k2 : (X - z.2) ^ 2 ≤ (X - S.2) ^ 2 := by nlinarith
  have k3 : offs b z.1 ^ 2 = offs b S.1 ^ 2 := by linarith
  have k4 : (X - z.2) ^ 2 = (X - S.2) ^ 2 := by linarith
  refine Prod.ext (offs_inj hb ?_) ?_
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 k3 with h | h <;> linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 k4 with h | h <;> linarith

end box

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k q f d i j p u v : Fin w.1.n}
  {s t τ T T₁ N J : ℕ} {H B X Y Z Ξ y β : ℝ} {y' : Fin w.1.n → ℝ × ℝ}

/-! ## 2. Signals and open gates -/

/-- The signal point of the leader with base `b` for `f` and its own row under `X`. -/
def Pt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (f : Fin w.1.n) : ℝ × ℝ := signalFor w.1.col (plc r α c 0) b X f

theorem pt_at (D : Duo r α c e b b' l l') (hf : Fo r α c f) : signalFor w.1.col (plc r α c t) b X f = Pt r α c b X f := SevenLastHomeOutStale.sig_eq D hf

/-- Three followers of the half of `l`, so one that is neither `i` nor `j`. -/
theorem third_in (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (i j : Fin w.1.n) : ∃ f, InHalf r α c b f ∧ f ≠ i ∧ f ≠ j := by
  obtain ⟨g, k, q, C⟩ := trio_ex D.symm n8
  obtain ⟨h1, h2, h3⟩ := C.ne
  obtain ⟨f1, f2, f3⟩ := C.foll
  obtain ⟨o1, o2, o3⟩ := C.own
  by_cases gi : g = i ∨ g = j
  · by_cases ki : k = i ∨ k = j
    · refine ⟨q, ⟨f3, o3⟩, fun h => ?_, fun h => ?_⟩
      · rcases gi with a | a
        · exact h2 (h.trans a.symm)
        · rcases ki with a' | a'
          · exact h3 (h.trans a'.symm)
          · exact h1 (a.trans a'.symm)
      · rcases gi with a | a
        · rcases ki with a' | a'
          · exact h1 (a.trans a'.symm)
          · exact h3 (h.trans a'.symm)
        · exact h2 (h.trans a.symm)
    · push Not at ki; exact ⟨k, ⟨f2, o2⟩, ki⟩
  · push Not at gi; exact ⟨g, ⟨f1, o1⟩, gi⟩

/-- **A leader in the box of the signal point for `d` that calls `j`** beside a half that is on its rows under `X`: it stands at this point, and calls `d` to its own row. -/
theorem call_read (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hd : InHalf r α c b d) (bx : Box b X (Pt r α c b X d) (plc r α c t l)) (hj : InHalf r α c b j)
    (rows : ∀ i, InHalf r α c b i → i ≠ j → i ≠ d → (plc r α c t i).2 = rowOf w.1.col X i) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card)
    (hs : plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c t j).1 k)
    (good : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ j → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g) :
    Ξ = X ∧ j = d ∧ k = rk (palette w.1.col) (w.1.col d) := by
  obtain ⟨i, hi, ij, id'⟩ := third_in D n8 j d
  have gi := good i (D.inner t hi.1).foll (own_at D hi) ij
  rw [rows i hi ij id'] at gi
  have col : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
  rw [D.column t hj.1] at hs
  obtain ⟨s1, s2, s3, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (col hj.1) hj.2 (Inner.foll hj.1) k1 k2
  rw [← hs] at s1 s2 s3 s4
  obtain ⟨-, d2, d3, d4⟩ := sig_facts (H := X) D hd
  have c2 := bx.2.1
  change (signalFor w.1.col (plc r α c 0) b X d).2 ≤ _ at c2
  have hr : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (mem_palette w.1.col i)
  obtain rfl : Ξ = X := by
    unfold rowOf row at gi
    rcases gi with h | h <;> linarith
  have e1 := bx.point D.b0 d4 s4 s1
  obtain ⟨-, a2, a3⟩ := signals_decode (K := palette w.1.col) (Q := ∅) (Q' := ∅) (T := ((plc r α c 0 j).1, 0)) (T' := ((plc r α c 0 d).1, 0)) (D.lead 0).1
    (col hj.1) (col hd.1) ⟨hs, k1, k2, hj.2, Inner.foll hj.1, by simp⟩ ⟨e1, rk_pos (mem_palette w.1.col d), rk_le _ _, hd.2, Inner.foll hd.1, by simp⟩
  exact ⟨rfl, SevenLastHomeOutSkewed.same_col (t := 0) D hj.1 hd.1 a2, a3⟩

/-- **A follower that moves while `l` is inside and `l'` on its base column has an open gate**: under some height `Y` the leader `l'` is at `(b', Y)` and its followers are on `Y` or on their rows; or all others are on their rows under `Y`, and the
follower itself is on some row under `Y`. -/
theorem gate_in (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (nw : ¬ ∃ h, WaitX (plc r α c t) h) (hi : Fo r α c i) (hl : r.Looks t i)
    (hz : tgt r α c (t + 1) i ≠ plc r α c t i) (h0 : offs b (plc r α c t l).1 < 0) (h1 : (plc r α c t l').1 = b') :
    ∃ Y, |(plc r α c t l).2 - Y| ≤ 1 / 3 ∧
      ((plc r α c t l' = (b', Y) ∧ ∀ g, InHalf r α c b' g → g ≠ i → (plc r α c t g).2 = Y ∨ (plc r α c t g).2 = rowOf w.1.col Y g) ∨
        ((∀ g, Fo r α c g → g ≠ i → (plc r α c t g).2 = rowOf w.1.col Y g) ∧ ∃ a, 1 ≤ rk (palette w.1.col) a ∧ (plc r α c t i).2 = row Y (rk (palette w.1.col) a))) := by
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
  refine ⟨Y + (plc r α c t i).2, by rw [show (plc r α c t l).2 - (Y + (plc r α c t i).2) = (plc r α c t l).2 - (plc r α c t i).2 - Y by ring]; exact v1, ?_⟩
  rcases hX with hX | hX
  · left
    have off : ∀ q ∈ S, Foll w.1.n q.1.1 → Own b' q.1.1 → (sigOf w.1.n (palette w.1.col) b' Y q).1 ≠ b' := fun q hq hf ho => by
      obtain ⟨j, ej, -⟩ := hV.back q hq
      refine SevenMixed.sig_off (D.lead' t).1 ?_ ho hf (rk_pos (hP q hq)) (rk_le _ _)
      rw [ej] at hf ⊢
      exact tm.onCol hf
    constructor
    · obtain ⟨a, ha, -⟩ := hV.all l'
      have h2 : (plc r α c t l').2 - (plc r α c t i).2 = Y := by
        rcases hX.2.2 b' (D.lead' t).1 _ ha (D.lead' t).2 with h | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
        · exact congrArg Prod.snd h
        · have e1 : (plc r α c t l').1 - b' = s * ((sigOf w.1.n (palette w.1.col) b' Y q).1 - b') := e1
          have e2 : (plc r α c t l').2 - (plc r α c t i).2 - Y = s * ((sigOf w.1.n (palette w.1.col) b' Y q).2 - Y) := e2
          rw [h1, sub_self] at e1
          rcases mul_eq_zero.1 e1.symm with h | h
          · rw [h, zero_mul] at e2; linarith
          · exact absurd (sub_eq_zero.1 h) (off q hq hf ho)
      exact Prod.ext h1 (by show _ = Y + _; linarith)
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
  · right
    have R := SevenRowsNear.sig_right D.b0 hV hX (D.lead t) h0
    constructor
    · intro g hg gi
      obtain ⟨a, ha, ha'⟩ := hV.all g
      rw [ha' (D.inner t hg) gi] at ha
      have h : (plc r α c t g).2 - (plc r α c t i).2 = row Y _ := R _ ha (D.inner t hg).foll
      unfold rowOf; rw [er]; linarith
    · obtain ⟨a, ha, -⟩ := hV.all i
      have h : (plc r α c t i).2 - (plc r α c t i).2 = row Y _ := R _ ha hi'.foll
      exact ⟨a, rk_pos (hP _ ha), by rw [er]; linarith⟩

/-! ## 3. All followers at rest on their rows -/

/-- Another follower of the same colour. -/
theorem twin (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hf : Fo r α c f) : ∃ g, Fo r α c g ∧ g ≠ f ∧ w.1.col g = w.1.col f := by
  obtain ⟨g, gf, cg⟩ := w.2.2.2 f
  exact ⟨g, SevenLastHomeOutStale.foll_of D (fun h => A.2 f hf (by rw [← cg, h])) (fun h => A.2 f hf (by rw [← cg, h, A.1])), gf, cg⟩

theorem col_of_row (h : rowOf w.1.col X f = rowOf w.1.col X g) : w.1.col f = w.1.col g := by
  refine rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) ?_
  unfold rowOf row at h
  exact_mod_cast (by linarith : (rk (palette w.1.col) (w.1.col f) : ℝ) = rk (palette w.1.col) (w.1.col g))

/-- **Beside a good view there is no homecoming.** -/
theorem snd_no_home (D : Duo r α c e b b' l l') (z : offs b (plc r α c t l).1 ≤ 0) (z' : offs b' (plc r α c t l').1 ≤ 0) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨β, p, hp, hne⟩ := hH.2.2
  have h1 := (hH.2.1 β p hp).1.1
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (offs_inj D.b0 ((le_antisymm z h1).trans (offs_base D.b0).symm))
  · exact hne (offs_inj D.b0' ((le_antisymm z' h1).trans (offs_base D.b0').symm))

/-- In a service with `l'` on its base column, only `l` calls. -/
theorem caller_in (D : Duo r α c e b b' l l') (home' : (plc r α c t l').1 = b') (hf : Fo r α c f) (hp : Leads (plc r α c t) β p) (ho : Own β (plc r α c t f).1)
    (hs : plc r α c t p = signalFor w.1.col (plc r α c t) β Y f) : InHalf r α c b f ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b Y f := by
  rw [D.column t hf] at ho
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨hf, ho⟩, hs⟩
  · exfalso
    have h1 := (sig_facts (H := Y) D.symm ⟨hf, ho⟩).1
    rw [← SevenLastHomeOutStale.sig_eq D hf (t := t), ← hs, home', offs_base D.b0'] at h1
    exact lt_irrefl _ h1

/-- **All followers on their rows under `X`, and a service under `Y` with `l'` on its base column**: `Y = X`. -/
theorem rows_serve (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) (tm : Team (plc r α c t) w.1.col e) (R : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f)
    (home' : (plc r α c t l').1 = b') (Sv : Serve w.1.col (plc r α c t) y' Y) : X = Y := by
  by_contra ne
  have key : ∀ f, Fo r α c f → rowOf w.1.col X f = Y ∨ (Own b (plc r α c t f).1 ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b Y f) := fun f hf => by
    rcases (Sv.foll f (D.inner t hf).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
    · exact .inl (by rw [← R f hf, h])
    · rw [R f hf] at h
      have := rowOf_sub (w := w) X Y f
      exact absurd (by linarith) ne
    · obtain ⟨h1, h2⟩ := caller_in D home' hf hp ho hs
      exact .inr ⟨own_at D h1, h2⟩
  have two : ∀ f, Fo r α c f → ∃ g, w.1.col g = w.1.col f ∧ rowOf w.1.col X g = Y := fun f hf => by
    rcases key f hf with h | ⟨o, h⟩
    · exact ⟨f, rfl, h⟩
    obtain ⟨g, hg, gf, cg⟩ := twin D A hf
    rcases key g hg with h' | ⟨o', h'⟩
    · exact ⟨g, cg, h'⟩
    · exact absurd (signal_one tm (D.lead t).1 (D.inner t hg).foll o' (D.inner t hf).foll o h' h) gf
  obtain ⟨f, f', hf, hf', nc⟩ := hu
  obtain ⟨g, cg, h⟩ := two f hf
  obtain ⟨g', cg', h'⟩ := two f' hf'
  exact nc (cg.symm.trans ((col_of_row (h.trans h'.symm)).trans cg'))

/-- **All followers on their rows under `X`, `l'` not inside: every good view is one of a final phase under `X`**, and it sends a leader to `(β, X)`, or along its base column. -/
theorem rows_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (R : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f)
    (h0 : 0 ≤ offs b' (plc r α c t l').1) (hp : Leads (plc r α c t) β p) (hl : r.Looks t p) (hS : Snd w.1.col (plc r α c t) p) :
    SeesFinal r α c t p ∧ ∃ zt s, 0 ≤ s ∧ s ≤ 1 ∧ tgt r α c (t + 1) p = partWay (plc r α c t p) zt s ∧ (s = 1 ∨ (δ / α) ^ 2 ≤ Service.sqDist (plc r α c t p) (tgt r α c (t + 1) p)) ∧
      (((plc r α c t p).1 ≠ β ∧ zt = (β, X)) ∨ ((plc r α c t p).1 = β ∧ zt.1 = β)) := by
  have D := O.duo
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' h0).trans (offs_base D.b0').symm)
  have hH := snd_no_home D z z'
  obtain ⟨f₁, f₂, hf₁, hf₂, nc⟩ := id hu
  obtain ⟨a, ha, -, Y, hI⟩ := hS
  have hF : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X := by
    rcases hI with hI | hF
    · obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
      obtain rfl := rows_serve D A hu tm R home' Sv
      have right : ∀ q ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n q.1.1 → Right (palette w.1.col) X q := fun q hq hf => by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        have jp : j ≠ p := ne_of tm hf hp
        have := R j (D.inner 0 (SevenLooseHalt.inner_of tm hf))
        show _ = row X (rk _ (if j = p then a else w.1.col j))
        rw [ite_eq_right jp]; exact this
      have off0 : ∀ q ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n q.1.1 → off (palette w.1.col) X q = 0 := fun q hq hf => sub_eq_zero.2 (right q hq hf)
      exact ⟨fun q hq hf => ⟨by rw [off0 q hq hf]; norm_num, fun h => absurd (off0 q hq hf) h⟩, fun β' hb q hq hw => .inr (.inr (.inr ⟨right, .inl (hI.2.2 β' hb q hq hw)⟩))⟩
    · obtain rfl : X = Y := by
        have h12 : f₁ ≠ f₂ := fun h => nc (by rw [h])
        by_cases h : (plc r α c t f₁).2 = rowOf w.1.col Y f₁
        · have := rowOf_sub (w := w) X Y f₁
          rw [R _ hf₁] at h; linarith
        by_cases h' : (plc r α c t f₂).2 = rowOf w.1.col Y f₂
        · have := rowOf_sub (w := w) X Y f₂
          rw [R _ hf₂] at h'; linarith
        exact absurd (off_one D A tm hp hF hf₁ h hf₂ h') h12
      exact hF
  refine ⟨⟨a, ha, X, hF⟩, ?_⟩
  obtain ⟨zt, s, s0, s1, ez, hd, h⟩ := SevenSeenOver.lead_go tm D.even hp (D.look hl).2.2 hH (O.no_wait ht) (fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [SevenLastHomeOld.not_out D.b0 z, SevenLastHomeOld.not_out D.b0' z']) ha hF ⟨f₁, (D.inner t hf₁).foll, sub_eq_zero.2 (R _ hf₁)⟩
  refine ⟨zt, s, s0, s1, ez, hd, ?_⟩
  rcases h with ⟨-, h⟩ | ⟨h, h', -⟩
  · by_cases k : (plc r α c t p).1 = β
    · exact .inr ⟨k, by rw [h]⟩
    · exact .inl ⟨k, h⟩
  · exact .inr ⟨h, h'⟩

/-- The leader `l` is not inside; or it is, place and target, in the box of the signal point for a follower of its half. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∨ ∃ d, InHalf r α c b d ∧ Box b X (Pt r α c b X d) (plc r α c t l) ∧ Box b X (Pt r α c b X d) (tgt r α c t l)

/-- **All followers rest on their rows under `X`**, `l'` is not inside, and `l` is `Held`. -/
structure Rows (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  rest : ∀ f, Fo r α c f → At r α c (rowOf w.1.col X f) t f
  out : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  held : Held r α c b X l t

/-- The way still to go for a leader inside the box: sideways and up. -/
def lack (b X : ℝ) (z : ℝ × ℝ) : ℝ := -offs b z.1 + (X - z.2)

theorem sq_offs (hb : b ≠ 0) (p z : ℝ × ℝ) : Service.sqDist p z = (offs b z.1 - offs b p.1) ^ 2 + (z.2 - p.2) ^ 2 := by
  unfold Service.sqDist
  rw [SevenReturns.offs_end hb, SevenReturns.offs_end hb]
  linear_combination -(z.1 - p.1) ^ 2 * SevenReturns.sign_sq hb

/-- **A look of `l` from inside the box**: the new target is in the box, and not inside any more, or nearer to that by a step. -/
theorem held_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (R : Rows r α c b b' l l' X t) (hd : InHalf r α c b d)
    (bx : Box b X (Pt r α c b X d) (plc r α c t l)) (h0 : offs b (plc r α c t l).1 < 0) (hl : r.Looks t l) :
    Box b X (Pt r α c b X d) (tgt r α c (t + 1) l) ∧ (0 ≤ offs b (tgt r α c (t + 1) l).1 ∨ lack b X (tgt r α c (t + 1) l) ≤ lack b X (plc r α c t l) - δ / α) := by
  have D := O.duo
  have hρ := D.step_pos
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => absurd (hH.2.1 b l (D.lead t)).1.1 (not_le.2 h0)
  obtain ⟨p1, p2, p3, -⟩ := sig_facts (H := X) D hd
  change offs b (Pt r α c b X d).1 < 0 at p1
  change (Pt r α c b X d).2 < X at p2
  change X - 1 / 3 ≤ (Pt r α c b X d).2 at p3
  have gain : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → (δ / α) ^ 2 ≤ u ^ 2 + v ^ 2 → δ / α ≤ u + v := fun {u v} hu hv h => by nlinarith [mul_nonneg hu hv]
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨-, zt, s, s0, s1, ez, hd, h⟩ := rows_look O ht A hu (fun f hf => (R.rest f hf).1) R.out.1 (D.lead t) hl hS
    have ne : (plc r α c t l).1 ≠ b := fun h => by rw [h, offs_base D.b0] at h0; exact lt_irrefl _ h0
    obtain rfl := (h.resolve_right fun h => ne h.1).2
    have o : offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 + s * (0 - offs b (plc r α c t l).1) := by
      rw [ez]; show offs b (_ + s * (b - _)) = _
      rw [offs_mix D.b0, offs_base D.b0]
    have o2 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + s * (X - (plc r α c t l).2) := by rw [ez]; rfl
    refine ⟨by rw [ez]; exact bx.mix D.b0 ⟨by rw [offs_base D.b0]; exact p1.le, p2.le, le_rfl⟩ s0 s1, ?_⟩
    rcases hd with rfl | hd
    · exact .inl (by rw [o]; linarith)
    · right
      rw [sq_offs D.b0, o, o2] at hd
      have := gain (mul_nonneg s0 (by linarith : 0 ≤ -offs b (plc r α c t l).1)) (mul_nonneg s0 (sub_nonneg.2 bx.2.2)) (by convert hd using 1; ring)
      unfold lack; rw [o, o2]; linarith
  · obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells t)
    have hg' := D.inner 0 hg
    have low : (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2 := by
      rw [(R.rest g hg').1]; linarith [rowOf_le w.1.col X g, bx.2.1]
    obtain ⟨s, s0, s1, o, o2, hd⟩ := break_level D.n5 (D.lead t) D.b0 (D.look hl).2.2 hH (O.no_wait ht) hS hg low (by linarith)
    have up : 0 ≤ s * (1 / 2 - offs b (plc r α c t l).1) := mul_nonneg s0 (by linarith)
    refine ⟨⟨by rw [o]; linarith [bx.1], by rw [o2]; exact bx.2.1, by rw [o2]; exact bx.2.2⟩, ?_⟩
    rcases hd with rfl | hd
    · exact .inl (by rw [o]; linarith)
    · right
      rw [sq_offs D.b0, o, o2] at hd
      have := gain up le_rfl (by convert hd using 1; ring)
      unfold lack; rw [o, o2]; linarith

/-- **A look of a leader that is not inside** keeps it so. -/
theorem free_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (R : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f)
    (h0 : 0 ≤ offs b' (plc r α c t l').1) (hl : r.Looks t l') : 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨H, hH⟩ := hH
    exact (look_home D hl hH).1.1.1
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨-, zt, s, -, -, ez, -, h⟩ := rows_look O ht A hu R h0 (D.lead' t) hl hS
    have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm (in_of_snd D hS).2 h0).trans (offs_base D.b0').symm)
    have h1 : zt.1 = b' := by rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> [exact absurd home' h; exact h]
    rw [ez]; show 0 ≤ offs b' (_ + s * (zt.1 - _))
    rw [h1, home', offs_mix D.b0', offs_base D.b0']; simp
  · exact (le_min (by norm_num) h0).trans (D.bad_mono hl ⟨hH, hS⟩).1

theorem mix_out (hb : b ≠ 0) {p z : ℝ × ℝ} (h : 0 ≤ offs b p.1) (h' : 0 ≤ offs b z.1) (b0 : 0 ≤ β) (b1 : β ≤ 1) : 0 ≤ offs b (partWay p z β).1 := by
  show 0 ≤ offs b (p.1 + β * (z.1 - p.1))
  rw [offs_mix hb]; nlinarith [mul_nonneg b0 h', mul_nonneg (sub_nonneg.2 b1) h]

/-- **One event: `Rows` lasts.** -/
theorem Rows.next (R : Rows r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) : Rows r α c b b' l l' X (t + 1) := by
  have D := O.duo
  have pr : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col X f := fun f hf => (R.rest f hf).1
  refine ⟨fun i hi => rest_next D (R.rest i hi) fun hl => ?_, ?_, ?_⟩
  · obtain ⟨j, hj, ji, -⟩ := third_foll D n8 i i
    rcases half_or D hi with h | h
    swap
    · exact look_row O ht A R.out.1 hi h.2 hj ji (pr i hi) (pr j hj) hl
    rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
    · exact look_row O.symm ht (apart_symm A) z hi h.2 hj ji (pr i hi) (pr j hj) hl
    obtain ⟨d, hd, bx, -⟩ := R.held.resolve_left fun h => absurd h.1 (not_le.2 z)
    have hi' := D.inner t hi
    obtain ⟨-, -, hT⟩ := D.look hl
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']
    have tm := SevenLastMono.team_in D z.le z'
    rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z.le z') hi'.foll hT with k | home | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, -, z1, z2⟩
    · rw [k]
    · exact absurd z (by rw [home b l (D.lead t), offs_base D.b0]; exact lt_irrefl _)
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
      · obtain ⟨rfl, rfl, rfl⟩ := call_read D n8 hd bx h (fun f hf _ _ => pr f hf.1) k1 k2 hs good
        rw [pr i hi] at z2 ⊢
        exact le_antisymm z2 z1
      · exact absurd (own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) own (own_at D h)) D.ne.symm
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]; exact ⟨mix_out D.b0' R.out.1 R.out.2 b0 b1, R.out.2⟩
    · rw [e1]; exact ⟨R.out.1, free_look O ht A hu pr R.out.1 hl⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · unfold Held; rw [e2, e1]
      rcases R.held with h | ⟨d, hd, h1, h2⟩
      · exact .inl ⟨mix_out D.b0 h.1 h.2 b0 b1, h.2⟩
      · exact .inr ⟨d, hd, h1.mix D.b0 h2 b0 b1, h2⟩
    · unfold Held; rw [e1]
      rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
      · exact .inl ⟨z, free_look O.symm ht (apart_symm A) hu pr z hl⟩
      obtain ⟨d, hd, bx, -⟩ := R.held.resolve_left fun h => absurd h.1 (not_le.2 z)
      exact .inr ⟨d, hd, bx, (held_look O ht A hu R hd bx z hl).1⟩

theorem Rows.lasts (R : Rows r α c b b' l l' X s) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    ∀ t, s ≤ t → t ≤ T + 1 → Rows r α c b b' l l' X t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => R
  | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) n8 A hu

/-- The epochs in which a leader in the box comes out. -/
def climbMoves (ρ : ℝ) : ℕ := ⌈2 / 3 / ρ⌉₊

/-- **`l` aims out after some epochs**, and it stays so. -/
theorem Rows.climb (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    ∀ m s u, Rows r α c b b' l l' X s → u ≤ T → r.EpochsBetween m s u → (0 ≤ offs b (tgt r α c s l).1 ∨ lack b X (tgt r α c s l) ≤ m * (δ / α)) → 0 ≤ offs b (tgt r α c u l).1 := by
  have D := O.duo
  -- an aim out stays
  have keep : ∀ s, Rows r α c b b' l l' X s → 0 ≤ offs b (tgt r α c s l).1 → ∀ t, s ≤ t → t ≤ T + 1 → 0 ≤ offs b (tgt r α c t l).1 := by
    intro s R h t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro hT
      have i1 := ih (by omega)
      have R' := R.lasts O n8 A hu t ht (by omega)
      rcases D.one t l with ⟨β, -, -, -, e2⟩ | ⟨hl, e0, -, -⟩
      · rw [e2]; exact i1
      · rw [e0] at i1
        exact free_look O.symm (by omega) (apart_symm A) hu (fun f hf => (R'.rest f hf).1) i1 hl
  intro m
  induction m with
  | zero =>
    intro s u R hu' hE h
    have su : s ≤ u := epochs_le hE
    refine keep s R ?_ u su (by omega)
    rcases h with h | h
    · exact h
    rcases R.held with h' | ⟨d, -, -, bx⟩
    · exact h'.2
    · unfold lack at h
      simp only [Nat.cast_zero, zero_mul] at h
      linarith [bx.2.2]
  | succ m ih =>
    intro s u R hu' hE h
    obtain ⟨v, E, hE⟩ := hE
    have vu := epochs_le hE
    have sv : s ≤ v := E.1
    refine ih v u (R.lasts O n8 A hu v sv (by omega)) hu' hE ?_
    rcases h with h | h
    · exact .inl (keep s R h v sv (by omega))
    obtain ⟨τ, a1, a2, hl, a3, a4⟩ := SevenLooseCut.next_look D E l
    have Rτ := R.lasts O n8 A hu τ a1 (by omega)
    have Rτ' := Rτ.next O (by omega) n8 A hu
    -- the target after the look
    have aim : 0 ≤ offs b (tgt r α c (τ + 1) l).1 ∨ lack b X (tgt r α c (τ + 1) l) ≤ m * (δ / α) := by
      rcases le_or_gt 0 (offs b (plc r α c τ l).1) with z | z
      · exact .inl (free_look O.symm (by omega) (apart_symm A) hu (fun f hf => (Rτ.rest f hf).1) z hl)
      obtain ⟨d, hd, bx, -⟩ := Rτ.held.resolve_left fun h => absurd h.1 (not_le.2 z)
      refine (held_look O (by omega) A hu Rτ hd bx z hl).2.imp id fun k => ?_
      rw [a3] at k
      push_cast at h
      linarith
    -- until the end of the epoch
    have run : ∀ t, τ + 1 ≤ t → t ≤ T + 1 → 0 ≤ offs b (tgt r α c t l).1 ∨ lack b X (tgt r α c t l) ≤ m * (δ / α) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => aim
      | succ t ht ih' =>
        intro hT
        have R' := R.lasts O n8 A hu t (by omega) (by omega)
        rcases D.one t l with ⟨β, -, -, -, e2⟩ | ⟨hl', e0, -, -⟩
        · rw [e2]; exact ih' (by omega)
        · have i1 := ih' (by omega)
          rw [e0] at i1
          rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
          · exact .inl (free_look O.symm (by omega) (apart_symm A) hu (fun f hf => (R'.rest f hf).1) z hl')
          obtain ⟨d, hd, bx, -⟩ := R'.held.resolve_left fun h => absurd h.1 (not_le.2 z)
          exact (held_look O (by omega) A hu R' hd bx z hl').2.imp id fun k => by linarith [i1.resolve_left (not_le.2 z), D.step_pos]
    exact run v (by omega) (by omega)

/-- The epochs of `rows_end`. -/
@[irreducible] def rowsEpochs (J N S m : ℕ) : ℕ := m + (1 + plainEpochs J N S)

/-- **All followers at rest on their rows, `l'` not inside, `l` not inside or in the box of a signal point: over in time.** -/
theorem rows_end (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (R : Rows r α c b b' l l' X s)
    (hE : r.EpochsBetween (rowsEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : False := by
  have D := O.duo
  unfold rowsEpochs at hE
  obtain ⟨u, E₁, hE⟩ := epochs_add _ hE
  obtain ⟨v, ⟨v', E₂, hv⟩, hE⟩ := epochs_add 1 hE
  have hv : v' ≤ v := hv
  have hT := epochs_le hE
  have uv : u ≤ v' := E₂.1
  have su := epochs_le E₁
  have all := R.lasts O n8 A hu
  have a0 : 0 ≤ offs b (tgt r α c u l).1 := by
    refine Rows.climb O n8 A hu _ s u R (by omega) E₁ ?_
    rcases R.held with h | ⟨d, hd, -, bx⟩
    · exact .inl h.2
    right
    obtain ⟨p1, p2, p3, p4⟩ := sig_facts (H := X) D hd
    have q1 : offs b (Pt r α c b X d).1 ≤ _ := bx.1
    have q2 : (Pt r α c b X d).2 ≤ _ := bx.2.1
    change X - 1 / 3 ≤ (Pt r α c b X d).2 at p3
    change offs b (Pt r α c b X d).1 ^ 2 + _ = _ at p4
    have p5 : -(1 / 3) ≤ offs b (Pt r α c b X d).1 := by nlinarith [sq_nonneg (X - (Pt r α c b X d).2)]
    have h1 : 2 / 3 / (δ / α) ≤ (climbMoves (δ / α) : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ D.step_pos] at h1
    unfold lack; linarith
  -- one more epoch, and it is there
  obtain ⟨τ, a1, a2, hl, a3, a4⟩ := SevenLooseCut.next_look D E₂ l
  have F : Free r α c b b' l l' τ := by
    have Rτ := all τ (by omega) (by omega)
    exact ⟨⟨by rw [a3]; exact a0, by rw [a4]; exact a0⟩, Rτ.out⟩
  have K : Plain r α c τ T := fun σ h1 h2 β p hp hl hS => by
    have Rσ := all σ (by omega) (by omega)
    exact (rows_look O h2 A hu (fun f hf => (Rσ.rest f hf).1) Rσ.out.1 hp hl hS).1
  exact plain_ends O n8 hB hN hJ A F K (epochs_earlier (by omega) hE)

/-! ## 4. Three followers on their rows, and one that is stuck -/

/-- A leader and its height: not above `X`, or not inside. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c b X : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).2 ≤ X ∧ (tgt r α c t l).2 ≤ X) ∨ (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1)

theorem Held.kept (h : Held r α c b X l t) : Kept r α c b X l t := by
  rcases h with h | ⟨d, -, h1, h2⟩
  · exact .inr h
  · exact .inl ⟨h1.2.2, h2.2.2⟩

/-- **A follower `f` is stuck**: it rests on `y`, more than `1/4` away from its own row and from the row of the leaders under `Z`, while `g`, `k`, `q` rest on their rows under `Z`; the height `X` is that of `g`, or it is `Z` and that of `f`;
and place and target of `l'` are `Below` the home line for `X`. -/
structure Stuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X Z y : ℝ) (g k q f : Fin w.1.n) (t : ℕ) : Prop where
  seat : Seated r α c b' Z g k q t
  foll : Fo r α c f
  rest : At r α c y t f
  off : 1 / 4 < |y - rowOf w.1.col Z f|
  lead : 1 / 4 < |y - leadRow w l Z|
  top : rowOf w.1.col Z g = X ∨ (Z = X ∧ y = X)
  low : Below b' X (plc r α c t l') ∧ Below b' X (tgt r α c t l')
  kept : Kept r α c b X l t

theorem Stuck.ne (S : Stuck r α c b b' l l' X Z y g k q f t) : f ≠ g := fun h => by
  have := S.off
  rw [← S.rest.1, h, S.seat.rest.1.1, sub_self, abs_zero] at this
  linarith

/-- A follower on `X`. -/
theorem Stuck.high (S : Stuck r α c b b' l l' X Z y g k q f t) : ∃ j, Fo r α c j ∧ (plc r α c t j).2 = X := by
  rcases S.top with h | ⟨-, h⟩
  · exact ⟨g, S.seat.foll.1, S.seat.rest.1.1.trans h⟩
  · exact ⟨f, S.foll, S.rest.1.trans h⟩

/-- **No leader has a good view.** -/
theorem Stuck.blind (S : Stuck r α c b b' l l' X Z y g k q f t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have o : offs b' (plc r α c t l').1 = 0 := le_antisymm z' S.low.1.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o.trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    obtain ⟨j, hj, jX⟩ := S.high
    have hrow := rowOf_le w.1.col Y j
    have := S.low.1.lt o
    rcases (Sv.foll j (D.inner t hj).foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
  · obtain rfl : Z = Y := by
      by_cases h : (plc r α c t g).2 = rowOf w.1.col Y g
      · have := rowOf_sub (w := w) Z Y g
        rw [S.seat.rest.1.1] at h; linarith
      by_cases h' : (plc r α c t k).2 = rowOf w.1.col Y k
      · have := rowOf_sub (w := w) Z Y k
        rw [S.seat.rest.2.1.1] at h'; linarith
      exact absurd (off_one D A tm hp hF S.seat.foll.1 h S.seat.foll.2.1 h') S.seat.ne.1
    have := near_final D hp hF S.foll
    rw [S.rest.1] at this
    exact absurd S.off (not_lt.2 this)

/-- **A look of the stuck follower**: it stays. -/
theorem Stuck.stay (S : Stuck r α c b b' l l' X Z y g k q f t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hl : r.Looks t f) :
    (tgt r α c (t + 1) f).2 = (plc r α c t f).2 := by
  have D := O.duo
  have fg := S.ne
  have hf' := D.inner t S.foll
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · rw [SevenLastInsideOld.out_still O ht hf' hT (D.lead t) z]
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hf' hT (D.lead' t) z']
  have tm := SevenLastMono.team_in D z z'
  have o' : offs b' (plc r α c t l').1 = 0 := le_antisymm z' S.low.1.1
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' (o'.trans (offs_base D.b0').symm)
  by_contra mv
  have mv' : tgt r α c (t + 1) f ≠ plc r α c t f := fun h => mv (by rw [h])
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z z') hf'.foll hT with h | home | ⟨β, p, hp, own, Ξ, κ, k1, k2, hs, good, top, z1, z2⟩
  · exact mv' h
  · rcases SevenLastFalls.look_read tm D.even hf'.foll hT home with h | ⟨a, W, V, γ, σ, g0, g1, ez, hs, hs0⟩
    · exact mv' h
    have e1 := view_exact D A V S.seat.foll.1 fg.symm
    have e2 := rowOf_sub (w := w) Z W g
    rw [S.seat.rest.1.1] at e1
    obtain rfl : Z = W := by linarith
    by_cases ha : a = w.1.col l
    · subst ha
      have := V.own.1
      rw [S.rest.1] at this
      exact absurd S.lead (not_lt.2 this)
    · have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have k1 : σ = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have k2 : (plc r α c t f).2 - row Z (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      exact mv (by rw [ez, k1]; linear_combination -γ * k2)
  · obtain ⟨-, s2, s3, -⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hf'.foll) own hf'.foll k1 k2
    have s1 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hf'.foll) own hf'.foll k1 k2).1
    rw [← hs] at s1 s2 s3
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    swap
    · linarith
    have rg := S.seat.rest.1.1
    obtain ⟨Y, hY, ⟨h1, h2⟩ | ⟨h1, a, a1, h2⟩⟩ := gate_in D tm (O.no_wait ht) S.foll hl mv' s1 home'
    · have lt := S.low.1.lt o'
      rw [h1] at lt
      have lt : Y < X := lt
      have gg := h2 g ⟨S.seat.foll.1, S.seat.own.1⟩ fg.symm
      have := rowOf_le w.1.col Y g
      rw [rg] at gg
      rcases S.top with h | ⟨rfl, h⟩
      · rw [h] at gg
        rcases gg with h | h <;> linarith
      · have e2 := rowOf_sub (w := w) Z Y g
        have := rowOf_le w.1.col Z g
        rw [S.rest.1, h] at top
        rcases gg with h | h
        · linarith [(abs_le.1 hY).2]
        · linarith
    · have e1 := h1 g S.seat.foll.1 fg.symm
      have e2 := rowOf_sub (w := w) Z Y g
      rw [rg] at e1
      obtain rfl : Z = Y := by linarith
      rcases S.top with h | ⟨rfl, h⟩
      · have := rowOf_le w.1.col Z g
        rcases S.kept with u | u
        · linarith [(abs_le.1 hY).1, u.1]
        · linarith [u.1]
      · have a1 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast a1
        rw [S.rest.1, h] at h2
        unfold row at h2; linarith

/-- **One event: it stays stuck.** -/
theorem Stuck.next (S : Stuck r α c b b' l l' X Z y g k q f t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') : Stuck r α c b b' l l' X Z y g k q f (t + 1) := by
  have D := O.duo
  obtain ⟨j, hj, jX⟩ := S.high
  have hH := S.low.1.no_home D hj jX
  refine ⟨S.seat.next O ht A S.low.1.1, S.foll, rest_next D S.rest fun hl => S.stay O ht A hl, S.off, S.lead, S.top, ?_, ?_⟩
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]; exact ⟨S.low.1.mix D.b0' S.low.2 b0 b1, S.low.2⟩
    · rw [e1]
      refine ⟨S.low.1, ?_⟩
      have h := S.low.1
      rcases look_out O ht hl hH (S.blind D A (D.lead' t)) hj jX h.1 h.beneath.2 with k | ⟨k1, k2, k3⟩
      · exact .of_past k
      · rcases h.1.eq_or_lt with z | z
        · have := h.lt z.symm
          refine ⟨by rw [k1]; exact h.1, .inl ?_⟩
          rw [k1, ← z, min_eq_right (by norm_num)]; linarith
        · rw [k3 z]; exact h
  · unfold Kept
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e2, e1]
      rcases S.kept with u | u
      · refine .inl ⟨?_, u.2⟩
        show (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) ≤ X
        nlinarith [mul_nonneg b0 (sub_nonneg.2 u.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u.1)]
      · exact .inr ⟨mix_out D.b0 u.1 u.2 b0 b1, u.2⟩
    · rw [e1]
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, S.blind D A (D.lead t)⟩
      exact S.kept.imp (fun u => ⟨u.1, m2.trans u.1⟩) fun u => ⟨u.1, (le_min (by norm_num) u.1).trans m1⟩

/-- **A stuck follower: over in time.** -/
theorem stuck_ends (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (S : Stuck r α c b b' l l' X Z y g k q f s) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have all : ∀ t, s ≤ t → t ≤ T → Stuck r α c b b' l l' X Z y g k q f t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) A
  exact SevenLastHomeAlone.blind_over O hB hN hJ S.foll (fun τ a1 a2 => by
    have K := all τ a1 a2
    obtain ⟨j, hj, jX⟩ := K.high
    exact K.low.1.no_home D hj jX) (fun τ a1 a2 _ => (all τ a1 a2).blind D A (D.lead' τ)) (fun τ a1 a2 => (all τ a1 a2).rest) hE

/-! ## 5. All followers on their rows but one, that is on its way down -/

/-- **All followers but `d` rest on their rows under `X`; `d`, of the half of `l`, is above its row, or rests there**; both leaders are lower than `X`, `l'` is not inside, and `l` is not inside or in the box of the signal point for `d`. -/
structure Last (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  half : InHalf r α c b d
  rest : ∀ f, Fo r α c f → f ≠ d → At r α c (rowOf w.1.col X f) t f
  above : rowOf w.1.col X d ≤ (plc r α c t d).2 ∧ rowOf w.1.col X d ≤ (tgt r α c t d).2
  there : (plc r α c t d).2 = rowOf w.1.col X d → (tgt r α c t d).2 = rowOf w.1.col X d
  out : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  low' : (plc r α c t l').2 < X ∧ (tgt r α c t l').2 < X
  low : (plc r α c t l).2 < X ∧ (tgt r α c t l).2 < X
  held : (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∨ (Box b X (Pt r α c b X d) (plc r α c t l) ∧ Box b X (Pt r α c b X d) (tgt r α c t l))

/-- Two followers other than `d` with different colours. -/
theorem two_but (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) (d : Fin w.1.n) :
    ∃ f f', (Fo r α c f ∧ f ≠ d) ∧ (Fo r α c f' ∧ f' ≠ d) ∧ w.1.col f ≠ w.1.col f' := by
  have one : ∀ f, Fo r α c f → ∃ g, (Fo r α c g ∧ g ≠ d) ∧ w.1.col g = w.1.col f := fun f hf => by
    by_cases h : f = d
    · obtain ⟨g, hg, gf, cg⟩ := twin D A hf
      exact ⟨g, ⟨hg, h ▸ gf⟩, cg⟩
    · exact ⟨f, ⟨hf, h⟩, rfl⟩
  obtain ⟨f, f', hf, hf', nc⟩ := hu
  obtain ⟨g, hg, cg⟩ := one f hf
  obtain ⟨g', hg', cg'⟩ := one f' hf'
  exact ⟨g, g', hg, hg', by rw [cg, cg']; exact nc⟩

theorem Last.rows (S : Last r α c b b' l l' X d t) (h : (plc r α c t d).2 = rowOf w.1.col X d) : Rows r α c b b' l l' X t :=
  ⟨fun f hf => by
    by_cases fd : f = d
    · rw [fd]; exact ⟨h, S.there h⟩
    · exact S.rest f hf fd, S.out, S.held.imp id fun h => ⟨d, S.half, h⟩⟩

theorem Last.no_home (S : Last r α c b b' l l' X d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, hH⟩
  obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu d
  have h1 := hH.1 f (D.inner t hf)
  have h2 := hH.1 f' (D.inner t hf')
  rw [(S.rest f hf fd).1] at h1
  rw [(S.rest f' hf' fd').1] at h2
  exact nc (col_of_row (h1.trans h2.symm))

/-- **While `d` is above its row, no leader has a good view.** -/
theorem Last.blind (S : Last r α c b b' l l' X d t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') (hu : Hues r α c) (up : (plc r α c t d).2 ≠ rowOf w.1.col X d)
    (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.out.1).trans (offs_base D.b0').symm)
  obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu d
  obtain ⟨a, ha, -, Y, hI | hF⟩ := hS
  · have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home').1
    obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
    have YX : Y < X := by rw [← top]; exact S.low'.1
    -- a caller is under `Y`, near to it, so `Y` is near to `X`
    have key : ∀ f, Fo r α c f → f ≠ d → rowOf w.1.col X f = Y ∨ X - 1 / 3 < Y := fun f hf fd => by
      rcases (Sv.foll f (D.inner t hf).foll).2 with ⟨-, h | h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
      · exact .inl (by rw [← (S.rest f hf fd).1, h])
      · rw [(S.rest f hf fd).1] at h
        have := rowOf_sub (w := w) X Y f
        linarith
      · right
        obtain ⟨h1, h2⟩ := caller_in D home' hf hp ho hs
        rw [SevenLastHomeOutStale.sig_eq D hf] at h2
        obtain ⟨q1, q2, -, -⟩ := sig_facts (H := Y) D h1
        rw [← h2] at q1 q2
        have bx := (S.held.resolve_left fun h => absurd h.1 (not_le.2 q1)).1.2.1
        have p3 := (sig_facts (H := X) D S.half).2.2.1
        change X - 1 / 3 ≤ (Pt r α c b X d).2 at p3
        linarith
    have near : ¬ X - 1 / 3 < Y := fun h => by
      -- then nobody else rests, but only one can call
      have call : ∀ f, Fo r α c f → f ≠ d → InHalf r α c b f ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b Y f := fun f hf fd => by
        have r1 := (S.rest f hf fd).1
        have r2 := rowOf_le w.1.col X f
        rcases (Sv.foll f (D.inner t hf).foll).2 with ⟨-, h' | h'⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
        · linarith
        · rw [r1] at h'
          have := rowOf_sub (w := w) X Y f
          linarith
        · exact caller_in D home' hf hp ho hs
      obtain ⟨c1, c2⟩ := call f hf fd
      obtain ⟨c3, c4⟩ := call f' hf' fd'
      exact nc (by rw [signal_one tm (D.lead t).1 (D.inner t hf).foll (own_at D c1) (D.inner t hf').foll (own_at D c3) c2 c4])
    exact nc (col_of_row (((key f hf fd).resolve_right near).trans ((key f' hf' fd').resolve_right near).symm))
  · obtain rfl : X = Y := by
      have ff : f ≠ f' := fun h => nc (by rw [h])
      by_cases h : (plc r α c t f).2 = rowOf w.1.col Y f
      · have := rowOf_sub (w := w) X Y f
        rw [(S.rest f hf fd).1] at h; linarith
      by_cases h' : (plc r α c t f').2 = rowOf w.1.col Y f'
      · have := rowOf_sub (w := w) X Y f'
        rw [(S.rest f' hf' fd').1] at h'; linarith
      exact absurd (off_one D A tm hp hF hf h hf' h') ff
    have gt : rowOf w.1.col X d < (plc r α c t d).2 := lt_of_le_of_ne S.above.1 (Ne.symm up)
    obtain ⟨-, -, ⟨h, -⟩ | ⟨-, own⟩⟩ := off_lead D A tm hp hF S.half.1 up
    · linarith
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    · exact own (own_at D S.half)
    have fd := (D.inner t S.half.1).foll
    obtain ⟨-, -, turn⟩ := (hF.1 _ (mem_seenBy (ne_of tm fd hp)) fd).2 (sub_ne_zero.2 up)
    obtain ⟨-, t1, t2⟩ := turn b (D.lead t).1 _ (mem_seenBy (a := a) (SevenLastHomeOutSkewed.lead_ne D)) (D.lead t).2
    have np : ¬ Placed w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) b X (plc r α c t l, w.1.col l) := by
      rintro ⟨⟨q, hq, fq, cq⟩, -⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      simp only [ne_of tm fq hp, ↓reduceIte] at cq
      exact A.2 j (D.inner 0 (SevenLooseHalt.inner_of tm fq)) cq
    rcases lt_trichotomy (w.1.col l) (w.1.col d) with h | h | h
    · exact np (t1 h)
    · exact A.2 d S.half.1 h.symm
    · rcases t2 h with h | h
      · exact np h
      · have h : plc r α c t l = (b, X) := h
        have := S.low.1
        rw [h] at this
        exact lt_irrefl _ this

/-- **A look of a follower other than `d`**: it stays. -/
theorem Last.stay (S : Last r α c b b' l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hi : Fo r α c i) (id' : i ≠ d) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  obtain ⟨j, hj, ji, jd⟩ := third_foll D n8 i d
  have ri := (S.rest i hi id').1
  have rj := (S.rest j hj jd).1
  rcases half_or D hi with h | h
  swap
  · exact look_row O ht A S.out.1 hi h.2 hj ji ri rj hl
  rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
  · exact look_row O.symm ht (apart_symm A) z hi h.2 hj ji ri rj hl
  obtain ⟨bx, -⟩ := S.held.resolve_left fun h => absurd h.1 (not_le.2 z)
  have hi' := D.inner t hi
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']
  have tm := SevenLastMono.team_in D z.le z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z.le z') hi'.foll hT with k | home | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, -, -, -⟩
  · rw [k]
  · exact absurd z (by rw [home b l (D.lead t), offs_base D.b0]; exact lt_irrefl _)
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    · exact absurd (call_read D n8 S.half bx h (fun f hf _ fd => (S.rest f hf.1 fd).1) k1 k2 hs good).2.1 id'
    · exact absurd (own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) own (own_at D h)) D.ne.symm

/-- **A look of `d` from above its row**: the new target is not below its row. -/
theorem Last.down (S : Last r α c b b' l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hl : r.Looks t d) :
    rowOf w.1.col X d ≤ (tgt r α c (t + 1) d).2 := by
  have D := O.duo
  have hd := S.half
  have hi' := D.inner t hd.1
  obtain ⟨-, -, hT⟩ := D.look hl
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z]; exact S.above.1
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · rw [SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z']; exact S.above.1
  have tm := SevenLastMono.team_in D z z'
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (snd_no_home D z z') hi'.foll hT with k | home | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, -, z1, -⟩
  · rw [k]; exact S.above.1
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, W, V, γ, σ, g0, g1, ez, hs, hs0⟩
    · rw [h]; exact S.above.1
    obtain ⟨j, hj, jd, -⟩ := third_foll D n8 d d
    have e1 := view_exact D A V hj jd
    have e2 := rowOf_sub (w := w) X W j
    rw [(S.rest j hj jd).1] at e1
    obtain rfl : X = W := by linarith
    by_cases ha : a = w.1.col l
    · subst ha
      have o := V.own.1
      have far := leadRow_far A hd.1 X
      have ab := S.above.1
      unfold leadRow at far
      generalize row X (rk (palette w.1.col) (w.1.col l)) = R at o ez far
      obtain ⟨a1, a2⟩ := abs_le.1 o
      obtain ⟨a3, a4⟩ := abs_le.1 hs
      have := (SevenLastHomeFew.hull a1 a2 a3 a4 g0 g1).1
      rcases le_abs.1 far with k | k
      · linarith
      · rw [ez]; linarith
    · have no : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a → False := fun β p hp h => ha (h.symm.trans (lead_col D A hp))
      have k1 : σ = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := hs0 h
        exact no β p hp hc
      have k2 : (plc r α c t d).2 - row X (rk (palette w.1.col) a) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := V.own.2 h
        exact no β p hp hc
      have : (tgt r α c (t + 1) d).2 = (plc r α c t d).2 := by rw [ez, k1]; linear_combination -γ * k2
      rw [this]; exact S.above.1
  · have s1 := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at s1
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    · obtain ⟨bx, -⟩ := S.held.resolve_left fun h => absurd h.1 (not_le.2 s1)
      obtain ⟨rfl, -, rfl⟩ := call_read D n8 hd bx hd (fun f hf fd _ => (S.rest f hf.1 fd).1) k1 k2 hs good
      exact z1
    · exact absurd (own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) own (own_at D hd)) D.ne.symm

/-- **One event while `d` is above its row.** -/
theorem Last.next (S : Last r α c b b' l l' X d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c)
    (up : (plc r α c t d).2 ≠ rowOf w.1.col X d) : Last r α c b b' l l' X d (t + 1) := by
  have D := O.duo
  have hH := S.no_home D A hu
  have gt : rowOf w.1.col X d < (plc r α c t d).2 := lt_of_le_of_ne S.above.1 (Ne.symm up)
  refine ⟨S.half, fun f hf fd => rest_next D (S.rest f hf fd) fun hl => S.stay O ht n8 A hf fd hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases D.one t d with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, S.above.2⟩
      show _ ≤ (plc r α c t d).2 + β * ((tgt r α c t d).2 - (plc r α c t d).2)
      nlinarith [mul_nonneg b0 (sub_nonneg.2 S.above.2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 S.above.1)]
    · rw [e1]; exact ⟨S.above.1, S.down O ht n8 A hl⟩
  · rcases D.one t d with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      intro h
      have h : (plc r α c t d).2 + β * ((tgt r α c t d).2 - (plc r α c t d).2) = rowOf w.1.col X d := h
      have h1 := mul_nonneg b0 (sub_nonneg.2 S.above.2)
      have h2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 S.above.1)
      have h3 : (1 - β) * ((plc r α c t d).2 - rowOf w.1.col X d) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h3 | h3
      · obtain rfl : β = 1 := by linarith
        linarith
      · linarith
    · rw [e1]; exact fun h => absurd h up
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]; exact ⟨mix_out D.b0' S.out.1 S.out.2 b0 b1, S.out.2⟩
    · rw [e1]; exact ⟨S.out.1, (le_min (by norm_num) S.out.1).trans (D.bad_mono hl ⟨hH, S.blind D A hu up (D.lead' t)⟩).1⟩
  · rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]; exact ⟨SevenLastBadInside.mix_lt b0 b1 S.low'.1 S.low'.2, S.low'.2⟩
    · rw [e1]; exact ⟨S.low'.1, (D.bad_mono hl ⟨hH, S.blind D A hu up (D.lead' t)⟩).2.trans_lt S.low'.1⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]; exact ⟨SevenLastBadInside.mix_lt b0 b1 S.low.1 S.low.2, S.low.2⟩
    · rw [e1]; exact ⟨S.low.1, (D.symm.bad_mono hl ⟨hH, S.blind D A hu up (D.lead t)⟩).2.trans_lt S.low.1⟩
  · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e2, e1]
      exact S.held.imp (fun h => ⟨mix_out D.b0 h.1 h.2 b0 b1, h.2⟩) fun h => ⟨h.1.mix D.b0 h.2 b0 b1, h.2⟩
    · rw [e1]
      have hS := S.blind D A hu up (D.lead t)
      rcases le_or_gt 0 (offs b (plc r α c t l).1) with z | z
      · exact .inl ⟨z, (le_min (by norm_num) z).trans (D.symm.bad_mono hl ⟨hH, hS⟩).1⟩
      obtain ⟨bx, -⟩ := S.held.resolve_left fun h => absurd h.1 (not_le.2 z)
      obtain ⟨g, hg, gd, -⟩ := third_foll D n8 d d
      have p3 := (sig_facts (H := X) D S.half).2.2.1
      change X - 1 / 3 ≤ (Pt r α c b X d).2 at p3
      have low : (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2 := by
        rw [(S.rest g hg gd).1]; linarith [rowOf_le w.1.col X g, bx.2.1]
      obtain ⟨s, s0, s1, o, o2, -⟩ := break_level D.n5 (D.lead t) D.b0 (D.look hl).2.2 hH (O.no_wait ht) hS (D.inner t hg) low (by linarith)
      have up : 0 ≤ s * (1 / 2 - offs b (plc r α c t l).1) := mul_nonneg s0 (by linarith)
      exact .inr ⟨bx, by rw [o]; linarith [bx.1], by rw [o2]; exact bx.2.1, by rw [o2]; exact bx.2.2⟩

/-- The epochs of `last_ends`. -/
@[irreducible] def lastEpochs (J N S m : ℕ) : ℕ := J + (N + 2 + 1) + 1 + rowsEpochs J N S m

/-- **All followers on their rows but one above its row: over in time.** -/
theorem last_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : Last r α c b b' l l' X d s)
    (hE : r.EpochsBetween (lastEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : False := by
  have D := O.duo
  unfold lastEpochs at hE
  obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  by_cases h : ∃ t, s ≤ t ∧ t ≤ u ∧ Rows r α c b b' l l' X t
  · obtain ⟨t, -, h2, R⟩ := h
    exact rows_end O n8 hB hN hJ A hu R (epochs_earlier h2 E₂)
  push Not at h
  have all : ∀ t, s ≤ t → t ≤ u → Last r α c b b' l l' X d t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih =>
      intro hu'
      have K := ih (by omega)
      exact K.next O (by omega) n8 A hu fun k => h t ht (by omega) (K.rows k)
  obtain ⟨g, hg, gd, -⟩ := third_foll D n8 d d
  exact SevenLastHomeAlone.blind_over (O.mono hT) hB hN hJ hg (fun τ a1 a2 => (all τ a1 a2).no_home D A hu)
    (fun τ a1 a2 _ => (all τ a1 a2).blind D A hu (fun k => h τ a1 a2 ((all τ a1 a2).rows k)) (D.lead' τ)) (fun τ a1 a2 => (all τ a1 a2).rest g hg gd) E₁

/-! ## 6. The leader `l'` has left -/

/-- **`l'` has left `(b', X)` with an old target `Below` the home line**: the followers rest on `X` or on their rows, but at most one, `d` of the half of `l`, that is on its way down to its row while `l` holds its signal. -/
structure Left (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  low : Below b' X (plc r α c t l') ∧ Below b' X (tgt r α c t l')
  base : offs b' (tgt r α c t l').1 = 0 → offs b' (plc r α c t l').1 = 0
  out : 0 < offs b' (tgt r α c t l').1 → 0 < offs b' (plc r α c t l').1
  held : Held r α c b X l t
  foll : (∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f) ∨
    ∃ d, InHalf r α c b d ∧ (rowOf w.1.col X d ≤ (tgt r α c t d).2 ∧ (tgt r α c t d).2 ≤ (plc r α c t d).2) ∧ (plc r α c t l = Pt r α c b X d ∧ tgt r α c t l = Pt r α c b X d) ∧
      ∀ f, Fo r α c f → f ≠ d → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f

/-- The epochs of `left_ends`. -/
@[irreducible] def leftEpochs (J N S m : ℕ) : ℕ := goneEpochs J N + lastEpochs J N S m

/-- **`l'` has left: over in time.** -/
theorem left_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (L : Left r α c b b' l l' X s)
    (hE : r.EpochsBetween (leftEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : False := by
  have D := O.duo
  unfold leftEpochs at hE
  have hE₁ := epochs_fewer hE (Nat.le_add_right (goneEpochs J N) _)
  have hE₂ := epochs_fewer hE (Nat.le_add_left (lastEpochs J N _ _) _)
  have hE' := hE₂
  unfold lastEpochs at hE'
  have hE₃ := epochs_fewer hE' (Nat.le_add_right (J + (N + 2 + 1) + 1) _)
  have hE₄ := epochs_fewer hE' (Nat.le_add_left (rowsEpochs J N _ _) _)
  -- one follower `d` may be on its way
  obtain ⟨d, hd⟩ : ∃ d, ∀ f, Fo r α c f → (f ≠ d ∨ InHalf r α c b' f) → At r α c X s f ∨ At r α c (rowOf w.1.col X f) s f := by
    rcases L.foll with h | ⟨d, h1, -, -, h4⟩
    · exact ⟨l, fun f hf _ => h f hf⟩
    · refine ⟨d, fun f hf h => h4 f hf ?_⟩
      rcases h with h | h
      · exact h
      · rintro rfl
        exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf⟩ h1.2 h.2)
  have half : ∀ f, InHalf r α c b' f → At r α c X s f ∨ At r α c (rowOf w.1.col X f) s f := fun f hf => hd f hf.1 (.inr hf)
  by_cases nM : Mixed r α c b' X s
  · exact mixed_ends O hB hN hJ A nM L.low.1.beneath L.low.2 hE₁
  by_cases nS : Split r α c b' X s
  · exact low_ends O hB hN hJ nS L.low.1.beneath L.low.2 hE₁
  obtain ⟨g, k, q, C⟩ := trio_ex D n8
  obtain ⟨⟨fg, fk, fq⟩, ⟨og, ok, oq⟩, ⟨gk, qg, qk⟩, kind⟩ := id C
  by_cases gX : At r α c X s g
  · -- the half of `l'` is on `X`, in one colour
    have onX : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → At r α c X s f := fun f hf of =>
      (half f ⟨hf, of⟩).resolve_right fun hr => nM ⟨g, f, ⟨fg, og, gX⟩, hf, of, hr⟩
    have cq : w.1.col q = w.1.col g := by
      by_contra hc
      have a2 := onX k fk ok
      exact nS ⟨g, k, q, C, ⟨gX, a2.by, (onX q fq oq).by, fun _ => a2⟩, hc⟩
    have ck := (kind.resolve_left fun h => h.1 cq).1.1
    have S := three_of_level C ck cq gX (onX k fk ok) (onX q fq oq)
    -- a follower of another colour that rests
    obtain ⟨f, ⟨hf, fd⟩, nc⟩ : ∃ f, (Fo r α c f ∧ f ≠ d) ∧ w.1.col f ≠ w.1.col g := by
      obtain ⟨f, f', h1, h2, nc⟩ := two_but D A hu d
      by_cases h : w.1.col f = w.1.col g
      · exact ⟨f', h2, fun h' => nc (h.trans h'.symm)⟩
      · exact ⟨f, h1, h⟩
    have rf := SevenLastHomeOutHalf.rk_far (mem_palette w.1.col f) (mem_palette w.1.col g) nc
    have rl := SevenLastHomeOutHalf.rk_far (mem_palette w.1.col g) (mem_palette w.1.col l) (A.2 g fg)
    have pg := SevenLastHomeOutStale.rk_one (w := w) g
    have e1 : rowOf w.1.col (topOf w g X) g = X := row_topOf rfl
    rcases hd f hf (.inl fd) with h | h
    · refine stuck_ends (f := f) (y := X) O hB hN hJ A ⟨S, hf, h, ?_, ?_, .inl e1, L.low, L.held.kept⟩ hE₃
      · have : X - rowOf w.1.col (topOf w g X) f = (rk (palette w.1.col) (w.1.col f) : ℝ) - rk (palette w.1.col) (w.1.col g) := by unfold rowOf row topOf; ring
        rw [this]; linarith
      · have : X - leadRow w l (topOf w g X) = -((rk (palette w.1.col) (w.1.col g) : ℝ) - rk (palette w.1.col) (w.1.col l)) := by unfold leadRow row topOf; ring
        rw [this, abs_neg]; linarith
    · refine stuck_ends (f := f) (y := rowOf w.1.col X f) O hB hN hJ A ⟨S, hf, h, ?_, ?_, .inl e1, L.low, L.held.kept⟩ hE₃
      · have : rowOf w.1.col X f - rowOf w.1.col (topOf w g X) f = -(rk (palette w.1.col) (w.1.col g) + 1 / 2 : ℝ) := by unfold rowOf row topOf; ring
        rw [this, abs_neg, abs_of_pos (by linarith)]; linarith
      · have : rowOf w.1.col X f - leadRow w l (topOf w g X) =
            (((rk (palette w.1.col) (w.1.col l) : ℤ) - rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col f) : ℤ) : ℝ) - 1 / 2 := by
          unfold leadRow rowOf row topOf; push_cast; ring
        rw [this]
        generalize ((rk (palette w.1.col) (w.1.col l) : ℤ) - rk (palette w.1.col) (w.1.col g) - rk (palette w.1.col) (w.1.col f) : ℤ) = m
        rcases le_or_gt m 0 with h | h
        · have : (m : ℝ) ≤ 0 := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]; linarith
        · have : (1 : ℝ) ≤ m := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
  -- the half of `l'` is on its rows
  have gr := (half g ⟨fg, og⟩).resolve_left gX
  have onR : ∀ f, Fo r α c f → Own b' (plc r α c 0 f).1 → At r α c (rowOf w.1.col X f) s f := fun f hf of =>
    (half f ⟨hf, of⟩).resolve_left fun hx => nM ⟨f, g, ⟨hf, of, hx⟩, fg, og, gr⟩
  have S : Seated r α c b' X g k q s := ⟨C.foll, C.own, C.ne, gr, onR k fk ok, onR q fq oq⟩
  by_cases hX : ∃ f, Fo r α c f ∧ At r α c X s f
  · obtain ⟨f, hf, h⟩ := hX
    refine stuck_ends (f := f) (y := X) O hB hN hJ A ⟨S, hf, h, ?_, ?_, .inr ⟨rfl, rfl⟩, L.low, L.held.kept⟩ hE₃
    · have := rowOf_le w.1.col X f
      rw [abs_of_pos (by linarith)]; linarith
    · have := SevenLastHomeOutStale.rk_one (w := w) l
      have e1 : X - leadRow w l X = rk (palette w.1.col) (w.1.col l) + 1 / 2 := by unfold leadRow row; ring
      rw [e1, abs_of_pos (by linarith)]; linarith
  push Not at hX
  rcases L.foll with h | ⟨d, h1, ⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩
  · exact rows_end O n8 hB hN hJ A hu ⟨fun f hf => (h f hf).resolve_left (hX f hf), ⟨L.low.1.1, L.low.2.1⟩, L.held⟩ hE₄
  have rest : ∀ f, Fo r α c f → f ≠ d → At r α c (rowOf w.1.col X f) s f := fun f hf fd => (h6 f hf fd).resolve_left (hX f hf)
  rcases L.low.2.1.eq_or_lt with z | z
  · have o := L.base z.symm
    obtain ⟨p1, p2, -, -⟩ := sig_facts (H := X) D h1
    have bx : Box b X (Pt r α c b X d) (Pt r α c b X d) := ⟨le_rfl, le_rfl, p2.le⟩
    refine last_ends O n8 hB hN hJ A hu ⟨h1, rest, ⟨h2.trans h3, h2⟩, fun h => le_antisymm (h ▸ h3) h2, ⟨L.low.1.1, L.low.2.1⟩, ⟨L.low.1.lt o, L.low.2.lt z.symm⟩, ?_, ?_⟩ hE₂
    · rw [h4, h5]; exact ⟨p2, p2⟩
    · rw [h4, h5]; exact .inr ⟨bx, bx⟩
  · -- two resting followers of different heights, and `l'` outside for good
    obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu d
    have a1 := rest f hf fd
    have a2 := rest f' hf' fd'
    refine Gone.ends (i := f) (j := f') (y := rowOf w.1.col X f') ⟨⟨L.out z, z⟩, a2, ?_⟩ O hf hf' hB hN hJ hE₃
    rw [a1.1, a1.2]
    rcases lt_trichotomy (rowOf w.1.col X f) (rowOf w.1.col X f') with h | h | h
    · exact .inl ⟨h, h⟩
    · exact absurd (col_of_row h) nc
    · exact .inr ⟨h, h⟩

/-! ## 7. An orderly state but for the old target of `l'` -/

theorem below_way (hb : b ≠ 0) {z : ℝ × ℝ} (h : Below b X z) (b0 : 0 < β) (b1 : β ≤ 1) : Below b X (partWay (b, X) z β) := by
  have o : offs b (partWay (b, X) z β).1 = β * offs b z.1 := by
    show offs b (b + β * (z.1 - b)) = _
    rw [offs_mix hb, offs_base hb]; ring
  have o2 : (partWay (b, X) z β).2 = X + β * (z.2 - X) := rfl
  obtain ⟨h0, h⟩ := h
  refine ⟨by rw [o]; exact mul_nonneg b0.le h0, ?_⟩
  rw [o, o2]
  have small : β * min (2 / 5) (offs b z.1) ≤ min (2 / 5) (β * offs b z.1) := by
    refine le_min ?_ (mul_le_mul_of_nonneg_left (min_le_right _ _) b0.le)
    nlinarith [min_le_left (2 / 5) (offs b z.1)]
  rcases h with h | ⟨h, h'⟩
  · left; nlinarith
  · rcases le_or_gt (β * offs b z.1) (2 / 5) with k | k
    · left; rw [min_eq_right k]; nlinarith
    · right; exact ⟨k, by nlinarith⟩

/-- `l'` is at `(b', X)` with a target `Below` the home line, and with the target `(b', X)` for it the state were in order under `X`. -/
structure Old (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  place : plc r α c t l' = (b', X)
  aim : Below b' X (tgt r α c t l')
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', X)) X

/-- **What such a state looks like**: `l` is not inside or on a ray in a box; and at most one follower is not at rest on `X` or its row. -/
theorem Old.read (S : Old r α c b' e l' X t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') : Held r α c b X l t ∧
    ((∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f) ∨
      ∃ d, InHalf r α c b d ∧ (rowOf w.1.col X d ≤ (tgt r α c t d).2 ∧ (tgt r α c t d).2 ≤ (plc r α c t d).2) ∧ (plc r α c t l = Pt r α c b X d ∧ tgt r α c t l = Pt r α c b X d) ∧
        ∀ f, Fo r α c f → f ≠ d → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f) := by
  have tm := S.team
  have home' : (plc r α c t l').1 = b' := by rw [S.place]
  have yl : Function.update (tgt r α c t) l' (b', X) l = tgt r α c t l := Function.update_of_ne (SevenLastHomeOutSkewed.lead_ne D) _ _
  have yf : ∀ {f}, Fo r α c f → Function.update (tgt r α c t) l' (b', X) f = tgt r α c t f := fun hf => Function.update_of_ne (SevenLastHomeOutSkewed.foll_ne D hf).2 _ _
  have ray : ∀ {f s s'}, Foll w.1.n (plc r α c t f).1 → Own b (plc r α c t f).1 → 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → plc r α c t l = onWay b X (signalFor w.1.col (plc r α c t) b X f) s →
      Function.update (tgt r α c t) l' (b', X) l = onWay b X (signalFor w.1.col (plc r α c t) b X f) s' → Held r α c b X l t := fun {f s s'} hf ho s0 s1 s0' s1' e1 e2 => by
    have hf0 : Fo r α c f := D.inner 0 (SevenLooseHalt.inner_of tm hf)
    have hh : InHalf r α c b f := ⟨hf0, by rwa [D.column t hf0] at ho⟩
    obtain ⟨p1, p2, -, -⟩ := sig_facts (H := X) D hh
    rw [yl] at e2
    rw [pt_at D hf0] at e1 e2
    exact .inr ⟨f, hh, by rw [e1]; exact Box.ray D.b0 p1.le p2.le s0 s1, by rw [e2]; exact Box.ray D.b0 p1.le p2.le s0' s1'⟩
  have flat : (plc r α c t l).1 = b → (tgt r α c t l).1 = b → Held r α c b X l t := fun h h' => .inl (by rw [h, h', offs_base D.b0]; exact ⟨le_rfl, le_rfl⟩)
  rcases S.order.1 with ⟨Sv, -⟩ | F
  · constructor
    · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, -, -⟩ := Sv.lead b l (D.lead t)
      exact ray hf ho s0 s1 s0' s1' e1 e2
    have key : ∀ f, Fo r α c f → (At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f) ∨
        (InHalf r α c b f ∧ (rowOf w.1.col X f ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2) ∧ plc r α c t l = signalFor w.1.col (plc r α c t) b X f ∧ tgt r α c t l = plc r α c t l) := by
      intro f hf
      have h := (Sv.foll f (D.inner t hf).foll).2
      rw [yf hf] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2, -, β, p, hp, ho, hs, hy⟩
      · exact .inl (h2.imp (fun h => ⟨h, by rw [h1]; exact h⟩) fun h => ⟨h, by rw [h1]; exact h⟩)
      · obtain ⟨k1, k2⟩ := caller_in D home' hf hp ho hs
        obtain rfl | rfl : p = l ∨ p = l' := (D.third hp).imp And.right And.right
        · rw [yl] at hy
          exact .inr ⟨k1, ⟨h1, h2⟩, k2, hy⟩
        · exfalso
          obtain rfl := (D.third hp).elim (fun h => absurd h.2.symm (SevenLastHomeOutSkewed.lead_ne D)) And.left
          rw [D.column t hf] at ho
          exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 ⟨e f, (e f).2, Settle.inner_at D.n5 (D.cells 0) hf⟩ k1.2 ho)
    by_cases h : ∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f
    · exact .inl h
    push Not at h
    obtain ⟨d, hd, nd⟩ := h
    obtain ⟨k1, k2, k3, k4⟩ := (key d hd).resolve_left (by push Not; exact nd)
    refine .inr ⟨d, k1, k2, ⟨by rw [k3, pt_at D hd], by rw [k4, k3, pt_at D hd]⟩, fun f hf fd => (key f hf).resolve_right fun k => ?_⟩
    exact fd (signal_one tm (D.lead t).1 (D.inner t hf).foll (own_at D k.1) (D.inner t hd).foll (own_at D k1) k.2.2.1 k3)
  · have no : ∀ {f β p}, Foll w.1.n (plc r α c t f).1 → Leads (plc r α c t) β p → w.1.col f = w.1.col p → False := fun {f β p} hf hp h =>
      A.2 f (D.inner 0 (SevenLooseHalt.inner_of tm hf)) (h.trans (lead_col D A hp))
    constructor
    · rcases F.lead b l (D.lead t) with ⟨⟨f, hf, h⟩, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨-, ⟨f, hf, ho, s, s', s0, s1, s2, e1, e2⟩ | ⟨-, h1, h2, -⟩⟩
      · exact (no hf (D.lead t) h).elim
      · rw [yl] at h2; exact flat (by rw [h1]) (by rw [h2, h1])
      · rw [yl] at h2; exact flat h1 h2
      · exact ray hf ho (s0.trans s1) s2 s0 (s1.trans s2) e1 e2
      · rw [yl] at h2; exact flat h1 h2
    · refine .inl fun f hf => .inr ⟨?_, ?_⟩
      · by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := F.back f (D.inner t hf).foll (sub_ne_zero.2 h)
        exact no hc.1 hp hc.2.1
      · by_contra h
        obtain ⟨β, p, hp, hc, -⟩ := F.out f (D.inner t hf).foll (by unfold gap; rw [yf hf]; exact sub_ne_zero.2 h)
        exact no hc.1 hp hc.2.1

/-- **One event from such a state**: it lasts, or `l'` has left. -/
theorem Old.next (S : Old r α c b' e l' X t) (D : Duo r α c e b b' l l') (A : Apart r α c l l') : Old r α c b' e l' X (t + 1) ∨ Left r α c b b' l l' X (t + 1) := by
  have ne : tgt r α c t l' ≠ (b', X) := fun h => by
    have := S.aim.lt (by rw [h, offs_base D.b0'])
    rw [h] at this; exact lt_irrefl _ this
  rcases order_next D S.place ne S.team S.order with ⟨h1, h2, h3, h4⟩ | ⟨nl, h2, a, a0, a1, h3⟩
  · exact .inl ⟨h1, by rw [h2]; exact S.aim, h3, h4⟩
  right
  obtain ⟨hl, hf⟩ := S.read D A
  have go : ∀ i, ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => nl i h.1
  have keep : ∀ {f y}, At r α c y t f → At r α c y (t + 1) f := fun h => rest_next D h fun hl => absurd hl (nl _)
  have o : offs b' (plc r α c (t + 1) l').1 = a * offs b' (tgt r α c t l').1 := by
    rw [h3]; show offs b' (b' + a * (_ - b')) = _
    rw [offs_mix D.b0', offs_base D.b0']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h2, h3]; exact ⟨below_way D.b0' S.aim a0 a1, S.aim⟩
  · rw [h2, o]; intro h; rw [h, mul_zero]
  · rw [h2, o]; exact fun h => mul_pos a0 h
  · obtain ⟨β, b0, b1, e1, e2⟩ := go l
    unfold Held; rw [e2, e1]
    rcases hl with h | ⟨d, hd, k1, k2⟩
    · exact .inl ⟨mix_out D.b0 h.1 h.2 b0 b1, h.2⟩
    · exact .inr ⟨d, hd, k1.mix D.b0 k2 b0 b1, k2⟩
  · rcases hf with h | ⟨d, hd, ⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩
    · exact .inl fun f hf => (h f hf).imp keep keep
    · refine .inr ⟨d, hd, ?_, ?_, fun f hf fd => (k5 f hf fd).imp keep keep⟩
      · obtain ⟨β, b0, b1, e1, e2⟩ := go d
        rw [e2, e1]
        refine ⟨k1, ?_⟩
        show _ ≤ (plc r α c t d).2 + β * ((tgt r α c t d).2 - (plc r α c t d).2)
        nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k2)]
      · obtain ⟨β, b0, b1, e1, e2⟩ := go l
        rw [e2, e1, k3, k4]
        exact ⟨mix_self _ _, rfl⟩

/-- The epochs of `old_ends`. -/
@[irreducible] def oldEpochs (J N S m : ℕ) : ℕ := 1 + leftEpochs J N S m

/-- **`l'` at `(b', X)` with an old target `Below` the home line, in a state that is in order else: over in time.**  The leaders are `Apart`; `l` may be inside, on the ray of a signal, and one follower may be on its way down. -/
theorem old_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : Old r α c b' e l' X s)
    (hE : r.EpochsBetween (oldEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : False := by
  have D := O.duo
  unfold oldEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have run : ∀ t, s ≤ t → (Old r α c b' e l' X t ∧ tgt r α c t l' = tgt r α c s l') ∨ ∃ v, s ≤ v ∧ v ≤ t ∧ Left r α c b b' l l' X v := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact .inl ⟨S, rfl⟩
    | succ t ht ih =>
      rcases ih with ⟨h, h'⟩ | ⟨v, h1, h2, h3⟩
      · rcases h.next D A with k | k
        · refine .inl ⟨k, ?_⟩
          rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
          · rw [e2, h']
          · exfalso
            have := h.aim
            rw [e0, h.place] at this
            exact lt_irrefl _ (this.lt (by show offs b' b' = 0; exact offs_base D.b0'))
        · exact .inr ⟨t + 1, by omega, le_rfl, k⟩
      · exact .inr ⟨v, h1, by omega, h3⟩
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 with ⟨h, -⟩ | ⟨τ, h1, h2, L⟩
  · have := h.aim
    rw [v4, ← v3, h.place] at this
    exact lt_irrefl _ (this.lt (by show offs b' b' = 0; exact offs_base D.b0'))
  · exact left_ends O n8 hB hN hJ A hu L (epochs_earlier (by omega) hE)

/-! ## 8. All followers at rest -/

/-- **All followers rest on `X` or on their rows under it**, neither leader is inside, and `l'` is at `(b', X)` with a target `Below` the home line. -/
structure Still (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  rest : ∀ f, Fo r α c f → At r α c X t f ∨ At r α c (rowOf w.1.col X f) t f
  free : Free r α c b b' l l' t
  place : plc r α c t l' = (b', X)
  aim : Below b' X (tgt r α c t l')

/-- No follower takes the colour of the leaders for its own. -/
theorem Still.stay (S : Still r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : Apart r α c l l') (hu : Hues r α c) (hi : Fo r α c i) (hl : r.Looks t i) :
    (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  rcases look_apart O ht A S.free hi hl with h | ⟨W, ⟨-, -, V⟩, h, -⟩
  · exact h
  exfalso
  obtain ⟨f, f', ⟨hf, fd⟩, ⟨hf', fd'⟩, nc⟩ := two_but D A hu i
  have key : ∀ f, Fo r α c f → f ≠ i → X = W ∨ rowOf w.1.col W f = X := fun f hf fi => by
    have e1 := view_exact D A V hf fi
    rcases S.rest f hf with k | k
    · exact .inr (by rw [← e1, k.1])
    · have := rowOf_sub (w := w) X W f
      rw [k.1] at e1
      exact .inl (by linarith)
  have XW : X = W := by
    rcases key f hf fd with k | k
    · exact k
    rcases key f' hf' fd' with k' | k'
    · exact k'
    · exact absurd (col_of_row (k.trans k'.symm)) nc
  subst XW
  rcases S.rest i hi with k | k
  · have e1 : X - leadRow w l X = rk (palette w.1.col) (w.1.col l) + 1 / 2 := by unfold leadRow row; ring
    have := SevenLastHomeOutStale.rk_one (w := w) l
    rw [k.1, e1, abs_of_pos (by linarith)] at h
    linarith
  · have := leadRow_far A hi X
    rw [k.1] at h
    linarith

/-- **One event**: it lasts, or `l'` has left, or `l` has seen a service, and the state is in order but for the old target of `l'`. -/
theorem Still.next (S : Still r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (A : Apart r α c l l') (hu : Hues r α c) :
    (Still r α c b b' l l' X (t + 1) ∧ tgt r α c (t + 1) l' = tgt r α c t l') ∨ Left r α c b b' l l' X (t + 1) ∨ Old r α c b' e l' X (t + 1) := by
  have D := O.duo
  have home' : (plc r α c t l').1 = b' := by rw [S.place]
  have nl : ¬ r.Looks t l' := fun hl => by
    have := S.aim
    rw [(D.look hl).1, S.place] at this
    exact lt_irrefl _ (this.lt (by show offs b' b' = 0; exact offs_base D.b0'))
  have foll : ∀ f, Fo r α c f → At r α c X (t + 1) f ∨ At r α c (rowOf w.1.col X f) (t + 1) f := fun f hf =>
    (S.rest f hf).imp (fun h => rest_next D h fun hl => S.stay O ht A hu hf hl) fun h => rest_next D h fun hl => S.stay O ht A hu hf hl
  obtain ⟨β, b0, b1, e1, e2⟩ := (D.one t l').resolve_right fun h => nl h.1
  by_cases K : Plain r α c t t
  · have F := free_next S.free O ht n8 A K
    by_cases h : β = 0
    · refine .inl ⟨⟨foll, F, ?_, by rw [e2]; exact S.aim⟩, e2⟩
      rw [e1, h, S.place]; unfold partWay; simp
    · have b0 := lt_of_le_of_ne b0 (Ne.symm h)
      have o : offs b' (plc r α c (t + 1) l').1 = β * offs b' (tgt r α c t l').1 := by
        rw [e1]; show offs b' (_ + β * (_ - _)) = _
        rw [home', offs_mix D.b0', offs_base D.b0']; ring
      refine .inr (.inl ⟨?_, ?_, ?_, .inl F.1, .inl foll⟩)
      · rw [e2]; refine ⟨?_, S.aim⟩
        rw [e1, S.place]; exact below_way D.b0' S.aim b0 b1
      · rw [e2, o]; intro h; rw [h, mul_zero]
      · rw [e2, o]; exact fun h => mul_pos b0 h
  · right; right
    unfold Plain at K
    push Not at K
    obtain ⟨τ, h1, h2, β', p, hp, hl, hS, hF⟩ := K
    obtain rfl := le_antisymm h2 h1
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := D.third hp
    swap
    · exact absurd hl nl
    obtain ⟨z, z'⟩ := in_of_snd D hS
    have tm := SevenLastMono.team_in D z z'
    obtain ⟨a, ha, -, Y, hI | hF'⟩ := id hS
    swap
    · exact absurd ⟨a, ha, Y, hF'⟩ hF
    have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead' τ) home').1
    rw [S.place] at top
    obtain rfl : X = Y := top
    have hs := SevenSeenService.serve_of tm hp hI
    have od : Service.InOrder w.1.col (plc r α c τ) (plc r α c τ) X := ⟨.inl hs, SevenSeenService.serve_notLow tm hs.1⟩
    obtain ⟨-, eP, hT⟩ := D.look hl
    have od' := look_order tm od hT rfl
    refine ⟨by rw [eP]; exact S.place, by rw [e2]; exact S.aim, by rw [eP]; exact tm, ?_⟩
    rw [eP]
    convert od' using 1
    funext j
    by_cases jl' : j = l'
    · subst jl'
      rw [Function.update_self, Function.update_of_ne (SevenLastHomeOutSkewed.lead_ne D).symm, S.place]
    rw [Function.update_of_ne jl']
    by_cases jl : j = p
    · subst jl; rw [Function.update_self]
    rw [Function.update_of_ne jl]
    have hj := SevenLastHomeOutStale.foll_of D jl jl'
    refine Prod.ext (by rw [SevenLastHomeOutStale.tgt_line D hj, eP]) ?_
    rcases S.rest j hj with h | h <;> rcases foll j hj with h' | h' <;> rcases D.one τ j with ⟨γ, -, -, -, e3⟩ | ⟨hl', -, -, -⟩
    all_goals first
      | (rw [S.stay O ht A hu hj hl'])
      | (rw [e3, h.1, h.2])

/-- The epochs of `still_ends`. -/
@[irreducible] def stillEpochs (J N S m : ℕ) : ℕ := 1 + oldEpochs J N S m

/-- **All followers at rest on `X` or on their rows, neither leader inside, `l'` at `(b', X)` with a target `Below` the home line: over in time.**  The other leader may be anywhere else, with any target. -/
theorem still_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (hu : Hues r α c) (S : Still r α c b b' l l' X s)
    (hE : r.EpochsBetween (stillEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : False := by
  have D := O.duo
  unfold stillEpochs at hE
  obtain ⟨u, ⟨u', E, hu'⟩, hE⟩ := epochs_add 1 hE
  have hu' : u' ≤ u := hu'
  have hT := epochs_le hE
  have run : ∀ t, s ≤ t → t ≤ u → (Still r α c b b' l l' X t ∧ tgt r α c t l' = tgt r α c s l') ∨ ∃ v, s ≤ v ∧ v ≤ t ∧ (Left r α c b b' l l' X v ∨ Old r α c b' e l' X v) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨S, rfl⟩
    | succ t ht ih =>
      intro hu''
      rcases ih (by omega) with ⟨h, h'⟩ | ⟨v, h1, h2, h3⟩
      · rcases h.next O (by omega) n8 A hu with ⟨k, k'⟩ | k
        · exact .inl ⟨k, k'.trans h'⟩
        · exact .inr ⟨t + 1, by omega, le_rfl, k⟩
      · exact .inr ⟨v, h1, by omega, h3⟩
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E l'
  rcases run v v1 (by omega) with ⟨h, -⟩ | ⟨τ, h1, h2, L | L⟩
  · have := h.aim
    rw [v4, ← v3, h.place] at this
    exact lt_irrefl _ (this.lt (by show offs b' b' = 0; exact offs_base D.b0'))
  · exact left_ends O n8 hB hN hJ A hu L (epochs_earlier (by omega) (epochs_fewer hE (by unfold oldEpochs; omega)))
  · exact old_ends O n8 hB hN hJ A hu L (epochs_earlier (by omega) hE)

/-! ## 9. The new residual, a condition on one state -/

/-- **`l'` is held up** in a state with both leaders at `(b, X)`, `(b', X)`: its target is not `Below` the home line for `X`; or some follower does not rest, and the state is not in order under `X` even with the target `(b', X)` for `l'`. -/
def Bound (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Below b' X (tgt r α c t l') → (∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ (plc r α c t f).2) ∧ ¬ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', X)) X

/-- **What is left of `Ajar`**, a condition on one state: an `Ajar` state in which each leader is `Bound`. -/
structure Jarred (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  ajar : Ajar r α c b b' l l' X t
  bound : Bound r α c b l X t
  bound' : Bound r α c b' l' X t

theorem Jarred.symm (h : Jarred r α c b b' l l' X t) : Jarred r α c b' b l' l X t := ⟨h.ajar.symm, h.bound', h.bound⟩

/-- **In a `Jarred` state an old target `Below` its home line needs a follower that is on its way.** -/
theorem Jarred.moves (h : Jarred r α c b b' l l' X t) : (∃ f, Fo r α c f ∧ (tgt r α c t f).2 ≠ (plc r α c t f).2) ∨ (¬ Below b X (tgt r α c t l) ∧ ¬ Below b' X (tgt r α c t l')) := by
  by_cases h1 : Below b X (tgt r α c t l)
  · exact .inl (h.bound h1).1
  by_cases h2 : Below b' X (tgt r α c t l')
  · exact .inl (h.bound' h2).1
  · exact .inr ⟨h1, h2⟩

/-- **None of the states of `Ajar.calm` is `Jarred`**: all followers at rest and the target of `l'` `Below` its home line. -/
theorem calm_out (rest : ∀ f, Fo r α c f → (tgt r α c t f).2 = (plc r α c t f).2) (hz : Below b' X (tgt r α c t l')) : ¬ Jarred r α c b b' l l' X t := fun h => by
  obtain ⟨⟨f, hf, h1⟩, -⟩ := h.bound' hz
  exact h1 (rest f hf)

/-- **An `Ajar` state in which `l'` is not `Bound`: over in time.** -/
theorem loose_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Ajar r α c b b' l l' X s) (nb : ¬ Bound r α c b' l' X s)
    (hE : r.EpochsBetween (stillEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : False := by
  have D := O.duo
  have R := h.rejoin
  unfold Bound at nb
  push Not at nb
  obtain ⟨hz, nb⟩ := nb
  by_cases rest : ∀ f, Fo r α c f → (tgt r α c s f).2 = (plc r α c s f).2
  · exact still_ends O n8 hB hN hJ R.apart R.hues ⟨fun f hf => (R.rows f hf).imp (fun h => ⟨h, (rest f hf).trans h⟩) fun h => ⟨h, (rest f hf).trans h⟩, R.free, R.ends.2, hz⟩ hE
  · push Not at rest
    have tm := SevenLastMono.team_in D (t := s) (by rw [R.ends.1, offs_base D.b0]) (by rw [R.ends.2, offs_base D.b0'])
    exact old_ends O n8 hB hN hJ R.apart R.hues ⟨R.ends.2, hz, tm, nb rest⟩ (epochs_fewer hE (by unfold stillEpochs; omega))

/-- **`Ajar`: over in time, or `Jarred`.** -/
theorem ajar_jarred (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Ajar r α c b b' l l' X s)
    (hE : r.EpochsBetween (stillEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : Jarred r α c b b' l l' X s :=
  ⟨h, by_contra fun k => loose_ends O.symm n8 hB.symm hN hJ h.symm k hE, by_contra fun k => loose_ends O n8 hB hN hJ h k hE⟩

/-- The epochs of `apart_jarred`. -/
@[irreducible] def jarredEpochs (J N S m : ℕ) : ℕ := ajarEpochs J N S + stillEpochs J N S m

/-- **Leaders that are `Apart`, neither inside**: over in time, or a `Jarred` state. -/
theorem apart_jarred (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (A : Apart r α c l l') (F : Free r α c b b' l l' s)
    (hE : r.EpochsBetween (jarredEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) s T) : ∃ X t, s ≤ t ∧ t ≤ T ∧ Jarred r α c b b' l l' X t := by
  unfold jarredEpochs at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  obtain ⟨X, t, h1, h2, h⟩ := apart_ajar (O.mono hT) n8 hB hN hJ A F E₁
  exact ⟨X, t, h1, h2.trans hT, ajar_jarred O n8 hB hN hJ h (epochs_earlier h2 E₂)⟩

/-- **`HomeAjar`, and**: from every state up to `T₁` with the leaders `Apart` and neither inside there comes a `Jarred` state; and up to `T₁` there is no `Old` state with leaders `Apart` and followers of two colours, for either leader. -/
structure HomeJarred (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t T₁ T : ℕ) : Prop where
  ajar : HomeAjar r α c b b' l l' t T₁ T
  jarred : ∀ s ≤ T₁, Apart r α c l l' → Free r α c b b' l l' s → ∃ X v, s ≤ v ∧ v ≤ T ∧ Jarred r α c b b' l l' X v
  old : ∀ s ≤ T₁, Apart r α c l l' → Hues r α c → ∀ X, ¬ Old r α c b e l X s ∧ ¬ Old r α c b' e l' X s

/-- The epochs of `over_or_homeJarred` after `T₁`. -/
@[irreducible] def homeJarredEpochs (J N S m k : ℕ) : ℕ := homeAjarEpochs J N S m + jarredEpochs J N S k

/-- `apart_jarred` from every state up to `T₁`. -/
theorem jarred_upto (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (jarredEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) (hs : s ≤ T₁) (A : Apart r α c l l') (F : Free r α c b b' l l' s) :
    ∃ X v, s ≤ v ∧ v ≤ T ∧ Jarred r α c b b' l l' X v := apart_jarred O n8 hB hN hJ A F (epochs_earlier hs hE)

/-- `old_ends` at every state up to `T₁`. -/
theorem old_none (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (oldEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) (hs : s ≤ T₁) (A : Apart r α c l l') (hu : Hues r α c) : ¬ Old r α c b' e l' X s := fun h =>
  old_ends O n8 hB hN hJ A hu h (epochs_earlier hs hE)

theorem few_jarred {S m k : ℕ} (hE : r.EpochsBetween (homeJarredEpochs J N S m k) s T) :
    r.EpochsBetween (homeAjarEpochs J N S m) s T ∧ r.EpochsBetween (jarredEpochs J N S k) s T ∧ r.EpochsBetween (oldEpochs J N S k) s T := by
  unfold homeJarredEpochs at hE
  have h := epochs_fewer hE (Nat.le_add_left (jarredEpochs J N S k) _)
  exact ⟨epochs_fewer hE (Nat.le_add_right _ _), h, epochs_fewer h (by unfold jarredEpochs stillEpochs; omega)⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeJarred` for one of the leaders. -/
theorem over_or_homeJarred (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (allEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (homeJarredEpochs J N (SevenStartEnds.size δ w.1) (steepMoves w.1.n (palette w.1.col).card (δ / α)) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeJarred r α c b b' e l l' t T₁ T ∨ HomeJarred r α c b' b e l' l t T₁ T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨E₀, E, E'⟩ := few_jarred hE₂
  clear hE₂
  rcases over_or_homeAjar D n8 hF hB hN hJ K st first St home home' off hE₁ E₀ with h | h | h
  · exact .inl h
  · refine .inr (.inl ⟨h, fun s hs A F => jarred_upto O n8 hB hN hJ E hs A F, fun s hs A hu X => ⟨?_, ?_⟩⟩)
    · exact old_none O.symm n8 hB.symm hN hJ E' hs (apart_symm A) hu
    · exact old_none O n8 hB hN hJ E' hs A hu
  · refine .inr (.inr ⟨h, fun s hs A F => jarred_upto O.symm n8 hB.symm hN hJ E hs A F, fun s hs A hu X => ⟨?_, ?_⟩⟩)
    · exact old_none O n8 hB hN hJ E' hs (apart_symm A) hu
    · exact old_none O.symm n8 hB.symm hN hJ E' hs A hu


end time

end SevenLastHomeOutAjar

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
