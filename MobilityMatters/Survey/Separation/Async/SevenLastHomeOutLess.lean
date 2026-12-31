module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutFar

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home at a rooted first last step, the target of `l'` outside: only a homecoming is left

Hub task 7823, after 7817 (`SevenLastHomeOutFar.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on the residual `OutLess`: in all four cases of it the start is over in time, or a homecoming of one of two kinds follows
(`OutBack`).  `OutBack` is not shown to end, nor shown to be impossible.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns, and the target of one of them, `l'`, is off its base column; here it is outside (`OutLeft`).  A **homecoming** (`HomeX`) on `H` is a
state with all followers on `H` and each leader on its *home line*, from `(b, H)` to `2/5` outside with the slope `1/4`, not both on their base columns; a robot that looks then goes in along this line, or stays if it is a follower.

## Results

1. **`over_or_late`**, a statement on the state at `t` only, and there only on the target of `l'`, which is outside; any even `n ≥ 8`, any colours, any old targets, any place of `l`.  Then the start is over in time, or there is a homecoming at some `σ`, and
   * **`Early`**: `l'` looks at `σ`, and three epochs are not yet over since `t`; or
   * **`Late`**: all followers rest on `H`, `l` is exactly at `(b, H)` with a target straight below (`Drop`), and either all followers have one colour, or a **false start** follows (`FalseStart`): `l'` comes home to `(b', H)` and has a good view before `l`
     has left `(b, H)`.
2. **The residual** (`over_or_outBack`): `OutLeft` at the first last step gives over in time, or `OutBack`: `OutLess`, and a last signal *lifts* a follower at some `u ≥ t`, and after it comes a homecoming, `Early` or `Late`.  So with no such lift from `t` on the
   start is over in time (`over_of_no_rise`).
3. **Item (1), the shape of `OutLess.shape`**: two followers have different colours there (`shape_hues`), so of `Late` only the false start is left.
4. **Case B with both leaders home** (`over_or_homeBack`): over in time, or `OutBack` or `InLess` for one of the leaders.

## Why

* `l'` leaves within one epoch, and no view is good while it is outside; all its looks take it farther out or down, but for a look at a homecoming.  A follower that looks keeps its place.  So after two epochs all followers rest, and after three the target
  of each leader is the one of a look at this state.
* **At the first homecoming after that**, on `H`, each leader rests or goes in along its home line, or it goes straight down (`kinds`): out to `1/2` it goes only from more than `1/10` above `H`, and sideways to `2/5` only from far below (`straight`).
  If both go in, the start is over (`homing`).
* **A leader straight below its home line stays below it** (`Falls`), as bad looks only lead out and down.  So there is no homecoming any more, no good view (`Falls.quiet`), and `SevenLastHomeAlone.blind_over` ends the start (`Falls.ends`).  One follower
  may still move: one whose colour no other follower has, by at most `1/4` (`look_near`).  Until this leader has left the line the other one can have a good view only in a `FalseStart`.
* **Without a lift there is no homecoming** (`rise_before`): `SevenLooseReturn.Loose` lasts.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where `t` is used.  *Bounds* are
`hF : IsFrame`, `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'`
(both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Eight* is `n8 : 8 ≤ n`.  *Back* is `hE` with `backEpochs` epochs from `t` to `T`, *Away* with `awayEpochs J N`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeBack`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), Back | PROVED: over in time, or `HomeBack` for one of the two leaders |
| **`over_or_outBack`** (all four cases of `OutLess`) | Duo, Eight, Bounds, Rooted, Home, Read, `h : OutLeft`, Back | PROVED: over in time, or `OutBack` |
| `less_or_back` | Duo, Eight, Bounds, Rooted, `h : OutLess`, `hE` with `awayEpochs J N + (N + 3)` epochs | PROVED: over in time, or `OutBack` |
| **`over_of_no_rise`** | Duo, Eight, Bounds, Rooted, Home, Read, `h : OutLeft`, `no` (no last signal lifts a follower from `t` to `T`), Back | PROVED, over time |
| **`over_or_late`** | Duo, Eight, Bounds, `out'` (the target of `l'` is outside at `t`), Away | PROVED: over in time, or `Early` or `Late` at some `σ` |
| `shape_hues` (item 1) | `h : OutLess`, Duo, Eight, Home, Read, `sink` (no target of a follower above its place), `aim` (the target of `l` not strictly inside), `hf : Foreign`, `far` (not `FarAims`) | PROVED, one state |
| `Falls.ends` | `S : Falls`, Open, Eight, `hB`, `hN`, `hJ`, `hx` (the target of `l` is on its column), `hE` with `1 + (J + N + 4)` epochs | PROVED, over time: `l` is on its base column, and a `FalseStart` follows |
| `Falls.next` | `S : Falls`, Open, Eight, `ng` (no good view of `l'` now) | PROVED, one event |
| `Falls.quiet` | `S : Falls`, Duo, Eight, `h` (`l` is below its home line) | PROVED, one state |
| `Falls.false_start` | `S : Falls`, Duo, Eight, `hx`, `hl`, `hS` (`l'` looks and has a good view) | PROVED, one state |
| `falls_of` | Duo, `hH : HomeX`, `rest` (the followers rest), `h1`, `h2` (the target of `l` is straight below), `o` (the target of `l'` is not inside), `side` (two colours, or `l` is outside) | PROVED, one state |
| `look_near` | Duo, Eight, `hu : Hues`, `F` (all followers `Near`), Home, `hj`, `hL` (a follower looks) | PROVED, one look |
| `kinds` | Duo, `nw` (no `WaitX` at the look), `hH : HomeX`, `hβ`, `hp` (a leader and its base), `hl`, `ng` (its look, no good view), `all` (all followers on `H` then), `g1`, `e1`, `e2` (place and target now, as `last_look` gives them) | PROVED, one look |
| `straight` | `5 ≤ n`, `hl`, `hT` (a look of a leader), `hH`, `hW`, `hS` (no `HomeX`, no `WaitX`, no good view), `all`, `g1`, `hP` (a place on its way is on the home line) | PROVED, one look |
| `last_look` | Duo, `hl` (a look of `p` at `s`) | PROVED, over time |
| `homing` | Duo, `hH : HomeX`, `hf` (the followers rest), `h1`, `h2` (both leaders go in along their home lines) | PROVED, one state |
| `rise_before` | Open (no `ht`), `hB`, `hN`, `L : Loose` at `t`, `t ≤ τ`, `N + 3` epochs from `τ` to `T`, `hH` (a homecoming at `τ`) | PROVED, over time |
| `loose_at` | Open (no `ht`), `hB`, `hN`, Rooted, `N + 3` epochs from `t` to `T` | PROVED, over time |
| `under_mix`, `one_hue`, `third_one`, `one_two`, `Near.close`, `rests_one` | as stated | PROVED: numbers, or one state |
| `Under`, `Fo`, `Hues`, `Two`, `Near`, `Falls`, `FalseStart`, `Drop`, `Early`, `Late`, `OutBack`, `HomeBack`, `awayEpochs`, `backEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.  `homing` is `SevenMixed.Duo.homing_over` with both leaders under way; `straight` has the case split of
`SevenMixed.rule_lead`, which does not keep the condition of the move sideways.

**Not covered here.**

* **What follows `OutBack`**, and whether it occurs at a first last step: neither a state nor a run with it is given, nor a proof that there is none.  In full, always after a last signal that lifts a follower, for each of the four cases of `OutLess`:
  * *`Early`*: `l'` looks at a homecoming before three epochs are over since `t`; a follower may still have an old target then, or `l` one off its home line;
  * *`Late`, one colour*: `Drop`, and all followers have one colour;
  * *`Late`, two colours or more*: `Drop`, and then a `FalseStart`: `l'` begins a service while `l` still has its old target below.
* So none of the items (1) to (4) of the task is closed in full: the shape of `OutLess.shape`, the one of `lowest`, `Level` and `Pinned`, and at most one `Snug` follower are each reduced to `OutBack`, for the shape of item (1) without *`Late`, one colour*.
  How the shapes restrict `OutBack` further is not worked out.
* `OutBack` holds `OutLess` and more, so it is contained in it; that it is strictly smaller is not proved.  If the targets of both leaders are off their base columns, `HomeBack` is stated for one only.
* **The target of `l'` strictly inside**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; it is its own task.
* **A leader off its base column at `t`**, but for `over_or_late`, which asks only for a target outside; and case C (both targets on the base columns).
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

namespace SevenLastHomeOutLess

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastFalls (Views rk_close)
open SevenLastHomeWide (height)
open SevenLastHomeFew (hull)
open SevenLastHomeStrip (Free Reads)
open SevenLastHomeJoin (OnRow Foreign FarAims OutLeft)
open SevenLastHomeRest (leaveEpochs restEpochs)
open SevenLastHomeOutFar (OutLess Snug)
open SevenLooseReturn (LastRise)

/-! ## 1. One look -/

/-- **Below the home line** of the base `b` for the height `H`, at the base column or outside. -/
def Under (b H : ℝ) (p : ℝ × ℝ) : Prop := 0 ≤ offs b p.1 ∧ p.2 < H + min (2 / 5) (offs b p.1) / 4

/-- The way between two places on or below the home line stays there; it is below if one end is and the way has begun. -/
theorem under_mix {b H β : ℝ} {p q : ℝ × ℝ} (hb : b ≠ 0) (h0 : 0 ≤ offs b p.1) (h1 : p.2 ≤ H + min (2 / 5) (offs b p.1) / 4) (h : Under b H q) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    0 ≤ offs b (partWay p q β).1 ∧ (partWay p q β).2 ≤ H + min (2 / 5) (offs b (partWay p q β).1) / 4 ∧ (Under b H p → Under b H (partWay p q β)) := by
  obtain ⟨h2, h3⟩ := h
  have e1 : offs b (partWay p q β).1 = offs b p.1 + β * (offs b q.1 - offs b p.1) := offs_mix hb _ _ _
  have e2 : (partWay p q β).2 = p.2 + β * (q.2 - p.2) := rfl
  have c1 := sub_nonneg.2 b1
  have k0 : 0 ≤ offs b (partWay p q β).1 := by rw [e1]; nlinarith [mul_nonneg b0 h2, mul_nonneg c1 h0]
  have k1 : min (2 / 5) (offs b p.1) + β * (min (2 / 5) (offs b q.1) - min (2 / 5) (offs b p.1)) ≤ min (2 / 5) (offs b (partWay p q β).1) := by
    refine le_min ?_ ?_
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_left (2 / 5) (offs b q.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_left (2 / 5) (offs b p.1)))]
    · rw [e1]
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (min_le_right (2 / 5) (offs b q.1))), mul_nonneg c1 (sub_nonneg.2 (min_le_right (2 / 5) (offs b p.1)))]
  refine ⟨k0, ?_, fun ⟨_, h4⟩ => ⟨k0, ?_⟩⟩
  · rw [e2]
    nlinarith [mul_nonneg b0 (sub_nonneg.2 h3.le), mul_nonneg c1 (sub_nonneg.2 h1)]
  · have := SevenLastBadInside.mix_lt (q := 0) b0 b1 (sub_neg.2 h4) (sub_neg.2 h3)
    rw [e2]
    nlinarith

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ρ H γ : ℝ} {i f : Fin n} {z : ℝ × ℝ}

/-- **A bad look whose way meets the home line goes straight down**, if all followers are on `H`: sideways it goes only when all followers are far above, and out to `1/2` only from more than `1/10` above `H`. -/
theorem straight (hn : 5 ≤ n) (hl : Leads x b i) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (hS : ¬ Snd col x i)
    (all : ∀ f, Inner n (x f).1 → (x f).2 = H) (g1 : γ ≤ 1) (hP : SevenMixed.Line b H (partWay (x i) z γ)) :
    z.1 = (partWay (x i) z γ).1 ∧ z.2 ≤ (partWay (x i) z γ).2 := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have e1 : z.1 = (x i).1 + β * (t.1 - (x i).1) := by rw [hz]; rfl
  have e2 : z.2 = (x i).2 + β * t.2 := by rw [hz]; show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _; ring
  have p1 : (partWay (x i) z γ).1 = (x i).1 + γ * (z.1 - (x i).1) := rfl
  have p2 : (partWay (x i) z γ).2 = (x i).2 + γ * (z.2 - (x i).2) := rfl
  obtain ⟨⟨o1, o2⟩, o3⟩ := hP
  have down : t.1 = (x i).1 → t.2 ≤ 0 → z.1 = (partWay (x i) z γ).1 ∧ z.2 ≤ (partWay (x i) z γ).2 := fun h1 h2 => by
    have h3 : z.1 = (x i).1 := by rw [e1, h1]; ring
    have h4 : β * t.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos b0 h2
    refine ⟨by rw [p1, h3]; ring, ?_⟩
    rw [p2, e2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (neg_nonneg.2 h4)]
  have lev : t.2 = 0 → H ≤ (x i).2 ∧ (x i).2 ≤ H + 1 / 10 := fun h => by
    have h3 : (partWay (x i) z γ).2 = (x i).2 := by rw [p2, e2, h]; ring
    rw [h3] at o3
    exact ⟨by linarith, by linarith⟩
  rcases hs with ⟨-, H', hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hSd⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, -⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hSd
    have h := Length.sound_down (-(x i).2) hSd
    rwa [back] at h
  have hw : w = H - (x i).2 := by
    obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    rw [← hqw, ← all j h2]; rfl
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases hB with ⟨-, ⟨-, l, -, ⟨b'', -, -, -, -, h3, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ | ⟨-, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · exact down rfl h3.le
  · exact down rfl le_rfl
  · exfalso; have := (lev rfl).2; linarith [not_le.1 h5]
  · exfalso; have := (lev rfl).1; linarith
  · exfalso; have := (lev rfl).2; linarith [h6.2]
  · exact down rfl (by show w - 2 * _ - 2 ≤ (0 : ℝ); linarith [not_le.1 h5])

/-- Two followers near their rows under one reading, less than `1/2` apart, have one colour. -/
theorem one_hue {f f' : Fin n} {Z : ℝ} (h : |gap col x Z f| ≤ 1 / 4) (h' : |gap col x Z f'| ≤ 1 / 4) (d : |(x f).2 - (x f').2| ≤ 1 / 4) : col f = col f' := by
  obtain ⟨a1, a2⟩ := abs_le.1 h
  obtain ⟨a3, a4⟩ := abs_le.1 h'
  obtain ⟨a5, a6⟩ := abs_le.1 d
  unfold gap rowOf row at a1 a2 a3 a4
  exact rk_close (mem_palette col f) (mem_palette col f') (abs_lt.2 ⟨by linarith, by linarith⟩)

end static

/-! ## 2. A leader below its home line -/

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' i j k f : Fin w.1.n} {a : Fin w.1.m} {s t T N J τ : ℕ} {H B X u₀ : ℝ}

/-- The robot `j` is a follower (its place at time `0`; it is one for ever). -/
def Fo (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (j : Fin w.1.n) : Prop := Inner w.1.n (plc r α c 0 j).1

/-- Two followers have different colours. -/
def Hues (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) : Prop := ∃ f f', Fo r α c f ∧ Fo r α c f' ∧ w.1.col f ≠ w.1.col f'

/-- Two followers other than `j` have different colours. -/
def Two (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (j : Fin w.1.n) : Prop := ∃ f f', f ≠ j ∧ f' ≠ j ∧ Fo r α c f ∧ Fo r α c f' ∧ w.1.col f ≠ w.1.col f'

/-- **All followers rest on `H`**, but for one whose colour no other follower has: this one is within `1/4` of `H`. -/
def Near (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (j : Fin w.1.n) : Prop :=
  (|(plc r α c t j).2 - H| ≤ 1 / 4 ∧ |(tgt r α c t j).2 - H| ≤ 1 / 4) ∧ (Two r α c j ∨ ¬ Hues r α c → (plc r α c t j).2 = H ∧ (tgt r α c t j).2 = H)

/-- **The leader `l` goes below its home line** for `H`.  Its place may still be on the line; the other leader is not inside; the followers are `Near`.  If all followers have one colour, then `l` is outside. -/
structure Falls (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  foll : ∀ j, Fo r α c j → Near r α c H t j
  p0 : 0 ≤ offs b (plc r α c t l).1
  p1 : (plc r α c t l).2 ≤ H + min (2 / 5) (offs b (plc r α c t l).1) / 4
  aim : Under b H (tgt r α c t l)
  other : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  side : Hues r α c ∨ (0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1)

/-- `n ≥ 8`: six followers, so one is not among any three robots. -/
theorem third_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (i j k : Fin w.1.n) : ∃ f, Fo r α c f ∧ f ≠ i ∧ f ≠ j ∧ f ≠ k := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ ({l, l', i, j, k} : Finset (Fin w.1.n)) := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun f _ => h f : (Finset.univ : Finset (Fin w.1.n)) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact absurd (this.trans Finset.card_le_five) (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf
  refine ⟨f, fun β hβ hw => ?_, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
  rcases D.third ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
  exacts [hf.1 h, hf.2.1 h]

theorem one_two (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hf : Fo r α c f) (hg : Fo r α c g) (hc : w.1.col f ≠ w.1.col g) : Two r α c f ∨ Two r α c g := by
  obtain ⟨k, hk, k1, k2, -⟩ := third_one D n8 f g g
  have fg : f ≠ g := fun h => hc (by rw [h])
  by_cases h : w.1.col k = w.1.col f
  · exact .inl ⟨g, k, fg.symm, k1, hg, hk, fun h' => hc (h.symm.trans h'.symm)⟩
  · exact .inr ⟨f, k, fg, k2, hf, hk, fun h' => h h'.symm⟩

theorem Near.close (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (F : ∀ j, Fo r α c j → Near r α c H t j) (hf : Fo r α c f) (hg : Fo r α c g) (hc : w.1.col f ≠ w.1.col g) :
    |(plc r α c t f).2 - (plc r α c t g).2| ≤ 1 / 4 := by
  rcases one_two D n8 hf hg hc with h | h
  · rw [((F f hf).2 (.inl h)).1, abs_sub_comm]; exact (F g hg).1.1
  · rw [((F g hg).2 (.inl h)).1]; exact (F f hf).1.1

/-- Some follower rests on `H`. -/
theorem rests_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ∃ g, Fo r α c g ∧ (Two r α c g ∨ ¬ Hues r α c) := by
  by_cases h : Hues r α c
  · obtain ⟨f, f', hf, hf', hc⟩ := h
    rcases one_two D n8 hf hf' hc with h | h
    exacts [⟨f, hf, .inl h⟩, ⟨f', hf', .inl h⟩]
  · obtain ⟨g, hg, -⟩ := third_one D n8 l l l
    exact ⟨g, hg, .inr h⟩

/-- **A look of a follower with both leaders on their base columns**, all followers `Near`. -/
theorem look_near (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (F : ∀ j, Fo r α c j → Near r α c H t j) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (hj : Fo r α c j) (hL : r.Looks t j) : |(tgt r α c (t + 1) j).2 - H| ≤ 1 / 4 ∧ (Two r α c j → (tgt r α c (t + 1) j).2 = H) := by
  obtain ⟨-, -, hT⟩ := D.look hL
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [home', offs_base D.b0'])
  have hj' := D.inner t hj
  have Fj := F j hj
  by_cases hz : tgt r α c (t + 1) j = plc r α c t j
  · rw [hz]; exact ⟨Fj.1.1, fun h => (Fj.2 (.inl h)).1⟩
  rcases SevenLastFalls.look_read tm D.even hj'.foll hT (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) with h | ⟨a, Z, V, β, s, b0, b1, ez, hs, -⟩
  · exact absurd h hz
  have hue : ∀ {f f'}, f ≠ j → f' ≠ j → Fo r α c f → Fo r α c f' → w.1.col f = w.1.col f' := fun {f f'} h1 h2 h3 h4 => by
    by_contra hc
    exact hc (one_hue (V.others f h1 (D.inner t h3).foll).1 (V.others f' h2 (D.inner t h4).foll).1 (Near.close D n8 F h3 h4 hc))
  have no : ¬ Two r α c j := fun ⟨f, f', h1, h2, h3, h4, hc⟩ => hc (hue h1 h2 h3 h4)
  refine ⟨?_, fun h => absurd h no⟩
  -- a follower on its row in this view
  have many := SevenLastHomeJoin.many_on D home home' (.inl ⟨j, a, ⟨hj', hL, hz⟩, V⟩)
  obtain ⟨k, hk, kj⟩ : ∃ k ∈ Finset.univ.filter (OnRow r α c b b' l l' Z t), k ≠ j := Finset.exists_mem_ne (by omega) j
  obtain ⟨⟨mk, -⟩, k0⟩ := (Finset.mem_filter.1 hk).2
  have hk0 : Fo r α c k := D.inner 0 mk
  have col_j : w.1.col k ≠ w.1.col j := fun h => by
    obtain ⟨f, f', hf, hf', hc⟩ := hu
    have all : ∀ q, Fo r α c q → w.1.col q = w.1.col j := fun q hq => by
      by_cases qj : q = j
      · rw [qj]
      · exact (hue qj kj hq hk0).trans h
    exact hc ((all f hf).trans (all f' hf').symm)
  have tk : Two r α c k := by
    obtain ⟨q, hq, q1, q2, -⟩ := third_one D n8 j k k
    exact ⟨j, q, kj.symm, q2, hj, hq, fun h => col_j ((hue kj q1 hk0 hq).trans h.symm)⟩
  have hH := ((F k hk0).2 (.inl tk)).1
  have own := V.own.1
  obtain ⟨o1, o2⟩ := abs_le.1 own
  obtain ⟨f1, f2⟩ := abs_le.1 Fj.1.1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  have ha : a = w.1.col k := by
    unfold gap rowOf at k0
    unfold row at k0 o1 o2
    exact rk_close V.mem (mem_palette w.1.col k) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hr : row Z (rk (palette w.1.col) a) = H := by unfold gap rowOf at k0; rw [ha]; linarith
  rw [hr] at ez
  have e1 : (tgt r α c (t + 1) j).2 - H = ((plc r α c t j).2 - H) + β * (s - ((plc r α c t j).2 - H)) := by rw [ez]; ring
  rw [e1]
  exact abs_le.2 (hull f1 f2 s1 s2 b0 b1)

namespace Falls

/-- **Below the line there is no homecoming and no good view.** -/
theorem quiet (S : Falls r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h : Under b H (plc r α c t l)) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  obtain ⟨g, hg, tg⟩ := rests_one D n8 (r := r)
  have gH := ((S.foll g hg).2 tg).1
  have hgi := D.inner t hg
  refine ⟨fun ⟨H', hH⟩ => ?_, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hH.2.1 b l (D.lead t)
    have h4 := hH.1 g hgi
    have h5 := h.2
    rw [min_eq_right h2] at h5
    linarith
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact ⟨SevenMixed.out_not_snd (D.lead t) z D.b0 l, SevenMixed.out_not_snd (D.lead t) z D.b0 l'⟩
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact ⟨SevenMixed.out_not_snd (D.lead' t) z' D.b0' l, SevenMixed.out_not_snd (D.lead' t) z' D.b0' l'⟩
  obtain ⟨f, f', hf, hf', hc⟩ := S.side.resolve_right fun k => absurd k.1 (not_lt.2 z)
  have tm := SevenLastMono.team_in D z z'
  have hb : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z h.1).trans (offs_base D.b0).symm)
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.other.1).trans (offs_base D.b0').symm)
  have low : (plc r α c t l).2 < H := by have := h.2; rw [hb, offs_base D.b0] at this; norm_num at this; exact this
  have key : ∀ {β p}, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := fun {β p} hp => by
    rintro ⟨q, hqK, -, Ξ, hI | hF⟩
    · have top := (SevenLastHomeOutRest.serve_top tm hp hI (D.lead t) hb).1
      obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
      have hr := height w.1.col (plc r α c t) Ξ g
      have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
      have hrow : rowOf w.1.col Ξ g ≤ Ξ := by unfold rowOf row; linarith
      rcases (Sv.foll g hgi.foll).2 with ⟨-, h1 | h1⟩ | ⟨-, -, h1, -⟩ <;> linarith
    · have ne : ∀ {j}, Fo r α c j → j ≠ p := fun hj h' => D.inner t hj β hp.1 (h' ▸ hp.2)
      have gp : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Ξ j| ≤ 1 / 4 := fun {j} hj => by
        have h1 := SevenSeenInside.final_near hF (D.inner t hj) (ne hj)
        rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Ξ = gap w.1.col (plc r α c t) Ξ j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
      exact hc (one_hue (gp hf) (gp hf') (Near.close D n8 S.foll hf hf' hc))
  exact ⟨key (D.lead t), key (D.lead' t)⟩

/-- **One event.**  `ng`: the other leader has no good view now. -/
theorem next (S : Falls r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (ng : r.Looks t l' → ¬ Snd w.1.col (plc r α c t) l') :
    Falls r α c b b' l l' H (t + 1) ∧ (Under b H (plc r α c t l) → Under b H (plc r α c (t + 1) l)) := by
  have D := O.duo
  -- the leader `l`
  have L : ((0 ≤ offs b (plc r α c (t + 1) l).1 ∧ (plc r α c (t + 1) l).2 ≤ H + min (2 / 5) (offs b (plc r α c (t + 1) l).1) / 4) ∧ Under b H (tgt r α c (t + 1) l)) ∧
      (Under b H (plc r α c t l) → Under b H (plc r α c (t + 1) l)) ∧
      ((0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1) → 0 < offs b (plc r α c (t + 1) l).1 ∧ 0 < offs b (tgt r α c (t + 1) l).1) := by
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · rw [e1, e2]
      obtain ⟨k1, k2, k3⟩ := under_mix D.b0 S.p0 S.p1 S.aim b0 b1
      refine ⟨⟨⟨k1, k2⟩, S.aim⟩, k3, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      show 0 < offs b (_ + β * (_ - _))
      rw [offs_mix D.b0]
      have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 h1) (neg_lt_zero.2 h2)
      linarith
    · have U : Under b H (plc r α c t l) := e0 ▸ S.aim
      obtain ⟨q1, q2, -⟩ := S.quiet D n8 U
      obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨q1, q2⟩
      have m3 := le_min (min_le_left _ _) m1
      rw [e1]
      refine ⟨⟨⟨S.p0, S.p1⟩, ⟨(le_min (by norm_num) S.p0).trans m1, ?_⟩⟩, id, fun ⟨h1, _⟩ => ⟨h1, (lt_min (by norm_num) h1).trans_le m1⟩⟩
      have := U.2
      linarith
  -- the leader `l'`
  have L' : 0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
    obtain ⟨o1, o2⟩ := S.other
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, o2⟩
      show 0 ≤ offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [mul_nonneg b0 o2, mul_nonneg (sub_nonneg.2 b1) o1]
    · rw [e1]
      refine ⟨o1, ?_⟩
      by_cases hH : ∃ H, HomeX (plc r α c t) H
      · rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', -, β, b0, b1, hz⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, w', -, -, t', β, b0, b1, hz, -, hG⟩
        · rw [hz]
          show 0 ≤ offs b' (_ + β * (b' - _))
          rw [offs_mix D.b0', offs_base D.b0']
          nlinarith [mul_nonneg (sub_nonneg.2 b1) o1]
        · exact absurd h (O.no_wait ht)
        · exact absurd h (ng hl)
        · rw [hz]; exact (le_min (by norm_num) o1).trans (SevenMixed.goes_mono D.b0' hG b0 b1).1
      · exact (le_min (by norm_num) o1).trans (D.bad_mono hl ⟨hH, ng hl⟩).1
  refine ⟨⟨fun j hj => ?_, L.1.1.1, L.1.1.2, L.1.2, L', S.side.imp id L.2.2⟩, L.2.1⟩
  -- the followers
  have F := S.foll j hj
  rcases D.one t j with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have e3 : (plc r α c (t + 1) j).2 = (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) := by rw [e1]; rfl
    obtain ⟨⟨h1, h2⟩, h3⟩ := F
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨a3, a4⟩ := abs_le.1 h2
    unfold Near
    rw [e2, e3]
    refine ⟨⟨?_, h2⟩, fun h => ?_⟩
    · rw [show (plc r α c t j).2 + β * ((tgt r α c t j).2 - (plc r α c t j).2) - H = ((plc r α c t j).2 - H) + β * (((tgt r α c t j).2 - H) - ((plc r α c t j).2 - H)) by ring]
      exact abs_le.2 (hull a1 a2 a3 a4 b0 b1)
    · obtain ⟨h4, h5⟩ := h3 h
      exact ⟨by rw [h4, h5]; ring, h5⟩
  · have stay : tgt r α c (t + 1) j = plc r α c t j → Near r α c H (t + 1) j := fun h => by
      unfold Near
      rw [h, e1]
      exact ⟨⟨F.1.1, F.1.1⟩, fun h => ⟨(F.2 h).1, (F.2 h).1⟩⟩
    rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
    · exact stay (SevenLastInsideOld.out_still O ht (D.inner t hj) hT (D.lead t) z)
    rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
    · exact stay (SevenLastInsideOld.out_still O ht (D.inner t hj) hT (D.lead' t) z')
    have hu := S.side.resolve_right fun k => absurd k.1 (not_lt.2 z)
    obtain ⟨h1, h2⟩ := look_near D n8 hu S.foll (offs_inj D.b0 ((le_antisymm z S.p0).trans (offs_base D.b0).symm)) (offs_inj D.b0' ((le_antisymm z' S.other.1).trans (offs_base D.b0').symm)) hj hl
    unfold Near
    rw [e1]
    exact ⟨⟨F.1.1, h1⟩, fun h => ⟨(F.2 h).1, h2 (h.resolve_right fun k => k hu)⟩⟩

end Falls

/-! ## 3. A leader below its home line ends the start -/

/-- **A false start**: all followers are on `H`, both leaders exactly on their base columns at `H`, and `l'` looks and has a good view; but `l` still has an old target straight below. -/
def FalseStart (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  (r.Looks t l' ∧ Snd w.1.col (plc r α c t) l') ∧ (∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = H) ∧ plc r α c t l = (b, H) ∧ plc r α c t l' = (b', H) ∧
    (tgt r α c t l).1 = b ∧ (tgt r α c t l).2 < H

/-- A good view of `l'` while `l` falls is a false start. -/
theorem Falls.false_start (S : Falls r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hx : (plc r α c t l).1 = (tgt r α c t l).1) (hl : r.Looks t l')
    (hS : Snd w.1.col (plc r α c t) l') : (plc r α c t l).1 = b ∧ FalseStart r α c b b' l l' H t := by
  obtain ⟨z, z'⟩ := SevenLastHomeOld.in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have hb : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z S.p0).trans (offs_base D.b0).symm)
  have hb' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.other.1).trans (offs_base D.b0').symm)
  have low : (plc r α c t l).2 ≤ H := by have := S.p1; rw [hb, offs_base D.b0] at this; norm_num at this; exact this
  have aim : (tgt r α c t l).2 < H := by have := S.aim.2; rw [← hx, hb, offs_base D.b0] at this; norm_num at this; exact this
  have hu := S.side.resolve_right fun k => absurd k.1 (not_lt.2 z)
  obtain ⟨g, hg, tg⟩ := rests_one D n8 (r := r)
  have gH := ((S.foll g hg).2 tg).1
  obtain ⟨q, hqK, -, Ξ, hI | hF⟩ := id hS
  swap
  · obtain ⟨f, f', hf, hf', hc⟩ := hu
    have ne : ∀ {j}, Fo r α c j → j ≠ l' := fun hj h' => D.inner t hj b' (D.lead' t).1 (h' ▸ (D.lead' t).2)
    have gp : ∀ {j}, Fo r α c j → |gap w.1.col (plc r α c t) Ξ j| ≤ 1 / 4 := fun {j} hj => by
      have h1 := SevenSeenInside.final_near hF (D.inner t hj) (ne hj)
      rwa [show SevenSeenInside.lev w.1.col (plc r α c t) j - Ξ = gap w.1.col (plc r α c t) Ξ j by unfold SevenSeenInside.lev gap rowOf row; ring] at h1
    exact absurd (one_hue (gp hf) (gp hf') (Near.close D n8 S.foll hf hf' hc)) hc
  have top := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead t) hb).1
  have top' := (SevenLastHomeOutRest.serve_top tm (D.lead' t) hI (D.lead' t) hb').1
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm (D.lead' t) hI
  have rows : ∀ f, rowOf w.1.col Ξ f ≤ Ξ - 3 / 2 := fun f => by
    have kg : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
    unfold rowOf row; linarith
  have spot : ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f := fun f hf => by
    rcases (Sv.foll f hf.foll).2 with ⟨-, h⟩ | ⟨-, -, -, ρ, p, hp, ho, h, -⟩
    · exact h
    · have hh : (plc r α c t p).1 = ρ := by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      exact absurd ((congrArg Prod.fst h).symm.trans hh) (SevenMixed.sig_off hp.1 (tm.onCol hf.foll) ho hf.foll (rk_pos (mem_palette _ f)) (rk_le _ _))
  have hΞ : Ξ = H := by
    rcases spot g (D.inner t hg) with h | h
    · exact h.symm.trans gH
    · linarith [rows g]
  subst hΞ
  refine ⟨hb, ⟨hl, hS⟩, fun f hf => (spot f hf).resolve_right fun h => ?_, Prod.ext hb top, Prod.ext hb' top', hx.symm.trans hb, aim⟩
  have := (abs_le.1 (S.foll f (D.inner 0 hf)).1.1).1
  linarith [rows f]

/-- **From a leader below its home line the start is over in time**, or there is a false start, and then this leader is exactly on its base column. -/
theorem Falls.ends (S : Falls r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hx : (plc r α c t l).1 = (tgt r α c t l).1) (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) :
    (plc r α c t l).1 = b ∧ ∃ τ, t ≤ τ ∧ τ ≤ T ∧ FalseStart r α c b b' l l' H τ := by
  have D := O.duo
  by_contra no
  obtain ⟨t₁, ⟨t₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : t₁' ≤ t₁ := h1
  have h2 := epochs_le hE
  have run : ∀ τ, t ≤ τ → τ ≤ T → Falls r α c b b' l l' H τ ∧ (Under b H (plc r α c τ l) ∨ ((plc r α c τ l).1 = (plc r α c t l).1 ∧ (tgt r α c τ l).1 = (plc r α c t l).1)) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, .inr ⟨rfl, hx.symm⟩⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨S', h'⟩ := ih (by omega)
      have ng : r.Looks τ l' → ¬ Snd w.1.col (plc r α c τ) l' := fun hl hS => by
        rcases h' with h' | ⟨h3, h4⟩
        · exact (S'.quiet D n8 h').2.2 hS
        · obtain ⟨h5, h6⟩ := S'.false_start D n8 (h3.trans h4.symm) hl hS
          exact no ⟨h3.symm.trans h5, τ, hτ, by omega, h6⟩
      obtain ⟨S₂, U⟩ := S'.next O (by omega) n8 ng
      refine ⟨S₂, ?_⟩
      rcases h' with h' | ⟨h3, h4⟩
      · exact .inl (U h')
      rcases D.one τ l with ⟨β, -, -, e1, e2⟩ | ⟨-, e0, -, -⟩
      · refine .inr ⟨?_, by rw [e2, h4]⟩
        rw [e1]; show (plc r α c τ l).1 + β * ((tgt r α c τ l).1 - (plc r α c τ l).1) = _
        rw [h3, h4]; ring
      · exact .inl (U (e0 ▸ S'.aim))
  obtain ⟨u, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₁ l
  have low : ∀ τ, u ≤ τ → τ ≤ T → Under b H (plc r α c τ l) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3]; exact S.aim
    | succ τ hτ ih =>
      intro h
      obtain ⟨S', -⟩ := run τ (by omega) (by omega)
      have h' := ih (by omega)
      exact (S'.next O (by omega) n8 fun _ => (S'.quiet D n8 h').2.2).2 h'
  obtain ⟨g, hg, tg⟩ := rests_one D n8 (r := r)
  exact SevenLastHomeAlone.blind_over (g := g) (y := H) (v := u) O.symm hH.symm hN hJ hg (fun τ a1 a2 => ((run τ (by omega) a2).1.quiet D n8 (low τ a1 a2)).1)
    (fun τ a1 a2 _ => ((run τ (by omega) a2).1.quiet D n8 (low τ a1 a2)).2.1) (fun τ a1 a2 => ((run τ (by omega) a2).1.foll g hg).2 tg) (epochs_earlier (by omega) hE)

/-! ## 4. After `l'` has left -/

/-- `Homing` from its parts: at a homecoming all followers rest and each leader goes in along its home line, or rests. -/
theorem homing (D : Duo r α c e b b' l l') (hH : HomeX (plc r α c t) H) (hf : ∀ g, Inner w.1.n (plc r α c t g).1 → (tgt r α c t g).2 = H)
    (h1 : SevenMixed.Line b H (tgt r α c t l) ∧ offs b (tgt r α c t l).1 ≤ offs b (plc r α c t l).1)
    (h2 : SevenMixed.Line b' H (tgt r α c t l') ∧ offs b' (tgt r α c t l').1 ≤ offs b' (plc r α c t l').1) : Over r α c t := by
  refine .inr (.inr ⟨H, ?_, hf, fun β j hj => ?_⟩)
  · have := (SevenOver.homeAt_iff (n := w.1.n) (H := H) (v := 0) (SevenSpan.image_iff (plc r α c t))).2 (by rwa [add_zero])
    exact this
  · rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨h1.1.1.1, h1.2⟩, h1.1.2⟩
    · exact ⟨⟨h2.1.1.1, h2.2⟩, h2.1.2⟩

/-- **The last look**: from a look of `p` on, its target is the one of a look at some `v`, and its place is on the way there from its place at `v`. -/
theorem last_look (D : Duo r α c e b b' l l') {p : Fin w.1.n} (hl : r.Looks s p) : ∀ t, s < t → ∃ v γ, s ≤ v ∧ v < t ∧ r.Looks v p ∧ 0 ≤ γ ∧ γ ≤ 1 ∧ tgt r α c t p = tgt r α c (v + 1) p ∧
    plc r α c t p = partWay (plc r α c v p) (tgt r α c (v + 1) p) γ := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨s, 0, le_rfl, by omega, hl, le_rfl, zero_le_one, rfl, by rw [SevenRowGroups.part_zero]; exact congrFun (D.look hl).2.1 p⟩
  | succ t ht ih =>
    obtain ⟨v, γ, h1, h2, h3, g0, g1, h4, h5⟩ := ih
    rcases D.one t p with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · refine ⟨v, γ + β * (1 - γ), h1, by omega, h3, by nlinarith [mul_nonneg b0 (sub_nonneg.2 g1)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 g1)], e2.trans h4, ?_⟩
      rw [e1, h4, h5]
      unfold partWay
      exact Prod.ext (by simp only; ring) (by simp only; ring)
    · exact ⟨t, 0, by omega, by omega, hl, le_rfl, zero_le_one, rfl, by rw [SevenRowGroups.part_zero, e1]⟩

/-- **The two kinds of a leader at a homecoming**: its last look was with all followers on `H` and without a good view.  Then it goes in along its home line, or straight down. -/
theorem kinds (D : Duo r α c e b b' l l') (nw : ¬ ∃ h, WaitX (plc r α c s) h) (hH : HomeX (plc r α c t) H) {p : Fin w.1.n} {β γ : ℝ} (hβ : β ≠ 0) (hp : ∀ v, Leads (plc r α c v) β p)
    (hl : r.Looks s p) (ng : ¬ Snd w.1.col (plc r α c s) p) (all : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 = H) (g1 : γ ≤ 1)
    (e1 : tgt r α c t p = tgt r α c (s + 1) p) (e2 : plc r α c t p = partWay (plc r α c s p) (tgt r α c (s + 1) p) γ) :
    (SevenMixed.Line β H (tgt r α c t p) ∧ offs β (tgt r α c t p).1 ≤ offs β (plc r α c t p).1) ∨ ((plc r α c t p).1 = (tgt r α c t p).1 ∧ (tgt r α c t p).2 < (plc r α c t p).2) := by
  have hP : SevenMixed.Line β H (plc r α c t p) := hH.2.1 β p (hp t)
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hh : ∃ H, HomeX (plc r α c s) H
  · obtain ⟨H₀, hH₀⟩ := hh
    obtain ⟨H', hH', β', b0, b1, hz⟩ := SevenLastMono.home_look D.n5 (hp s) hH₀ hT
    obtain ⟨g, hg⟩ := SevenSpan.inner_ex D.n5 (D.cells s)
    obtain rfl : H' = H := (hH'.1 g hg).symm.trans (all g hg)
    have hQ : SevenMixed.Line β H' (plc r α c s p) := hH'.2.1 β p (hp s)
    left
    rw [e2, e1]
    refine ⟨by rw [hz]; exact hQ.mix hβ (SevenMixed.Line.base β H') b0 b1, ?_⟩
    have k1 : offs β (tgt r α c (s + 1) p).1 = offs β (plc r α c s p).1 + β' * (0 - offs β (plc r α c s p).1) := by
      rw [hz]; show offs β (_ + β' * (β - _)) = _; rw [offs_mix hβ, offs_base hβ]
    show _ ≤ offs β (_ + γ * (_ - _))
    rw [offs_mix hβ, k1]
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (mul_nonneg b0 hQ.1.1)]
  · obtain ⟨k1, k2⟩ := straight D.n5 (hp s) hT hh nw ng all g1 (e2 ▸ hP)
    rw [← e2, ← e1] at k1 k2
    rcases k2.lt_or_eq with k2 | k2
    · exact .inr ⟨k1.symm, k2⟩
    · have : tgt r α c t p = plc r α c t p := Prod.ext k1 k2
      rw [this]; exact .inl ⟨hP, le_rfl⟩

/-- A leader that goes straight down at a homecoming at which all followers rest. -/
theorem falls_of (D : Duo r α c e b b' l l') (hH : HomeX (plc r α c t) H) (rest : ∀ j, Fo r α c j → (tgt r α c t j).2 = H) (h1 : (plc r α c t l).1 = (tgt r α c t l).1)
    (h2 : (tgt r α c t l).2 < (plc r α c t l).2) (o : 0 ≤ offs b' (tgt r α c t l').1) (side : Hues r α c ∨ 0 < offs b (plc r α c t l).1) : Falls r α c b b' l l' H t := by
  obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 b l (D.lead t)
  have e1 : (plc r α c t l).2 = H + min (2 / 5) (offs b (plc r α c t l).1) / 4 := by rw [min_eq_right a2]; exact a3
  refine ⟨fun j hj => ?_, a1, e1.le, ⟨by rw [← h1]; exact a1, by rw [← h1]; exact h2.trans_eq e1⟩, ⟨(hH.2.1 b' l' (D.lead' t)).1.1, o⟩, side.imp id fun h => ⟨h, by rw [← h1]; exact h⟩⟩
  have h3 := hH.1 j (D.inner t hj)
  have h4 := rest j hj
  unfold Near
  rw [h3, h4]
  exact ⟨by norm_num, fun _ => ⟨rfl, rfl⟩⟩

/-- **A leader drops off a homecoming**: all followers rest on `H`, it is a homecoming, and `l` is exactly at the end `(b, H)` of its home line, with a target straight below. -/
def Drop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop :=
  HomeX (plc r α c t) H ∧ (∀ f, Inner w.1.n (plc r α c t f).1 → (tgt r α c t f).2 = H) ∧ plc r α c t l = (b, H) ∧ (tgt r α c t l).1 = b ∧ (tgt r α c t l).2 < H

/-- **`l'` looks at a homecoming early**: before three epochs are over since `t`. -/
def Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (t σ : ℕ) : Prop :=
  r.Looks σ l' ∧ (∃ H, HomeX (plc r α c σ) H) ∧ ¬ r.EpochsBetween (1 + (1 + 1)) t σ

/-- **`l` drops off a homecoming at `σ`**, and all followers have one colour, or a false start follows up to `T`. -/
def Late (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (σ T : ℕ) : Prop :=
  ∃ H, Drop r α c b l H σ ∧ (¬ Hues r α c ∨ ∃ τ, σ ≤ τ ∧ τ ≤ T ∧ FalseStart r α c b b' l l' H τ)

/-- The epochs of `over_or_late`. -/
def awayEpochs (J N : ℕ) : ℕ := (1 + (1 + 1)) + ((J + (N + 2 + 1) + 1) + (1 + (J + (N + 2 + 1) + 1)))

/-- **A leader whose target is outside ends the start**, or there is a homecoming of one of two kinds.  A statement on the state at `t` only, and only on the target of `l'`: nothing is asked of its place, of the followers, of `l`, or
of the colours. -/
theorem over_or_late (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (out' : 0 < offs b' (tgt r α c t l').1) (hE : r.EpochsBetween (awayEpochs J N) t T) :
    (∃ v ≤ T, Over r α c v) ∨ ∃ σ, t ≤ σ ∧ σ ≤ T ∧ (Early r α c l' t σ ∨ Late r α c b b' l l' σ T) := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  right
  by_contra no
  push Not at no
  -- the three first epochs, as few times as possible
  obtain ⟨m₀, hm₀, hE⟩ := epochs_add (1 + (1 + 1)) hE
  have ex : ∃ m, r.EpochsBetween (1 + (1 + 1)) t m := ⟨m₀, hm₀⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find ex := ⟨_, rfl⟩
  have hm1 : r.EpochsBetween (1 + (1 + 1)) t m := hm ▸ Nat.find_spec ex
  have hE := epochs_earlier (hm ▸ Nat.find_min' ex hm₀ : m ≤ m₀) hE
  obtain ⟨M, hEM, hEL⟩ := epochs_add (J + (N + 2 + 1) + 1) hE
  have mM := epochs_le hEM
  have MT := epochs_le hEL
  have calm : ∀ σ, t ≤ σ → σ < m → r.Looks σ l' → ¬ ∃ H, HomeX (plc r α c σ) H := fun σ h1 h2 h3 h4 =>
    (no σ h1 (by omega)).1 ⟨h3, h4, Nat.find_min ex (hm ▸ h2)⟩
  obtain ⟨u₁, ⟨u₁', E₁, h1⟩, hm1⟩ := epochs_add 1 hm1
  have h1 : u₁' ≤ u₁ := h1
  obtain ⟨u₂, ⟨u₂', E₂, h2⟩, ⟨u₃, E₃, h3⟩⟩ := epochs_add 1 hm1
  have h2 : u₂' ≤ u₂ := h2
  have h3 : u₃ ≤ m := h3
  have k2 : u₁ ≤ u₂' := E₂.1
  have k3 : u₂ ≤ u₃ := E₃.1
  obtain ⟨v₁, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E₁ l'
  -- `l'` stays outside up to the first homecoming after `m`
  have out : ∀ Z, Z ≤ T → (∀ σ, m ≤ σ → σ < Z → ¬ ∃ H, HomeX (plc r α c σ) H) → ∀ τ, v₁ ≤ τ → τ ≤ Z → 0 < offs b' (plc r α c τ l').1 ∧ 0 < offs b' (tgt r α c τ l').1 := by
    intro Z hZ hc τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => intro _; rw [v3, v4]; exact ⟨out', out'⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
      · rw [e1, e2]
        refine ⟨?_, i2⟩
        show 0 < offs b' (_ + β * (_ - _))
        rw [offs_mix D.b0']
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_zero.2 i1) (neg_lt_zero.2 i2)
        linarith
      · rw [e1]
        have hH : ¬ ∃ H, HomeX (plc r α c τ) H := by
          by_cases h' : τ < m
          · exact calm τ (by omega) h' hl
          · exact hc τ (by omega) (by omega)
        exact ⟨i1, (lt_min (by norm_num) i1).trans_le (D.bad_mono hl ⟨hH, SevenMixed.out_not_snd (D.lead' τ) i1 D.b0' l'⟩).1⟩
  -- so the followers rest from the second epoch on
  have rest : ∀ Z, Z ≤ T → (∀ σ, m ≤ σ → σ < Z → ¬ ∃ H, HomeX (plc r α c σ) H) → ∀ j, Fo r α c j → ∃ y : ℝ × ℝ, ∀ τ, u₂ ≤ τ → τ ≤ Z → plc r α c τ j = y ∧ tgt r α c τ j = y := by
    intro Z hZ hc j hj
    obtain ⟨q, q1, q2, -, q3, q4⟩ := SevenLooseCut.next_look D E₂ j
    have key : ∀ τ, q ≤ τ → τ ≤ Z → plc r α c τ j = tgt r α c u₁ j ∧ tgt r α c τ j = tgt r α c u₁ j := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨q3, q4⟩
      | succ τ hτ ih =>
        intro h
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one τ j with ⟨β, -, -, e1, e2⟩ | ⟨-, -, e1, hT⟩
        · refine ⟨?_, by rw [e2, i2]⟩
          rw [e1, i1, i2]; unfold partWay; exact Prod.ext (by simp) (by simp)
        · rw [e1]
          exact ⟨i1, (SevenLastInsideOld.out_still O (by omega) (D.inner τ hj) hT (D.lead' τ) (out Z hZ hc τ (by omega) (by omega)).1).trans i1⟩
    exact ⟨_, fun τ a1 a2 => key τ (by omega) a2⟩
  by_cases hx : ∃ σ, m ≤ σ ∧ σ ≤ M ∧ ∃ H, HomeX (plc r α c σ) H
  swap
  · -- no homecoming at all: `l'` is blind for ever
    push Not at hx
    have hc : ∀ σ, m ≤ σ → σ ≤ M → ¬ ∃ H, HomeX (plc r α c σ) H := fun σ a1 a2 ⟨H, h⟩ => hx σ a1 a2 H h
    obtain ⟨g, hg, -⟩ := third_one D n8 l l l
    obtain ⟨y, hy⟩ := rest M MT (fun σ a1 a2 => hc σ a1 a2.le) g hg
    exact SevenLastHomeAlone.blind_over (g := g) (y := y.2) (v := m) (T := M) ⟨D, hF, fun v hv => O.opn v (hv.trans MT)⟩ hB hN hJ hg hc
      (fun τ a1 a2 _ => SevenMixed.out_not_snd (D.lead' τ) (out M MT (fun σ a1 a2 => hc σ a1 a2.le) τ (by omega) a2).1 D.b0' l')
      (fun τ a1 a2 => by obtain ⟨a3, a4⟩ := hy τ (by omega) a2; rw [a3, a4]; exact ⟨rfl, rfl⟩) hEM
  -- the first homecoming after `m`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2, H, hH⟩ : m ≤ σ ∧ σ ≤ M ∧ ∃ H, HomeX (plc r α c σ) H := hσ ▸ Nat.find_spec hx
  have hc : ∀ τ, m ≤ τ → τ < σ → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ a1 a2 h => Nat.find_min hx (hσ ▸ a2) ⟨a1, by omega, h⟩
  have sT : σ ≤ T := by omega
  have all : ∀ j, Fo r α c j → ∀ τ, u₂ ≤ τ → τ ≤ σ → (plc r α c τ j).2 = H ∧ (tgt r α c τ j).2 = H := fun j hj τ a1 a2 => by
    obtain ⟨y, hy⟩ := rest σ sT hc j hj
    have h := hH.1 j (D.inner σ hj)
    rw [(hy σ (by omega) le_rfl).1] at h
    rw [(hy τ a1 a2).1, (hy τ a1 a2).2]
    exact ⟨h, h⟩
  have kind : ∀ {p β}, β ≠ 0 → (∀ v, Leads (plc r α c v) β p) →
      (SevenMixed.Line β H (tgt r α c σ p) ∧ offs β (tgt r α c σ p).1 ≤ offs β (plc r α c σ p).1) ∨ ((plc r α c σ p).1 = (tgt r α c σ p).1 ∧ (tgt r α c σ p).2 < (plc r α c σ p).2) := fun {p β} hβ hp => by
    obtain ⟨q, q1, q2, q0, -, -⟩ := SevenLooseCut.next_look D E₃ p
    obtain ⟨v, γ, a1, a2, a3, -, g1, a4, a5⟩ := last_look D q0 σ (by omega)
    exact kinds D (O.no_wait (by omega)) hH hβ hp a3 (SevenMixed.out_not_snd (D.lead' v) (out σ sT hc v (by omega) (by omega)).1 D.b0' p)
      (fun f hf => (all f (D.inner 0 hf) v (by omega) (by omega)).1) g1 a4 a5
  have ol := (hH.2.1 b l (D.lead σ)).1.1
  have ol' := (out σ sT hc σ (by omega) le_rfl).1
  have nn : ∀ {p β}, 0 ≤ offs β (plc r α c σ p).1 → ((SevenMixed.Line β H (tgt r α c σ p) ∧ offs β (tgt r α c σ p).1 ≤ offs β (plc r α c σ p).1) ∨
      ((plc r α c σ p).1 = (tgt r α c σ p).1 ∧ (tgt r α c σ p).2 < (plc r α c σ p).2)) → 0 ≤ offs β (tgt r α c σ p).1 := fun h0 h => by
    rcases h with h | h
    · exact h.1.1.1
    · rw [← h.1]; exact h0
  have hE' := epochs_earlier s2 hEL
  have rs : ∀ j, Fo r α c j → (tgt r α c σ j).2 = H := fun j hj => (all j hj σ (by omega) le_rfl).2
  rcases kind D.b0' D.lead' with q' | ⟨q1, q2⟩
  swap
  · have S := falls_of D.symm hH rs q1 q2 (nn ol (kind D.b0 D.lead)) (.inr ol')
    have := (S.ends O.symm n8 hB.symm hN hJ q1 hE').1
    rw [this, offs_base D.b0'] at ol'
    exact lt_irrefl _ ol'
  rcases kind D.b0 D.lead with q | ⟨q1, q2⟩
  · exact O.opn σ sT (homing D hH (fun g hg => rs g (D.inner 0 hg)) q q')
  rcases ol.lt_or_eq with ol | ol
  · have S := falls_of D hH rs q1 q2 (nn ol'.le (.inl q')) (.inr ol)
    have := (S.ends O n8 hB hN hJ q1 hE').1
    rw [this, offs_base D.b0] at ol
    exact lt_irrefl _ ol
  · have hb : (plc r α c σ l).1 = b := offs_inj D.b0 (ol.symm.trans (offs_base D.b0).symm)
    have hb2 : (plc r α c σ l).2 = H := by have := (hH.2.1 b l (D.lead σ)).2; rw [← ol] at this; linarith
    refine (no σ (by omega) sT).2 ⟨H, ⟨hH, fun f hf => rs f (D.inner 0 hf), Prod.ext hb hb2, q1.symm.trans hb, hb2 ▸ q2⟩, ?_⟩
    by_cases hu : Hues r α c
    · exact .inr ((falls_of D hH rs q1 q2 (nn ol'.le (.inl q')) (.inl hu)).ends O n8 hB hN hJ q1 hE').2
    · exact .inl hu

/-! ## 5. A follower rises before -/

/-- **Before a homecoming a last signal lifts a follower**: without one `Loose` lasts, and `Loose.no_home` applies. -/
theorem rise_before (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (L : SevenLooseReturn.Loose r α c b b' l l' t) (tτ : t ≤ τ)
    (hE : r.EpochsBetween (N + 2 + 1) τ T) (hH : ∃ H, HomeX (plc r α c τ) H) : ∃ u, t ≤ u ∧ u < τ ∧ LastRise r α c u := by
  by_contra no
  push Not at no
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact (SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE L no τ tτ le_rfl).no_home O.duo hH

/-- At the first last step after a rest `Loose` still holds. -/
theorem loose_at (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t)
    (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (N + 2 + 1) t T) : SevenLooseReturn.Loose r α c b b' l l' t := by
  obtain ⟨hB0, hR⟩ := O.rels hB
  obtain ⟨s₀, h1, h2, -, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  exact SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h)) t h1 le_rfl

/-- **What is left of the case**, for the residual `OutLess` at `t`: a last signal lifts a follower at some `u`, and after it there is a homecoming at `σ`, `Early` or `Late`. -/
structure OutBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧ (Early r α c l' t σ ∨ Late r α c b b' l l' σ T)

/-- The epochs of `over_or_outBack`. -/
def backEpochs (J N S : ℕ) : ℕ := restEpochs J N S + (awayEpochs J N + (N + 2 + 1))

theorem less_or_back (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (awayEpochs J N + (N + 2 + 1)) t T)
    (h : OutLess r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ OutBack r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have L := loose_at O hB hN K st first (epochs_fewer hE (by omega))
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add (awayEpochs J N) hE
  have h1 := epochs_le hE₂
  rcases over_or_late D n8 hF hB hN hJ h.old.old.out hE₁ with ⟨v, hv, h⟩ | ⟨σ, s1, s2, hσ⟩
  · exact .inl ⟨v, hv.trans h1, h⟩
  have hH : ∃ H, HomeX (plc r α c σ) H := by
    rcases hσ with h | ⟨H, h, -⟩
    exacts [h.2.1, ⟨H, h.1⟩]
  obtain ⟨u, u1, u2, hu⟩ := rise_before O hB hN L s1 (epochs_earlier s2 hE₂) hH
  refine .inr ⟨h, u, σ, ⟨u1, u2, s2.trans h1⟩, hu, hσ.imp id ?_⟩
  rintro ⟨H, h2, h3⟩
  exact ⟨H, h2, h3.imp id fun ⟨τ, h4, h5, h6⟩ => ⟨τ, h4, h5.trans h1, h6⟩⟩

/-- **`OutLeft` at the first last step: over in time or `OutBack`**, any even `n ≥ 8`, any colours; all four cases of `OutLess` at once. -/
theorem over_or_outBack (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (backEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) : (∃ v ≤ T, Over r α c v) ∨ OutBack r α c b b' l l' X t T := by
  rcases SevenLastHomeOutFar.over_or_outLess D n8 hF hB hN hJ K st first (epochs_fewer hE (by unfold backEpochs; omega)) home home' R h with h | h
  · exact .inl h
  · exact less_or_back D n8 hF hB hN hJ K st first (epochs_fewer hE (by unfold backEpochs; omega)) h

/-- **If no last signal lifts a follower after `t`, the start is over in time**, from `OutLeft` at the first last step. -/
theorem over_of_no_rise (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (backEpochs J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) (no : ∀ u, t ≤ u → u < T → ¬ LastRise r α c u) :
    ∃ v ≤ T, Over r α c v := by
  rcases over_or_outBack D n8 hF hB hN hJ K st first hE home home' R h with h | ⟨-, u, σ, ⟨h1, h2, h3⟩, hu, -⟩
  · exact h
  · exact absurd hu (no u h1 (by omega))

/-- **Item (1), the shape `OutLess.shape`**: two followers have different colours, so of `Late` only the false start is left. -/
theorem shape_hues (h : OutLess r α c b b' l l' X t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X)
    (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) (aim : 0 ≤ offs b (tgt r α c t l).1) (hf : Foreign r α c X t) (far : ¬ FarAims r α c X t) : Hues r α c := by
  obtain ⟨i, a, hc, -, ne, one, -⟩ := h.shape D home home' R sink aim hf far
  obtain ⟨j, hj, ji, -⟩ := third_one D n8 i i i
  exact ⟨j, i, hj, D.inner 0 hc.1, fun h' => ne ((one j ji (D.inner t hj)).symm.trans h')⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `OutBack`, or `InLess` as it is. -/
def HomeBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `HomeBack` for one of the leaders. -/
theorem over_or_homeBack (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (backEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomeBack r α c b b' l l' t T ∨ HomeBack r α c b' b l' l t T := by
  have hE' := epochs_fewer hE (by unfold backEpochs; omega : awayEpochs J N + (N + 2 + 1) ≤ _)
  rcases SevenLastHomeOutFar.over_or_homeLast D n8 hF hB hN hJ K st first St home home' off (epochs_fewer hE (by unfold backEpochs; omega)) with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact (less_or_back D n8 hF hB hN hJ K st first hE' h).imp id fun h => .inl ⟨X, R, .inl h⟩
  · exact .inr (.inl ⟨X, R, .inr h⟩)
  · exact (less_or_back D.symm n8 hF hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE' h).imp id fun h => .inr ⟨X, R, .inl h⟩
  · exact .inr (.inr ⟨X, R, .inr h⟩)

end time

end SevenLastHomeOutLess

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
