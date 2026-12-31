module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCallBelow

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home: `CallBelowLeft`, the target of `l'` straight below its end and below its own row

Hub task 8116, after 8098 (`SevenLastHomeOutCallBelow.lean`), 8079 (`SevenLastHomeOutCallOpen.lean`) and 8060 (`SevenLastHomeOutCallLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a part of item (1) of the task is closed, the targets of `l'` that are below the row of its own colour; no item is closed in full, and items (2) to (5) are not touched.

The words of 8098 are used.  `StuckOld` (7904): a leader looks and reads a service on `H` while some robot has an *old target* (a target that is not its place); both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row under `H`.  A robot is *pending* if it has an old target.
The leaders are `Apart` if they share a colour that no follower has.  The *own row* of `l'` is the row of its colour under `H`; it is at least `3/2` below `H`.  A *caller* (`CallStraightCaller`) is the follower of the colour of a leader that is closest to the base of this leader; there are at most two.

## Results

1. **`CallStraightShut.ends`: from a `CallBelowLeft` state that is `CallStraightShut` the start is over within `J + N + 5` epochs.**  `CallStraightShut` is a condition on the state at one time: no follower is pending, the leaders are not `Apart`, and the target of `l'` is on its base column and below its own row.  Every even `n ≥ 8`, any number of colours.
2. **`callStraight_ends`: the same from every state in order** (`Old` of `SevenLastHomeOutAjar.lean`) with `l'` at its end and such a target, if the half of `l'` is at least `1` under `H` and each leader has a follower of its colour.  Here `l` may be on the ray of a signal, and one follower of its half may be on its way down.
3. **`callStraightLeft_of`: a smaller residual.**  `CallStraightLeft` is `CallBelowLeft` of 8098 (a field, so it is contained in it) without the states of result 1, for `l'` and for `l`; what is taken out is settled by `CallStraightShut.ends`.  **`over_or_homeCallStraight`** is the reduction of case B to it.
4. **`CallStraightLeft.straight`: what is left of item (1), spelt out.**  If `l'` has an old target and no follower is pending, the state is `CallReady`, the leaders are not `Apart`, all followers of the half of `l'` are on their rows, and the target of `l'` is on its base column, **from its own row (included) up to `H` (not included)**.

## Why

* **Until `l'` leaves** (at most one epoch) all other robots go on in order (`order_next`), and the half of `l'` stays at least `1` under `H`, since `l'` sends no signal.
* **When `l'` has left** (`CallStraightGone`) a follower is at rest on its row; or it is a caller near its row, and then `l` is not inside; or it is `d`, the one that `l` has called, and not below its row; or it is of the half of `l` and rests on `H`.  And `l` is inside in the box of the signal point for `d`, or it is not inside.
* **Every reading of a final phase has the height `H`** (`callStraight_level`).  Of at least six followers one is at rest on its row, is not `d` and not the robot that looks, and does not count as the closest one of a colour for whoever looks.  For any other height it would be off its row, and only the closest one of a colour may be.
* **There is no service and no homecoming** (`callStraight_no_service`, `callStraight_no_home`).  With `l'` on its base column a service has the height of `l'`, below `H`; a follower at rest gives that this height is a row under `H`.  Then all followers near their rows have one colour; this is excluded by the two colours of the followers, or by the follower with the colour of `l'`, or because `l` is higher.
* **So the state lasts** (`CallStraightGone.next`).  In particular `l'` looks within the epoch, when it is already below its own row, and from there it never goes up.
* **Then `l` has no good view any more** (`CallStraightGone.blind`): in a final phase under `H` the leader `l'` would be at `H`, on its own row or between them.  So `l` is blind for ever beside a follower that rests, and `blind_over` of `SevenLastHomeAlone.lean` ends the start.

With the target of `l'` on its own row or higher the last step fails: `l'` can come to rest where a final phase allows it.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`); *Eight* is `n8 : 8 ≤ n`; *Now* is `ht : t ≤ T`; *Low* is `hB : Low r α c B l l'` with `hN : B + 6 * colours + 9 + 2 * (δ / α) ≤ N * (δ / α)` and
`hJ : B + 8 * colours + 10 ≤ J * (δ / α)`.  *Hues* is `C : CallStraightHues` (the followers have two colours, and each leader has a follower of its colour).  *Gone* is `S : CallStraightGone` at `t`.  *Half* is `hd` (`d` is a follower of the half of `l`); *Places* is `P` (every follower is in `CallStraightPlace`).
`hE` gives epochs from the time named to `T`; "contradiction" means that the start is over by `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `callStraight_two` | Duo | PROVED: at most two followers are the closest ones of two given colours |
| `callStraight_free` | Duo, Eight | PROVED: a follower that is none of four given robots |
| `callStraight_calm` | Duo, Eight | PROVED: a follower of the half of `l'` that is no caller |
| `callStraight_hue` | `h`, `h'` (two colours of the team), `lt` (their rows are less than `1` apart) | PROVED: one colour |
| `callStraight_other` | Duo, Half, `P` (`f` is in `CallStraightPlace`), `hf` (`f` is of the half of `l'`) | PROVED: near its row, and on it if it is no caller |
| `callStraight_level` | Duo, Eight, Half, Places, `V` (all but `i` are near their rows under `X`, and who is off its row is the closest one of `c₁` or `c₂`), `x`, `hx` (no follower but `x` is `i`, or a caller that is not one of these) | PROVED: `X = H`, and nobody but perhaps `i` is on `H` |
| `callStraight_final` | Duo, Eight, Half, Places, `hp : Leads`, `hI : InFinal` (what the leader `p` sees) | PROVED: the same, for a leader that looks |
| `callStraight_flat` | `hu : Hues`, `hc` (a follower has the colour of `l'`), Places, `hd` (`d` is a follower), `hX` (all followers on the row of `g`), `lo` (if `l'` is below its row, it is not below this height), `Z : CallStraightHeld` | PROVED: `l` is at `H - 1/3` or higher |
| `callStraight_no_home` | Duo, Eight, `hu`, `hc`, Half, Places, `Z` (`CallStraightHeld`, or `l` is more than `2/5` outside, or below a follower at rest) | PROVED: no homecoming |
| `callStraight_no_service` | Duo, Eight, `hu`, `hc`, Half, Places, `tm : Team`, `home'` (`l'` on its base column), `low` (below `H`), `Z : CallStraightHeld`, `hin` (`l` on its base column or high), `hp : Leads`, `hI : InService` | PROVED: contradiction |
| `CallStraightFoll.place`, `CallStraightDone.near` | `h` (the state named) | PROVED: its place |
| `CallStraightLead.inside` | `h : CallStraightLead`, `z` (`l` is inside) | PROVED: `l` is in the box, place and target |
| `callStraight_high` | Duo, Half, `h : Box` | PROVED: a point of the box is at `H - 1/3` or higher |
| `CallStraightLead.held` | `h : CallStraightLead`, Duo, Half | PROVED: the condition `Z` above |
| `CallStraightGone.no_home` | Gone, Duo, Eight, Hues | PROVED: no homecoming |
| `CallStraightGone.no_service` | Gone, Duo, Eight, Hues, `tm : Team`, `z` (`l` is not outside), `home'`, `hp : Leads`, `hI : InService` | PROVED: contradiction |
| `CallStraightGone.view` | Gone, Duo, Eight, Hues, `hp : Leads`, `hS : Snd` (a good view) | PROVED: it is a final phase under `H`, and no follower is on `H` |
| `callStraight_low` | Duo, `tm : Team`, `home'`, `low`, `hI : InFinal`, `hp` (`p` is no follower), `ha'` (the colour of `l'` that is seen), `hc` (a follower has it) | PROVED: `l'` is not below the row of this colour, and on it if nobody is off its row |
| **`CallStraightGone.blind`** | Gone, Duo, Eight, Hues, `lo` (`l'` is below its own row) | PROVED: `l` has no good view |
| `CallStraightGone.exact` | Gone, Duo, `hg` (`g` is of the half of `l'`), `ng` (it is no caller) | PROVED: `g` is at rest on its row |
| `CallStraightGone.look'` | Gone, Open, Now, Eight, Hues, `hl` (`l'` looks) | PROVED: its new target is not inside and not higher |
| `CallStraightGone.look_in` | Gone, Open, Now, Eight, Hues, `hl` (`l` looks), `z` (it is inside) | PROVED: its new target is in the box |
| `CallStraightGone.done` | Gone, Duo, `hI : InFinal` (what `l` sees), `no` (no follower on `H`) | PROVED: `d` is at rest on its row, or a caller near it |
| `CallStraightGone.look_out` | Gone, Open, Now, Eight, Hues, `hl` (`l` looks), `z` (it is not inside) | PROVED: its new target is not inside, and it stays safe |
| `CallStraightGone.call` | Gone, Duo, Eight, `z` (`l` is inside), `hj` (`j` is of the half of `l`), `k1`, `k2`, `hs` (`l` is at a signal point for `j`), `good` (the others of this half are on the level or on their rows) | PROVED: `j` is `d`, and it is called to its own row under `H` |
| `CallStraightGone.look_foll` | Gone, Open, Now, Eight, Hues, `hi` (`i` is a follower), `hl` (it looks) | PROVED: the four cases of its new target |
| `CallStraightFoll.move` | `h : CallStraightFoll` at `t`, `out` (`l` stays not inside), `b0`, `b1`, `e1`, `e2` (`f` goes a part of its way) | PROVED: the same at `t + 1` |
| `CallStraightGone.next_foll` | Gone, Open, Now, Eight, Hues, `out`, `hf` (`f` is a follower) | PROVED: the state of `f` at `t + 1` |
| `CallStraightGone.next_out` | Gone, Open, Now, Eight, Hues, `h : CallStraightOut` at `t` | PROVED: the same at `t + 1` |
| `CallStraightLead.move` | `h : CallStraightLead` at `t`, Duo, Half, `b0`, `b1`, `e1`, `e2` (`l` goes a part of its way), `done`, `rest`, `low` (what lasts for `d` and `l'`) | PROVED: the same at `t + 1` |
| **`CallStraightGone.next`** | Gone, Open, Now, Eight, Hues | PROVED: the state at `t + 1`; and `l'` stays below its row |
| `callStraight_enter` | `S : Old` at `t`, Duo, Eight, `under` (the half of `l'` is at least `1` under `H`) | PROVED: the followers and `l` are as in `CallStraightGone`, for some `d` |
| `callStraight_leaves` | the same, `z`, `lo` (the target of `l'` is on its base column and below its row), `nl` (nobody looks at `t`), `h2` (its target stays), `a0`, `h3` (it goes a part of its way) | PROVED: `CallStraightGone` at `t + 1` for some `d` |
| **`CallStraightGone.ends`** | Gone at `s`, `lo` (`l'` is below its row), Open, Eight, Hues, Low, `hE` (`J + (N + 2 + 1) + 1`) | PROVED: contradiction |
| **`callStraight_ends`** | `S : Old` at `s`, `under`, `z`, `lo`, Open, Eight, Hues, Low, `hE` (`1 + (J + (N + 2 + 1) + 1)`) | PROVED: contradiction |
| `callStraight_hues` | Duo, `hu : Hues`, `A` (the leaders are not `Apart`) | PROVED: Hues |
| **`CallStraightShut.ends`** | `S : CallStraightShut` at `t`, `h : CallBelowLeft` at `t`, Open, Eight, Low, `hE` (the same) | PROVED: contradiction |
| `CallStraightLeft.symm` | `h : CallStraightLeft` | PROVED: the same with the two leaders exchanged |
| **`callStraightLeft_of`** | Open, Eight, Low, `h : StuckOld` at `t`, `hE` (`callStraightEpochs`) | PROVED: `CallStraightLeft` at `t` |
| **`CallStraightLeft.straight`** | `h : CallStraightLeft` at `t`, Open, Eight, Now, `hz` (`l'` has an old target), `rest` (no follower is pending) | PROVED: result 4 |
| **`over_or_homeCallStraight`** | Duo, Eight, `hF : IsFrame` at the start, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step in `[s, t)`), `St : LastStep` at `t`, `home`, `home'` (both leaders on their base columns), `off` (a target is off its base column), `hE₁` (`fullEpochs` from `t` to `T₁`), `hE₂` (`callStraightEpochs` from `T₁` to `T`) | PROVED: over by `T`, or `HomeCallStraight` up to `T₁` for one of the two leaders |
| `CallStraightClose`, `CallStraightCaller`, `CallStraightPlace`, `CallStraightHeld`, `CallStraightNear`, `CallStraightOut`, `CallStraightDown`, `CallStraightDone`, `CallStraightFoll`, `CallStraightSafe`, `CallStraightLead`, `CallStraightGone`, `CallStraightHues`, `CallStraightShut`, `callStraightEpochs`, `CallStraightLeft`, `HomeCallStraight` | | DEFINED |

The table is complete.  No search and no simulation was run for this file; everything above is a proof.  `CallStraightGone.call` follows the proof of `SevenLastHomeOutAjar.call_read`, which asks for all followers of the half on their rows.

**Not covered here.**

* **Item (1), the rest**: no follower pending, the leaders not `Apart`, the target of `l'` straight below its end **on its own row or between this row and `H`**.  There `l'` may come to rest on its row or above it, and a final phase under `H` may go on or not; nothing is proved for it.
* **Item (2), `CallReady` with a pending follower, the target of `l'` straight below its end**: open in each of the cases of 8079: the leaders are `Apart`; a follower aims above `H + 1/4`; a follower of the half of `l'` is on its row; a follower of the half of `l'` is pending.
* **Item (3), `CallReady` with a pending follower, the target of `l'` outside**: open if no follower of the half of `l'` is high (each is on its row, or is on `H` and aims below `H`); and open if one is, but no follower of the half of `l` has the colour of `l` and no two of the half of `l'` are in the band from `H` to `H + 1/4` (`CallBelowLeft.outside` of 8098).
* **Item (4), a `StuckOld` with a pending follower and both leaders at rest**: it is wholly in `CallStraightLeft`; it is neither excluded nor given by a run, and what follows it is open.
* **Item (5)**: none of the open cases is shown to be reached, and none is excluded; no admitted run that is never over is given.  It is also not shown that an admitted run reaches a state that is taken out here; so containment is proved, and strictness for states of admitted runs is not.
* **Whether `CallReady` occurs at or after a first last step of case B** is open, as in 8079; so it is not shown that `HomeCallStraight` is strictly smaller than `HomeCallBelow`.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  **Leaders that are `Apart` in a `Level` state** outside `StuckOld`.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutCallStraight

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views rk_close)
open SevenLastOutsideOld (RestRooted)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix offs_inj)
open SevenLastHomeOld (in_of_snd)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutCalled (At apart)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutStale (half_or own_at sig_facts)
open SevenLastHomeOutSkewed (order_next lead_ne foll_ne)
open SevenLastHomeOutHalf (rowOf_sub)
open SevenLastHomeOutSwing (own_not look_first)
open SevenLastHomeOutSoon (StuckOld fullEpochs)
open SevenLastHomeOutStuckLast (CallReady)
open SevenLastHomeOutAjar (Old Box Pt pt_at third_in break_level snd_no_home mix_out climbMoves)
open SevenLastHomeOutCallLeft (callLeft_hues callLeft_old callLeft_called callLeft_gap)
open SevenLastHomeOutCallOpen (callOpen_break callOpen_ge)
open SevenLastHomeOutCallBelow

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β X Ξ y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f d i j k p q : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B : ℝ} {a c₁ c₂ : Fin w.1.m} {z : ℝ × ℝ}

/-! ## 1. The closest ones of a colour -/

/-- `g` is the closest one to `b` of the colour `c₁`, or to `b'` of the colour `c₂`, among the followers other than `i`. -/
def CallStraightClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (i : Fin w.1.n) (c₁ c₂ : Fin w.1.m) (g : Fin w.1.n) : Prop :=
  ∃ β a, ((β = b ∧ a = c₁) ∨ (β = b' ∧ a = c₂)) ∧ w.1.col g = a ∧ ∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col g → |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|

/-- There are at most two of them. -/
theorem callStraight_two (D : Duo r α c e b b' l l') (i : Fin w.1.n) (c₁ c₂ : Fin w.1.m) :
    ∃ q q', ∀ g, Fo r α c g → g ≠ i → CallStraightClose r α c b b' i c₁ c₂ g → g = q ∨ g = q' := by
  have one : ∀ β a, (β = b ∨ β = b') → ∃ q, ∀ g, Fo r α c g → g ≠ i → w.1.col g = a →
      (∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col g → |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|) → g = q := by
    intro β a hβ
    by_cases h : ∃ g, Fo r α c g ∧ g ≠ i ∧ w.1.col g = a ∧ ∀ k, k ≠ i → Fo r α c k → w.1.col k = w.1.col g → |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|
    · obtain ⟨q, h1, h2, h3, h4⟩ := h
      refine ⟨q, fun g g1 g2 g3 g4 => by_contra fun ne => ?_⟩
      exact apart D g1 h1 ne hβ (le_antisymm (g4 q h2 h1 (h3.trans g3.symm)) (h4 g g2 g1 (g3.trans h3.symm)))
    · exact ⟨i, fun g g1 g2 g3 g4 => absurd ⟨g, g1, g2, g3, g4⟩ h⟩
  obtain ⟨q, hq⟩ := one b c₁ (.inl rfl)
  obtain ⟨q', hq'⟩ := one b' c₂ (.inr rfl)
  refine ⟨q, q', fun g g1 g2 ⟨β, a, h, g3, g4⟩ => ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (hq g g1 g2 g3 g4)
  · exact .inr (hq' g g1 g2 g3 g4)

/-- There are at least six followers. -/
theorem callStraight_free (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (q₁ q₂ q₃ q₄ : Fin w.1.n) : ∃ g, Fo r α c g ∧ g ≠ q₁ ∧ g ≠ q₂ ∧ g ≠ q₃ ∧ g ≠ q₄ := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ ({l, l', q₁, q₂, q₃, q₄} : Finset (Fin w.1.n)) := by
    by_contra h
    push Not at h
    have h1 := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset (Fin w.1.n)) ⊆ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have := h1.trans Finset.card_le_six
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
  exact ⟨g, SevenLastHomeOutStale.foll_of D hg.1 hg.2.1, hg.2.2⟩

/-- `f` is the caller of a leader: the closest one of its colour. -/
abbrev CallStraightCaller (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) : Prop := CallStraightClose r α c b b' l (w.1.col l) (w.1.col l') f

/-- A follower of the half of `l'` that is no caller. -/
theorem callStraight_calm (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) : ∃ g, InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g := by
  obtain ⟨q, q', h⟩ := callStraight_two D l (w.1.col l) (w.1.col l')
  obtain ⟨g, hg, g1, g2⟩ := third_in D.symm n8 q q'
  exact ⟨g, hg, fun k => (h g hg.1 (foll_ne D hg.1).1 k).elim g1 g2⟩

/-- Two rows under one height less than `1` apart are one. -/
theorem callStraight_hue {a a' : Fin w.1.m} (h : a ∈ palette w.1.col) (h' : a' ∈ palette w.1.col) (lt : |row X (rk (palette w.1.col) a) - row X (rk (palette w.1.col) a')| < 1) : a = a' := by
  refine rk_close h h' ?_
  unfold row at lt
  obtain ⟨h1, h2⟩ := abs_lt.1 lt
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-! ## 2. The places after `l'` has left -/

/-- **The place of a follower `f`**: on its row under `H`; or it is a caller within `1/4` of its row; or it is `d`, not below its row; or it is of the half of `l` and on `H`. -/
def CallStraightPlace (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) (f : Fin w.1.n) : Prop :=
  (plc r α c t f).2 = rowOf w.1.col H f ∨ (CallStraightCaller r α c b b' l l' f ∧ |gap w.1.col (plc r α c t) H f| ≤ 1 / 4) ∨ (f = d ∧ rowOf w.1.col H f ≤ (plc r α c t f).2) ∨
    (InHalf r α c b f ∧ (plc r α c t f).2 = H)

/-- Off the half of `l` the place is near the row, and exact if it is no caller. -/
theorem callStraight_other (D : Duo r α c e b b' l l') (hd : InHalf r α c b d) (P : CallStraightPlace r α c b b' l l' H d t f) (hf : InHalf r α c b' f) :
    |gap w.1.col (plc r α c t) H f| ≤ 1 / 4 ∧ (¬ CallStraightCaller r α c b b' l l' f → (plc r α c t f).2 = rowOf w.1.col H f) := by
  rcases P with h | h | h | h
  · exact ⟨by unfold gap; rw [h, sub_self, abs_zero]; norm_num, fun _ => h⟩
  · exact ⟨h.2, fun k => absurd h.1 k⟩
  · exact absurd hf.2 fun k => own_not D hd.1 hd.2 (h.1 ▸ k)
  · exact absurd hf.2 fun k => own_not D hf.1 h.1.2 k

/-- **Every reading of a final phase gives the height `H`**, and then no follower that is seen is on `H`. -/
theorem callStraight_level (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hd : InHalf r α c b d) (P : ∀ f, Fo r α c f → CallStraightPlace r α c b b' l l' H d t f)
    (V : ∀ f, Fo r α c f → f ≠ i → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 ∧ (gap w.1.col (plc r α c t) X f ≠ 0 → CallStraightClose r α c b b' i c₁ c₂ f))
    (x : Fin w.1.n) (hx : ∀ g, Fo r α c g → g ≠ x → g ≠ i ∧ (CallStraightCaller r α c b b' l l' g → CallStraightClose r α c b b' i c₁ c₂ g)) :
    X = H ∧ ∀ f, Fo r α c f → f ≠ i → (plc r α c t f).2 ≠ H := by
  obtain ⟨k, hk, ki, -⟩ := third_in D.symm n8 i i
  have k1 := abs_le.1 (callStraight_other D hd (P k hk.1) hk).1
  have k2 := abs_le.1 (V k hk.1 ki).1
  have k3 := rowOf_sub (w := w) X H k
  unfold gap at k1 k2
  have no : ∀ f, Fo r α c f → f ≠ i → (plc r α c t f).2 ≠ H := fun f hf fi h => by
    have h1 := abs_le.1 (V f hf fi).1
    have h2 := rowOf_le w.1.col X f
    unfold gap at h1
    rw [h] at h1
    linarith [k1.1, k1.2, k2.1, k2.2, h1.1, h1.2]
  refine ⟨?_, no⟩
  obtain ⟨q, q', two⟩ := callStraight_two D i c₁ c₂
  obtain ⟨g, hg, g1, g2, g3, g4⟩ := callStraight_free D n8 d q q' x
  obtain ⟨gi, gc⟩ := hx g hg g4
  have ncl : ¬ CallStraightClose r α c b b' i c₁ c₂ g := fun h => (two g hg gi h).elim g2 g3
  have gr : (plc r α c t g).2 = rowOf w.1.col H g := by
    rcases P g hg with h | h | h | h
    · exact h
    · exact absurd (gc h.1) ncl
    · exact absurd h.1 g1
    · exact absurd h.2 (no g hg gi)
  by_contra ne
  refine ncl ((V g hg gi).2 fun h => ne ?_)
  have := rowOf_sub (w := w) X H g
  unfold gap at h
  linarith

/-- The same for the final phase that a leader sees. -/
theorem callStraight_final (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hd : InHalf r α c b d) (P : ∀ f, Fo r α c f → CallStraightPlace r α c b b' l l' H d t f)
    (hp : Leads (plc r α c t) β p) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) :
    X = H ∧ ∀ f, Fo r α c f → (plc r α c t f).2 ≠ H := by
  have np : ∀ f, Fo r α c f → f ≠ p := fun f hf => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [(foll_ne D hf).1, (foll_ne D hf).2]
  have V : ∀ f, Fo r α c f → f ≠ p → |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 ∧ (gap w.1.col (plc r α c t) X f ≠ 0 →
      CallStraightClose r α c b b' p (if l = p then a else w.1.col l) (if l' = p then a else w.1.col l') f) := fun f hf fp => by
    have := SevenSeenInside.final_near hI (D.inner t hf) fp
    rw [SevenSeenOver.lev_gap] at this
    refine ⟨this, fun ne => ?_⟩
    rw [← SevenSeenOver.lev_gap] at ne
    obtain ⟨γ, q, hq, cq, cl, -⟩ := SevenSeenInside.final_off hI (D.inner t hf) fp (sub_ne_zero.1 ne)
    refine ⟨γ, _, ?_, cq.symm, fun k kp hk ck => ?_⟩
    · exact (D.third hq).imp (fun h => ⟨h.1, by rw [h.2]⟩) fun h => ⟨h.1, by rw [h.2]⟩
    · have := cl k kp (D.inner t hk) ck
      rwa [D.column t hf, D.column t hk] at this
  obtain ⟨q, q', two⟩ := callStraight_two D l (w.1.col l) (w.1.col l')
  have gen : ∀ x, (∀ g, Fo r α c g → g ≠ x → g ≠ p ∧ (CallStraightCaller r α c b b' l l' g → CallStraightClose r α c b b' p (if l = p then a else w.1.col l) (if l' = p then a else w.1.col l') g)) →
      X = H ∧ ∀ f, Fo r α c f → (plc r α c t f).2 ≠ H := fun x hx => by
    obtain ⟨h1, h2⟩ := callStraight_level D n8 hd P V x hx
    exact ⟨h1, fun f hf => h2 f hf (np f hf)⟩
  have ll := lead_ne D
  -- the caller of the leader that looks
  have own : ∃ x, ∀ g, Fo r α c g → g ≠ x → CallStraightCaller r α c b b' l l' g → ∃ γ m, m ≠ p ∧ ((γ = b ∧ m = l) ∨ (γ = b' ∧ m = l')) ∧ w.1.col g = w.1.col m ∧
      ∀ k, k ≠ l → Fo r α c k → w.1.col k = w.1.col g → |(plc r α c 0 g).1 - γ| ≤ |(plc r α c 0 k).1 - γ| := by
    by_cases h : ∃ x, Fo r α c x ∧ w.1.col x = w.1.col p ∧ ∀ k, k ≠ l → Fo r α c k → w.1.col k = w.1.col x → |(plc r α c 0 x).1 - β| ≤ |(plc r α c 0 k).1 - β|
    · obtain ⟨x, x1, x2, x3⟩ := h
      refine ⟨x, fun g hg gx ⟨γ, a', h, ca, cl⟩ => ?_⟩
      have key : ∀ m, ((γ = b ∧ m = l) ∨ (γ = b' ∧ m = l')) → w.1.col g = w.1.col m → m ≠ p := fun m hm cm mp => by
        have hγ : γ = β := by
          subst mp
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hp with ⟨rfl, no⟩ | ⟨rfl, no⟩
          exacts [rfl, absurd no ll, absurd no.symm ll, rfl]
        subst hγ mp
        exact apart D hg x1 gx ((D.third hp).imp And.left And.left) (le_antisymm (cl x (foll_ne D x1).1 x1 (x2.trans cm.symm)) (x3 g (foll_ne D hg).1 hg (cm.trans x2.symm)))
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨γ, l, key l (.inl ⟨h, rfl⟩) ca, .inl ⟨h, rfl⟩, ca, cl⟩
      · exact ⟨γ, l', key l' (.inr ⟨h, rfl⟩) ca, .inr ⟨h, rfl⟩, ca, cl⟩
    · refine ⟨l, fun g hg _ ⟨γ, a', h', ca, cl⟩ => ?_⟩
      have key : ∀ m, ((γ = b ∧ m = l) ∨ (γ = b' ∧ m = l')) → w.1.col g = w.1.col m → m ≠ p := fun m hm cm mp => by
        have hγ : γ = β := by
          subst mp
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases D.third hp with ⟨rfl, no⟩ | ⟨rfl, no⟩
          exacts [rfl, absurd no ll, absurd no.symm ll, rfl]
        subst hγ mp
        exact h ⟨g, hg, cm, cl⟩
      rcases h' with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact ⟨γ, l, key l (.inl ⟨h, rfl⟩) ca, .inl ⟨h, rfl⟩, ca, cl⟩
      · exact ⟨γ, l', key l' (.inr ⟨h, rfl⟩) ca, .inr ⟨h, rfl⟩, ca, cl⟩
  obtain ⟨x, hx⟩ := own
  refine gen x fun g hg gx => ⟨np g hg, fun hc => ?_⟩
  obtain ⟨γ, m, mp, hm, cm, cl⟩ := hx g hg gx hc
  refine ⟨γ, w.1.col m, ?_, cm, fun k _ hk ck => cl k (foll_ne D hk).1 hk ck⟩
  rcases hm with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inl ⟨h, by rw [ite_eq_right mp]⟩
  · exact .inr ⟨h, by rw [ite_eq_right mp]⟩

/-! ## 3. No service and no homecoming -/

/-- **What excludes a level below `H`**: `d` is near its row; or `l'` is below its own row; or `l` is not `1/3` below `H`. -/
def CallStraightHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (l l' d : Fin w.1.n) (t : ℕ) : Prop :=
  |gap w.1.col (plc r α c t) H d| ≤ 1 / 4 ∨ (plc r α c t l').2 < rowOf w.1.col H l' ∨ H - 1 / 3 ≤ (plc r α c t l).2

/-- All followers on one level `X` with a follower `g` that is on its row: impossible, but if `l` is high. -/
theorem callStraight_flat (hu : Hues r α c) (hc : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l') (P : ∀ f, Fo r α c f → CallStraightPlace r α c b b' l l' H d t f)
    (hd : Fo r α c d) (hX : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col H g) (lo : (plc r α c t l').2 < rowOf w.1.col H l' → rowOf w.1.col H g ≤ (plc r α c t l').2)
    (Z : CallStraightHeld r α c H l l' d t) : H - 1 / 3 ≤ (plc r α c t l).2 := by
  have near : ∀ f, Fo r α c f → |gap w.1.col (plc r α c t) H f| ≤ 1 / 4 → w.1.col f = w.1.col g := fun f hf h => by
    refine callStraight_hue (X := H) (mem_palette _ f) (mem_palette _ g) ?_
    unfold gap at h; rw [hX f hf] at h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    unfold rowOf at h1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have most : ∀ f, Fo r α c f → |gap w.1.col (plc r α c t) H f| ≤ 1 / 4 ∨ (f = d ∧ rowOf w.1.col H f ≤ (plc r α c t f).2) := fun f hf => by
    rcases P f hf with h | h | h | h
    · left; unfold gap; rw [h, sub_self, abs_zero]; norm_num
    · exact .inl h.2
    · exact .inr h
    · have := rowOf_le w.1.col H g
      rw [hX f hf] at h
      linarith [h.2]
  rcases Z with Z | Z | Z
  · exfalso
    have all : ∀ f, Fo r α c f → w.1.col f = w.1.col g := fun f hf => by
      rcases most f hf with h | ⟨rfl, -⟩
      exacts [near f hf h, near f hf Z]
    obtain ⟨f, f', h1, h2, h3⟩ := hu
    exact h3 ((all f h1).trans (all f' h2).symm)
  · exfalso
    obtain ⟨h, hh, ch⟩ := hc
    have eq : rowOf w.1.col H h = rowOf w.1.col H l' := by unfold rowOf; rw [ch]
    have := lo Z
    rcases most h hh with k | ⟨-, k⟩
    · have : rowOf w.1.col H g = rowOf w.1.col H l' := by rw [← eq]; unfold rowOf; rw [near h hh k]
      linarith
    · rw [hX h hh, eq] at k
      linarith
  · exact Z

/-- **No homecoming.** -/
theorem callStraight_no_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hc : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l') (hd : InHalf r α c b d)
    (P : ∀ f, Fo r α c f → CallStraightPlace r α c b b' l l' H d t f)
    (Z : CallStraightHeld r α c H l l' d t ∨ 2 / 5 < offs b (plc r α c t l).1 ∨ ∃ g, InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g ∧ (plc r α c t l).2 < rowOf w.1.col H g) :
    ¬ ∃ X, HomeX (plc r α c t) X := by
  rintro ⟨X, h1, h2, -⟩
  obtain ⟨⟨l1, l2⟩, l3⟩ := h2 b l (D.lead t)
  obtain ⟨⟨l4, -⟩, l5⟩ := h2 b' l' (D.lead' t)
  have ex : ∀ g, InHalf r α c b' g → ¬ CallStraightCaller r α c b b' l l' g → X = rowOf w.1.col H g := fun g hg ng =>
    (h1 g (D.inner t hg.1)).symm.trans ((callStraight_other D hd (P g hg.1) hg).2 ng)
  rcases Z with Z | Z | ⟨g, hg, ng, Z⟩
  · obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
    have e1 := ex g hg ng
    have h := callStraight_flat (g := g) hu hc P hd.1 (fun f hf => (h1 f (D.inner t hf)).trans e1) (fun _ => by linarith) Z
    have := rowOf_le w.1.col H g
    linarith
  · linarith
  · have := ex g hg ng
    linarith

/-- **No service**, if `l'` is on its base column below `H`. -/
theorem callStraight_no_service (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hu : Hues r α c) (hc : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l') (hd : InHalf r α c b d)
    (P : ∀ f, Fo r α c f → CallStraightPlace r α c b b' l l' H d t f) (tm : Team (plc r α c t) w.1.col e) (home' : (plc r α c t l').1 = b') (low : (plc r α c t l').2 < H)
    (Z : CallStraightHeld r α c H l l' d t) (hin : (plc r α c t l).1 = b ∨ H - 1 / 3 ≤ (plc r α c t l).2)
    (hp : Leads (plc r α c t) β p) (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) : False := by
  obtain ⟨top, -⟩ := SevenLastHomeOutRest.serve_top tm hp hI (D.lead' t) home'
  obtain ⟨Sv, -⟩ := SevenSeenService.serve_of tm hp hI
  -- `l` is not above the level
  have lt : (plc r α c t l).2 ≤ Ξ := by
    obtain ⟨f, hf, ho, s, -, s0, -, -, -, ex, -⟩ := Sv.lead b l (D.lead t)
    have hf' : Fo r α c f := D.inner 0 (inner_of tm hf)
    have ho' : Own b (plc r α c 0 f).1 := by rwa [D.column t hf'] at ho
    have h := (sig_facts (H := Ξ) D ⟨hf', ho'⟩).2.1
    rw [SevenLastHomeOutStale.sig_eq D hf'] at ex
    rw [ex]
    show Ξ + s * ((signalFor w.1.col (plc r α c 0) b Ξ f).2 - Ξ) ≤ Ξ
    nlinarith
  -- no signal of `l'`
  have sig' : ∀ {f}, Fo r α c f → ∀ {γ q}, Leads (plc r α c t) γ q → (plc r α c t q).1 = γ → Own γ (plc r α c t f).1 → plc r α c t q ≠ signalFor w.1.col (plc r α c t) γ Ξ f := fun {f} hf {γ q} hq h ho hs =>
    SevenMixed.sig_off hq.1 (tm.onCol (D.inner t hf).foll) ho (D.inner t hf).foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _) ((congrArg Prod.fst hs).symm.trans h)
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have gr := (callStraight_other D hd (P g hg.1) hg).2 ng
  have two : ∀ f, Fo r α c f → InHalf r α c b' f ∨ (plc r α c t l).1 = b → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f := fun f hf ho => by
    rcases (Sv.foll f (D.inner t hf).foll).2 with h | ⟨-, -, -, γ, q, hq, hoq, hs, -⟩
    · exact h.2
    exfalso
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ho with ho | ho
      · rw [D.column t hf] at hoq
        exact own_not D hf hoq ho.2
      · exact sig' hf hq ho hoq hs
    · exact sig' hf hq home' hoq hs
  have lev : Ξ = rowOf w.1.col H g := by
    rcases two g hg.1 (.inl hg) with h | h
    · rw [← h, gr]
    · have := rowOf_sub (w := w) Ξ H g
      linarith
  have lg := rowOf_le w.1.col H g
  rcases hin with hin | hin
  swap
  · linarith
  have flat : ∀ f, Fo r α c f → (plc r α c t f).2 = rowOf w.1.col H g := fun f hf => by
    rcases two f hf (.inr hin) with h | h
    · rw [h, lev]
    exfalso
    have h1 := rowOf_sub (w := w) Ξ H f
    have h2 := rowOf_le w.1.col Ξ f
    rcases P f hf with k | k | k | k
    · linarith
    · have := (abs_le.1 k.2).1
      unfold gap at this; linarith
    · linarith [k.2]
    · linarith [k.2]
  have := callStraight_flat (g := g) hu hc P hd.1 flat (fun _ => by linarith) Z
  linarith

/-! ## 4. The state after `l'` has left -/

/-- Place and target of `f` are within `1/4` of its row under `H`. -/
def CallStraightNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (t : ℕ) (f : Fin w.1.n) : Prop :=
  |gap w.1.col (plc r α c t) H f| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) H f| ≤ 1 / 4

/-- `l` is not inside, place and target. -/
def CallStraightOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop := 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1

/-- **`d` goes down to its row**: it is not below it, and it does not go up, but near the row of another colour. -/
def CallStraightDown (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  rowOf w.1.col H d ≤ (plc r α c t d).2 ∧ rowOf w.1.col H d ≤ (tgt r α c t d).2 ∧
    ((tgt r α c t d).2 ≤ (plc r α c t d).2 ∨ ∃ a ∈ palette w.1.col, a ≠ w.1.col d ∧ |(plc r α c t d).2 - row H (rk (palette w.1.col) a)| ≤ 1 / 4 ∧ |(tgt r α c t d).2 - row H (rk (palette w.1.col) a)| ≤ 1 / 4)

/-- `d` is at rest on its row, or it is a caller near its row. -/
def CallStraightDone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  At r α c (rowOf w.1.col H d) t d ∨ (CallStraightCaller r α c b b' l l' d ∧ CallStraightNear r α c H t d)

/-- **Place and target of a follower `f`**: at rest on its row; a caller near its row, and then `l` is not inside; `d` on its way down; or at rest on `H`, of the half of `l`. -/
def CallStraightFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) (f : Fin w.1.n) : Prop :=
  At r α c (rowOf w.1.col H f) t f ∨ ((CallStraightCaller r α c b b' l l' f ∧ CallStraightNear r α c H t f) ∧ CallStraightOut r α c b l t) ∨ (f = d ∧ CallStraightDown r α c H d t) ∨
    (InHalf r α c b f ∧ At r α c H t f)

/-- `l` is not inside, and it is low enough or high enough that nobody takes a level below `H` for `H`. -/
def CallStraightSafe (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  CallStraightDone r α c b b' l l' H d t ∨ (plc r α c t l').2 < rowOf w.1.col H l' ∨ (H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c t l).2) ∨
    (2 / 5 < offs b (plc r α c t l).1 ∧ 2 / 5 < offs b (tgt r α c t l).1) ∨
      ∃ g, (InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g) ∧ (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c t l).1) ∧
        (plc r α c t l).2 < rowOf w.1.col H g ∧ (tgt r α c t l).2 < rowOf w.1.col H g

/-- **Place and target of `l`**: inside, in the box of the signal point for `d`; on the way in there, and `d` is still on `H`; or not inside. -/
def CallStraightLead (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop :=
  ((SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (plc r α c t l) ∧ SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c t l)) ∧
      (offs b (plc r α c t l).1 < 0 ∨ (0 ≤ offs b (plc r α c t l).1 ∧ offs b (tgt r α c t l).1 < 0 ∧ At r α c H t d))) ∨
    (CallStraightOut r α c b l t ∧ CallStraightSafe r α c b b' l l' H d t)

/-- **The state after `l'` has left its end straight down**, to a height below its own row: the followers and `l` as above, and `l'` is not inside, below `H`, and it aims below its row; it is on its base column, or below its row. -/
structure CallStraightGone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (d : Fin w.1.n) (t : ℕ) : Prop where
  half : InHalf r α c b d
  foll : ∀ f, Fo r α c f → CallStraightFoll r α c b b' l l' H d t f
  lead : CallStraightLead r α c b b' l l' H d t
  out' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  low : (plc r α c t l').2 < H ∧ (tgt r α c t l').2 < rowOf w.1.col H l'
  base : (offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0) ∨ (plc r α c t l').2 < rowOf w.1.col H l'

/-- What is known of the colours: the followers have two, and each leader has a follower of its colour. -/
structure CallStraightHues (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop where
  hues : Hues r α c
  lead : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l
  lead' : ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l'

theorem CallStraightFoll.place (h : CallStraightFoll r α c b b' l l' H d t f) : CallStraightPlace r α c b b' l l' H d t f := by
  rcases h with h | h | ⟨rfl, h⟩ | h
  exacts [.inl h.1, .inr (.inl ⟨h.1.1, h.1.2.1⟩), .inr (.inr (.inl ⟨rfl, h.1⟩)), .inr (.inr (.inr ⟨h.1, h.2.1⟩))]

theorem CallStraightDone.near (h : CallStraightDone r α c b b' l l' H d t) : |gap w.1.col (plc r α c t) H d| ≤ 1 / 4 := by
  rcases h with h | h
  · unfold gap; rw [h.1, sub_self, abs_zero]; norm_num
  · exact h.2.1

/-- Inside, `l` is in the box. -/
theorem CallStraightLead.inside (h : CallStraightLead r α c b b' l l' H d t) (z : offs b (plc r α c t l).1 < 0) :
    SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (plc r α c t l) ∧ SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c t l) :=
  (h.imp And.left fun k => absurd k.1.1 (not_le.2 z)).resolve_right id

theorem callStraight_high (D : Duo r α c e b b' l l') (hd : InHalf r α c b d) {z : ℝ × ℝ} (h : SevenLastHomeOutAjar.Box b H (Pt r α c b H d) z) : H - 1 / 3 ≤ z.2 :=
  (sig_facts (H := H) D hd).2.2.1.trans h.2.1

theorem CallStraightLead.held (h : CallStraightLead r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hd : InHalf r α c b d) :
    CallStraightHeld r α c H l l' d t ∨ 2 / 5 < offs b (plc r α c t l).1 ∨
      ∃ g, (InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g) ∧ 2 / 5 ≤ offs b (plc r α c t l).1 ∧ (plc r α c t l).2 < rowOf w.1.col H g := by
  rcases h with h | ⟨-, h | h | h | h | ⟨g, h1, h2, h3⟩⟩
  · exact .inl (.inr (.inr (callStraight_high D hd h.1.1)))
  · exact .inl (.inl h.near)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h.1))
  · exact .inr (.inl h.1)
  · exact .inr (.inr ⟨g, h1, h2.1, h3.1⟩)

theorem CallStraightGone.no_home (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') : ¬ ∃ X, HomeX (plc r α c t) X :=
  callStraight_no_home D n8 C.hues C.lead' S.half (fun f hf => (S.foll f hf).place) ((S.lead.held D S.half).imp id (Or.imp id fun ⟨g, h1, _, h3⟩ => ⟨g, h1.1, h1.2, h3⟩))

/-- No service, while no leader is outside. -/
theorem CallStraightGone.no_service (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (tm : Team (plc r α c t) w.1.col e)
    (z : offs b (plc r α c t l).1 ≤ 0) (home' : (plc r α c t l').1 = b') (hp : Leads (plc r α c t) β p) (hI : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) : False := by
  refine callStraight_no_service D n8 C.hues C.lead' S.half (fun f hf => (S.foll f hf).place) tm home' S.low.1 ?_ ?_ hp hI
  · rcases S.lead.held D S.half with h | h | ⟨-, -, h, -⟩
    · exact h
    · linarith
    · linarith
  · rcases z.eq_or_lt with z | z
    · exact .inl (offs_inj D.b0 (z.trans (offs_base D.b0).symm))
    · exact .inr (callStraight_high D S.half (S.lead.inside z).1)

/-- **A good view of a leader is a final phase under `H`**, and no follower is on `H`. -/
theorem CallStraightGone.view (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hp : Leads (plc r α c t) β p)
    (hS : Snd w.1.col (plc r α c t) p) : (Team (plc r α c t) w.1.col e ∧ offs b (plc r α c t l).1 ≤ 0 ∧ (plc r α c t l').1 = b') ∧
      (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) H) ∧ ∀ f, Fo r α c f → (plc r α c t f).2 ≠ H := by
  obtain ⟨z, z'⟩ := in_of_snd D hS
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.out'.1).trans (offs_base D.b0').symm)
  obtain ⟨a, ha, -, Y, hI⟩ := hS
  rcases hI with hI | hI
  · exact (S.no_service D n8 C tm z home' hp hI).elim
  · obtain ⟨rfl, no⟩ := callStraight_final D n8 S.half (fun f hf => (S.foll f hf).place) hp hI
    exact ⟨⟨tm, z, home'⟩, ⟨a, ha, hI⟩, no⟩

/-- **In a final phase under `H` a leader on its base column below `H` is not below the row of its colour**; it is on this row if no follower calls. -/
theorem callStraight_low (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (home' : (plc r α c t l').1 = b') (low : (plc r α c t l').2 < H)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) H) (hp : ∀ f, Fo r α c f → f ≠ p) {a' : Fin w.1.m} (ha' : a' = if l' = p then a else w.1.col l')
    (hc : ∃ f, Fo r α c f ∧ w.1.col f = a') :
    row H (rk (palette w.1.col) a') ≤ (plc r α c t l').2 ∧ ((∀ f, Fo r α c f → gap w.1.col (plc r α c t) H f = 0) → (plc r α c t l').2 = row H (rk (palette w.1.col) a')) := by
  have L := hI.2 b' (D.lead' t).1 (plc r α c t l', a') (Finset.mem_image.2 ⟨l', Finset.mem_univ _, by rw [ha']⟩) (D.lead' t).2
  have get : ∀ q ∈ seenBy w.1.col (plc r α c t) p a, Foll w.1.n q.1.1 → ∃ j, q = (plc r α c t j, w.1.col j) ∧ Fo r α c j := fun q hq hf => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj : Fo r α c j := D.inner 0 (inner_of tm hf)
    exact ⟨j, by rw [ite_eq_right (hp j hj)], hj⟩
  rcases L with ⟨-, -, h⟩ | h | ⟨-, h1, -, q, hq, hf, -, -, h2⟩ | ⟨-, h | ⟨h, -⟩⟩
  · have h : (plc r α c t l').2 = row H (rk (palette w.1.col) a') := h
    exact ⟨h.ge, fun _ => h⟩
  · exact absurd (congrArg Prod.snd h) low.ne
  · refine ⟨h1, fun h => ?_⟩
    obtain ⟨j, rfl, hj⟩ := get q hq hf
    rw [SevenSeenInside.off_lev, SevenSeenOver.lev_gap, h j hj, abs_zero] at h2
    norm_num at h2
  · exfalso
    rcases h with h | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
    · exact absurd (congrArg Prod.snd h) low.ne
    obtain ⟨j, rfl, hj⟩ := get q hq hf
    have e1 : (plc r α c t l').1 - b' = s * ((sigOf w.1.n (palette w.1.col) b' H (plc r α c t j, w.1.col j)).1 - b') := e1
    have e2 : (plc r α c t l').2 - H = s * ((sigOf w.1.n (palette w.1.col) b' H (plc r α c t j, w.1.col j)).2 - H) := e2
    rw [home', sub_self] at e1
    rcases mul_eq_zero.1 e1.symm with h | h
    · rw [h, zero_mul] at e2; linarith
    · exact SevenMixed.sig_off (D.lead' t).1 (tm.onCol hf) ho hf (rk_pos (mem_palette w.1.col j)) (rk_le _ _) (sub_eq_zero.1 h)
  · obtain ⟨f, hf, cf⟩ := hc
    exact absurd cf (h _ (SevenSeenInside.mem_seenBy (hp f hf)) (D.inner t hf).foll)

/-- **While `l'` is below its row, `l` has no good view.** -/
theorem CallStraightGone.blind (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (lo : (plc r α c t l').2 < rowOf w.1.col H l') : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
  obtain ⟨⟨tm, -, home'⟩, ⟨a, -, hI⟩, -⟩ := S.view D n8 C (D.lead t) hS
  have := (callStraight_low D tm home' S.low.1 hI (fun f hf => (foll_ne D hf).1) (by rw [ite_eq_right (lead_ne D).symm]) C.lead').1
  exact absurd lo (not_lt.2 this)

/-! ## 5. The looks -/

/-- A follower on its row is one that is seen there. -/
theorem CallStraightGone.exact (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hg : InHalf r α c b' g) (ng : ¬ CallStraightCaller r α c b b' l l' g) :
    At r α c (rowOf w.1.col H g) t g := by
  rcases S.foll g hg.1 with h | h | h | h
  · exact h
  · exact absurd h.1.1 ng
  · exact absurd (h.1 ▸ hg.2) fun k => own_not D S.half.1 S.half.2 k
  · exact absurd hg.2 fun k => own_not D hg.1 h.1.2 k

/-- **A look of `l'` from below its row**: it stays not inside, and it does not go up. -/
theorem CallStraightGone.look' (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l') :
    0 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
  have D := O.duo
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨S.no_home D n8 C, hS⟩
    exact ⟨(le_min (by norm_num) S.out'.1).trans m1, m2⟩
  obtain ⟨⟨tm, z, home'⟩, ⟨a, ha, hI⟩, no⟩ := S.view D n8 C (D.lead' t) hS
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) H f = 0 := ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 (S.exact D hg ng).1⟩
  have cols : ∀ β p, Leads (plc r α c t) β p → ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col p := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨f, hf, h⟩ := C.lead; exact ⟨f, (D.inner t hf).foll, h⟩
    · obtain ⟨f, hf, h⟩ := C.lead'; exact ⟨f, (D.inner t hf).foll, h⟩
  have base : ∀ {z : ℝ × ℝ}, z.1 = b' → 0 ≤ offs b' z.1 := fun h => by rw [h, offs_base D.b0']
  rcases z.eq_or_lt with z | z
  · have home : (plc r α c t l).1 = b := offs_inj D.b0 (z.trans (offs_base D.b0).symm)
    obtain ⟨h1, h2⟩ := SevenHaltSix.final_look tm D.even (D.lead' t) (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) (D.look hl).2.2 (O.no_wait ht) ha hI hex
    exact ⟨base h1, h2 cols⟩
  -- `l` is inside: all followers are on their rows
  have right : ∀ f, Fo r α c f → gap w.1.col (plc r α c t) H f = 0 := by
    have off : (plc r α c t l).1 ≠ b := fun h => by rw [h, offs_base D.b0] at z; exact lt_irrefl _ z
    have L := hI.2 b (D.lead t).1 (plc r α c t l, w.1.col l) (SevenSeenInside.mem_seenBy (lead_ne D)) (D.lead t).2
    rcases L with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h off
    · exact absurd (congrArg Prod.fst h) off
    · exact absurd h off
    · exact fun f hf => sub_eq_zero.2 (h _ (SevenSeenInside.mem_seenBy (foll_ne D hf).2) (D.inner t hf).foll)
  have pl : (plc r α c t l').2 = row H (rk (palette w.1.col) a) := by
    refine (callStraight_low D tm home' S.low.1 hI (fun f hf => (foll_ne D hf).2) (by rw [ite_eq_left rfl]) ?_).2 right
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    by_cases j1 : j = l
    · rw [j1]; exact C.lead
    by_cases j2 : j = l'
    · rw [j2]; exact C.lead'
    exact ⟨j, SevenLastHomeOutStale.foll_of D j1 j2, rfl⟩
  obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead' t) (D.look hl).2.2 (S.no_home D n8 C) (O.no_wait ht) (fun γ q hq => by
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [SevenLastHomeOld.not_out D.b0 z.le, SevenLastHomeOld.not_out D.b0' (by rw [home', offs_base D.b0'])]) ha hI hex
  have : zt = plc r α c t l' := by
    rcases h with ⟨h | ⟨β, q, hq, -, h⟩, -⟩ | ⟨-, -, ⟨f, hf, h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩⟩
    · exact absurd home' h
    · obtain ⟨f, hf, k⟩ := cols β q hq
      exact absurd k (h f hf)
    · have := right f (D.inner 0 (inner_of tm hf))
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [this] at h <;> norm_num at h
    · exact h
    · exact absurd pl (h _ (rk_pos ha) (rk_le _ _))
  rw [ez, this, mix_self]
  exact ⟨S.out'.1, le_rfl⟩

/-- **A look of `l` from inside**: the new target is in the box. -/
theorem CallStraightGone.look_in (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l)
    (z : offs b (plc r α c t l).1 < 0) : SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c (t + 1) l) := by
  have D := O.duo
  have bx := (S.lead.inside z).1
  obtain ⟨p1, p2, p3, -⟩ := sig_facts (H := H) D S.half
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have G := (S.exact D hg ng).1
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨⟨tm, -, home'⟩, ⟨a, ha, hI⟩, -⟩ := S.view D n8 C (D.lead t) hS
    obtain ⟨zt, s, s0, s1, ez, -, h⟩ := SevenSeenOver.lead_go tm D.even (D.lead t) (D.look hl).2.2 (S.no_home D n8 C) (O.no_wait ht) (fun γ q hq => by
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [SevenLastHomeOld.not_out D.b0 z.le, SevenLastHomeOld.not_out D.b0' (by rw [home', offs_base D.b0'])]) ha hI ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 G⟩
    have ne : (plc r α c t l).1 ≠ b := fun h => by rw [h, offs_base D.b0] at z; exact lt_irrefl _ z
    obtain rfl := (h.resolve_right fun h => ne h.1).2
    rw [ez]
    exact bx.mix D.b0 ⟨by rw [offs_base D.b0]; exact p1.le, p2.le, le_rfl⟩ s0 s1
  · have low : (plc r α c t g).2 + 3 / 4 < (plc r α c t l).2 := by
      rw [G]; linarith [rowOf_le w.1.col H g, callStraight_high D S.half bx]
    obtain ⟨s, s0, s1, o, o2, -⟩ := break_level D.n5 (D.lead t) D.b0 (D.look hl).2.2 (S.no_home D n8 C) (O.no_wait ht) hS (D.inner t hg.1) low (by linarith)
    have up : 0 ≤ s * (1 / 2 - offs b (plc r α c t l).1) := mul_nonneg s0 (by linarith)
    exact ⟨by rw [o]; linarith [bx.1], by rw [o2]; exact bx.2.1, by rw [o2]; exact bx.2.2⟩

/-- `d`, near its row in a final phase, is done. -/
theorem CallStraightGone.done (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) H)
    (no : ∀ f, Fo r α c f → (plc r α c t f).2 ≠ H) : CallStraightDone r α c b b' l l' H d t := by
  have hd := S.half
  rcases S.foll d hd.1 with h | h | ⟨-, h1, h2, h3⟩ | h
  · exact .inl h
  · exact .inr h.1
  swap
  · exact absurd h.2.1 (no d hd.1)
  have n1 := SevenSeenInside.final_near hI (D.inner t hd.1) (foll_ne D hd.1).1
  rw [SevenSeenOver.lev_gap] at n1
  have n2 := abs_le.1 n1
  unfold gap at n2
  have h3 := h3.resolve_right fun ⟨a', ha', ne, k, _⟩ => by
    have k := abs_le.1 k
    refine ne (callStraight_hue (X := H) ha' (mem_palette _ d) ?_)
    unfold rowOf at n2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  by_cases h0 : (plc r α c t d).2 = rowOf w.1.col H d
  · exact .inl ⟨h0, le_antisymm (h3.trans h0.le) h2⟩
  right
  have gt : H < SevenSeenInside.lev w.1.col (plc r α c t) d := by
    have : 0 < gap w.1.col (plc r α c t) H d := sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm h0))
    rw [← SevenSeenOver.lev_gap] at this; linarith
  refine ⟨?_, n1, by unfold gap; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨γ, q, hq, cq, cl, h⟩ := SevenSeenInside.final_off hI (D.inner t hd.1) (foll_ne D hd.1).1 gt.ne'
  have ow := (h.resolve_left fun h => absurd h.1 (not_lt.2 gt.le)).2
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd (own_at D hd) ow
  rw [ite_eq_right (lead_ne D).symm] at cq
  refine ⟨γ, w.1.col q, .inr ⟨rfl, rfl⟩, cq.symm, fun k kl hk ck => ?_⟩
  have := cl k kl (D.inner t hk) ck
  rwa [D.column t hd.1, D.column t hk] at this

/-- **A look of `l` that is not inside**: it stays so, and safe. -/
theorem CallStraightGone.look_out (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hl : r.Looks t l)
    (z : 0 ≤ offs b (plc r α c t l).1) : 0 ≤ offs b (tgt r α c (t + 1) l).1 ∧
      (CallStraightDone r α c b b' l l' H d t ∨ (plc r α c t l').2 < rowOf w.1.col H l' ∨ (H - 1 / 3 ≤ (plc r α c t l).2 ∧ H - 1 / 3 ≤ (tgt r α c (t + 1) l).2) ∨
        (2 / 5 < offs b (plc r α c t l).1 ∧ 2 / 5 < offs b (tgt r α c (t + 1) l).1) ∨
          ∃ g, (InHalf r α c b' g ∧ ¬ CallStraightCaller r α c b b' l l' g) ∧ (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) ∧
            (plc r α c t l).2 < rowOf w.1.col H g ∧ (tgt r α c (t + 1) l).2 < rowOf w.1.col H g) := by
  have D := O.duo
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  have G := (S.exact D hg ng).1
  by_cases hS : Snd w.1.col (plc r α c t) l
  · obtain ⟨⟨tm, z', home'⟩, ⟨a, ha, hI⟩, no⟩ := S.view D n8 C (D.lead t) hS
    have home : (plc r α c t l).1 = b := offs_inj D.b0 ((le_antisymm z' z).trans (offs_base D.b0).symm)
    obtain ⟨h1, -⟩ := SevenHaltSix.final_look tm D.even (D.lead t) (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption) (D.look hl).2.2 (O.no_wait ht) ha hI
      ⟨g, (D.inner t hg.1).foll, sub_eq_zero.2 G⟩
    exact ⟨by rw [h1, offs_base D.b0], .inl (S.done D hI no)⟩
  have hH := S.no_home D n8 C
  obtain ⟨m1, m2⟩ := D.symm.bad_mono hl ⟨hH, hS⟩
  refine ⟨(le_min (by norm_num) z).trans m1, ?_⟩
  have low := rowOf_le w.1.col H g
  rcases S.lead with h | ⟨-, h | h | h⟩
  · exfalso
    have e0 := (D.look hl).1
    rcases h.2 with h | ⟨-, h, -⟩
    · linarith
    · rw [e0] at h; linarith
  · exact .inl h
  · exact .inr (.inl h)
  rcases S.base with ⟨b0, -⟩ | h'
  swap
  · exact .inr (.inl h')
  right; right
  have far : ∀ {q : Fin w.1.n}, InHalf r α c b' q ∧ ¬ CallStraightCaller r α c b b' l l' q → 2 / 5 ≤ offs b (plc r α c t l).1 → (plc r α c t l).2 < rowOf w.1.col H q →
      (2 / 5 ≤ offs b (plc r α c t l).1 ∧ 2 / 5 ≤ offs b (tgt r α c (t + 1) l).1) ∧ (plc r α c t l).2 < rowOf w.1.col H q ∧ (tgt r α c (t + 1) l).2 < rowOf w.1.col H q := fun _ h1 h2 =>
    ⟨⟨h1, (le_min le_rfl h1).trans m1⟩, h2, m2.trans_lt h2⟩
  rcases h with h | h | ⟨q, h1, h2, h3⟩
  rotate_left 2
  · exact .inr (.inr ⟨q, h1, far h1 h2.1 h3.1⟩)
  all_goals
    obtain ⟨v, s, s0, s1, ez, k⟩ := callOpen_break D.n5 (D.lead t) D.b0 (D.look hl).2.2 hH (O.no_wait ht) hS (D.inner t hg.1)
    have e1 : offs b (tgt r α c (t + 1) l).1 = offs b (plc r α c t l).1 + s * (offs b v.1 - offs b (plc r α c t l).1) := by rw [ez]; exact offs_mix D.b0 _ _ _
    have e2 : (tgt r α c (t + 1) l).2 = (plc r α c t l).2 + s * (v.2 - (plc r α c t l).2) := by rw [ez]; rfl
    have h := h.1
    rw [G] at k
    rcases k with ⟨k1, -, k3 | ⟨γ, j, ne, hj, k3⟩⟩ | ⟨k1, k2⟩ | ⟨k1, k2, k3⟩
  · exact .inl ⟨h, by rw [e2, k3]; linarith⟩
  · exfalso
    rcases D.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ne rfl
    · rw [b0] at k3; norm_num at k3
  · exact .inl ⟨h, by rw [e2, k1]; linarith⟩
  · have : 2 / 5 < offs b (plc r α c t l).1 := lt_of_le_of_ne (not_lt.1 fun k => k3 ⟨k, by linarith⟩) (Ne.symm k1)
    exact .inr (.inl ⟨this, by rw [e1, k2]; linarith⟩)
  · linarith
  · linarith
  · rcases k2 with k2 | k2
    · exact .inr (.inr ⟨g, ⟨hg, ng⟩, far ⟨hg, ng⟩ h.le (by linarith)⟩)
    · linarith
  · exact .inr (.inl ⟨h, by rw [e1, k2]; linarith⟩)

/-- **A call that a follower reads from `l` inside**: it is for `d`, to its own row. -/
theorem CallStraightGone.call (S : CallStraightGone r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (z : offs b (plc r α c t l).1 < 0) (hj : InHalf r α c b j)
    {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card) (hs : plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c t j).1 k)
    (good : ∀ g, Foll w.1.n (plc r α c t g).1 → Own b (plc r α c t g).1 → g ≠ j → (plc r α c t g).2 = Ξ ∨ (plc r α c t g).2 = rowOf w.1.col Ξ g) :
    Ξ = H ∧ j = d ∧ k = rk (palette w.1.col) (w.1.col d) := by
  have hd := S.half
  have bx := (S.lead.inside z).1
  obtain ⟨i, hi, ij, id'⟩ := third_in D n8 j d
  have gi := good i (D.inner t hi.1).foll (own_at D hi) ij
  have at' : (plc r α c t i).2 = rowOf w.1.col H i ∨ (plc r α c t i).2 = H := by
    rcases S.foll i hi.1 with h | h | h | h
    exacts [.inl h.1, absurd h.2.1 (not_le.2 z), absurd h.1 id', .inr h.2.1]
  have col : ∀ {j}, Fo r α c j → OnCol w.1.n (plc r α c 0 j).1 := fun {j} hj => ⟨e j, (e j).2, Settle.inner_at D.n5 (D.cells 0) hj⟩
  rw [D.column t hj.1] at hs
  obtain ⟨s1, s2, s3, s4⟩ := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (col hj.1) hj.2 (Inner.foll hj.1) k1 k2
  rw [← hs] at s1 s2 s3 s4
  obtain ⟨-, d2, d3, d4⟩ := sig_facts (H := H) D hd
  have c2 := callStraight_high D hd bx
  have c3 := bx.2.2
  have hr := rowOf_le w.1.col H i
  have hr' := rowOf_sub (w := w) Ξ H i
  obtain rfl : Ξ = H := by
    rcases at' with h' | h' <;> rw [h'] at gi <;> rcases gi with h | h <;> linarith
  have e1 := bx.point D.b0 d4 s4 s1
  obtain ⟨-, a2, a3⟩ := signals_decode (K := palette w.1.col) (Q := ∅) (Q' := ∅) (T := ((plc r α c 0 j).1, 0)) (T' := ((plc r α c 0 d).1, 0)) (D.lead 0).1
    (col hj.1) (col hd.1) ⟨hs, k1, k2, hj.2, Inner.foll hj.1, by simp⟩ ⟨e1, rk_pos (mem_palette w.1.col d), rk_le _ _, hd.2, Inner.foll hd.1, by simp⟩
  exact ⟨rfl, SevenLastHomeOutSkewed.same_col (t := 0) D hj.1 hd.1 a2, a3⟩

/-- **A look of a follower `i`.**  It stays; or it is `d` and `l` calls it to its row; or it is near its row, and it goes towards it, or as a caller beside it; or it is `d` near the row of another colour. -/
theorem CallStraightGone.look_foll (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hi : Fo r α c i)
    (hl : r.Looks t i) : tgt r α c (t + 1) i = plc r α c t i ∨
      (i = d ∧ offs b (plc r α c t l).1 < 0 ∧ rowOf w.1.col H d ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∨
      (CallStraightOut r α c b l t ∧ |gap w.1.col (plc r α c t) H i| ≤ 1 / 4 ∧
        ((∃ s, 0 ≤ s ∧ s ≤ 1 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + s * (rowOf w.1.col H i - (plc r α c t i).2)) ∨
          (CallStraightCaller r α c b b' l l' i ∧ |(tgt r α c (t + 1) i).2 - rowOf w.1.col H i| ≤ 1 / 4))) ∨
      (i = d ∧ CallStraightOut r α c b l t ∧ ¬ |gap w.1.col (plc r α c t) H d| ≤ 1 / 4 ∧ ∃ a ∈ palette w.1.col, a ≠ w.1.col d ∧ |(plc r α c t i).2 - row H (rk (palette w.1.col) a)| ≤ 1 / 4 ∧
        |(tgt r α c (t + 1) i).2 - row H (rk (palette w.1.col) a)| ≤ 1 / 4) := by
  have D := O.duo
  have hi' := D.inner t hi
  have hT := (D.look hl).2.2
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  rcases lt_or_ge 0 (offs b' (plc r α c t l').1) with z' | z'
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead' t) z')
  have tm := SevenLastMono.team_in D z z'
  have home' : (plc r α c t l').1 = b' := offs_inj D.b0' ((le_antisymm z' S.out'.1).trans (offs_base D.b0').symm)
  rcases SevenSeenService.foll_look tm (O.no_wait ht) (S.no_home D n8 C) hi'.foll hT with h | home | ⟨β, p, hp, own, Ξ, k, k1, k2, hs, good, -, z1, z2⟩
  · exact .inl h
  swap
  · -- a signal
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 : offs β (plc r α c t p).1 < 0 := lt_of_le_of_ne z fun h => by
        have h := offs_inj D.b0 (h.trans (offs_base D.b0).symm)
        rw [hs] at h
        exact SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2 h
      have hj : InHalf r α c β i := ⟨hi, by rw [← D.column t hi]; exact own⟩
      obtain ⟨rfl, rfl, rfl⟩ := S.call D n8 h0 hj k1 k2 hs good
      exact .inr (.inl ⟨rfl, h0, z1, z2⟩)
    · rw [hs] at home'
      exact absurd home' (SevenMixed.sig_off hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2)
  -- both leaders are on their base columns
  rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a, X, V, γ, s, c0, c1, hz, hs, ne⟩
  · exact .inl h
  have clo : ∀ {f : Fin w.1.n} {β : ℝ} {p : Fin w.1.n}, Fo r α c f → Leads (plc r α c t) β p → w.1.col p = w.1.col f →
      (∀ k, k ≠ i → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β| ≤ |(plc r α c t k).1 - β|) → CallStraightClose r α c b b' i (w.1.col l) (w.1.col l') f := by
    intro f β p hf hp cp cl
    refine ⟨β, w.1.col p, (D.third hp).imp (fun h => ⟨h.1, by rw [h.2]⟩) (fun h => ⟨h.1, by rw [h.2]⟩), cp.symm, fun k ki hk ck => ?_⟩
    have := cl k ki (D.inner t hk).foll ck
    rwa [D.column t hf, D.column t hk] at this
  obtain ⟨rfl, no⟩ := callStraight_level D n8 S.half (fun f hf => (S.foll f hf).place) (fun f hf fi => by
      obtain ⟨h1, h2⟩ := V.others f fi (D.inner t hf).foll
      refine ⟨h1, fun h => ?_⟩
      obtain ⟨β, p, hp, cp, -, cl, -⟩ := h2 h
      exact clo hf hp cp cl) i (fun g hg gi => ⟨gi, fun ⟨β, a', h, ca, cl⟩ => ⟨β, a', h, ca, fun k _ hk ck => cl k (foll_ne D hk).1 hk ck⟩⟩)
  have own := V.own.1
  have own' := abs_le.1 own
  have noi : (plc r α c t i).2 ≠ X := fun h => by
    have hr : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
    rw [h] at own'; unfold row at own'; linarith
  have out : CallStraightOut r α c b l t := by
    rcases S.lead with ⟨-, h | ⟨-, -, h⟩⟩ | h
    · rw [home b l (D.lead t), offs_base D.b0] at h; exact absurd h (lt_irrefl _)
    · by_cases di : d = i
      · exact absurd (di ▸ h.1) noi
      · exact absurd h.1 (no d S.half.1 di)
    · exact h.1
  have near : ∀ {R : ℝ}, |(plc r α c t i).2 - R| ≤ 1 / 4 → R = row X (rk (palette w.1.col) a) → |(tgt r α c (t + 1) i).2 - R| ≤ 1 / 4 := fun {R} h1 h2 => by
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 hs
    rw [hz, ← h2]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  by_cases ca : a = w.1.col i
  · have rw' : rowOf w.1.col X i = row X (rk (palette w.1.col) a) := by rw [ca]; rfl
    have g1 : |(plc r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := by rw [rw']; exact own
    refine .inr (.inr (.inl ⟨out, g1, ?_⟩))
    by_cases s0 : s = 0
    · exact .inl ⟨γ, c0, c1, by rw [hz, s0, add_zero, rw']⟩
    · right
      obtain ⟨β, p, hp, cp, cl⟩ := ne s0
      refine ⟨⟨β, w.1.col p, (D.third hp).imp (fun h => ⟨h.1, by rw [h.2]⟩) (fun h => ⟨h.1, by rw [h.2]⟩), by rw [cp, ca], fun k _ hk ck => ?_⟩, near g1 rw'⟩
      by_cases ki : k = i
      · rw [ki]
      have := cl k ki (D.inner t hk).foll (ck.trans ca.symm)
      rwa [D.column t hi, D.column t hk] at this
  · have far : ¬ |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun h => by
      have h := abs_le.1 h
      unfold gap rowOf at h
      exact ca (callStraight_hue (X := X) V.mem (mem_palette _ i) (abs_lt.2 ⟨by linarith, by linarith⟩))
    have di : i = d := by
      rcases S.foll i hi with h | h | h | h
      · exact absurd (by unfold gap; rw [h.1, sub_self, abs_zero]; norm_num) far
      · exact absurd h.1.2.1 far
      · exact h.1
      · exact absurd h.2.1 noi
    exact .inr (.inr (.inr ⟨di, out, di ▸ far, a, V.mem, di ▸ ca, own, near own rfl⟩))

/-! ## 6. One event -/

/-- A follower that does not look. -/
theorem CallStraightFoll.move (h : CallStraightFoll r α c b b' l l' H d t f) (out : CallStraightOut r α c b l t → CallStraightOut r α c b l (t + 1)) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (e1 : plc r α c (t + 1) f = partWay (plc r α c t f) (tgt r α c t f) β) (e2 : tgt r α c (t + 1) f = tgt r α c t f) :
    CallStraightFoll r α c b b' l l' H d (t + 1) f := by
  have e3 : (plc r α c (t + 1) f).2 = (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) := by rw [e1]; rfl
  have rest : ∀ {y}, At r α c y t f → At r α c y (t + 1) f := fun h => ⟨by rw [e3, h.1, h.2]; ring, by rw [e2]; exact h.2⟩
  rcases h with h | ⟨⟨h1, h2, h3⟩, h4⟩ | ⟨rfl, h1, h2, h3⟩ | h
  · exact .inl (rest h)
  · exact .inr (.inl ⟨⟨h1, callLeft_gap h2 h3 b0 b1 e1, by unfold gap; rw [e2]; exact h3⟩, out h4⟩)
  · refine .inr (.inr (.inl ⟨rfl, ?_, by rw [e2]; exact h2, ?_⟩))
    · rw [e3]; exact callOpen_ge h1 h2 b0 b1
    · rw [e2, e3]
      rcases h3 with h3 | ⟨a, ha, ne, k1, k2⟩
      · exact .inl (by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h3)])
      · refine .inr ⟨a, ha, ne, ?_, k2⟩
        have k1 := abs_le.1 k1
        have k2 := abs_le.1 k2
        exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · exact .inr (.inr (.inr ⟨h.1, rest h.2⟩))

/-- One event keeps `d` done, and at rest on `H` while `l` goes in. -/
theorem CallStraightGone.next_foll (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (out : CallStraightOut r α c b l t → CallStraightOut r α c b l (t + 1)) (hf : Fo r α c f) : CallStraightFoll r α c b b' l l' H d (t + 1) f ∧
      (f = d → (CallStraightDone r α c b b' l l' H d t → CallStraightDone r α c b b' l l' H d (t + 1)) ∧
        (0 ≤ offs b (plc r α c t l).1 → offs b (tgt r α c t l).1 < 0 → At r α c H t d → At r α c H (t + 1) d)) := by
  have D := O.duo
  rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · refine ⟨(S.foll f hf).move out b0 b1 e1 e2, fun fd => ?_⟩
    subst fd
    have rest : ∀ {y}, At r α c y t f → At r α c y (t + 1) f := fun h =>
      ⟨by rw [e1]; show (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2) = _; rw [h.1, h.2]; ring, by rw [e2]; exact h.2⟩
    exact ⟨fun h => h.imp rest fun h => ⟨h.1, callLeft_gap h.2.1 h.2.2 b0 b1 e1, by unfold gap; rw [e2]; exact h.2.2⟩, fun _ _ => rest⟩
  -- `f` looks
  rcases S.look_foll O ht n8 C hf hl with h | ⟨rfl, h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨rfl, h0, h1, a, ha, ne, h2, h3⟩
  · -- it stays
    have rest : ∀ {y}, At r α c y t f → At r α c y (t + 1) f := fun k => ⟨by rw [e1]; exact k.1, by rw [h]; exact k.1⟩
    have near : CallStraightNear r α c H t f → CallStraightNear r α c H (t + 1) f := fun k => ⟨by rw [e1]; exact k.1, by unfold gap; rw [h]; exact k.1⟩
    refine ⟨?_, fun fd => ?_⟩
    · rcases S.foll f hf with k | k | ⟨rfl, k⟩ | k
      · exact .inl (rest k)
      · exact .inr (.inl ⟨⟨k.1.1, near k.1.2⟩, out k.2⟩)
      · exact .inr (.inr (.inl ⟨rfl, by rw [e1]; exact k.1, by rw [h]; exact k.1, .inl (by rw [h, e1])⟩))
      · exact .inr (.inr (.inr ⟨k.1, rest k.2⟩))
    · subst fd
      exact ⟨fun k => k.imp rest fun k => ⟨k.1, near k.2⟩, fun _ _ => rest⟩
  · -- `l` calls it
    have pl : rowOf w.1.col H f ≤ (plc r α c t f).2 := h1.trans h2
    refine ⟨.inr (.inr (.inl ⟨rfl, by rw [e1]; exact pl, h1, .inl (by rw [e1]; exact h2)⟩)), fun _ => ⟨fun k => ?_, fun k => absurd k (not_le.2 h0)⟩⟩
    rcases k with k | k
    · exact .inl ⟨by rw [e1]; exact k.1, le_antisymm (h2.trans k.1.le) h1⟩
    · refine .inr ⟨k.1, by rw [e1]; exact k.2.1, ?_⟩
      have k := abs_le.1 k.2.1
      unfold gap at k ⊢
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- near its row
    have h1' := abs_le.1 h1
    unfold gap at h1'
    have nr : CallStraightNear r α c H (t + 1) f := by
      refine ⟨by rw [e1]; exact h1, ?_⟩
      unfold gap
      rcases h2 with ⟨s, s0, s1, h2⟩ | h2
      · rw [h2]; exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
      · exact h2.2
    have ex : At r α c (rowOf w.1.col H f) t f → At r α c (rowOf w.1.col H f) (t + 1) f ∨ CallStraightCaller r α c b b' l l' f := fun k => by
      rcases h2 with ⟨s, s0, s1, h2⟩ | h2
      · exact .inl ⟨by rw [e1]; exact k.1, by rw [h2, k.1]; ring⟩
      · exact .inr h2.1
    refine ⟨?_, fun fd => ?_⟩
    · rcases S.foll f hf with k | k | ⟨rfl, k⟩ | k
      · exact (ex k).imp id fun k => .inl ⟨⟨k, nr⟩, out h0⟩
      · exact .inr (.inl ⟨⟨k.1.1, nr⟩, out h0⟩)
      · rcases h2 with ⟨s, s0, s1, h2⟩ | h2
        · have k1 := k.1
          refine .inr (.inr (.inl ⟨rfl, by rw [e1]; exact k1, ?_, .inl ?_⟩))
          · rw [h2]; nlinarith
          · rw [h2, e1]; nlinarith
        · exact .inr (.inl ⟨⟨h2.1, nr⟩, out h0⟩)
      · exfalso
        have := rowOf_le w.1.col H f
        rw [k.2.1] at h1'; linarith
    · subst fd
      refine ⟨fun k => ?_, fun _ k => absurd h0.2 (not_le.2 k)⟩
      rcases k with k | k
      · exact (ex k).imp id fun k => ⟨k, nr⟩
      · exact .inr ⟨k.1, nr⟩
  · -- `d` near the row of another colour
    refine ⟨?_, fun _ => ⟨fun k => absurd k.near h1, fun _ k => absurd h0.2 (not_le.2 k)⟩⟩
    have pl : rowOf w.1.col H f ≤ (plc r α c t f).2 := by
      rcases S.foll f hf with k | k | k | k
      · exact k.1.ge
      · exact absurd k.1.2.1 h1
      · exact k.2.1
      · rw [k.2.1]; linarith [rowOf_le w.1.col H f]
    refine .inr (.inr (.inl ⟨rfl, by rw [e1]; exact pl, ?_, .inr ⟨a, ha, ne, by rw [e1]; exact h2, h3⟩⟩))
    by_contra lt
    have lt := not_le.1 lt
    have k2 := abs_le.1 h2
    have k3 := abs_le.1 h3
    unfold rowOf at pl lt
    exact ne (callStraight_hue (X := H) ha (mem_palette _ f) (abs_lt.2 ⟨by linarith, by linarith⟩))

/-- `l` stays not inside. -/
theorem CallStraightGone.next_out (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l')
    (h : CallStraightOut r α c b l t) : CallStraightOut r α c b l (t + 1) := by
  have D := O.duo
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · exact ⟨by rw [e1]; exact mix_out D.b0 h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩
  · exact ⟨by rw [e1]; exact h.1, (S.look_out O ht n8 C hl h.1).1⟩

/-- `l` when it does not look. -/
theorem CallStraightLead.move (h : CallStraightLead r α c b b' l l' H d t) (D : Duo r α c e b b' l l') (hd : InHalf r α c b d) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (e1 : plc r α c (t + 1) l = partWay (plc r α c t l) (tgt r α c t l) β) (e2 : tgt r α c (t + 1) l = tgt r α c t l)
    (done : CallStraightDone r α c b b' l l' H d t → CallStraightDone r α c b b' l l' H d (t + 1))
    (rest : 0 ≤ offs b (plc r α c t l).1 → offs b (tgt r α c t l).1 < 0 → At r α c H t d → At r α c H (t + 1) d)
    (low : (plc r α c t l').2 < rowOf w.1.col H l' → (plc r α c (t + 1) l').2 < rowOf w.1.col H l') : CallStraightLead r α c b b' l l' H d (t + 1) := by
  have o : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + β * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
  have o2 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + β * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
  · have bx := h1.mix D.b0 h2 b0 b1
    rw [← e1] at bx
    have bx' := h2
    rw [← e2] at bx'
    rcases lt_or_ge (offs b (plc r α c (t + 1) l).1) 0 with z | z
    · exact .inl ⟨⟨bx, bx'⟩, .inl z⟩
    rcases h3 with h3 | ⟨h3, h4, h5⟩
    · refine .inr ⟨⟨z, ?_⟩, .inr (.inr (.inl ⟨callStraight_high D hd bx, callStraight_high D hd bx'⟩))⟩
      rw [e2]; rw [o] at z
      by_contra k
      have k := not_le.1 k
      rcases b1.eq_or_lt with rfl | b1
      · linarith
      · nlinarith [mul_pos (sub_pos.2 b1) (neg_pos.2 h3), mul_nonneg b0 (neg_pos.2 k).le]
    · exact .inl ⟨⟨bx, bx'⟩, .inr ⟨z, by rw [e2]; exact h4, rest h3 h4 h5⟩⟩
  · refine .inr ⟨⟨by rw [e1]; exact mix_out D.b0 h1.1 h1.2 b0 b1, by rw [e2]; exact h1.2⟩, ?_⟩
    have up : ∀ {y : ℝ}, y < 0 → ∀ {p q : ℝ}, p < y → q < y → p + β * (q - p) < y := fun {y} _ {p q} h h' => by
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]
    have gt : ∀ {y p q : ℝ}, y < p → y < q → y < p + β * (q - p) := fun {y p q} h h' => by
      rcases b0.eq_or_lt with rfl | b0
      · linarith
      · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]
    rcases h2 with h | h | h | h | ⟨g, h3, h4, h5⟩
    · exact .inl (done h)
    · exact .inr (.inl (low h))
    · exact .inr (.inr (.inl ⟨by rw [o2]; exact callOpen_ge h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩))
    · exact .inr (.inr (.inr (.inl ⟨by rw [o]; exact gt h.1 h.2, by rw [e2]; exact h.2⟩)))
    · refine .inr (.inr (.inr (.inr ⟨g, h3, ⟨by rw [o]; exact callOpen_ge h4.1 h4.2 b0 b1, by rw [e2]; exact h4.2⟩, ?_, by rw [e2]; exact h5.2⟩)))
      have := gt (neg_lt_neg h5.1) (neg_lt_neg h5.2)
      rw [o2]; linarith

/-- **One event keeps the state.** -/
theorem CallStraightGone.next (S : CallStraightGone r α c b b' l l' H d t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') :
    CallStraightGone r α c b b' l l' H d (t + 1) ∧ ((plc r α c t l').2 < rowOf w.1.col H l' → (plc r α c (t + 1) l').2 < rowOf w.1.col H l') := by
  have D := O.duo
  have hr := rowOf_le w.1.col H l'
  have out := S.next_out O ht n8 C
  have F := fun f hf => S.next_foll (f := f) O ht n8 C out hf
  obtain ⟨done, rest⟩ := (F d S.half.1).2 rfl
  have mixlt : ∀ {y p q β : ℝ}, 0 ≤ β → β ≤ 1 → p < y → q < y → p + β * (q - p) < y := fun {y p q β} b0 b1 h h' => by
    rcases b0.eq_or_lt with rfl | b0
    · linarith
    · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]
  -- `l'`
  have L' : (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) ∧ ((plc r α c (t + 1) l').2 < H ∧ (tgt r α c (t + 1) l').2 < rowOf w.1.col H l') ∧
      ((offs b' (plc r α c (t + 1) l').1 = 0 ∧ offs b' (tgt r α c (t + 1) l').1 = 0) ∨ (plc r α c (t + 1) l').2 < rowOf w.1.col H l') ∧
        ((plc r α c t l').2 < rowOf w.1.col H l' → (plc r α c (t + 1) l').2 < rowOf w.1.col H l') := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
    · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
      have o2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
      have low : (plc r α c t l').2 < rowOf w.1.col H l' → (plc r α c (t + 1) l').2 < rowOf w.1.col H l' := fun h => by rw [o2]; exact mixlt b0 b1 h S.low.2
      refine ⟨⟨by rw [e1]; exact mix_out D.b0' S.out'.1 S.out'.2 b0 b1, by rw [e2]; exact S.out'.2⟩, ⟨?_, by rw [e2]; exact S.low.2⟩, ?_, low⟩
      · rw [o2]; exact mixlt b0 b1 S.low.1 (S.low.2.trans (by linarith))
      · exact S.base.imp (fun h => ⟨by rw [o, h.1, h.2]; ring, by rw [e2]; exact h.2⟩) low
    · have lo : (plc r α c t l').2 < rowOf w.1.col H l' := by rw [← e0]; exact S.low.2
      obtain ⟨h1, h2⟩ := S.look' O ht n8 C hl
      rw [e1]
      exact ⟨⟨S.out'.1, h1⟩, ⟨S.low.1, h2.trans_lt lo⟩, .inr lo, id⟩
  refine ⟨⟨S.half, fun f hf => (F f hf).1, ?_, L'.1, L'.2.1, L'.2.2.1⟩, L'.2.2.2⟩
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
  · exact S.lead.move D S.half b0 b1 e1 e2 done rest L'.2.2.2
  rcases lt_or_ge (offs b (plc r α c t l).1) 0 with z | z
  · exact .inl ⟨by rw [e1]; exact ⟨(S.lead.inside z).1, S.look_in O ht n8 C hl z⟩, .inl (by rw [e1]; exact z)⟩
  · obtain ⟨h1, h2⟩ := S.look_out O ht n8 C hl z
    refine .inr ⟨⟨by rw [e1]; exact z, h1⟩, ?_⟩
    rcases h2 with h | h | h
    · exact .inl (done h)
    · exact .inr (.inl (L'.2.2.2 h))
    · unfold CallStraightSafe; rw [e1]; exact .inr (.inr h)

/-! ## 7. The state when `l'` leaves -/

/-- **A state in order under `H` with `l'` at its end**, and the followers of its half are `1` under `H`: the followers are as in `CallStraightGone`, and so is `l`, for some `d`. -/
theorem callStraight_enter (S : Old r α c b' e l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (under : ∀ f, InHalf r α c b' f → (plc r α c t f).2 ≤ H - 1) :
    ∃ d, InHalf r α c b d ∧ (∀ f, Fo r α c f → CallStraightFoll r α c b b' l l' H d t f) ∧ CallStraightLead r α c b b' l l' H d t := by
  have upd : ∀ {j}, j ≠ l' → Function.update (tgt r α c t) l' (b', H) j = tgt r α c t j := fun h => Function.update_of_ne h _ _
  have tm := S.team
  have pos : ∀ {d : Fin w.1.n} {s : ℝ}, InHalf r α c b d → offs b (onWay b H (Pt r α c b H d) s).1 = s * offs b (Pt r α c b H d).1 := fun {d s} hd => by
    show offs b (b + s * ((Pt r α c b H d).1 - b)) = _
    rw [offs_mix D.b0, offs_base D.b0]; ring
  -- `l` on the ray for `d`
  have ray : ∀ {d : Fin w.1.n} {s s' : ℝ}, InHalf r α c b d → 0 ≤ s → s ≤ 1 → 0 ≤ s' → s' ≤ 1 → plc r α c t l = onWay b H (Pt r α c b H d) s → tgt r α c t l = onWay b H (Pt r α c b H d) s' →
      (s = 0 → 0 < s' → At r α c H t d) → CallStraightLead r α c b b' l l' H d t := fun {d s s'} hd s0 s1 s0' s1' e1 e2 h => by
    obtain ⟨p1, p2, -, -⟩ := sig_facts (H := H) D hd
    change offs b (Pt r α c b H d).1 < 0 at p1
    have b1 : SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (plc r α c t l) := by rw [e1]; exact SevenLastHomeOutAjar.Box.ray D.b0 p1.le p2.le s0 s1
    have b2 : SevenLastHomeOutAjar.Box b H (Pt r α c b H d) (tgt r α c t l) := by rw [e2]; exact SevenLastHomeOutAjar.Box.ray D.b0 p1.le p2.le s0' s1'
    have o1 : offs b (plc r α c t l).1 = s * offs b (Pt r α c b H d).1 := by rw [e1]; exact pos hd
    have o2 : offs b (tgt r α c t l).1 = s' * offs b (Pt r α c b H d).1 := by rw [e2]; exact pos hd
    rcases s0.eq_or_lt with rfl | s0
    · rw [zero_mul] at o1
      rcases s0'.eq_or_lt with rfl | s0'
      · rw [zero_mul] at o2
        exact .inr ⟨⟨o1.ge, o2.ge⟩, .inr (.inr (.inl ⟨callStraight_high D hd b1, callStraight_high D hd b2⟩))⟩
      · exact .inl ⟨⟨b1, b2⟩, .inr ⟨o1.ge, by rw [o2]; exact mul_neg_of_pos_of_neg s0' p1, h rfl s0'⟩⟩
    · exact .inl ⟨⟨b1, b2⟩, .inl (by rw [o1]; exact mul_neg_of_pos_of_neg s0 p1)⟩
  rcases S.order with ⟨Sv, -⟩ | F
  · obtain ⟨d, fd, od, s, s', s0, s1, s0', s1', e1, e2, up, -⟩ := Sv.lead b l (D.lead t)
    have hd' : Fo r α c d := D.inner 0 (inner_of tm fd)
    have hd : InHalf r α c b d := ⟨hd', by rw [← D.column t hd']; exact od⟩
    have e1' := e1
    rw [upd (lead_ne D)] at e2
    rw [SevenLastHomeOutStale.sig_eq D hd'] at e1 e2
    -- a follower that is called is `d`
    have only : ∀ {f}, Fo r α c f → Own b (plc r α c t f).1 → plc r α c t l = signalFor w.1.col (plc r α c t) b H f → f = d ∧ 1 = s := fun {f} hf ho hs => by
      have : onWay b H (signalFor w.1.col (plc r α c t) b H f) 1 = onWay b H (signalFor w.1.col (plc r α c t) b H d) s := by
        rw [← e1', hs]; unfold onWay; ext <;> simp
      exact (ray_one tm (D.lead t).1 (D.inner t hf).foll ho fd od one_pos le_rfl s0 s1 this).symm
    have rest : ∀ {f}, Fo r α c f → tgt r α c t f = plc r α c t f → ((plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f) → At r α c H t f ∨ At r α c (rowOf w.1.col H f) t f :=
      fun hf h1 h2 => h2.imp (fun h => ⟨h, by rw [h1]; exact h⟩) fun h => ⟨h, by rw [h1]; exact h⟩
    refine ⟨d, hd, fun f hf => ?_, ray hd s0 s1 s0' s1' e1 e2 fun h0 h1 => ?_⟩
    · rcases callLeft_called S D Sv hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases rest hf h1 h2 with h | h
        swap
        · exact .inl h
        rcases half_or D hf with k | k
        · exact .inr (.inr (.inr ⟨k, h⟩))
        · have := under f k
          rw [h.1] at this; linarith
      · obtain ⟨rfl, -⟩ := only hf h1 h2
        have h := (Sv.foll f fd).2
        rw [upd (foll_ne D hf).2] at h
        rcases h with ⟨h, k⟩ | ⟨k1, k2, -⟩
        · rcases rest hf h k with k | k
          · exact .inr (.inr (.inr ⟨hd, k⟩))
          · exact .inl k
        · exact .inr (.inr (.inl ⟨rfl, k1.trans k2, k1, .inl k2⟩))
    · rcases callLeft_called S D Sv hd' with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact (rest hd' h2 h3).resolve_right fun k => up (by rw [h0]; exact h1) k.1
      · have := (only hd' h2 h3).2
        rw [h0] at this; exact absurd this one_ne_zero
  · -- a final phase
    have call : ∀ {f γ q}, Fo r α c f → Leads (plc r α c t) γ q → Caller w.1.col (plc r α c t) γ q f → CallStraightCaller r α c b b' l l' f := fun {f γ q} hf hq h => by
      refine ⟨γ, w.1.col q, (D.third hq).imp (fun h => ⟨h.1, by rw [h.2]⟩) (fun h => ⟨h.1, by rw [h.2]⟩), h.2.1, fun k _ hk ck => ?_⟩
      have := h.2.2 k (D.inner t hk).foll (ck.trans h.2.1)
      rwa [D.column t hf, D.column t hk] at this
    have st : ∀ f, Fo r α c f → At r α c (rowOf w.1.col H f) t f ∨ (CallStraightCaller r α c b b' l l' f ∧ CallStraightNear r α c H t f) := fun f hf => by
      have ff := (D.inner t hf).foll
      have eq : gap w.1.col (Function.update (tgt r α c t) l' (b', H)) H f = gap w.1.col (tgt r α c t) H f := by unfold gap; rw [upd (foll_ne D hf).2]
      have nr : CallStraightNear r α c H t f := by
        have := (F.foll f ff).2
        rw [eq] at this; exact this
      by_cases h1 : gap w.1.col (plc r α c t) H f = 0
      · by_cases h2 : gap w.1.col (tgt r α c t) H f = 0
        · exact .inl ⟨sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
        · obtain ⟨γ, q, hq, hc, -⟩ := F.out f ff (by rw [eq]; exact h2)
          exact .inr ⟨call hf hq hc, nr⟩
      · obtain ⟨γ, q, hq, hc, -⟩ := F.back f ff h1
        exact .inr ⟨call hf hq hc, nr⟩
    have base : (plc r α c t l).1 = b → (tgt r α c t l).1 = b →
        ∃ d, InHalf r α c b d ∧ (∀ f, Fo r α c f → CallStraightFoll r α c b b' l l' H d t f) ∧ CallStraightLead r α c b b' l l' H d t := fun h1 h2 => by
      obtain ⟨d, hd, -⟩ := third_in D n8 l l
      have out : CallStraightOut r α c b l t := ⟨by rw [h1, offs_base D.b0], by rw [h2, offs_base D.b0]⟩
      exact ⟨d, hd, fun f hf => (st f hf).imp id fun h => .inl ⟨h, out⟩, .inr ⟨out, .inl (st d hd.1)⟩⟩
    have L := F.lead b l (D.lead t)
    unfold LeadDone LeadWaits LeadMoves LeadHome at L
    simp only [upd (lead_ne D)] at L
    rcases L with ⟨-, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩ | ⟨h, ⟨d, fd, od, s, s', s0', ss, s1, e1, e2⟩ | ⟨-, h1, h2, -⟩⟩
    · exact base (by rw [h1]) (by rw [h2, h1])
    · exact base (by rw [h1]) (by rw [h2, h1])
    · exact base h1 h2
    · have hd' : Fo r α c d := D.inner 0 (inner_of tm fd)
      have hd : InHalf r α c b d := ⟨hd', by rw [← D.column t hd']; exact od⟩
      rw [SevenLastHomeOutStale.sig_eq D hd'] at e1 e2
      refine ⟨d, hd, fun f hf => .inl ?_, ray hd (s0'.trans ss) s1 s0' (ss.trans s1) e1 e2 fun h0 h1 => by linarith⟩
      obtain ⟨k1, k2⟩ := h f (D.inner t hf).foll
      rw [upd (foll_ne D hf).2] at k2
      exact ⟨k1, by rw [k2]; exact k1⟩
    · exact base h1 h2

/-- **When `l'` has left straight down, the state is `CallStraightGone`.** -/
theorem callStraight_leaves (S : Old r α c b' e l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (under : ∀ f, InHalf r α c b' f → (plc r α c t f).2 ≤ H - 1)
    (z : (tgt r α c t l').1 = b') (lo : (tgt r α c t l').2 < rowOf w.1.col H l') (nl : ∀ i, ¬ r.Looks t i) (h2 : tgt r α c (t + 1) l' = tgt r α c t l')
    {a : ℝ} (a0 : 0 < a) (h3 : plc r α c (t + 1) l' = partWay (b', H) (tgt r α c t l') a) : ∃ d, CallStraightGone r α c b b' l l' H d (t + 1) := by
  obtain ⟨d, hd, F, L⟩ := callStraight_enter S D n8 under
  have go : ∀ i, ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i := fun i =>
    (D.one t i).resolve_right fun h => nl i h.1
  obtain ⟨β, b0, b1, e1, e2⟩ := go l
  obtain ⟨β', b0', b1', e1', e2'⟩ := go d
  have out : CallStraightOut r α c b l t → CallStraightOut r α c b l (t + 1) := fun h => ⟨by rw [e1]; exact mix_out D.b0 h.1 h.2 b0 b1, by rw [e2]; exact h.2⟩
  have rest : ∀ {y}, At r α c y t d → At r α c y (t + 1) d := fun h =>
    ⟨by rw [e1']; show (plc r α c t d).2 + β' * ((tgt r α c t d).2 - (plc r α c t d).2) = _; rw [h.1, h.2]; ring, by rw [e2']; exact h.2⟩
  have hr := rowOf_le w.1.col H l'
  have p1 : (plc r α c (t + 1) l').1 = b' := by rw [h3]; show b' + a * ((tgt r α c t l').1 - b') = b'; rw [z]; ring
  have p2 : (plc r α c (t + 1) l').2 < H := by
    rw [h3]; show H + a * ((tgt r α c t l').2 - H) < H
    nlinarith
  have o1 : offs b' (plc r α c (t + 1) l').1 = 0 := by rw [p1, offs_base D.b0']
  have o2 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [h2, z, offs_base D.b0']
  refine ⟨d, hd, fun f hf => ?_, ?_, ⟨o1.ge, o2.ge⟩, ⟨p2, by rw [h2]; exact lo⟩, .inl ⟨o1, o2⟩⟩
  · obtain ⟨γ, c0, c1, k1, k2⟩ := go f
    exact (F f hf).move out c0 c1 k1 k2
  · refine L.move D hd b0 b1 e1 e2 (fun h => h.imp rest fun h => ⟨h.1, callLeft_gap h.2.1 h.2.2 b0' b1' e1', by unfold gap; rw [e2']; exact h.2.2⟩) (fun _ _ => rest) fun h => ?_
    rw [S.place] at h
    have h : H < rowOf w.1.col H l' := h
    linarith

/-! ## 8. The start is over -/

/-- **From `CallStraightGone` with `l'` below its row the start is over in time**: `l` has no good view any more. -/
theorem CallStraightGone.ends (S : CallStraightGone r α c b b' l l' H d s) (lo : (plc r α c s l').2 < rowOf w.1.col H l') (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (C : CallStraightHues r α c l l') (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (J + (N + 2 + 1) + 1) s T) : False := by
  have D := O.duo
  have run : ∀ τ, s ≤ τ → τ ≤ T → CallStraightGone r α c b b' l l' H d τ ∧ (plc r α c τ l').2 < rowOf w.1.col H l' := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, lo⟩
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨n1, n2⟩ := i1.next O (by omega) n8 C
      exact ⟨n1, n2 i2⟩
  obtain ⟨g, hg, ng⟩ := callStraight_calm D n8
  exact SevenLastHomeAlone.blind_over (g := g) (y := rowOf w.1.col H g) O.symm hB.symm hN hJ hg.1 (fun τ a1 a2 => (run τ a1 a2).1.no_home D n8 C)
    (fun τ a1 a2 _ => (run τ a1 a2).1.blind D n8 C (run τ a1 a2).2) (fun τ a1 a2 => (run τ a1 a2).1.exact D hg ng) hE

/-- **`l'` at its end in a state in order under `H`, its half `1` under `H`, and its target straight below its own row: over in time.**  `l` may be inside, on the ray of a signal, and one follower may be on its way down. -/
theorem callStraight_ends (S : Old r α c b' e l' H s) (under : ∀ f, InHalf r α c b' f → (plc r α c s f).2 ≤ H - 1) (z : (tgt r α c s l').1 = b')
    (lo : (tgt r α c s l').2 < rowOf w.1.col H l') (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (C : CallStraightHues r α c l l') (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v3, -⟩ := look_first D E l'
  have hr := rowOf_le w.1.col H l'
  have ne : tgt r α c s l' ≠ (b', H) := fun h => by
    rw [h] at lo
    have lo : H < rowOf w.1.col H l' := lo
    linarith
  have run : ∀ τ, s ≤ τ → τ ≤ v → (Old r α c b' e l' H τ ∧ tgt r α c τ l' = tgt r α c s l' ∧ ∀ f, InHalf r α c b' f → (plc r α c τ f).2 ≤ H - 1) ∨ ∃ d, CallStraightGone r α c b b' l l' H d τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => .inl ⟨S, rfl, under⟩
    | succ τ hτ ih =>
      intro hv
      rcases ih (by omega) with ⟨i1, i2, i3⟩ | ⟨d, i⟩
      swap
      · exact .inr ⟨d, (i.next O (by omega) n8 C).1⟩
      rcases order_next D i1.place (by rw [i2]; exact ne) i1.team i1.order with ⟨h1, h2, h3, h4⟩ | ⟨nl, h2, a, a0, -, h3⟩
      · refine .inl ⟨⟨h1, by rw [h2]; exact i1.aim, h3, h4⟩, h2.trans i2, fun f hf => ?_⟩
        rcases D.one τ f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · have p := i3 f hf
          have q := SevenLastHomeOutCallLeft.CallLeftWait.aim ⟨i1, p⟩ D hf.1
          rw [e1]; show (plc r α c τ f).2 + β * ((tgt r α c τ f).2 - (plc r α c τ f).2) ≤ _
          have := callOpen_ge (neg_le_neg p) (neg_le_neg q) b0 b1
          linarith
        · rw [e1]; exact i3 f hf
      · exact .inr (callStraight_leaves i1 D n8 i3 (by rw [i2]; exact z) (by rw [i2]; exact lo) nl h2 a0 h3)
  rcases run v v1 le_rfl with ⟨h, -⟩ | ⟨d, h⟩
  · exact ne (v3.symm.trans h.place)
  · exact h.ends (by rw [v3]; exact lo) O n8 C hB hN hJ (epochs_earlier (by omega) hE)

/-! ## 9. The states that are taken out, and the residual -/

/-- **What is taken out of `CallBelowLeft`, for a leader `l'`**: no follower has an old target, the leaders are not `Apart`, and the target of `l'` is straight below its end and below the row of the colour of `l'` under `H`. -/
structure CallStraightShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f
  duo : ¬ Apart r α c l l'
  line : (tgt r α c t l').1 = b'
  low : (tgt r α c t l').2 < rowOf w.1.col H l'

/-- If the leaders are not `Apart`, each has a follower of its colour. -/
theorem callStraight_hues (D : Duo r α c e b b' l l') (hu : Hues r α c) (A : ¬ Apart r α c l l') : CallStraightHues r α c l l' := by
  have key : ∀ {p q}, p ≠ q → (∀ i, i ≠ p → i ≠ q → Fo r α c i) → (w.1.col p = w.1.col q → ∃ f, Fo r α c f ∧ w.1.col f = w.1.col p) → ∃ f, Fo r α c f ∧ w.1.col f = w.1.col p := fun {p q} _ fo h => by
    obtain ⟨g, gp, cg⟩ := w.2.2.2 p
    by_cases gq : g = q
    · exact h (by rw [← cg, gq])
    · exact ⟨g, fo g gp gq, cg⟩
  have same : w.1.col l = w.1.col l' → ∃ f, Fo r α c f ∧ w.1.col f = w.1.col l := fun h => by
    by_contra no
    push Not at no
    exact A ⟨h, no⟩
  exact ⟨hu, key (lead_ne D) (fun _ => SevenLastHomeOutStale.foll_of D) same,
    key (lead_ne D).symm (fun _ h1 h2 => SevenLastHomeOutStale.foll_of D h2 h1) fun h => by obtain ⟨f, hf, k⟩ := same h.symm; exact ⟨f, hf, k.trans h.symm⟩⟩

/-- **From these states the start is over in time.** -/
theorem CallStraightShut.ends (S : CallStraightShut r α c b' l l' H t) (h : CallBelowLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (1 + (J + (N + 2 + 1) + 1)) t T) : False := by
  have hz : tgt r α c t l' ≠ (b', H) := fun k => by
    have lo := S.low
    rw [k] at lo
    have lo : H < rowOf w.1.col H l' := lo
    linarith [rowOf_le w.1.col H l']
  obtain ⟨R, k | ⟨⟨f, hf, k⟩, -⟩⟩ := h.left.ready O n8 (epochs_le hE) hz
  · exact callStraight_ends (callLeft_old O R.stuck hz S.rest) (fun f hf => by rw [k.2.2.1 f hf.1 hf.2]; linarith [rowOf_le w.1.col H f]) S.line S.low O n8
      (callStraight_hues O.duo (callLeft_hues O R.stuck) S.duo) hB hN hJ hE
  · exact k (S.rest f hf)

/-- The epochs that suffice. -/
def callStraightEpochs (J N S m : ℕ) : ℕ := callBelowEpochs J N S m + (1 + (J + (N + 2 + 1) + 1))

/-- **What is left of `CallBelowLeft`**: neither leader is `CallStraightShut`. -/
structure CallStraightLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  left : CallBelowLeft r α c b b' l l' H t
  not_right : ¬ CallStraightShut r α c b' l l' H t
  not_left : ¬ CallStraightShut r α c b l' l H t

theorem CallStraightLeft.symm (h : CallStraightLeft r α c b b' l l' H t) : CallStraightLeft r α c b' b l' l H t := ⟨h.left.symm, h.not_left, h.not_right⟩

/-- **From every `StuckOld` the start is over in time, or the state itself is `CallStraightLeft`.** -/
theorem callStraightLeft_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : StuckOld r α c b b' l l' H t)
    (hE : r.EpochsBetween (callStraightEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) t T) : CallStraightLeft r α c b b' l l' H t := by
  have k := callBelowLeft_of O n8 hB hN hJ h (epochs_fewer hE (Nat.le_add_right _ _))
  have hE' := epochs_fewer hE (Nat.le_add_left _ _)
  exact ⟨k, fun S => S.ends k O n8 hB hN hJ hE', fun S => S.ends k.symm O.symm n8 hB.symm hN hJ hE'⟩

/-- **The residual with an old target of `l'` and no old target of a follower, spelt out**: it is `CallReady`, the leaders are not `Apart`, all followers of the half of `l'` are on their rows, and the target of `l'`
is straight below its end, not below the row of its own colour. -/
theorem CallStraightLeft.straight (h : CallStraightLeft r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (hz : tgt r α c t l' ≠ (b', H))
    (rest : ∀ f, Fo r α c f → tgt r α c t f = plc r α c t f) : CallReady r α c b b' l l' H t ∧ ¬ Apart r α c l l' ∧
      (∀ g, Fo r α c g → Own b' (plc r α c 0 g).1 → (plc r α c t g).2 = rowOf w.1.col H g) ∧ (tgt r α c t l').1 = b' ∧ rowOf w.1.col H l' ≤ (tgt r α c t l').2 ∧ (tgt r α c t l').2 < H := by
  obtain ⟨R, ⟨-, k1, k2, k3, k4⟩ | ⟨⟨f, hf, k⟩, -⟩⟩ := h.left.left.ready O n8 ht hz
  · exact ⟨R, k1, k2, k3, not_lt.1 fun k => h.not_right ⟨rest, k1, k3, k⟩, k4⟩
  · exact absurd (rest f hf) k

/-- **The residual for case B**: `HomeCallBelow` of 8098, and every `StuckOld` up to `T₁` is `CallStraightLeft`. -/
structure HomeCallStraight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T₁ : ℕ) : Prop where
  before : HomeCallBelow r α c b b' l l' t T₁
  left : ∀ σ ≤ T₁, ∀ H, StuckOld r α c b b' l l' H σ → CallStraightLeft r α c b b' l l' H σ

/-- **Case B, both leaders home at a first last step, a target off its base column: over in time, or `HomeCallStraight`** for one of the two leaders. -/
theorem over_or_homeCallStraight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE₁ : r.EpochsBetween (fullEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T₁)
    (hE₂ : r.EpochsBetween (callStraightEpochs J N (SevenStartEnds.size δ w.1) (climbMoves (δ / α))) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeCallStraight r α c b b' l l' t T₁ ∨ HomeCallStraight r α c b' b l' l t T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  rcases over_or_homeCallBelow D n8 hF hB hN hJ K st first St home home' off hE₁ (epochs_fewer hE₂ (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · exact .inr (.inl ⟨h, fun σ hσ H k => callStraightLeft_of O n8 hB hN hJ k (epochs_earlier hσ hE₂)⟩)
  · exact .inr (.inr ⟨h, fun σ hσ H k => callStraightLeft_of O.symm n8 hB.symm hN hJ k (epochs_earlier hσ hE₂)⟩)

end time

end SevenLastHomeOutCallStraight

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
