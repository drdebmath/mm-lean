module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallRay

/-!
# Even teams, C1 with three or more colours: a waiting follower that its leader does not call, and the other leader on top

Hub task 7942, after 7925 (`SevenLastManyEightCallRay.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.  A part of the cases 3b and 3c and one more part of case 3a are over in time, and the residual is smaller.
None of 3a, 3b, 3c is closed in full, so the join keeps an alternative.**

## The result, inside `Cast`

At the first departure `v` from the common height `Ξ` a follower `g` with an old target has left downwards.  Let `l` be the leader of its half and `l'` the other one; `O` is the set of the robots with old targets.  `CallRestAlone`, a condition on the
places and targets at `v`, says that one of these holds:

* **(wait)**, in 3b and 3c: every follower but `g` rests at `Ξ` or on its row; `l` is not in `O` and its target is not the signal point for `g`; and some follower is with its target more than `13/12` under `Ξ`, or `l` is, with its target, not
  strictly inside its base column.  **Nothing is asked of `l'`**;
* **(top)**, in 3a: `g` is the only follower in `O`, the target of `l` is the signal point for `g`, some other follower is not at `Ξ`, and `l'` rests at `(b', Ξ)`, or is in `O` with a target strictly outside.  Task 7925 asked for two followers of the
  half of `l'` at `Ξ`; here none has to be there.

**Then the start is over within `2 + restEpochs` epochs** (`CallRestAlone.ends`), for `g` of any colour, girt team or not.  The new residual `CallRestLeft` is `CallRayLeft` of task 7925 with `CallRestFree` (no `CallRestAlone` for any follower that has
left downwards, for either leader) at the departure `v`; the containment is `CallRestLeft.old`.

## Why (wait) is over

* All followers but `g` are at `Ξ` or on their rows, and `l` is at most `1/3` under `Ξ` (or a follower is at `Ξ`).  So every service that fits has the level `Ξ` (`callRest_level`).  The follower `g` is neither there nor on its row, and `l` is on no signal point
  for it: no service fits, wherever `l'` is (`callRest_shut`).  No rows fit either, for there are two followers of the colour `a` and two other colours (`callRest_rows`).
* So no leader has a good view, and every follower keeps its target (`CallRestWait.bad`, `CallRestWait.foll`).  A follower that does not know its own colour can take a wrong one only for a row on which it stands already (`callRest_own`).
* A bad view sends `l` sideways, if some follower is more than `3/4` under it.  So `l` never comes to a signal point for `g` (`CallRestLane.next`), and the start is over by `dark_over`.

## Why (top) is over

* Before `l` stands on the point the same holds, so `l'` breaks; from the top it goes sideways, as some follower is on its row (`CallRestWalk.next`).
* If `l'` still rests on top when `l` arrives, the state is a service in order (`CallRestWalk.arrived`): over.  If it has looked but not left, the service goes on without it (`CallRestHeld`) for one epoch at most.
* When it leaves the top it is outside for good.  Then no view is good, and the followers cannot come to one height under `Ξ` (`CallRestUneven`), so no home line appears; the start is over by `blind_ends` (`CallRestOut.ends`).

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what has it is a step
of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are
`hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`.  *Wait*, *Lane*, *Walk*, *Held*, *Out* are the states `CallRestWait`, `CallRestLane`, `CallRestWalk`, `CallRestHeld`,
`CallRestOut` at `t` (at `s` for `.ends`).  *Place* is `P : CallRestPlace`; *Place or outside* is `P`: Place, or a leader is strictly outside.  *Short* is `short` (`l` is not on the signal point yet), *There* is `there` (it is).
*Keep* is `keep` (every follower keeps its target at this event), *Still* is `still` (all but `g` keep their places).  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Alone* is `A : CallRestAlone`.
For one state: *Team* is `tm`, `ho` (`n` even); *Leads* is `hl`, `hl'` (the two leaders); *Oth* is `oth` (the followers of the half of `b'` are at `Ξ` or on their rows); *Rest* is `rest` (so are all followers but `g`); *Waiting* is `hg`, `up`, `lt` (`g` is a
follower, more than `1/2` above its row and under `Ξ`); *Colours* are `last`, `kin`, `hues` (`a` has the last rank, two followers have it, and there are two other colours).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`CallRestAlone.ends`** | Open, Eight, Low, Sizes, Cast, Off, Down, Alone at `v`, `2 + restEpochs` epochs from `v` | PROVED here, over time: `False` |
| **`callRest_free`** | Open, Eight, Low, Sizes, Cast, Off, `2 + restEpochs` epochs from `v` | PROVED here, over time: `CallRestFree` |
| **`callRest_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `CallRestLeft` |
| **`callRest_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `CallRestLeft` are OPEN |
| **`CallRestLeft.old`** | `h` (the new residual) | PROVED here: containment in the one of task 7925 |
| `callRest_read` | Duo, Eight, Off, Down, `h : ¬ CallRestAlone`, `h' : ¬ CallRayAlone` | PROVED here, one state: what is left of case 3 |
| `CallRestWait.ends` | Open, Eight, Low, Sizes, Cast, Wait, Lane, `darkEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallRestWalk.ends` | Open, Eight, Low, Sizes, Cast, Walk, `2 + restEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallRestHeld.ends` | Open, Low, Sizes, Cast, Held, `1 + restEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallRestOut.ends` | Open, Low, Sizes, Out, `restEpochs` epochs from `s` | PROVED here, over time: `False` |
| `CallRestAlone.lane` | Duo, Off, Down, `rest`, `hl`, `aim`, `h` (the parts of (wait)), `two` (a follower besides `g`) | PROVED here, one state: Wait and Lane |
| `CallRestAlone.walk` | Duo, Cast, Off, Down, `only`, `aim`, `low`, `A` (the parts of (top)) | PROVED here, one state: Walk or Out |
| `callRest_fall` | Duo, Off, Down | PROVED here, one state |
| `CallRestWait.not_over` | Duo, Eight, Cast, Wait, Place or outside, `ins` (`l` is not strictly outside) | PROVED here, one state |
| `CallRestWalk.not_over` | Duo, Eight, Cast, Walk, Short | PROVED here, one state |
| `CallRestWait.next` | Duo, Wait, Keep | PROVED here, one event: Wait and Still |
| `CallRestWait.foll` | Open, Now, Eight, Cast, Wait, Place or outside, `hi` (a follower) | PROVED here, one event |
| `CallRestWait.bad` | Duo, Eight, Cast, Wait, Place or outside, `hp` (`p` leads) | PROVED here, one state |
| `CallRestWait.shut` | Duo, Eight, Cast, Wait, Place, Team, `gi` (`g ≠ i`), `hc`, `cf` (the shown colours of all followers but `i` are right) | PROVED here, one state |
| `CallRestWait.uneven`, `CallRestWait.no_home` | Duo, Cast, Wait | PROVED here, one state |
| `CallRestLane.next` | Duo, Eight, Cast, Wait, Lane, Keep, Still | PROVED here, one event |
| `CallRestLane.place` | Duo, Wait, Lane | PROVED here, one state: Place or outside |
| `CallRestWalk.next` | Open, Now, Eight, Cast, Walk, Short | PROVED here, one event: Walk or Out |
| `CallRestWalk.arrived` | Duo, Eight, Cast, Walk, There | PROVED here, one state |
| `CallRestWalk.place` | Duo, Walk, Short | PROVED here, one state |
| `CallRestHeld.next` | Duo, Cast, Held | PROVED here, one event: Held or Out |
| `callRest_leave` | Duo, `top`, `aim` (`l'` on top, its target strictly outside), `g0`, `g1`, `e1`, `e2` (a move of positive length), `un` (`CallRestUneven` after it) | PROVED here, one event: Out |
| `CallRestOut.next` | Open, Now, Out | PROVED here, one event |
| `CallRestOut.blind` | Duo, Out | PROVED here, one state |
| `CallRestUneven.next` | Duo, `M : CallRestUneven`, `keep` | PROVED here, one event |
| `callRest_cast` | Duo, Cast | PROVED here |
| `callRest_cast_foll` | Duo, Cast, `tm` (a team) | PROVED here, one state |
| `callRest_lead` | Duo, Cast, `hp` (`p` leads) | PROVED here |
| `callRest_level` | Team, Eight, Leads, Place, Oth, `hc` (the shown colours are in the palette), `hI` (a service fits) | PROVED here, one state |
| `callRest_shut` | Team, Eight, Leads, Place, Oth, Waiting, `hc`, `cg` (the shown colour of `g` is right) | PROVED here, one state |
| `CallRestPlace.miss` | Team, `hl`, Place, `hg`, `h1`, `h2` (a rank) | PROVED here, one state |
| `callRest_rows` | Rest, Waiting, Colours, `gi`, `h` (all followers but `i` are within `1/4` of rows) | PROVED here, one state: `False` |
| `callRest_own` | `V : Views` (what `g` accepts as its colour), `hl` (the leaders have the colour `a`), Rest, `hg`, `up`, Colours | PROVED here, one state |
| `callRest_uneven` | `rest` (all followers but `g` rest at `Ξ` or on their rows), Colours | PROVED here, one state |
| `callRest_uneven_order` | Team, `hC` (a service in order), `hl'`, `top` (`l'` on top), `two` (the two leaders), Colours | PROVED here, one state |
| `callRest_same` | `h1`, `h2`, `hz`, `hz'`, `lt` (one height is a level or a row for `Ξ` and for `Y`, less than `1` apart) | PROVED here |
| `CallRestPlace`, `CallRestUneven`, `CallRestWait`, `CallRestLane`, `CallRestOut`, `CallRestTop`, `CallRestWalk`, `CallRestHeld`, `CallRestAlone`, `CallRestFree`, `CallRestLeft` | | DEFINED |
| `CallRestLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `CallRestWait`, `CallRestWalk`, `CallRestAlone` or `CallRestLeft` is given in Lean, and none is known to us; no run was searched.  `CallRestWait.not_over` and `CallRestWalk.not_over` say that these states are not over already.
Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`CallRestLeft`.**  At the first departure `v` neither `CallRayAlone` nor `CallRestAlone` holds for a follower that has left downwards, and one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards, more than `1/2` above its row, and no other is above it with place and target; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards, and one stays above it**, no second follower of its half waits so, and one of these holds (`callRest_read`):
     (3a) the target of its leader `l` is the signal point for `g`, and
       another follower has an old target too;
       or `l'` or its target is strictly inside its base column (but for the part (ray) of task 7925);
       or `l'` is in `O` with its target on its base column, and at most one follower of its half is at `Ξ`;
     (3b, 3c) the target of `l` is another point of the ray to the signal point for `g`, or on the ray of a nearer follower, and
       another follower is under way, or rests neither at `Ξ` nor on its row;
       or `l` or its target is strictly inside, and no follower is with its target more than `13/12` under `Ξ`;
     (`callRest_read` lists also `l ∈ O`, the leader of `g` with an old target.)
     In time `g` is called (task 7892); what follows that call is open in all of these;
  4. **a follower has left upwards**: a follower that waits at `Ξ` or lower, more than `1/2` above its row, is called in time, and what follows is open; if nobody waits so, nothing is said;
  5. **the one follower that is not plain has left**, with a target at most `1/2` above its row for `Ξ`.
* **Why these parts of 3 are left.**  If another follower is under way because its leader calls it, it may come to its row, and then a final phase may fit a view.  If `l'` is strictly inside, it can go outwards over rays of its own half, and views can be good there.  If `l'` in `O` breaks
  straight down on its base column, the level of a later service need not be `Ξ`.  If no follower is `13/12` under `Ξ`, `l` can break straight down from a place strictly inside, and meet a signal point of a wrong rank.  These are hand remarks, not theorems.
* So `callRest_over_or` and `callRest_over_or_never` keep an alternative.  Its cases 3 and 4 speak, as in task 7892, also of a later time up to `T`; what is taken out here are conditions on the state at `v` alone.
* `CallRestLeft` does not repeat the conditions of `OldLoose` on times after `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.  `HomeState` (task 7909) is another task too.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `callRest_over_or_never` says nothing about it.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.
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

namespace SevenLastManyEightCallRest

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastFalls (Views rk_close)
open SevenLastBadInside (Shown others_of)
open SevenLastManyEightRest (restEpochs foll_le Blind blind_ends)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink callEpochs)
open SevenLastManyEightMove (shown_eq over_or_loose)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall
open SevenLastManyEightCallRay

/-! ## 1. Places: one follower waits, and its leader does not call it -/

section places

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' Ξ Y v X : ℝ} {l l' f g h i j k : Fin n} {c : Fin n → Fin m} {a a' : Fin m}

/-- A height that is a level or a row for `Ξ`, and a level or a row for `Y`, less than `1` from `Ξ`: then `Y = Ξ`. -/
theorem callRest_same {q q' : ℕ} {z : ℝ} (h1 : 1 ≤ q) (h2 : 1 ≤ q') (hz : z = Ξ ∨ z = Ξ - ((q : ℝ) + 1 / 2)) (hz' : z = Y ∨ z = Y - ((q' : ℝ) + 1 / 2)) (lt : |Y - Ξ| < 1) : Y = Ξ := by
  obtain ⟨l1, l2⟩ := abs_lt.1 lt
  have k1 : (1 : ℝ) ≤ q := by exact_mod_cast h1
  have k2 : (1 : ℝ) ≤ q' := by exact_mod_cast h2
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · linarith
  · linarith
  · linarith
  · have e : (q' : ℝ) - q = Y - Ξ := by linarith
    have : q' = q := by
      rcases Nat.lt_trichotomy q' q with h | h | h
      · have : (q' : ℝ) + 1 ≤ q := by exact_mod_cast h
        linarith
      · exact h
      · have : (q : ℝ) + 1 ≤ q' := by exact_mod_cast h
        linarith
    rw [this] at e; linarith

/-- **The place of the leader `l` of a waiting follower `g`**, at `Ξ` or lower: at most `1/3` under `Ξ`, and not strictly inside, or in the disc of the signals and on no signal point for `g`; or not strictly inside while another follower is at `Ξ`. -/
def CallRestPlace (x : Fin n → ℝ × ℝ) (κ : ℕ) (b Ξ : ℝ) (l g : Fin n) : Prop :=
  (x l).2 ≤ Ξ ∧ (((0 ≤ offs b (x l).1 ∨ PartedIn n κ b Ξ (x g).1 (x l)) ∧ Ξ - 1 / 3 ≤ (x l).2) ∨ (0 ≤ offs b (x l).1 ∧ ∃ z, Foll n (x z).1 ∧ (x z).2 = Ξ))

/-- **Every service that fits has the level `Ξ`**, if the followers of the other half are at `Ξ` or on their rows. -/
theorem callRest_level (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l) (hl' : Leads x b' l') (P : CallRestPlace x (palette col).card b Ξ l g)
    (oth : ∀ k, Foll n (x k).1 → Own b' (x k).1 → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k) (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X) : X + v = Ξ := by
  obtain ⟨p1, P⟩ := P
  have near : |X + v - Ξ| < 1 := by
    rcases P with ⟨-, p2⟩ | ⟨p2, z, hz, zΞ⟩
    · have h1 := partedCalls_reach tm ho hl hc hI
      have h2 : (X + v - (x l).2) ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg (offs b (x l).1)]
      obtain ⟨h3, h4⟩ := abs_le.1 (abs_le_of_sq_le_sq h2 (by norm_num))
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · have h1 : (x l).2 = X + v := congrArg Prod.snd (lead_in_service tm ho hl p2 hc hI)
      have h2 := foll_le hz (.inl hI)
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨f, f', ne, -, -, hf, hf'⟩ := others_of tm ho n8 hl'.1 l'
  have key : ∀ {j}, Foll n (x j).1 ∧ Own b' (x j).1 → X + v = Ξ ∨ x l' = sig n (palette col).card b' (X + v) (x j).1 (rk (palette col) (c j)) := fun {j} hj => by
    have h0 := oth j hj.1 hj.2
    rcases svc_any tm hl' hj.1 hj.2 hI with h1 | h1 | ⟨-, h1⟩
    · exact .inl (callRest_same (rk_pos (mem_palette col j)) (rk_pos (hc j)) h0 (.inl h1) near)
    · exact .inl (callRest_same (rk_pos (mem_palette col j)) (rk_pos (hc j)) h0 (.inr h1) near)
    · exact .inr h1
  rcases key hf with h1 | h1
  · exact h1
  rcases key hf' with h2 | h2
  · exact h2
  exact (ne (tm.foll_inj hf.1 hf'.1 (one_signal hl'.1 (tm.onCol hf.1) (tm.onCol hf'.1) hf.2 hf'.2 hf.1 hf'.1 (rk_pos (hc f)) (rk_le _ _) (rk_pos (hc f')) (rk_le _ _) (h1.symm.trans h2)).2)).elim

/-- Such a leader is on no signal point of the level `Ξ` for `g`. -/
theorem CallRestPlace.miss (P : CallRestPlace x (palette col).card b Ξ l g) (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hg : Foll n (x g).1 ∧ Own b (x g).1) {q : ℕ}
    (h1 : 1 ≤ q) (h2 : q ≤ (palette col).card) : x l ≠ sig n (palette col).card b Ξ (x g).1 q := fun h => by
  have s1 := (sig_point (Ξ := Ξ) tm.n5 ho hl.1 (tm.onCol hg.1) hg.2 hg.1 h1 h2).1
  rw [← h] at s1
  rcases P.2 with ⟨p | p, -⟩ | ⟨p, -⟩
  · linarith
  · exact p.2 q h1 h2 h
  · linarith

/-- **No service fits**, if the shown colour of the waiting follower `g` is right; wherever the other leader is. -/
theorem callRest_shut (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l) (hl' : Leads x b' l') (P : CallRestPlace x (palette col).card b Ξ l g)
    (oth : ∀ k, Foll n (x k).1 → Own b' (x k).1 → (x k).2 = Ξ ∨ (x k).2 = rowOf col Ξ k) (hg : Foll n (x g).1 ∧ Own b (x g).1) (up : rowOf col Ξ g + 1 / 2 < (x g).2) (lt : (x g).2 < Ξ)
    (hc : ∀ j, c j ∈ palette col) (cg : c g = col g) : ¬ InService n (palette col) (Shown x c v) X := fun hI => by
  have lv := callRest_level tm ho n8 hl hl' P oth hc hI
  rcases svc_any tm hl hg.1 hg.2 hI with h | h | ⟨-, h⟩
  · linarith
  · rw [cg, lv] at h
    have : rowOf col Ξ g = row Ξ (rk (palette col) (col g)) := rfl
    linarith
  · rw [lv] at h
    exact P.miss tm ho hl hg (rk_pos (hc g)) (rk_le _ _) h

/-- **No rows fit** within `1/4` to all followers but one other than `g`. -/
theorem callRest_rows (rest : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f) (hg : Foll n (x g).1) (up : rowOf col Ξ g + 1 / 2 < (x g).2) (lt : (x g).2 < Ξ)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') (gi : g ≠ i)
    (h : ∀ f, f ≠ i → Foll n (x f).1 → |(x f).2 - (Y - ((rk (palette col) (col f) : ℝ) + 1 / 2))| ≤ 1 / 4) : False := by
  have rw' : ∀ f, rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := fun f => rfl
  have h0 := abs_le.1 (h g gi hg)
  rw [rw'] at up
  have top : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ := fun f hf => by
    by_cases fg : f = g
    · rw [fg]; exact lt.le
    · rcases rest f hf fg with k | k
      · exact k.le
      · linarith [rowOf_le col Ξ f]
  have hi : ∀ f, f ≠ i → Foll n (x f).1 → Y ≤ Ξ + rk (palette col) (col f) + 3 / 4 := fun f fi hf => by linarith [(abs_le.1 (h f fi hf)).1, top f hf]
  have lo : ∀ f, f ≠ i → f ≠ g → Foll n (x f).1 → Ξ + rk (palette col) (col f) + 1 / 4 ≤ Y := fun f fi fg hf => by
    have k1 := abs_le.1 (h f fi hf)
    rcases rest f hf fg with k | k
    · linarith [k1.2]
    · rw [rw'] at k; linarith [k1.1, h0.2]
  obtain ⟨p, p', ⟨⟨hp, pa⟩, hp', pa'⟩, np⟩ := kin
  obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := hues
  by_cases hk : ∃ p, (p ≠ i ∧ p ≠ g) ∧ Foll n (x p).1 ∧ col p = a
  · obtain ⟨p, ⟨p1, p2⟩, p3, p4⟩ := hk
    have k1 := lo p p1 p2 p3
    rw [p4] at k1
    obtain ⟨d, di, hd, da⟩ : ∃ d, d ≠ i ∧ Foll n (x d).1 ∧ col d ≠ a := by
      by_cases q : f = i
      · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
      · exact ⟨f, q, hf, fa⟩
    have k2 : (rk (palette col) (col d) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last d hd da
    linarith [hi d di hd]
  · have key : ∀ p, Foll n (x p).1 → col p = a → p = i ∨ p = g := fun p hp pa => by
      by_contra q
      push Not at q
      exact hk ⟨p, q, hp, pa⟩
    have both : ∀ f, col f ≠ a → f ≠ i ∧ f ≠ g := fun f fa => by
      rcases key p hp pa with rfl | rfl <;> rcases key p' hp' pa' with h3 | h3
      · exact absurd h3.symm np
      · exact ⟨fun q => fa (by rw [q]; exact pa), fun q => fa (by rw [q, ← h3]; exact pa')⟩
      · exact ⟨fun q => fa (by rw [q, ← h3]; exact pa'), fun q => fa (by rw [q]; exact pa)⟩
      · exact absurd h3.symm np
    refine nf (rk_close (mem_palette col f) (mem_palette col f') (abs_lt.2 ⟨?_, ?_⟩))
    · linarith [hi f (both f fa).1 hf, lo f (both f fa).1 (both f fa).2 hf, hi f' (both f' fa').1 hf', lo f' (both f' fa').1 (both f' fa').2 hf']
    · linarith [hi f (both f fa).1 hf, lo f (both f fa).1 (both f fa).2 hf, hi f' (both f' fa').1 hf', lo f' (both f' fa').1 (both f' fa').2 hf']

/-- **What `g` itself reads in a final phase**: that it is on the row of the colour that it takes for its own, and this is not the colour `a` of the leaders. -/
theorem callRest_own (V : Views col x g a' X) (hl : ∀ β p, Leads x β p → col p = a) (rest : ∀ f, Foll n (x f).1 → f ≠ g → (x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)
    (hg : Foll n (x g).1) (up : rowOf col Ξ g + 1 / 2 < (x g).2) (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Foll n (x h).1 ∧ col h = a) ∧ Foll n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') : (x g).2 = row X (rk (palette col) a') ∧ a' ≠ a := by
  have rw' : ∀ Ξ f, rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := fun _ f => rfl
  obtain ⟨f, fg, hf, fa⟩ : ∃ d, d ≠ g ∧ Foll n (x d).1 ∧ col d ≠ a := by
    obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := hues
    by_cases q : f = g
    · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
    · exact ⟨f, q, hf, fa⟩
  obtain ⟨p, pg, hp, pa⟩ : ∃ d, d ≠ g ∧ Foll n (x d).1 ∧ col d = a := by
    obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := kin
    by_cases q : f = g
    · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
    · exact ⟨f, q, hf, fa⟩
  have k0 : (x f).2 - rowOf col X f = 0 := by
    by_contra q
    obtain ⟨β, z, hz, e1, -⟩ := (V.others f fg hf).2 q
    exact fa (e1.symm.trans (hl β z hz))
  have k1 : |(x p).2 - rowOf col X p| ≤ 1 / 4 := (V.others p pg hp).1
  rw [rw', pa] at k1
  rw [rw'] at k0
  have k1 := abs_le.1 k1
  have k2 : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last f hf fa
  have k3 : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
  have eX : X = Ξ := by
    rcases rest f hf fg with q | q
    · exfalso
      rcases rest p hp pg with q' | q'
      · linarith [k1.1, k1.2]
      · rw [rw', pa] at q'; linarith [k1.1, k1.2]
    · rw [rw'] at q; linarith
  have k4 := V.own
  rw [eX] at k4 ⊢
  have ne : a' ≠ a := fun q => by
    have k5 := abs_le.1 k4.1
    rw [q] at k5
    have k6 : row Ξ (rk (palette col) a) = Ξ - ((rk (palette col) a : ℝ) + 1 / 2) := rfl
    have k7 : (rk (palette col) (col g) : ℝ) ≤ rk (palette col) a := by
      by_cases q' : col g = a
      · rw [q']
      · exact_mod_cast (last g hg q').le
    rw [rw'] at up
    linarith [k5.2]
  refine ⟨?_, ne⟩
  by_contra q
  obtain ⟨β, z, hz, e1, -⟩ := k4.2 (sub_ne_zero.2 q)
  exact ne (e1.symm.trans (hl β z hz))

/-- **The followers cannot come to one height under `Ξ`**: one of them stays at `Ξ` or higher, or two of them are kept apart by a height. -/
def CallRestUneven (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) : Prop :=
  (∃ k, Inner n (x k).1 ∧ Ξ ≤ (x k).2 ∧ Ξ ≤ (y k).2) ∨ ∃ f h z, (Inner n (x f).1 ∧ Inner n (x h).1) ∧ ((x f).2 < z ∧ (y f).2 < z) ∧ z < (x h).2 ∧ z < (y h).2

/-- All followers but at most one rest at `Ξ` or on their rows. -/
theorem callRest_uneven (rest : ∀ f, Inner n (x f).1 → f ≠ g → y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f))
    (last : ∀ f, Inner n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Inner n (x h).1 ∧ col h = a) ∧ Inner n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Inner n (x f).1 ∧ col f ≠ a) ∧ Inner n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') : CallRestUneven x y Ξ := by
  have rw' : ∀ Ξ f, rowOf col Ξ f = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := fun _ f => rfl
  obtain ⟨f, fg, hf, fa⟩ : ∃ d, d ≠ g ∧ Inner n (x d).1 ∧ col d ≠ a := by
    obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := hues
    by_cases q : f = g
    · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
    · exact ⟨f, q, hf, fa⟩
  obtain ⟨p, pg, hp, pa⟩ : ∃ d, d ≠ g ∧ Inner n (x d).1 ∧ col d = a := by
    obtain ⟨f, f', ⟨⟨hf, fa⟩, hf', fa'⟩, nf⟩ := kin
    by_cases q : f = g
    · exact ⟨f', fun q' => nf (by rw [q, q']), hf', fa'⟩
    · exact ⟨f, q, hf, fa⟩
  have k2 : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last f hf fa
  obtain ⟨e1, h1⟩ := rest f hf fg
  obtain ⟨e2, h2⟩ := rest p hp pg
  rcases h1 with h1 | h1
  · exact .inl ⟨f, hf, h1.ge, by rw [e1]; exact h1.ge⟩
  rcases h2 with h2 | h2
  · exact .inl ⟨p, hp, h2.ge, by rw [e2]; exact h2.ge⟩
  rw [rw'] at h1
  rw [rw', pa] at h2
  exact .inr ⟨p, f, (x p).2 + 1 / 2, ⟨hp, hf⟩, ⟨by linarith, by rw [e2]; linarith⟩, by linarith, by rw [e1]; linarith⟩

/-- **So in every service in order, or final phase, with a leader on top.** -/
theorem callRest_uneven_order (tm : Team x col e) (ho : ¬ Odd n) (hC : Service.InOrder col x y Ξ) (hl' : Leads x b' l') (top : x l' = (b', Ξ))
    (two : ∀ β p, Leads x β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l'))
    (last : ∀ f, Inner n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (kin : ∃ h h', ((Inner n (x h).1 ∧ col h = a) ∧ Inner n (x h').1 ∧ col h' = a) ∧ h ≠ h')
    (hues : ∃ f f', ((Inner n (x f).1 ∧ col f ≠ a) ∧ Inner n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') : CallRestUneven x y Ξ := by
  rcases hC.1 with ⟨S, -⟩ | F
  · obtain ⟨g, hg⟩ := callRay_one tm S (fun f hf o h => by
      have h1 := (sig_point (Ξ := Ξ) tm.n5 ho hl'.1 (tm.onCol hf) o hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))).1
      have h2 : x l' = sig n (palette col).card b' Ξ (x f).1 (rk (palette col) (col f)) := h
      rw [← h2, top, SevenOver.offs_self] at h1
      exact lt_irrefl _ h1) two
    exact callRest_uneven (fun f hf fg => hg f hf.foll fg) last kin hues
  · obtain ⟨p, -, ⟨⟨hp, pa⟩, -⟩, -⟩ := kin
    obtain ⟨f, -, ⟨⟨hf, fa⟩, -⟩, -⟩ := hues
    have k2 : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast last f hf fa
    obtain ⟨-, h1, h2⟩ := F.foll f hf.foll
    obtain ⟨-, h3, h4⟩ := F.foll p hp.foll
    have rw' : ∀ (x : Fin n → ℝ × ℝ) f, gap col x Ξ f = (x f).2 - (Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2)) := fun _ f => rfl
    rw [rw'] at h1 h2 h3 h4
    rw [pa] at h3 h4
    exact .inr ⟨p, f, Ξ - (rk (palette col) a : ℝ), ⟨hp, hf⟩, ⟨by linarith [(abs_le.1 h3).2], by linarith [(abs_le.1 h4).2]⟩, by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h2).1]⟩

end places

/-! ## 2. The states -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ θ β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f k p : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u : ℕ} {O : Finset (Fin w.1.n)}

/-- **One follower `g` of the half of `b` waits**: it is, with its target, under `Ξ` and more than `1/2` above its row, and does not rise; all other followers rest, at `Ξ` or on their rows. -/
structure CallRestWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (g : Fin w.1.n) (t : ℕ) : Prop where
  rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c t f = plc r α c t f ∧ ((plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f)
  wait : Mate r α c b g ∧ (rowOf w.1.col Ξ g + 1 / 2 < (plc r α c t g).2 ∧ (plc r α c t g).2 < Ξ) ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c t g).2

/-- **The way of the leader `l`, on which it cannot call `g`**, place and target, both at `Ξ` or lower.  (disc) Both at most `1/3` under `Ξ`, some follower is with its target more than `13/12` under `Ξ`, and the way meets no signal point for `g`;
(top) both not strictly inside, and a follower other than `g` is at `Ξ`; (out) both strictly outside. -/
def CallRestLane (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l g : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l).2 ≤ Ξ ∧ (tgt r α c t l).2 ≤ Ξ) ∧
    ((PartedLane w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c t l) (tgt r α c t l) ∧ (Ξ - 1 / 3 ≤ (plc r α c t l).2 ∧ Ξ - 1 / 3 ≤ (tgt r α c t l).2) ∧
        ∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c t q).2 < Ξ - 13 / 12 ∧ (tgt r α c t q).2 < Ξ - 13 / 12) ∨
      ((0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∧ ∃ z, z ≠ g ∧ Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c t z).2 = Ξ) ∨
      (0 < offs b (plc r α c t l).1 ∧ 0 < offs b (tgt r α c t l).1))

/-- **The leader `l'` is outside for ever**: with its target strictly outside and under its home line; and the followers cannot come to one height under `Ξ`. -/
structure CallRestOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop where
  under : UnderLine b' Ξ (plc r α c t l') ∧ UnderLine b' Ξ (tgt r α c t l')
  out : 0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1
  uneven : CallRestUneven (plc r α c t) (tgt r α c t) Ξ

/-- **The leader `l'` on top**, with its target there, or strictly outside and under its home line. -/
def CallRestTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  plc r α c t l' = (b', Ξ) ∧ (tgt r α c t l' = (b', Ξ) ∨ 0 < offs b' (tgt r α c t l').1 ∧ UnderLine b' Ξ (tgt r α c t l'))

/-- **The leader `l` goes to the signal point for the waiting follower `g`, and `l'` is on top**; some other follower is on its row. -/
structure CallRestWalk (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' g : Fin w.1.n) (t : ℕ) : Prop where
  waits : CallRestWait r α c b Ξ g t
  near : ∀ k, Mate r α c b k → |(plc r α c 0 k).1 - b| < |(plc r α c 0 g).1 - b| → (plc r α c t k).2 = rowOf w.1.col Ξ k
  way : ∃ s, (0 ≤ s ∧ s ≤ 1) ∧ plc r α c t l = onWay b Ξ (AfterCallPoint r α c b Ξ g) s ∧ tgt r α c t l = AfterCallPoint r α c b Ξ g
  top : CallRestTop r α c b' Ξ l' t
  low : ∃ q, q ≠ g ∧ Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c t q).2 = rowOf w.1.col Ξ q

/-- **The service goes on while `l'` is about to leave the top**: did `l'` rest there, the state would be in order. -/
structure CallRestHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l' : Fin w.1.n) (t : ℕ) : Prop where
  top : plc r α c t l' = (b', Ξ)
  aim : 0 < offs b' (tgt r α c t l').1 ∧ UnderLine b' Ξ (tgt r α c t l')
  team : Team (plc r α c t) w.1.col e
  order : Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (plc r α c t l')) Ξ

/-- The colours of the team, at the time `t`. -/
theorem callRest_cast (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (t : ℕ) :
    (∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ a → rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a) ∧
    (∃ h h', ((Inner w.1.n (plc r α c t h).1 ∧ w.1.col h = a) ∧ Inner w.1.n (plc r α c t h').1 ∧ w.1.col h' = a) ∧ h ≠ h') ∧
    ∃ f f', ((Inner w.1.n (plc r α c t f).1 ∧ w.1.col f ≠ a) ∧ Inner w.1.n (plc r α c t f').1 ∧ w.1.col f' ≠ a) ∧ w.1.col f ≠ w.1.col f' := by
  refine ⟨fun f hf h => C.last f ⟨D.inner 0 hf, h⟩, ?_, ?_⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.kin
    exact ⟨h, h', ⟨⟨D.inner t h1.1, h1.2⟩, D.inner t h2.1, h2.2⟩, ne⟩
  · obtain ⟨h, h', ⟨h1, h2⟩, ne⟩ := C.hues
    exact ⟨h, h', ⟨⟨D.inner t h1.1, h1.2⟩, D.inner t h2.1, h2.2⟩, ne⟩

/-- The same, for a team. -/
theorem callRest_cast_foll (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (tm : Team (plc r α c t) w.1.col e) :
    (∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ a → rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) a) ∧
    (∃ h h', ((Foll w.1.n (plc r α c t h).1 ∧ w.1.col h = a) ∧ Foll w.1.n (plc r α c t h').1 ∧ w.1.col h' = a) ∧ h ≠ h') ∧
    ∃ f f', ((Foll w.1.n (plc r α c t f).1 ∧ w.1.col f ≠ a) ∧ Foll w.1.n (plc r α c t f').1 ∧ w.1.col f' ≠ a) ∧ w.1.col f ≠ w.1.col f' := by
  obtain ⟨h1, ⟨h, h', ⟨k1, k2⟩, k3⟩, f, f', ⟨k4, k5⟩, k6⟩ := callRest_cast D C t
  exact ⟨fun f hf => h1 f (inner_of tm hf), ⟨h, h', ⟨⟨k1.1.foll, k1.2⟩, k2.1.foll, k2.2⟩, k3⟩, f, f', ⟨⟨k4.1.foll, k4.2⟩, k5.1.foll, k5.2⟩, k6⟩

/-- The leaders have the colour `a`. -/
theorem callRest_lead (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (hp : Leads (plc r α c t) β p) : w.1.col p = a := by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact C.lead.1
  · exact C.lead.2

/-! ## 3. While `g` waits and is not called, nobody has a good view -/

theorem CallRestWait.uneven (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) : CallRestUneven (plc r α c t) (tgt r α c t) Ξ := by
  obtain ⟨last, kin, hues⟩ := callRest_cast D C t
  exact callRest_uneven (fun f hf fg => W.rest f (D.inner 0 hf) fg) last kin hues

/-- **No home line**: `g` is under `Ξ`, and the other followers have different heights or one is at `Ξ`. -/
theorem CallRestWait.no_home (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h1, -⟩
  rcases W.uneven D C with ⟨k, hk, k1, -⟩ | ⟨f, h, z, ⟨hf, hh⟩, ⟨z1, -⟩, z2, -⟩
  · linarith [h1 k hk, W.wait.2.1.2, h1 g (W.wait.1.at D t).1]
  · linarith [h1 f hf, h1 h hh]

theorem CallRestLane.place (L : CallRestLane r α c b Ξ l g t) (D : Duo r α c e b b' l l') (W : CallRestWait r α c b Ξ g t) :
    CallRestPlace (plc r α c t) (palette w.1.col).card b Ξ l g ∨ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1 := by
  obtain ⟨⟨h1, -⟩, ⟨h2, ⟨h3, -⟩, -⟩ | ⟨⟨h2, -⟩, z, -, hz, zΞ⟩ | ⟨h2, -⟩⟩ := L
  · exact .inl ⟨h1, .inl ⟨by rw [D.column t W.wait.1.1]; exact h2.spot, h3⟩⟩
  · exact .inl ⟨h1, .inr ⟨h2, z, (D.inner t hz).foll, zΞ⟩⟩
  · exact .inr ⟨b, l, D.lead t, h2⟩

/-- **No service and no final phase fits a view that shows the colour of `g`**, wherever `l'` is. -/
theorem CallRestWait.shut (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t)
    (P : CallRestPlace (plc r α c t) (palette w.1.col).card b Ξ l g) (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n} (gi : g ≠ i) {cc : Fin w.1.n → Fin w.1.m} {V X : ℝ}
    (hc : ∀ j, cc j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) :
    ¬ (InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) := by
  have hg := W.wait.1.at D t
  have rest : ∀ f, Foll w.1.n (plc r α c t f).1 → f ≠ g → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = rowOf w.1.col Ξ f := fun f hf fg => (W.rest f (D.inner 0 (inner_of tm hf)) fg).2
  rintro (hS | hF)
  · refine callRest_shut tm D.even n8 (D.lead t) (D.lead' t) P (fun k hk ok => rest k hk fun h => ?_) ⟨hg.1.foll, hg.2⟩ W.wait.2.1.1 W.wait.2.1.2 hc (cf g gi hg.1.foll) hS
    rw [h] at ok
    exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hg.1.foll) hg.2 ok)
  · obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
    refine callRest_rows (i := i) (Y := X + V) rest hg.1.foll W.wait.2.1.1 W.wait.2.1.2 last kin hues gi fun f hf h => ?_
    have h1 : |(plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (cc f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
    rw [cf f hf h] at h1
    rwa [show (plc r α c t f).2 - (X + V - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) = (plc r α c t f).2 - V - (X - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) by ring]

/-- **No leader has a good view.** -/
theorem CallRestWait.bad (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t)
    (P : CallRestPlace (plc r α c t) (palette w.1.col).card b Ξ l g ∨ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1) (hp : Leads (plc r α c t) β p) :
    ¬ Snd w.1.col (plc r α c t) p := by
  rcases P with P | ⟨β', p', hp', h⟩
  swap
  · exact SevenMixed.out_not_snd hp' h (SevenRowGroups.ne_zero D.n5 D.even hp'.1) p
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  exact W.shut (i := p) D n8 C P tm (fun h' => (W.wait.1.at D t).1 β hp.1 (h' ▸ hp.2)) (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h

/-- **Every follower keeps its target**, `g` too. -/
theorem CallRestWait.foll (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t)
    (P : CallRestPlace (plc r α c t) (palette w.1.col).card b Ξ l g ∨ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i := by
  have D := Op.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact e2
  rw [e0]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenLastMono.out_stay Op ht hi' hT hp h
  have P := P.resolve_right out
  have tm := team_le D fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have hW := Op.no_wait ht
  have hH := W.no_home D C
  have hg := W.wait.1.at D t
  by_cases gi : g = i
  swap
  · rcases SevenLastBadInside.gate tm hW hH hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
    · exact h
    · exact (W.shut D n8 C P tm gi hc cf hS).elim
  subst gi
  rcases SevenSeenService.foll_look tm hW hH hi'.foll hT with h | home | ⟨β, p, hp, o, Y, q, k1, k2, h1, h2, -⟩
  · exact h
  · obtain ⟨last, kin, hues⟩ := callRest_cast_foll D C tm
    rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X, V, β, s, -, -, h1, -, h2⟩
    · exact h
    obtain ⟨h3, h4⟩ := callRest_own V (fun β p hp => callRest_lead D C hp) (fun f hf fg => (W.rest f (D.inner 0 (inner_of tm hf)) fg).2) hg.1.foll W.wait.2.1.1 last kin hues
    have s0 : s = 0 := by
      by_contra q
      obtain ⟨β', p', hp', h5, -⟩ := h2 q
      exact h4 (h5.symm.trans (callRest_lead D C hp'))
    refine Prod.ext ?_ (by rw [h1, s0, h3]; ring)
    rw [SevenLastManyEightCalls.target_on_column D hi (t + 1), e1]
  exfalso
  obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi'.foll) o hg.2
  obtain rfl := tm.lead_one hp (D.lead t)
  have sp := sig_point (Ξ := Y) D.n5 D.even hp.1 (tm.onCol hi'.foll) o hi'.foll k1 k2
  rw [← h1] at sp
  -- the signal is one of the level `Ξ`
  have near : |Y - Ξ| < 1 := by
    rcases P with ⟨p1, ⟨-, p2⟩ | ⟨p2, -⟩⟩
    · exact abs_lt.2 ⟨by linarith [sp.2.1], by linarith [sp.2.2.1]⟩
    · linarith [sp.1]
  obtain ⟨m, -, -, mg, -, ⟨hm, om⟩, -⟩ := others_of tm D.even n8 hp.1 g
  have eY : Y = Ξ := callRest_same (rk_pos (mem_palette w.1.col m)) (rk_pos (mem_palette w.1.col m)) (W.rest m (D.inner 0 (inner_of tm hm)) mg).2 (h2 m hm om mg) near
  exact P.miss tm D.even hp ⟨hg.1.foll, hg.2⟩ k1 k2 (by rw [← eY]; exact h1)

/-- One event, if the followers keep their targets. -/
theorem CallRestWait.next (D : Duo r α c e b b' l l') (W : CallRestWait r α c b Ξ g t) (keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i) :
    CallRestWait r α c b Ξ g (t + 1) ∧ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → plc r α c (t + 1) f = plc r α c t f := by
  have still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → plc r α c (t + 1) f = plc r α c t f := fun f hf fg => by
    obtain ⟨γ, -, -, h⟩ := callRay_event D t f
    rw [h, (W.rest f hf fg).1, mix_self]
  refine ⟨⟨fun f hf fg => by rw [still f hf fg, keep hf]; exact W.rest f hf fg, W.wait.1, ?_⟩, still⟩
  obtain ⟨mg, ⟨g1, g2⟩, g3, g4⟩ := W.wait
  obtain ⟨γ, c0, c1, h⟩ := callRay_event D t g
  have h1 := mix_ge c0 c1 g4 le_rfl
  have h2 := mix_le c0 c1 le_rfl g4
  rw [keep mg.1, h, SevenOver.part_snd]
  exact ⟨⟨g3.trans_le h1, h2.trans_lt g2⟩, g3, h1⟩

/-- **One event for the leader `l`** on such a way. -/
theorem CallRestLane.next (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t) (L : CallRestLane r α c b Ξ l g t)
    (keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i) (still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → plc r α c (t + 1) f = plc r α c t f) :
    CallRestLane r α c b Ξ l g (t + 1) := by
  have hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l := ⟨W.no_home D C, W.bad D n8 C (L.place D W) (D.lead t)⟩
  have oc := parted_on_col D W.wait.1.1
  have hb := (D.lead 0).1
  have hf := W.wait.1.1.foll
  have D' := D.symm
  obtain ⟨⟨h1, h2⟩, L⟩ := L
  rcases D.one t l with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have o1 : offs b (plc r α c (t + 1) l).1 = offs b (plc r α c t l).1 + γ * (offs b (tgt r α c t l).1 - offs b (plc r α c t l).1) := by rw [e1]; exact offs_mix D.b0 _ _ _
    have y1 : (plc r α c (t + 1) l).2 = (plc r α c t l).2 + γ * ((tgt r α c t l).2 - (plc r α c t l).2) := by rw [e1]; rfl
    refine ⟨⟨by rw [y1]; exact mix_le g0 g1 h1 h2, by rw [e2]; exact h2⟩, ?_⟩
    rcases L with ⟨h3, ⟨h4, h5⟩, q, hq, q1, q2⟩ | ⟨⟨h3, h4⟩, z, zg, hz, zΞ⟩ | ⟨h3, h4⟩
    · refine .inl ⟨by rw [e1, e2]; exact h3.go D.n5 D.even hb oc W.wait.1.2 hf g0 g1, ⟨by rw [y1]; exact mix_ge g0 g1 h4 h5, by rw [e2]; exact h5⟩, q, hq, ?_, by rw [keep hq]; exact q2⟩
      exact plc_mix D (P := (· < Ξ - 13 / 12)) (fun x y γ g0 g1 hx hy => (mix_le g0 g1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hx hy)) q1 q2
    · exact .inr (.inl ⟨⟨by rw [o1]; exact mix_ge g0 g1 h3 h4, by rw [e2]; exact h4⟩, z, zg, hz, by rw [still z hz zg]; exact zΞ⟩)
    · exact .inr (.inr ⟨by rw [o1]; exact (lt_min h3 h4).trans_le (mix_ge g0 g1 (min_le_left _ _) (min_le_right _ _)), by rw [e2]; exact h4⟩)
  · obtain ⟨m1, m2⟩ := D'.bad_mono hl hB
    refine ⟨⟨by rw [e1]; exact h1, m2.trans h1⟩, ?_⟩
    rcases L with ⟨h3, ⟨h4, -⟩, q, hq, q1, q2⟩ | ⟨⟨h3, -⟩, z, zg, hz, zΞ⟩ | ⟨h3, -⟩
    · rcases lt_or_ge (offs b (plc r α c t l).1) (2 / 5) with lt | ge
      · have k3 := parted_side_look D.n5 (D.lead t) D.b0 hT hB.1 hB.2 lt (D.inner t hq) (by linarith)
        refine .inl ⟨?_, ⟨by rw [e1]; exact h4, by rw [k3.1]; exact h4⟩, q, hq, by rw [e1]; exact q1, by rw [keep hq]; exact q2⟩
        rw [e1]
        exact .inr (.inl ⟨k3.1, k3.2, h3.spot⟩)
      · exact .inr (.inr ⟨by rw [e1]; linarith, (lt_min (by norm_num) (by linarith)).trans_le m1⟩)
    · exact .inr (.inl ⟨⟨by rw [e1]; exact h3, (le_min (by norm_num) h3).trans m1⟩, z, zg, hz, by rw [e1]; exact zΞ⟩)
    · exact .inr (.inr ⟨by rw [e1]; exact h3, (lt_min (by norm_num) h3).trans_le m1⟩)

/-- **A waiting follower whose leader cannot call it ends the start in time**, whatever the other leader does. -/
theorem CallRestWait.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g s) (L : CallRestLane r α c b Ξ l g s)
    (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨k, kg, hk⟩ : ∃ k, k ≠ g ∧ Inner w.1.n (plc r α c 0 k).1 := by
    obtain ⟨f, f', ⟨h1, h2⟩, ne⟩ := C.kin
    by_cases h : f = g
    · exact ⟨f', fun h' => ne (by rw [h, h']), h2.1⟩
    · exact ⟨f, h, h1.1⟩
  have run : ∀ t, s ≤ t → t ≤ T → (CallRestWait r α c b Ξ g t ∧ CallRestLane r α c b Ξ l g t) ∧ (plc r α c t k).2 = (plc r α c s k).2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨⟨W, L⟩, rfl⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
      have keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i := fun hi => h1.foll Op (by omega) n8 C (h2.place D h1) hi
      obtain ⟨h4, h5⟩ := h1.next D keep
      exact ⟨⟨h4, h2.next D n8 C h1 keep h5⟩, by rw [h5 k hk kg]; exact h3⟩
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := k) (y := (plc r α c s k).2) (F := Ξ - (palette w.1.col).card - 1 / 2) D.symm Op.frame hH.symm hN hJ hk
    ⟨fun τ h1 h2 => (run τ h1 h2).1.1.no_home D C, fun τ h1 h2 => (run τ h1 h2).1.1.bad D n8 C ((run τ h1 h2).1.2.place D (run τ h1 h2).1.1) (D.lead τ),
      fun τ h1 h2 i hi => by
        have W := (run τ h1 h2).1.1
        have h4 : rowOf w.1.col Ξ i = Ξ - ((rk (palette w.1.col) (w.1.col i) : ℝ) + 1 / 2) := rfl
        have h5 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
        by_cases ig : i = g
        · rw [ig] at h4 h5 ⊢; linarith [W.wait.2.1.1]
        · rcases (W.rest i (D.inner 0 hi) ig).2 with h | h
          · have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := Nat.cast_nonneg _
            linarith
          · linarith,
      fun τ h1 h2 => ⟨(run τ h1 h2).2, by rw [((run τ h1 h2).1.1.rest k hk kg).1]; exact (run τ h1 h2).2⟩⟩
    ⟨by linarith [L.1.1, hH.1], by linarith [L.1.2, hH.1]⟩ hE
  exact Op.opn u₀ h1 h2

/-- **Such a state is not over**, while `l` is not strictly outside; so what is taken out here is not over already. -/
theorem CallRestWait.not_over (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWait r α c b Ξ g t)
    (P : CallRestPlace (plc r α c t) (palette w.1.col).card b Ξ l g ∨ ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1) (ins : offs b (plc r α c t l).1 ≤ 0) : ¬ Over r α c t := by
  rintro (h | h | ⟨H', h1, -⟩)
  · have k := h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, add_zero] at k
    refine W.bad D n8 C P (D.lead t) ⟨w.1.col l, mem_palette _ _, ?_⟩
    have e : (fun j => (plc r α c t j, if j = l then w.1.col l else w.1.col j)) = fun j => (plc r α c t j, w.1.col j) := by
      funext j; split_ifs with hj
      · rw [hj]
      · rfl
    rw [e]; exact k
  · have k : offs b (plc r α c t l).1 = 2 / 5 := (h b l (D.lead t)).1.1
    linarith
  · exact W.no_home D C (SevenMixed.home_x.1 ⟨H', h1⟩)

/-! ## 4. After `l'` has gone outside -/

/-- There is no home line, and no view is good. -/
theorem CallRestOut.blind (D : Duo r α c e b b' l l') (M : CallRestOut r α c b' Ξ l' t) : (¬ ∃ H, HomeX (plc r α c t) H) ∧ Blind r α c t := by
  refine ⟨?_, .inl ⟨b', l', D.lead' t, M.out.1⟩⟩
  rintro ⟨H', h1, h2, -⟩
  obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
  have h5 := M.under.1.2
  rw [min_eq_left h3, h4] at h5
  rcases M.uneven with ⟨k, hk, k1, -⟩ | ⟨f, h, z, ⟨hf, hh⟩, ⟨z1, -⟩, z2, -⟩
  · linarith [h1 k hk]
  · linarith [h1 f hf, h1 h hh]

theorem CallRestUneven.next (D : Duo r α c e b b' l l') (M : CallRestUneven (plc r α c t) (tgt r α c t) Ξ)
    (keep : ∀ {i}, Inner w.1.n (plc r α c t i).1 → tgt r α c (t + 1) i = tgt r α c t i) : CallRestUneven (plc r α c (t + 1)) (tgt r α c (t + 1)) Ξ := by
  have lo : ∀ {z : ℝ} {i}, (plc r α c t i).2 < z → (tgt r α c t i).2 < z → (plc r α c (t + 1) i).2 < z := fun {z i} h1 h2 =>
    plc_mix D (P := (· < z)) (fun x y γ g0 g1 hx hy => (mix_le g0 g1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hx hy)) h1 h2
  have hi : ∀ {z : ℝ} {i}, z < (plc r α c t i).2 → z < (tgt r α c t i).2 → z < (plc r α c (t + 1) i).2 := fun {z i} h1 h2 =>
    plc_mix D (P := (z < ·)) (fun x y γ g0 g1 hx hy => (lt_min hx hy).trans_le (mix_ge g0 g1 (min_le_left _ _) (min_le_right _ _))) h1 h2
  rcases M with ⟨k, hk, k1, k2⟩ | ⟨f, h, z, ⟨hf, hh⟩, ⟨z1, z1'⟩, z2, z2'⟩
  · exact .inl ⟨k, D.inner _ hk, plc_mix D (P := (Ξ ≤ ·)) (fun x y γ g0 g1 hx hy => mix_ge g0 g1 hx hy) k1 k2, by rw [keep hk]; exact k2⟩
  · exact .inr ⟨f, h, z, ⟨D.inner _ hf, D.inner _ hh⟩, ⟨lo z1 z1', by rw [keep hf]; exact z1'⟩, hi z2 z2', by rw [keep hh]; exact z2'⟩

/-- One event. -/
theorem CallRestOut.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (M : CallRestOut r α c b' Ξ l' t) : CallRestOut r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  obtain ⟨hH, hB⟩ := M.blind D
  have un := CallRestUneven.next D M.uneven fun hk => hB.stay Op ht hH hk
  obtain ⟨⟨u1, u2⟩, ⟨o1, o2⟩, -⟩ := M
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have h1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    refine ⟨⟨?_, by rw [e2]; exact u2⟩, ⟨by rw [h1]; exact (lt_min o1 o2).trans_le (mix_ge g0 g1 (min_le_left _ _) (min_le_right _ _)), by rw [e2]; exact o2⟩, un⟩
    rcases g0.eq_or_lt with rfl | g0
    · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]; exact u1
    · rw [e1]; exact .mix D.b0' u1.weak u2 g0 g1
  · have h := D.bad_mono hl ⟨hH, hB.not_snd D l'⟩
    exact ⟨⟨by rw [e1]; exact u1, u1.sink h.1 h.2⟩, ⟨by rw [e1]; exact o1, (lt_min (by norm_num) o1).trans_le h.1⟩, un⟩

/-- **The start is over in time.** -/
theorem CallRestOut.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (M : CallRestOut r α c b' Ξ l' s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have run : ∀ t, s ≤ t → t ≤ T → CallRestOut r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => M
    | succ t ht ih => exact fun hT => (ih (by omega)).next Op (by omega)
  exact blind_ends Op hH hN hJ (fun τ h1 h2 => (run τ h1 h2).blind Op.duo) hE

/-- **The leader leaves the top** outwards. -/
theorem callRest_leave (D : Duo r α c e b b' l l') (top : plc r α c t l' = (b', Ξ)) (aim : 0 < offs b' (tgt r α c t l').1 ∧ UnderLine b' Ξ (tgt r α c t l')) {γ : ℝ} (g0 : 0 < γ) (g1 : γ ≤ 1)
    (e1 : plc r α c (t + 1) l' = partWay (plc r α c t l') (tgt r α c t l') γ) (e2 : tgt r α c (t + 1) l' = tgt r α c t l')
    (un : CallRestUneven (plc r α c (t + 1)) (tgt r α c (t + 1)) Ξ) : CallRestOut r α c b' Ξ l' (t + 1) := by
  refine ⟨⟨?_, by rw [e2]; exact aim.2⟩, ⟨?_, by rw [e2]; exact aim.1⟩, un⟩
  · rw [e1, top]
    refine .mix D.b0' ?_ aim.2 g0 g1
    show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
    rw [SevenOver.offs_self]; norm_num
  · have h1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by rw [e1]; exact offs_mix D.b0' _ _ _
    rw [h1, top]
    show 0 < offs b' b' + γ * (_ - offs b' b')
    rw [SevenOver.offs_self]
    have := mul_pos g0 aim.1
    linarith

/-! ## 5. While `l'` is about to leave the top -/

/-- **One event**: the service, or the final phase, goes on; or `l'` has gone outside. -/
theorem CallRestHeld.next (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (L : CallRestHeld r α c b' Ξ e l' t) : CallRestHeld r α c b' Ξ e l' (t + 1) ∨ CallRestOut r α c b' Ξ l' (t + 1) := by
  obtain ⟨top, aim, tm, hC⟩ := L
  have ne' : tgt r α c t l' ≠ plc r α c t l' := fun h => by
    have := aim.1
    rw [h, top, SevenOver.offs_self] at this
    exact lt_irrefl _ this
  by_cases hL : ∃ i, r.Looks t i
  · obtain ⟨i, hi⟩ := hL
    obtain ⟨q1, q2, q3⟩ := D.look hi
    have il' : i ≠ l' := fun h => ne' (by rw [← h]; exact q1)
    have oth : ∀ j, j ≠ i → tgt r α c (t + 1) j = tgt r α c t j := fun j hj => by
      rcases D.one t j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hi) hj
    have ho := SevenLastHeld.order_look tm hC q3 (by rw [Function.update_of_ne il']; exact q1)
    have ex : Function.update (Function.update (tgt r α c t) l' (plc r α c t l')) i (tgt r α c (t + 1) i) = Function.update (tgt r α c (t + 1)) l' (plc r α c t l') := by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Function.update_of_ne il']
      rw [Function.update_of_ne hj]
      by_cases hj' : j = l'
      · rw [hj', Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj', Function.update_of_ne hj', oth j hj]
    rw [ex] at ho
    exact .inl ⟨by rw [q2]; exact top, by rw [oth l' il'.symm]; exact aim, by rw [q2]; exact tm, by rw [q2]; exact ho⟩
  -- a move
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i :=
    fun i => (D.one t i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have hs := Service.inOrder_stop tm hC (s := fun i => if i = l' then 0 else β i) (fun i => by
    by_cases hi : i = l'
    · simp [hi]
    · simp only [ite_eq_right hi]; exact ⟨b0 i, b1 i⟩)
  have ex : (fun j => partWay (plc r α c t j) (Function.update (tgt r α c t) l' (plc r α c t l') j) ((fun i => if i = l' then (0 : ℝ) else β i) j)) =
      Function.update (plc r α c (t + 1)) l' (plc r α c t l') := by
    funext j
    by_cases hj : j = l'
    · rw [hj, Function.update_self, Function.update_self, mix_self]
    · simp only [ite_eq_right hj]
      rw [Function.update_of_ne hj, Function.update_of_ne hj, e1]
  rw [ex, ← funext e2] at hs
  rcases (b0 l').eq_or_lt with hz | hz
  · have hp' : plc r α c (t + 1) l' = plc r α c t l' := by rw [e1, ← hz]; unfold partWay; simp
    rw [← hp', Function.update_eq_self] at hs
    exact .inl ⟨by rw [hp']; exact top, by rw [e2]; exact aim, hs.1, hs.2⟩
  -- `l'` has left
  obtain ⟨tm', hC'⟩ := hs
  have fl : ∀ {f}, Inner w.1.n (plc r α c (t + 1) f).1 → f ≠ l' := fun h h' => h b' (D.lead' (t + 1)).1 (h' ▸ (D.lead' (t + 1)).2)
  have pf : ∀ {f}, f ≠ l' → Function.update (plc r α c (t + 1)) l' (plc r α c t l') f = plc r α c (t + 1) f := fun h => Function.update_of_ne h _ _
  have ld : Leads (Function.update (plc r α c (t + 1)) l' (plc r α c t l')) b' l' := ⟨(D.lead' t).1, by rw [Function.update_self]; exact (D.lead' t).2⟩
  have back : ∀ {f}, Inner w.1.n (Function.update (plc r α c (t + 1)) l' (plc r α c t l') f).1 → f ≠ l' ∧ Inner w.1.n (plc r α c (t + 1) f).1 := fun {f} h => by
    have h1 : f ≠ l' := fun h' => h b' ld.1 (h' ▸ ld.2)
    exact ⟨h1, by rwa [pf h1] at h⟩
  have two : ∀ β p, Leads (Function.update (plc r α c (t + 1)) l' (plc r α c t l')) β p → (β = b ∧ p = l) ∨ (β = b' ∧ p = l') := by
    rintro β p ⟨h1, h2⟩
    by_cases h : p = l'
    · rw [h, Function.update_self] at h2
      exact .inr ⟨wide_unique D.n5 h1 (D.lead' 0).1 h2 (D.lead' t).2, h⟩
    · rw [pf h] at h2
      exact D.third ⟨h1, h2⟩
  obtain ⟨last, ⟨h, h', ⟨k1, k2⟩, k3⟩, f, f', ⟨k4, k5⟩, k6⟩ := callRest_cast D C (t + 1)
  have up : ∀ {f}, Inner w.1.n (plc r α c (t + 1) f).1 → Inner w.1.n (Function.update (plc r α c (t + 1)) l' (plc r α c t l') f).1 := fun h => by rw [pf (fl h)]; exact h
  have un := callRest_uneven_order (a := a) tm' D.even hC' ld (by rw [Function.update_self]; exact top) two (fun f hf => last f (back hf).2)
    ⟨h, h', ⟨⟨up k1.1, k1.2⟩, up k2.1, k2.2⟩, k3⟩ ⟨f, f', ⟨⟨up k4.1, k4.2⟩, up k5.1, k5.2⟩, k6⟩
  refine .inr (callRest_leave D top aim hz (b1 l') (e1 l') (e2 l') ?_)
  rcases un with ⟨k, hk, q1, q2⟩ | ⟨f, h, z, ⟨hf, hh⟩, ⟨z1, z1'⟩, z2, z2'⟩
  · obtain ⟨n1, n2⟩ := back hk
    rw [pf n1] at q1
    rw [Function.update_of_ne n1] at q2
    exact .inl ⟨k, n2, q1, q2⟩
  · obtain ⟨n1, n2⟩ := back hf
    obtain ⟨n3, n4⟩ := back hh
    rw [pf n1] at z1
    rw [pf n3] at z2
    rw [Function.update_of_ne n1] at z1'
    rw [Function.update_of_ne n3] at z2'
    exact .inr ⟨f, h, z, ⟨n2, n4⟩, ⟨z1, z1'⟩, z2, z2'⟩

/-- **The start is over in time.** -/
theorem CallRestHeld.ends (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (L : CallRestHeld r α c b' Ξ e l' s) (hE : r.EpochsBetween (1 + restEpochs J N) s T) : False := by
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E l'
  have run : ∀ t, s ≤ t → t ≤ T → CallRestHeld r α c b' Ξ e l' t ∨ CallRestOut r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl L
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h
      · exact h.next D C
      · exact .inr (h.next Op (by omega))
  rcases run v v1 (by omega) with h | h
  · have h1 := h.aim.1
    rw [(D.look v3).1, h.top, SevenOver.offs_self] at h1
    exact lt_irrefl _ h1
  · exact h.ends Op hH hN hJ (epochs_earlier (by omega) hE)

/-! ## 6. Case 3a with `l'` on top -/

theorem CallRestWalk.place (D : Duo r α c e b b' l l') (W : CallRestWalk r α c b b' Ξ l l' g t) (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) :
    CallRestPlace (plc r α c t) (palette w.1.col).card b Ξ l g := by
  obtain ⟨s, ⟨s0, s1⟩, h, -⟩ := W.way
  have mg := W.waits.wait.1
  have pt := afterCall_point (Ξ := Ξ) D mg
  have y1 : (plc r α c t l).2 = Ξ + s * ((AfterCallPoint r α c b Ξ g).2 - Ξ) := by rw [h]; rfl
  have lt : s < 1 := s1.lt_of_ne fun h' => short (by rw [h, h', onWay_one])
  have dist : (offs b (plc r α c t l).1) ^ 2 + (Ξ - (plc r α c t l).2) ^ 2 = s ^ 2 / 9 := by
    rw [h]
    exact afterCall_dist D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll (rk_pos (mem_palette w.1.col g)) (rk_le (palette w.1.col) _)
  have s2 : s ^ 2 < 1 := by nlinarith
  refine ⟨by rw [y1]; nlinarith [pt.2.1], .inl ⟨.inr ⟨by linarith, fun q h1 h2 h3 => ?_⟩, by rw [y1]; nlinarith [pt.2.2.1, pt.2.1]⟩⟩
  have hg := mg.at D t
  have := (sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D (D.inner t mg.1)) hg.2 hg.1.foll h1 h2).2.2.2
  rw [← h3] at this
  linarith

/-- **Such a state is not over**, before `l` stands on the point. -/
theorem CallRestWalk.not_over (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWalk r α c b b' Ξ l l' g t)
    (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) : ¬ Over r α c t := by
  refine W.waits.not_over D n8 C (.inl (W.place D short)) ?_
  obtain ⟨s, ⟨s0, -⟩, h, -⟩ := W.way
  rw [h, parted_offs_ray D.b0]
  exact mul_nonpos_of_nonneg_of_nonpos s0 (afterCall_point (Ξ := Ξ) D W.waits.wait.1).1.le

/-- **One event** before `l` stands on the point: it is still on its way, or there; or `l'` has gone outside. -/
theorem CallRestWalk.next (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWalk r α c b b' Ξ l l' g t)
    (short : plc r α c t l ≠ AfterCallPoint r α c b Ξ g) : CallRestWalk r α c b b' Ξ l l' g (t + 1) ∨ CallRestOut r α c b' Ξ l' (t + 1) := by
  have D := Op.duo
  have P := W.place D short
  have keep : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → tgt r α c (t + 1) f = tgt r α c t f := fun hf => W.waits.foll Op ht n8 C (.inl P) hf
  obtain ⟨W', still⟩ := W.waits.next D keep
  have hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := ⟨W.waits.no_home D C, W.waits.bad D n8 C (.inl P) (D.lead' t)⟩
  obtain ⟨q, qg, hq, hrow⟩ := W.low
  have walk : CallRestTop r α c b' Ξ l' (t + 1) → CallRestWalk r α c b b' Ξ l l' g (t + 1) := fun h => by
    refine ⟨W', fun k hk nk => ?_, ?_, h, q, qg, hq, by rw [still q hq qg]; exact hrow⟩
    · rw [still k hk.1 fun h => by rw [h] at nk; exact lt_irrefl _ nk]; exact W.near k hk nk
    · obtain ⟨s, ⟨s0, s1⟩, e1, e2⟩ := W.way
      obtain ⟨γ, c0, c1, h⟩ := callRay_event D t l
      refine ⟨s + γ * (1 - s), ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [h, e1, e2]
        refine Prod.ext ?_ ?_
        · show b + s * (_ - b) + γ * (_ - (b + s * (_ - b))) = b + (s + γ * (1 - s)) * (_ - b); ring
        · show Ξ + s * (_ - Ξ) + γ * (_ - (Ξ + s * (_ - Ξ))) = Ξ + (s + γ * (1 - s)) * (_ - Ξ); ring
      · rcases D.one t l with ⟨-, -, -, -, h⟩ | ⟨-, h, -, -⟩
        · rw [h]; exact e2
        · exact absurd (h.symm.trans e2) short
  obtain ⟨top, aim⟩ := W.top
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · rcases aim with aim | aim
    · exact .inl (walk ⟨by rw [e1, top, aim, mix_self], .inl (by rw [e2, aim])⟩)
    · rcases g0.eq_or_lt with rfl | g0
      · exact .inl (walk ⟨by rw [e1, ← top]; unfold partWay; simp, .inr (by rw [e2]; exact aim)⟩)
      · exact .inr (callRest_leave D top aim g0 g1 e1 e2 (W'.uneven D C))
  · -- a break from the top goes sideways
    have h2 := row_below (col := w.1.col) Ξ (w.1.col q) (mem_palette _ _)
    have h3 : rowOf w.1.col Ξ q = row Ξ (rk (palette w.1.col) (w.1.col q)) := rfl
    have o0 : offs b' (plc r α c t l').1 = 0 := by rw [top]; exact SevenOver.offs_self b'
    have y0 : (plc r α c t l').2 = Ξ := by rw [top]
    obtain ⟨k1, k2⟩ := parted_side_look D.n5 (D.lead' t) D.b0' hT hB.1 hB.2 (by rw [o0]; norm_num) (D.inner t hq) (by linarith)
    rw [y0] at k1
    rw [o0] at k2
    refine .inl (walk ⟨by rw [e1]; exact top, ?_⟩)
    rcases k2.eq_or_lt with h | h
    · exact .inl (Prod.ext (SevenReturns.offs_inj D.b0' (by rw [← h, SevenOver.offs_self])) k1)
    · exact .inr ⟨h, h.le, by rw [k1]; have : 0 < min (offs b' (tgt r α c (t + 1) l').1) (2 / 5) := lt_min h (by norm_num); linarith⟩

/-- **When `l` stands on the point**, with `l'` on top, the state would be a service in order, did `l'` rest there. -/
theorem CallRestWalk.arrived (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (C : Cast r α c l l' a) (W : CallRestWalk r α c b b' Ξ l l' g t) (there : plc r α c t l = AfterCallPoint r α c b Ξ g) :
    Team (plc r α c t) w.1.col e ∧ Service.InOrder w.1.col (plc r α c t) (Function.update (tgt r α c t) l' (b', Ξ)) Ξ := by
  have top := W.top.1
  have mg := W.waits.wait.1
  have gr := W.waits.wait.2
  have pt := afterCall_point (Ξ := Ξ) D mg
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [there]; exact pt.1.le
    · rw [top]; exact (SevenOver.offs_self β).le
  refine ⟨tm, ?_⟩
  have inn : ∀ {f}, Foll w.1.n (plc r α c t f).1 → Inner w.1.n (plc r α c 0 f).1 := fun h => D.inner 0 (inner_of tm h)
  have up : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Function.update (tgt r α c t) l' (b', Ξ) f = tgt r α c t f := fun h => Function.update_of_ne (parted_not_lead D h).2 _ _
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have ul : Function.update (tgt r α c t) l' (b', Ξ) l = plc r α c t l := by
    obtain ⟨-, -, -, h⟩ := W.way
    rw [Function.update_of_ne ne, h, there]
  have hg := mg.at D t
  have sg : plc r α c t l = signalFor w.1.col (plc r α c t) b Ξ g := by rw [there]; unfold AfterCallPoint signalFor; rw [D.column t mg.1]
  obtain ⟨f, -, -, -, -, ⟨hf, of⟩, -⟩ := others_of tm D.even n8 (D.lead' t).1 l
  have cl : ∀ {s : ℝ}, 0 < s → s ≤ 0 → Clear w.1.col (plc r α c t) b' Ξ f := fun h1 h2 => absurd h1 (not_lt.2 h2)
  have oz : OrdAt w.1.col (plc r α c t) b' Ξ (b', Ξ) := by
    have h := ordAt_ray (col := w.1.col) (Ξ := Ξ) tm (D.lead' t).1 hf of le_rfl zero_le_one fun h => cl h le_rfl
    rwa [onWay_zero] at h
  refine ⟨.inl ⟨⟨?_, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp _ hβ => ?_⟩
  · obtain ⟨-, -, h, h', ⟨h1, h2⟩, ne⟩ := callRest_cast_foll D C tm
    exact ⟨h, h', h1.1, h2.1, ne⟩
  · rw [up (inn hf)]
    refine ⟨SevenLastManyEightCalls.target_on_column D (inn hf) t, ?_⟩
    by_cases fg : f = g
    · subst fg
      exact .inr ⟨by linarith [gr.2.1], gr.2.2, gr.1.2.le, b, l, D.lead t, hg.2, sg, ul⟩
    · exact .inl (W.waits.rest f (inn hf) fg)
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, hg.1.foll, hg.2, 1, 1, zero_le_one, le_rfl, zero_le_one, le_rfl, by rw [onWay_one]; exact sg, by rw [onWay_one, ul]; exact sg,
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨f, hf, of, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero]; exact top, by rw [onWay_zero, Function.update_self],
        fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h : OrdAt w.1.col (plc r α c t) β Ξ (plc r α c t p) := by
        rw [sg, ← onWay_one β Ξ (signalFor w.1.col (plc r α c t) β Ξ g)]
        refine ordAt_ray tm hp.1 hg.1.foll hg.2 zero_le_one le_rfl fun _ k hk ok nk => W.near k (Mate.of D ⟨inner_of tm hk, ok⟩) ?_
        rwa [D.column t (inn hk), D.column t mg.1] at nk
      rw [ul]; exact ⟨h, h⟩
    · rw [Function.update_self, top]; exact ⟨oz, oz⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := pt.1
      rw [← there, hβ, SevenOver.offs_self] at h
      exact absurd h (lt_irrefl _)
    · rw [top]; exact Service.row_card_le Ξ _

/-- **This way of `l` ends the start in time.** -/
theorem CallRestWalk.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (W : CallRestWalk r α c b b' Ξ l l' g s) (hE : r.EpochsBetween (2 + restEpochs J N) s T) : False := by
  have D := Op.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 (show r.EpochsBetween (1 + (1 + restEpochs J N)) s T by rwa [← Nat.add_assoc])
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨-, -, -, aim⟩ := W.way
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l
  rw [aim] at v4
  have served : ∀ t ≤ T, CallRestWalk r α c b b' Ξ l l' g t → plc r α c t l = AfterCallPoint r α c b Ξ g → CallRestHeld r α c b' Ξ e l' t := fun t ht W there => by
    obtain ⟨tm, hC⟩ := W.arrived D n8 C there
    obtain ⟨top, h | h⟩ := W.top
    · rw [← h, Function.update_eq_self] at hC
      exact (Op.opn t ht (parted_over_of_order D ⟨tm, hC⟩)).elim
    · exact ⟨top, h, tm, by rw [top]; exact hC⟩
  have run : ∀ t, s ≤ t → t ≤ v → CallRestWalk r α c b b' Ξ l l' g t ∨ CallRestHeld r α c b' Ξ e l' t ∨ CallRestOut r α c b' Ξ l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl W
    | succ t ht ih =>
      intro hT
      rcases ih (by omega) with h | h | h
      · by_cases there : plc r α c t l = AfterCallPoint r α c b Ξ g
        · exact .inr ((served t (by omega) h there).next D C)
        · exact (h.next Op (by omega) n8 C there).imp id .inr
      · exact .inr (h.next D C)
      · exact .inr (.inr (h.next Op (by omega)))
  have hE' := epochs_earlier (by omega : v ≤ u) hE
  rcases run v v1 le_rfl with h | h | h
  · exact (served v (by omega) h v4).ends Op hH hN hJ C hE'
  · exact h.ends Op hH hN hJ C hE'
  · exact h.ends Op hH hN hJ (epochs_fewer hE' (by omega))

/-! ## 7. The departures that are over -/

/-- **Three ways of the leaders at a departure**, a condition on the state at `v`; `g` has left downwards, `l` leads its half.
(wait) Every follower but `g` rests at `Ξ` or on its row, `l` is not in `O` and its target is not the signal point for `g` (3b, 3c); and some follower is with its target more than `13/12` under `Ξ`, or `l` is, with its target, not strictly inside.
(top) `g` is the only follower of `O`, the target of `l` is the signal point for `g` (3a), another follower is not at `Ξ`, and `l'` rests on top, or is in `O` with a target strictly outside. -/
def CallRestAlone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  ((∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f)) ∧
      (l ∉ O ∧ tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g) ∧
      ((∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 < Ξ - 13 / 12 ∧ (tgt r α c v q).2 < Ξ - 13 / 12) ∨ 0 ≤ offs b (plc r α c v l).1 ∧ 0 ≤ offs b (tgt r α c v l).1)) ∨
    ((∀ f ∈ O, Inner w.1.n (plc r α c 0 f).1 → f = g) ∧ tgt r α c v l = signalFor w.1.col (plc r α c v) b Ξ g ∧
      (∃ q, q ≠ g ∧ Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 ≠ Ξ) ∧
      ((plc r α c v l' = (b', Ξ) ∧ tgt r α c v l' = (b', Ξ)) ∨ l' ∈ O ∧ 0 < offs b' (tgt r α c v l').1))

theorem callRest_fall (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) : (tgt r α c v g).2 ≤ (plc r α c v g).2 := by
  obtain ⟨hg, ⟨mg, -, -⟩, -, lt⟩ := dn
  obtain ⟨γ, c0, c1, y, -⟩ := V.height D hg mg.1
  rw [y]; nlinarith

/-- **The first way**: a waiting follower whose leader cannot call it. -/
theorem CallRestAlone.lane (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))
    (hl : l ∉ O) (aim : tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g)
    (h : (∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 < Ξ - 13 / 12 ∧ (tgt r α c v q).2 < Ξ - 13 / 12) ∨ 0 ≤ offs b (plc r α c v l).1 ∧ 0 ≤ offs b (tgt r α c v l).1)
    (two : ∃ k, Inner w.1.n (plc r α c 0 k).1 ∧ k ≠ g) :
    CallRestWait r α c b Ξ g v ∧ CallRestLane r α c b Ξ l g v := by
  have fall := callRest_fall D V dn
  obtain ⟨hg, ⟨mg, hi, hi'⟩, pl, lt⟩ := dn
  refine ⟨⟨rest, mg, ⟨hi, pl⟩, hi', fall⟩, ?_⟩
  obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, back, -⟩ := (V.symm D).ray D.symm hl
  have eS : signalFor w.1.col (plc r α c v) b Ξ f = AfterCallPoint r α c b Ξ f := by unfold AfterCallPoint signalFor; rw [D.column v mf.1]
  rw [eS] at e1 e2
  have pt := afterCall_point (Ξ := Ξ) D mf
  have y : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → (onWay b Ξ (AfterCallPoint r α c b Ξ f) s).2 ≤ Ξ ∧ Ξ - 1 / 3 ≤ (onWay b Ξ (AfterCallPoint r α c b Ξ f) s).2 := fun {s} s0 s1 => by
    constructor
    · show Ξ + s * (_ - Ξ) ≤ Ξ; nlinarith [pt.2.1]
    · show _ ≤ Ξ + s * (_ - Ξ); nlinarith [pt.2.1, pt.2.2.1]
  -- a signal point for `g` on this ray is the end of the ray, and `f` is `g`
  have key : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ q, 1 ≤ q → q ≤ (palette w.1.col).card → onWay b Ξ (AfterCallPoint r α c b Ξ f) s = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q → s = 1 ∧ f = g :=
    fun {s} s0 s1 q h1 h2 h3 => by
    have k1 := afterCall_dist (Ξ := Ξ) (s := s) D.n5 D.even (D.lead 0).1 (parted_on_col D mf.1) mf.2 mf.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) _)
    have k2 := (sig_point (Ξ := Ξ) D.n5 D.even (D.lead 0).1 (parted_on_col D mg.1) mg.2 mg.1.foll h1 h2).2.2.2
    have h3' : onWay b Ξ (sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f))) s = sig w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 q := h3
    rw [h3', k2] at k1
    have es : s = 1 := by nlinarith
    refine ⟨es, ?_⟩
    rw [es, onWay_one] at h3'
    have k3 := (one_signal (x := plc r α c 0) (D.lead 0).1 (parted_on_col D mf.1) (parted_on_col D mg.1) mf.2 mg.2 mf.1.foll mg.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _) h1 h2 h3').2
    have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
    have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
    exact V.row.1.foll_inj (by rw [sf.1]; exact (D.inner v mf.1).foll) (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sf.1, sg.1, D.column v mf.1, D.column v mg.1, k3])
  have no : ¬ (s' = 1 ∧ f = g) := fun ⟨h1, h2⟩ => aim (by rw [e2, h1, onWay_one, h2]; unfold AfterCallPoint signalFor; rw [D.column v mg.1])
  have no' : ¬ (s = 1 ∧ f = g) := fun ⟨h1, h2⟩ => by
    rcases s1'.lt_or_eq with h3 | h3
    · exact back (by rw [h1]; exact h3) (by rw [h2]; exact hg)
    · exact no ⟨h3, h2⟩
  have inn : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ¬ (s = 1 ∧ f = g) → PartedIn w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (onWay b Ξ (AfterCallPoint r α c b Ξ f) s) := fun {s} s0 s1 h => by
    refine ⟨?_, fun q h1 h2 h3 => h (key s0 s1 q h1 h2 h3)⟩
    have k1 := afterCall_dist (Ξ := Ξ) (s := s) D.n5 D.even (D.lead 0).1 (parted_on_col D mf.1) mf.2 mf.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) _)
    refine k1.trans_le ?_
    nlinarith
  refine ⟨by rw [e1, e2]; exact ⟨(y s0 s1).1, (y s0' s1').1⟩, ?_⟩
  have disc : (∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 < Ξ - 13 / 12 ∧ (tgt r α c v q).2 < Ξ - 13 / 12) →
      (PartedLane w.1.n (palette w.1.col).card b Ξ (plc r α c 0 g).1 (plc r α c v l) (tgt r α c v l) ∧ (Ξ - 1 / 3 ≤ (plc r α c v l).2 ∧ Ξ - 1 / 3 ≤ (tgt r α c v l).2) ∧
        ∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 < Ξ - 13 / 12 ∧ (tgt r α c v q).2 < Ξ - 13 / 12) := fun h =>
    ⟨.inl ⟨by rw [e1]; exact inn s0 s1 no', by rw [e2]; exact inn s0' s1' no⟩, ⟨by rw [e1]; exact (y s0 s1).2, by rw [e2]; exact (y s0' s1').2⟩, h⟩
  rcases h with h | h
  · exact .inl (disc h)
  obtain ⟨k, hk, kg⟩ := two
  obtain ⟨k1, k2 | k2⟩ := rest k hk kg
  · exact .inr (.inl ⟨h, k, kg, hk, k2⟩)
  · have k3 := row_below (col := w.1.col) Ξ (w.1.col k) (mem_palette _ _)
    have k4 : (plc r α c v k).2 = row Ξ (rk (palette w.1.col) (w.1.col k)) := k2
    exact .inl (disc ⟨k, hk, by linarith, by rw [k1]; linarith⟩)

/-- **The second way**: `l` goes to the signal point for `g` and `l'` is on top; or `l'` has gone outside. -/
theorem CallRestAlone.walk (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (only : ∀ f ∈ O, Inner w.1.n (plc r α c 0 f).1 → f = g) (aim : tgt r α c v l = signalFor w.1.col (plc r α c v) b Ξ g)
    (low : ∃ q, q ≠ g ∧ Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 ≠ Ξ) (A : (plc r α c v l' = (b', Ξ) ∧ tgt r α c v l' = (b', Ξ)) ∨ l' ∈ O ∧ 0 < offs b' (tgt r α c v l').1) :
    CallRestWalk r α c b b' Ξ l l' g v ∨ CallRestOut r α c b' Ξ l' v := by
  have fall := callRest_fall D V dn
  obtain ⟨hg, ⟨mg, hi, hi'⟩, pl, lt⟩ := dn
  have hb := (D.lead v).1
  have aim' : tgt r α c v l = AfterCallPoint r α c b Ξ g := by rw [aim]; unfold AfterCallPoint signalFor; rw [D.column v mg.1]
  have pt := afterCall_point (Ξ := Ξ) D mg
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  have hl : l ∉ O := fun h => by
    have := (V.lead.1 h).1
    rw [aim'] at this; linarith [pt.1]
  obtain ⟨tm, hC⟩ := V.row
  have sp : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → (PartedSpot r α c b b' Ξ l l' O v f).1 = (plc r α c v f).1 := fun hf => (parted_spot_foll D hf).1
  have ff : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → Foll w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1 := fun hf => by rw [sp hf]; exact (D.inner v hf).foll
  have es : ∀ {f} β, Inner w.1.n (plc r α c 0 f).1 → signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) β Ξ f = AfterCallPoint r α c β Ξ f := fun β hf => by
    unfold signalFor AfterCallPoint; rw [sp hf, D.column v hf]
  have own : ∀ {β f}, Mate r α c β f → Own β (PartedSpot r α c b b' Ξ l l' O v f).1 := fun hf => by rw [sp hf.1]; exact (hf.at D v).2
  have out : ∀ {f}, f ∉ O → PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f ∧ PartedAim r α c b b' Ξ l l' O v f = tgt r α c v f := fun h => by
    unfold PartedSpot PartedAim; exact ⟨ite_eq_right h, ite_eq_right h⟩
  obtain ⟨S, Ao⟩ : Serve w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ ∧ Ord w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h
    exfalso
    have h1 := (abs_le.1 (F'.foll g (ff mg.1)).2.1).2
    unfold gap at h1
    rw [(parted_spot_foll D mg.1).2 hg] at h1
    linarith [rowOf_le w.1.col Ξ g]
  have ldl : Leads (PartedSpot r α c b b' Ξ l l' O v) b l := ⟨hb, by rw [(out hl).1]; exact (D.lead v).2⟩
  have top' : PartedSpot r α c b b' Ξ l l' O v l' = (b', Ξ) := by
    rcases A with ⟨h, -⟩ | ⟨h, -⟩
    · by_cases qO : l' ∈ O
      · unfold PartedSpot PartedTop; rw [ite_eq_left qO, ite_eq_right ne.symm, ite_eq_left rfl]
      · rw [(out qO).1, h]
    · unfold PartedSpot PartedTop; rw [ite_eq_left h, ite_eq_right ne.symm, ite_eq_left rfl]
  have same : ∀ {f} {s : ℝ}, Mate r α c b f → 0 ≤ s → s ≤ 1 → tgt r α c v l = onWay b Ξ (AfterCallPoint r α c b Ξ f) s → 1 = s ∧ g = f := fun {f s} hf s0 s1 h => by
    refine ray_one (Ξ := Ξ) tm hb (ff mg.1) (own mg) (ff hf.1) (own hf) one_pos le_rfl s0 s1 ?_
    rw [es b mg.1, es b hf.1, onWay_one, ← h, aim']
  have rest : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ g → tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f) := fun f hf fg => by
    have fO : f ∉ O := fun h => fg (only f h hf)
    have h := (S.foll f (ff hf)).2
    rw [(out fO).1, (out fO).2] at h
    refine h.resolve_right ?_
    rintro ⟨-, -, -, β, q, hq, oq, h1, h2⟩
    have mf : Mate r α c β f := Mate.of D ⟨D.inner v hf, oq⟩
    rw [es β hf] at h1
    rcases Settle.inner_or D.n5 (D.cells 0) q with iq | ⟨β', iq⟩
    · exact inner_of tm (ff iq) β hq.1 hq.2
    rcases D.third iq with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · obtain rfl : β = b := wide_unique D.n5 hq.1 hb hq.2 ldl.2
      rw [(out hl).1, (out hl).2] at h2
      rw [(out hl).1] at h1
      exact fg (same (s := 1) mf zero_le_one le_rfl (by rw [onWay_one, h2, h1])).2.symm
    · have := (sig_point (Ξ := Ξ) D.n5 D.even hq.1 (parted_on_col D mf.1) mf.2 mf.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) _)).2.1
      have h1 : _ = sig w.1.n (palette w.1.col).card β Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f)) := h1
      rw [← h1, top'] at this
      exact lt_irrefl _ this
  have waits : CallRestWait r α c b Ξ g v := ⟨rest, mg, ⟨hi, pl⟩, hi', fall⟩
  -- the leader `l`
  obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, -⟩ := (V.symm D).ray D.symm hl
  have eS : ∀ {f}, Inner w.1.n (plc r α c 0 f).1 → signalFor w.1.col (plc r α c v) b Ξ f = AfterCallPoint r α c b Ξ f := fun hf => by unfold AfterCallPoint signalFor; rw [D.column v hf]
  rw [eS mf.1] at e1 e2
  obtain ⟨-, rfl⟩ := same mf s0' s1' e2
  have walk : CallRestTop r α c b' Ξ l' v → CallRestWalk r α c b b' Ξ l l' g v := fun h1 => by
    refine ⟨waits, fun k hk nk => ?_, ⟨s, ⟨s0, s1⟩, e1, aim'⟩, h1, ?_⟩
    · have kg : k ≠ g := fun h => by rw [h] at nk; exact lt_irrefl _ nk
      have h := (Ao b l ldl).2 g (ff mg.1) (own mg) 1 one_pos le_rfl (by rw [onWay_one, (out hl).2, es b mg.1]; exact aim') k (ff hk.1) (own hk)
        (by rw [sp hk.1, sp mg.1, D.column v hk.1, D.column v mg.1]; exact nk)
      rwa [(out fun h => kg (only k h hk.1)).1] at h
    · obtain ⟨q, qg, hq, h⟩ := low
      exact ⟨q, qg, hq, (rest q hq qg).2.resolve_left h⟩
  rcases A with h | ⟨hl', pos⟩
  · exact .inl (walk ⟨h.1, .inl h.2⟩)
  have under := V.lead.2 hl'
  obtain ⟨-, γ, c0, c1, h⟩ := V.way l' hl'
  have ht : PartedTop r α c b b' Ξ l l' v l' = (b', Ξ) := by unfold PartedTop; rw [ite_eq_right ne.symm, ite_eq_left rfl]
  rw [ht] at h
  rcases c0.eq_or_lt with rfl | c0
  · exact .inl (walk ⟨by rw [h]; unfold partWay; simp, .inr ⟨pos, under⟩⟩)
  refine .inr ⟨⟨?_, under⟩, ⟨?_, pos⟩, waits.uneven D C⟩
  · rw [h]
    refine .mix D.b0' ?_ under c0 c1
    show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
    rw [SevenOver.offs_self]; norm_num
  · have h1 : offs b' (plc r α c v l').1 = offs b' b' + γ * (offs b' (tgt r α c v l').1 - offs b' b') := by rw [h]; exact offs_mix D.b0' _ _ _
    rw [h1, SevenOver.offs_self]
    have := mul_pos c0 pos
    linarith

/-- **These departures are over in time**, for `g` of any colour, girt team or not. -/
theorem CallRestAlone.ends (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (A : CallRestAlone r α c b b' Ξ l l' O v g) (hE : r.EpochsBetween (2 + restEpochs J N) v T) : False := by
  have D := Op.duo
  rcases A with ⟨rest, ⟨hl, aim⟩, h⟩ | ⟨only, aim, low, h⟩
  · obtain ⟨k, hk, kg⟩ := callRay_half D n8 V (D.lead 0).1 g
    obtain ⟨W, L⟩ := CallRestAlone.lane D V dn rest hl aim h ⟨k, hk.1, kg⟩
    exact W.ends Op n8 hH hN hJ C L (epochs_fewer hE (by unfold restEpochs; omega))
  · rcases CallRestAlone.walk D C V dn only aim low h with W | M
    · exact W.ends Op n8 hH hN hJ C hE
    · exact M.ends Op hH hN hJ (epochs_fewer hE (by omega))

/-! ## 8. The smaller residual -/

/-- **`CallRestAlone` holds for no follower that has left downwards**, for either leader: a condition on the state at `v`. -/
def CallRestFree (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → ¬ CallRestAlone r α c β β' Ξ p p' O v g

/-- **In a start that stays open `CallRestFree` holds at every departure**, girt team or not. -/
theorem callRest_free (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (2 + restEpochs J N) v T) :
    CallRestFree r α c b b' Ξ l l' O v := by
  intro β p β' p' g hp hp' ne dn A
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ne rfl
  · exact A.ends Op n8 hH hN hJ C V dn hE
  · exact A.ends Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn hE
  · exact ne rfl

/-- **What is left of case 3 at `v`**, read, for a follower `g` that has left downwards and its leader `l`.
The target of `l` is not the signal point for `g`, and: another follower is under way or rests between `Ξ` and its row; or `l` is in `O`; or `l` or its target is strictly inside and no follower is with its target more than `13/12` under `Ξ`.
Or it is this point, and: another follower is in `O`; or `l'` or its target is strictly inside; or `l'` is in `O` with a target on its base column, and at most one follower of its half is at `Ξ`. -/
theorem callRest_read (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g)
    (h : ¬ CallRestAlone r α c b b' Ξ l l' O v g) (h' : ¬ CallRayAlone r α c b b' Ξ l l' O v g) :
    (tgt r α c v l ≠ signalFor w.1.col (plc r α c v) b Ξ g ∧
      ((∃ f, (Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ g) ∧ ¬ (tgt r α c v f = plc r α c v f ∧ ((plc r α c v f).2 = Ξ ∨ (plc r α c v f).2 = rowOf w.1.col Ξ f))) ∨ l ∈ O ∨
        ((offs b (plc r α c v l).1 < 0 ∨ offs b (tgt r α c v l).1 < 0) ∧ ∀ q, Inner w.1.n (plc r α c 0 q).1 → (plc r α c v q).2 < Ξ - 13 / 12 → Ξ - 13 / 12 ≤ (tgt r α c v q).2))) ∨
    (tgt r α c v l = signalFor w.1.col (plc r α c v) b Ξ g ∧
      ((∃ f ∈ O, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ g) ∨ (offs b' (plc r α c v l').1 < 0 ∨ offs b' (tgt r α c v l').1 < 0) ∨
        ((l' ∈ O ∧ offs b' (tgt r α c v l').1 = 0) ∧ ∃ i, ∀ k, Mate r α c b' k → (plc r α c v k).2 = Ξ → k = i))) := by
  by_cases aim : tgt r α c v l = signalFor w.1.col (plc r α c v) b Ξ g
  swap
  · refine .inl ⟨aim, ?_⟩
    by_contra no
    push Not at no
    obtain ⟨n1, n2, n3⟩ := no
    refine h (.inl ⟨fun f hf fg => n1 f ⟨hf, fg⟩, ⟨n2, aim⟩, ?_⟩)
    by_cases ins : 0 ≤ offs b (plc r α c v l).1 ∧ 0 ≤ offs b (tgt r α c v l).1
    · exact .inr ins
    · refine .inl (n3 ?_)
      by_contra q
      push Not at q
      exact ins q
  refine .inr ⟨aim, ?_⟩
  by_contra no
  push Not at no
  obtain ⟨n1, ⟨n2, n2'⟩, n3⟩ := no
  -- a follower of the half of `l'` is not at `Ξ`
  have low : ∃ q, q ≠ g ∧ Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 ≠ Ξ := by
    by_contra q
    push Not at q
    refine h' ⟨⟨n1, aim⟩, .inl ⟨⟨n2, n2'⟩, fun i => ?_⟩⟩
    obtain ⟨k, hk, ki⟩ := callRay_half D n8 V (D.lead' 0).1 i
    refine ⟨k, ki, hk, q k (fun kg => ?_) hk.1⟩
    rw [kg] at hk
    exact D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (parted_on_col D dn.2.1.1.1) dn.2.1.1.2 hk.2)
  refine h (.inr ⟨n1, aim, low, ?_⟩)
  by_cases hl' : l' ∈ O
  · refine .inr ⟨hl', n2'.lt_of_ne fun q => h' ⟨⟨n1, aim⟩, .inl ⟨⟨n2, n2'⟩, fun i => ?_⟩⟩⟩
    obtain ⟨k, h1, h2, h3⟩ := n3 ⟨hl', q.symm⟩ i
    exact ⟨k, h3, h1, h2⟩
  · left
    obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, -⟩ := V.ray D hl'
    have eS : signalFor w.1.col (plc r α c v) b' Ξ f = AfterCallPoint r α c b' Ξ f := by unfold AfterCallPoint signalFor; rw [D.column v mf.1]
    rw [eS] at e1 e2
    have pt := (afterCall_point (Ξ := Ξ) D.symm mf).1
    rw [e1, parted_offs_ray D.b0'] at n2
    rw [e2, parted_offs_ray D.b0'] at n2'
    have z1 : s = 0 := by nlinarith
    have z2 : s' = 0 := by nlinarith
    rw [e1, e2, z1, z2, onWay_zero]; exact ⟨rfl, rfl⟩

/-- **The residual**: `CallRayLeft` of task 7925, with `CallRestFree` at the departure. -/
def CallRestLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v

/-- **Containment**: the new residual implies the one of task 7925. -/
theorem CallRestLeft.old (h : CallRestLeft r α c b b' H Ξ a e l l' s t T) : CallRayLeft r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6⟩

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls and `CallRestLeft` holds. -/
theorem callRest_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallRestLeft r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  have hE₂ : r.EpochsBetween (2 + restEpochs J N) q T :=
    epochs_earlier (qu.trans hu) (epochs_fewer hE (by unfold SevenLastManyEightAligned.lateEpochs darkEpochs; omega))
  have hE₃ : r.EpochsBetween (1 + restEpochs J N) q T := epochs_fewer hE₂ (by omega)
  have hE₄ : r.EpochsBetween (restEpochs J N) q T := epochs_fewer hE₃ (by omega)
  have P := parted_state_of_off Op hH hN hJ C W' hE₄
  refine .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, _, E, ⟨W.after, qu⟩, P, W', ⟨callRay_free Op n8 hH hN hJ C W' hE₃, ?_⟩, callRest_free Op n8 hH hN hJ C W' hE₂⟩
  by_cases girt : ∀ θ, H - 1 / 4 < θ → ¬ LooseGuards r α c θ a q
  · exact .inl girt
  push Not at girt
  obtain ⟨θ, hθ, G⟩ := girt
  exact (partedCalls_rest Op hH hN hJ C P W' h3.2 hE₄).imp id (Or.imp id (Or.imp (fun ⟨β, p, g, k1, k2, k3⟩ => ⟨β, p, g, k1, ⟨k2, callRay_single Op hH hN hJ C W' h3.2 hθ G k1 k2.1.2.1 k2.2.1 hE₄⟩, k3⟩) id))

/-- **The join, from a rest**, `n ≥ 8`: as `callRay_over_or_never`, with `CallRestLeft` in place of `CallRayLeft`. -/
theorem callRest_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallRestLeft r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callRay_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callRest_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallRest
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
