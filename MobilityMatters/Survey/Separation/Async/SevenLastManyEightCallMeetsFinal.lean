module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCallMeetsLast

/-!
# Even teams, C1 with three or more colours: the final phase after the last call

Hub task 8152, after 8138 (`SevenLastManyEightCallMeetsLast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result on item (1): if the final phase is read at the first time `t'` of `CallMeetsLastNext`, the start is over in time, unless a follower is called lower than its row or `CallMeetsFinalLeft`, a condition on the one state at `t'`, holds.
Whether the start is over in time from `CallMeetsFinalLeft` is OPEN, and items (2), (3) and (4) of the task are OPEN.**

## The result, inside `Cast`

`Ξ` is the common height of the service; `l`, `l'` lead the halves of `b`, `b'`.  At `t'` a view fits a final phase of a level from `Ξ - 1/3` to `Ξ + 1/4` (`CallMeetsLastFinal`), for the first time after the last call.  Let no follower have a target lower than its row (not `CallMeetsLastSunk`).

* **(A) A leader is strictly inside.**  Then all followers that are within `1/4` of their rows are exactly on them (`callMeetsFinal_on_rows`), and they rest.  A leader has an *ordinary way* (`CallMeetsFinalWay`) if it is strictly inside, its way has no signal point for a wrong row, and its place and target are at a height from
  `Ξ - 1/3` to `Ξ`; or if it is, with its target, on its base column or outside.  With ordinary ways of both leaders no follower gets a new target (`callMeetsFinal_stay`), every good view of a leader is a final view of the level `Ξ` (`callMeetsFinal_seen`), and it goes towards `(b, Ξ)`; a bad look takes it level and outwards.
  So after at most `J + 1` epochs no leader is strictly inside (`callMeetsFinal_away`).
* **(B) No leader is strictly inside**, nor its target, and every follower is on its row or off it as a true caller, by at most `1/4` (`SevenHaltSix.Fit`): the start is over in time, by `SevenHaltSix.hold_of` and `SevenHaltSix.over_of_fit` (`callMeetsFinal_rim`).
* **What is left, `CallMeetsFinalLeft`**: some follower is at a height that `Fit` does not allow, or some leader has no ordinary way.  In words (`CallMeetsFinalLeft.cases`): a follower off its row that is not a true caller there; or a leader exactly on its base column with its target strictly inside; or a leader strictly inside
  whose way has a point that is not quiet, or whose place or target is not at a height from `Ξ - 1/3` to `Ξ`.
* **The step holds for both kinds of start** of task 8138, also for `CallMeetsDropCore`, where the other two patterns stay possible at `t'` (`callMeetsFinal_next` with any `d`).

`CallMeetsLastFinal` leaves the colours of the viewer and of the leaders free.  A follower far from its row can only be the viewer, shown with a colour that is not its own.  Nothing is said here about whether such a viewer looks at `t'`.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame`.  *Open* is `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what is concluded from Open says "or the start is over up to `T`".  *Now* is `ht : t ≤ T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the
leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`; *One* is only `hJ : 1 ≤ Jδ/α`.  *Eight* is `n8 : 8 ≤ n`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F` (in the joins).  *Off* is `V : PartedOff` at `v` with the set `O`; *Down* is `dn : PartedCallsDown` for `g`; *Exact* is
`A : CallHitLeftExact`.  *Base* is `K : CallMeetsLeftBase`; *Ex* is `ex : CallMeetsLeftEx`; *Top* is `P : CallMeetsServeTop`; *High* is `CallMeetsLastHigh`; *Floor* is the floor `Ξ - 2κ - 1` for all followers.  *Final* is `B : CallMeetsLastFinal`.  *State* is `S : CallMeetsFinalState` (all followers rest on their rows, both leaders have
ordinary ways).  *Some* is `ig` (`g` is a follower).  *Not out* is `no` (not both leaders are `Rim`: on the base column or outside, with the target).  *View* is `h : Team`, `hc : Cells`, `ho` (`n` even) for one configuration `x`; *Rows* is `rows` (all followers are on their rows).  *Beside* is `ex` (beside every robot some follower is exactly on its row).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`callMeetsFinal_left`** | Final, `falls` (no target is above the place), `no` (not `CallMeetsLastSunk`), Beside at `t`, Open, Eight, Low, Sizes, Cast, `callMeetsFinalEpochs` epochs from `t` | PROVED here, over time: `CallMeetsFinalLeft` at `t` |
| **`callMeetsFinal_next`** | `Z : CallMeetsAloneNone`, `L : CallMeetsAloneLast`, Base, High for `l` at `s`, `on` (all followers but `z`, `y`, `y'` are exactly on their rows), `hd` (with `d` there is no `y'`), Open, Eight, Low, Sizes, Cast, `callMeetsFinalMore` epochs from `s` | PROVED here, over time: `CallMeetsFinalNext` |
| `CallMeetsFinalNext.left` | `h : CallMeetsFinalNext` with `d` true | PROVED here: at the first time `CallMeetsLastSunk`, or the final phase with `CallMeetsFinalLeft` |
| `CallMeetsFinalLeft.cases` | `L : CallMeetsFinalLeft`, Final, Duo at `t` | PROVED here, one state: the cases in words |
| **`callMeetsFinal_core`** | `K : CallMeetsLeftCore`, Ex, Top, High for `l`, Floor at `s`, Open, Eight, Low, Sizes, Cast, `callMeetsServeEpochs` epochs from `s` to `T₁` and `callMeetsFinalMore` from `T₁` to `T` | PROVED here, over time: `CallMeetsAloneNone`, then `CallMeetsFinalNext` with `d` true |
| **`callMeetsFinal_dropCore`** | `K : CallMeetsDropCore`, and the same | PROVED here, over time: `CallMeetsAloneNone`, then `CallMeetsFinalNext` with `d` false; or `CallMeetsServeReads` with `CallMeetsDropFits` |
| **`callMeetsFinal_away`** | State at `s`, Open, Eight, One, Some, `v ≤ T`, `J + 1` epochs from `s` to `v` | PROVED here, over time: State with both leaders `Rim` at a time up to `v` |
| `callMeetsFinal_comes` | Open, Eight, One, Some, `v ≤ T`, `J + 1` epochs from `s` to `v`, State and Not out from `s` to `v` | PROVED here, over time: `l'` is `Rim` at `v` |
| **`callMeetsFinal_rim`** | Open, Eight, Low, Sizes, Cast, `tm : Team` at some time `s`, `F` (places and targets of all followers are `Fit`) and `Rim` for both leaders at `t`, `haltEpochs` epochs from `t` | PROVED here, over time: impossible, so the start is over; by the theorems of `SevenHaltSix` |
| `CallMeetsFinalState.next`, `CallMeetsFinalState.lead_next` | State, Open, Now, Eight, Some, Not out | PROVED here, one event: State at `t + 1`; for `l'` an ordinary way, `Rim` is kept, and less is left to go |
| `CallMeetsFinalState.look` | State, Open, Now, Eight, Some, `hq`, `hin`, `high` (the leader `p` is strictly inside and not lower than `Ξ - 1/3`), `hl` (`l'` looks) | PROVED here, one look |
| `CallMeetsFinalState.inside` | State, Duo, Not out | PROVED here, one state: a leader is strictly inside, and each such leader is at a quiet point and not lower than `Ξ - 1/3` |
| `CallMeetsFinalWay.move` | `W : CallMeetsFinalWay`, `hb` (`b' ≠ 0`), `g0`, `g1`, `e1`, `e2` (a part `γ` of the way is made) | PROVED here, one move |
| `callMeetsFinal_on_rows` | Final, Duo, Beside, `hq`, `hin` (a leader is strictly inside), `hf` (`f` is a follower), `near` (`f` is within `1/4` of its row) | PROVED here, one state: `f` is exactly on its row |
| `callMeetsFinal_seen` | View, Eight, `hp` (`p` leads), `hq`, `hin`, `high` (the leader `q` is strictly inside and not lower than `X - 1/3`), Rows, `hS` (a good view of `p`) | PROVED here, one view: it is a final view of the level `X` |
| `callMeetsFinal_stay` | View, Eight, `hW`, `hH` (no waiting line, no home line), `hq`, `hin` (a leader is strictly inside), `quiet` (each such leader is at a quiet point and not lower than `X - 1/3`), Rows, `hi` (`i` is a follower), `hT` (its look) | PROVED here, one look: its height stays |
| `callMeetsFinal_go` | View, Eight, `hH`, `hW`, `ins` (no leader is outside), `hp`, `ha`, `hI` (a final view of the leader `p`), `hT` (its look) | PROVED here, one look: towards `(b, X)`, or along the base column |
| `callMeetsFinal_pot` | `hb` (`b ≠ 0`), `hρ` (`0 < ρ`), `hin`, `hy` (inside, not above `X`), `g0`, `far` (the move is at least `ρ` long) | PROVED here, geometry |
| **`callMeetsFinal_exact`** | Open, Eight, Low, Sizes, Cast, Off, Down, Exact, `callMeetsEpochs` epochs from `v` to `T₀`, `callMeetsServeEpochs` to `T₁`, `callMeetsFinalMore` to `T` | PROVED here, over time: `CallMeetsFinalAfter` |
| `callMeetsFinal_all` | Open, Eight, Low, Sizes, Cast, Off, the same epochs | PROVED here, over time: `CallMeetsFinalAll` |
| **`callMeetsFinal_over_or`** | Duo, Eight, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, two epochs from `s` to `v`, `callMeetsFinalJoin` epochs from `v` to `T` | PROVED here, over time: over, or `CallMeetsFinalRest` |
| **`callMeetsFinal_over_or_never`** | Duo, Eight, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs from `s` | PROVED here, over time: over, or what is left in task 8138 with `CallMeetsFinalRest` in place of `CallMeetsLastRest` |
| `CallMeetsFinalNext.old`, `CallMeetsFinalStates.old`, `CallMeetsFinalAfter.old`, `CallMeetsFinalAll.old`, `CallMeetsFinalRest.old` | `h` (the new condition) | PROVED here: **containment** in the conditions of task 8138 |
| `CallMeetsFinalState.symm` | State | PROVED here: the leaders exchanged |
| `CallMeetsFinalPot`, `CallMeetsFinalWay`, `CallMeetsFinalNear`, `CallMeetsFinalState`, `CallMeetsFinalLeft`, `CallMeetsFinalNext`, `CallMeetsFinalStates`, `CallMeetsFinalAfter`, `CallMeetsFinalAll`, `CallMeetsFinalRest`, `callMeetsFinalEpochs`, `callMeetsFinalMore`, `callMeetsFinalJoin` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`CallMeetsFinalLeft` at the first time** (rest of item (1)): a follower off its row that is not a true caller there (it is shown with a foreign colour, or it calls only a foreign colour of a leader); a leader exactly on its base column with its target strictly inside; a leader strictly inside whose way has a point that is
  not quiet, or whose place or target is not at a height from `Ξ - 1/3` to `Ξ`.  It is not shown that an admitted run reaches such a state, nor that none does.
* **`CallMeetsLastSunk`** at the first time, a follower called lower than its row; and, from `CallMeetsDropCore`, **`CallMeetsLastLower`** and **`CallMeetsLastHome`** (item (2)).
* **`CallMeetsServeReads` with `CallMeetsDropFits`** (item (3)).
* **Whether an admitted run reaches the exact hit** (item (4)).
* The other parts of the residual of task 8138, which `CallMeetsFinalRest` keeps (`OldMove`, `PartedState`, `CallRayRest` and the conditions of the departure), and what `callMeetsFinal_over_or_never` leaves beside it: `LeaderLeft` and `EightLeft`.
* `n = 6`, odd teams, the correctness of the whole program, and the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyEightCallMeetsFinal

open SevenLastManyEightCallMeetsLast
open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenSeenService (halfOf)
open SevenOver (HomeX WaitX)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point)
open SevenLastBadInside (Shown others_of sigOf_eq)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastManyEightLook (Cast Sides Sinks mix_ge mix_le Foe Kin)
open SevenLastManyEightLoose
open SevenLastManyEightParted
open SevenLastManyEightPartedCalls
open SevenLastManyEightAfterCall
open SevenLastManyEightCallRay
open SevenLastManyEightCallRest
open SevenLastManyEightCallLast
open SevenLastManyEightCallHit
open SevenLastManyEightCallHitLeft
open SevenLastManyEightCallMeets
open SevenLastManyEightCallMeetsLeft
open SevenLastManyEightCallMeetsDrop
open SevenLastManyEightCallMeetsServe
open SevenLastManyEightCallMeetsAlone
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightMove (shown_eq)
open SevenReturns (sign_sq offs_end)
open SevenRowGroups (ne_zero offs_base fol_iff at_col)
open SevenOver (part_fst part_snd)
open SevenSeenInside (seenBy)
open SevenLastInsideOld (row_under ray_of_final ray_of_reach)
open SevenLastCross (half_other)
open SevenSeenService (mem_half)
open SevenLooseHalt (ne_of)
open SevenLooseInner (row_ex)
open SevenHaltSix (Rim Field Fit rim_base base_of_offs held_fit hold_of over_of_fit haltEpochs)
open SevenLastFalls (gap_eq)
open SevenLastAloneRest (same_fst)
open SevenLastManyEightLoose (one_signal)

/-! ## 1. One view -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ X : ℝ} {i p q : Fin n} {z : ℝ × ℝ}

/-- **A good view of a leader while a leader `q` is strictly inside**, not lower than `X - 1/3`, and all followers are on their rows for `X`: it is a final view of the level `X`. -/
theorem callMeetsFinal_seen (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hp : Leads x b p) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0) (high : X - 1 / 3 ≤ (x q).2)
    (rows : ∀ j, Foll n (x j).1 → gap col x X j = 0) (hS : Snd col x p) : ∃ a ∈ palette col, InFinal n (palette col) (seenBy col x p a) X := by
  obtain ⟨a, ha, -, X', hX⟩ := id hS
  have hX : InService n (palette col) (seenBy col x p a) X' ∨ InFinal n (palette col) (seenBy col x p a) X' := hX
  have rr : ∀ Y j, rowOf col Y j = Y - ((rk (palette col) (col j) : ℝ) + 1 / 2) := fun _ _ => rfl
  have r0 : ∀ j, Foll n (x j).1 → (x j).2 = rowOf col X j := fun j hj => sub_eq_zero.1 (rows j hj)
  have mem : ∀ j, (x j, if j = p then a else col j) ∈ seenBy col x p a := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨j, hj, -, -⟩ := half_other h ho n8 hp.1 p p
  obtain ⟨j', hj', jj, -⟩ := half_other h ho n8 hp.1 j j
  obtain ⟨j1, j2⟩ := mem_half.1 hj
  obtain ⟨j1', j2'⟩ := mem_half.1 hj'
  rcases hX with hX | hX
  swap
  · have k := (ray_of_final h hc ho hp hq hin hX).1 j j1
    have k : (x j).2 - rowOf col X' j = 0 := k
    have e1 := r0 j j1
    rw [rr] at k e1
    obtain rfl : X' = X := by linarith
    exact ⟨a, ha, hX⟩
  have hqX := (ray_of_reach h hc ho hq hin hp (hX.2.2 b' hq.1 _ (mem q) hq.2)).2.2
  have cases : ∀ k, Foll n (x k).1 → X' = X ∨ ∃ β y, Leads x β y ∧ Own β (x k).1 ∧ row X' (rk (palette col) (col k)) < (x k).2 ∧ x y = sig n (palette col).card β X' (x k).1 (rk (palette col) (col k)) := fun k hk => by
    have e1 := r0 k hk
    have lo := row_under X col k
    rcases hX.2.1 _ (mem k) hk with (h1 | h1) | ⟨β, hβ, o, ⟨h1, -⟩, y, hy, wy, h2⟩
    · have h1 : (x k).2 = X' := h1
      linarith
    · have h1 : (x k).2 = row X' (rk (palette col) (if k = p then a else col k)) := h1
      rw [ite_eq_right (ne_of h hk hp)] at h1
      have h1 : (x k).2 = rowOf col X' k := h1
      rw [rr] at h1 e1
      exact .inl (by linarith)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hy
      have h1 : row X' (rk (palette col) (if k = p then a else col k)) < (x k).2 := h1
      have h2 : x y = sig n (palette col).card β X' (x k).1 (rk (palette col) (if k = p then a else col k)) := h2
      rw [ite_eq_right (ne_of h hk hp)] at h1 h2
      exact .inr ⟨β, y, ⟨hβ, wy⟩, o, h1, h2⟩
  have eX : X' = X := by
    rcases cases j j1 with k | ⟨β, y, ly, o, -, k⟩
    · exact k
    rcases cases j' j1' with k' | ⟨β', y', ly', o', -, k'⟩
    · exact k'
    obtain rfl := own_unique hp.1 ly.1 (h.onCol j1) j2 o
    obtain rfl := own_unique hp.1 ly'.1 (h.onCol j1') j2' o'
    obtain rfl := h.lead_one ly ly'
    exact absurd (h.foll_inj j1 j1' (one_signal (x := x) hp.1 (h.onCol j1) (h.onCol j1') j2 j2' j1 j1' (rk_pos (mem_palette _ _)) (rk_le _ _) (rk_pos (mem_palette _ _)) (rk_le _ _) (k.symm.trans k')).2).symm jj
  subst eX
  have right : ∀ y ∈ seenBy col x p a, Foll n y.1.1 → Right (palette col) X' y := by
    intro y hy hF
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
    have hF : Foll n (x k).1 := hF
    show (x k).2 = row X' (rk (palette col) (if k = p then a else col k))
    rw [ite_eq_right (ne_of h hF hp)]
    exact r0 k hF
  have zero : ∀ y ∈ seenBy col x p a, Foll n y.1.1 → off (palette col) X' y = 0 := fun y hy hF => sub_eq_zero.2 (right y hy hF)
  exact ⟨a, ha, fun y hy hF => ⟨by rw [zero y hy hF, abs_zero]; norm_num, fun h1 => absurd (zero y hy hF) h1⟩,
    fun β hβ y hy hw => .inr (.inr (.inr ⟨right, .inl (hX.2.2 β hβ y hy hw)⟩))⟩

/-- **Nobody is called** while a leader is strictly inside, each leader strictly inside is at a quiet point not lower than `X - 1/3`, and all followers are on their rows for `X`. -/
theorem callMeetsFinal_stay (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H) (hq : Leads x b' q) (hin : offs b' (x q).1 < 0)
    (quiet : ∀ β y, Leads x β y → offs β (x y).1 < 0 → SevenRowGroups.Quiet e col β X (x y) ∧ X - 1 / 3 ≤ (x y).2)
    (rows : ∀ j, Foll n (x j).1 → gap col x X j = 0) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z.2 = (x i).2 := by
  rcases SevenSeenService.foll_look h hW hH hi hT with rfl | home | ⟨β, y, hy, hio, Y, k, k1, k2, hs, hg, -, z1, z2⟩
  · rfl
  · rw [home b' q hq, offs_base (ne_zero h.n5 ho hq.1)] at hin; exact absurd hin (lt_irrefl _)
  obtain ⟨s1, s2, -, -⟩ := sig_point (κ := (palette col).card) (Ξ := Y) h.n5 ho hy.1 (h.onCol hi) hio hi k1 k2
  rw [← hs] at s1 s2
  obtain ⟨qu, high⟩ := quiet β y hy s1
  have hj := (fol_iff h.n5 hc).2 (inner_of h hi)
  have ec := at_col h.n5 hc hj
  obtain ⟨j, hj', ji, -⟩ := half_other h ho n8 hy.1 i i
  obtain ⟨j1, j2⟩ := mem_half.1 hj'
  have g0 : (x j).2 - rowOf col X j = 0 := rows j j1
  have eY : Y = X := by
    rcases hg j j1 j2 ji with h1 | h1
    · have := row_under X col j
      linarith
    · have e1 : rowOf col Y j = Y - (rk (palette col) (col j) + 1 / 2) := rfl
      have e2 : rowOf col X j = X - (rk (palette col) (col j) + 1 / 2) := rfl
      linarith
  subst eY
  rw [hs, ec] at qu
  rw [ec] at hio
  have ek := qu.right h.n5 ho hy.1 hj hio k1 k2
  subst ek
  have z1 : rowOf col Y i ≤ z.2 := z1
  have : (x i).2 - rowOf col Y i = 0 := rows i hi
  linarith

/-- **Where a leader `p` goes at a final view** while all followers are on their rows for `X` and a leader is strictly inside: from inside towards `(b, X)`, by at least `ρ` or to it; from its base column along it. -/
theorem callMeetsFinal_go {a : Fin m} (h : Team x col e) (hc : Cells x e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ H, WaitX x H) (ins : ∀ β y, Leads x β y → offs β (x y).1 ≤ 0) (hp : Leads x b p)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x p a) X) (hT : Turn col x p ρ z) :
    ((x p).1 = b ∧ z.1 = b) ∨ ((x p).1 ≠ b ∧ ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ z = partWay (x p) (b, X) γ ∧ (γ = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x p) z)) := by
  have hout : ∀ β y, Leads x β y → ¬ Outside β (x y).1 := fun β y hy => SevenHaltSix.not_outside (ne_zero h.n5 ho hy.1) (ins β y hy)
  obtain ⟨zt, γ, g0, g1, e1, e2, h1⟩ := SevenSeenOver.lead_go h ho hp hT hH hW hout ha hI (row_ex h hc (by omega) ho hp hI)
  by_cases h0 : (x p).1 = b
  · have h2 : zt.1 = b := by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1]
    exact .inl ⟨h0, by rw [e1, part_fst, h2, h0]; ring⟩
  · obtain ⟨-, rfl⟩ := h1.resolve_right fun h => h0 h.1
    exact .inr ⟨h0, γ, g0, g1, e1, e2⟩

end view

/-- What is left of the way of a leader to `(b, X)`, as a sum of the two distances. -/
def CallMeetsFinalPot (b X : ℝ) (z : ℝ × ℝ) : ℝ := -offs b z.1 + (X - z.2)

/-- A move of at least `ρ` towards `(b, X)` makes it smaller by `ρ`. -/
theorem callMeetsFinal_pot {b X ρ γ : ℝ} {y : ℝ × ℝ} (hb : b ≠ 0) (hρ : 0 < ρ) (hin : offs b y.1 ≤ 0) (hy : y.2 ≤ X) (g0 : 0 ≤ γ) (far : ρ ^ 2 ≤ Service.sqDist y (partWay y (b, X) γ)) :
    CallMeetsFinalPot b X (partWay y (b, X) γ) ≤ CallMeetsFinalPot b X y - ρ := by
  unfold CallMeetsFinalPot
  have e1 : offs b (partWay y (b, X) γ).1 = offs b y.1 + γ * (0 - offs b y.1) := by rw [part_fst, offs_mix hb, offs_base hb]
  have e2 : Service.sqDist y (partWay y (b, X) γ) = (γ * (-offs b y.1)) ^ 2 + (γ * (X - y.2)) ^ 2 := by
    unfold Service.sqDist
    rw [part_fst, part_snd, offs_end hb]
    have := sign_sq hb
    linear_combination (-(γ ^ 2 * (y.1 - b) ^ 2)) * this
  rw [e1, part_snd]
  have A : 0 ≤ γ * (-offs b y.1) := mul_nonneg g0 (by linarith)
  have B : 0 ≤ γ * (X - y.2) := mul_nonneg g0 (by linarith)
  have key : ρ ≤ γ * (-offs b y.1) + γ * (X - y.2) := by
    by_contra lt
    rw [not_le] at lt
    rw [e2] at far
    nlinarith [mul_nonneg A B]
  linarith

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ h β x : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g g' f k p y y' z : Fin w.1.n} {a : Fin w.1.m} {s t T N J v M : ℕ} {O : Finset (Fin w.1.n)}

/-! ## 2. The way of a leader -/

/-- **An ordinary way** of a leader `p` in the final phase of the level `Ξ`, a condition on its place and target at `t`: it is on its base column or outside, and so is its target (outside if the place is); or it is strictly inside, its way has only quiet points, and place and target are at a height
from `Ξ - 1/3` to `Ξ`.  A point is quiet if it is not a signal point for a wrong row. -/
def CallMeetsFinalWay (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (β Ξ : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop :=
  Rim r α c β p t ∨ offs β (plc r α c t p).1 < 0 ∧ SevenRowGroups.Calm e w.1.col β Ξ (plc r α c t p) (tgt r α c t p) ∧ (Ξ - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Ξ) ∧ Ξ - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ Ξ

/-- `p` has at most `x` left to go, or it does not go to a point strictly inside. -/
def CallMeetsFinalNear (r : SepERun (axesAt δ) program w.1 w.junk) (α c β Ξ : ℝ) (p : Fin w.1.n) (x : ℝ) (t : ℕ) : Prop :=
  Rim r α c β p t ∨ 0 ≤ offs β (tgt r α c t p).1 ∨ CallMeetsFinalPot β Ξ (tgt r α c t p) ≤ x

/-- **The state in case (A)**: all followers rest exactly on their rows, and both leaders have ordinary ways. -/
structure CallMeetsFinalState (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' Ξ : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  rest : ∀ i, Inner w.1.n (plc r α c 0 i).1 → tgt r α c t i = plc r α c t i ∧ gap w.1.col (plc r α c t) Ξ i = 0
  way : CallMeetsFinalWay r α c e b Ξ l t
  way' : CallMeetsFinalWay r α c e b' Ξ l' t

theorem CallMeetsFinalState.symm (S : CallMeetsFinalState r α c e b b' Ξ l l' t) : CallMeetsFinalState r α c e b' b Ξ l' l t := ⟨S.rest, S.way', S.way⟩

/-- A move along an ordinary way. -/
theorem CallMeetsFinalWay.move {γ : ℝ} (W : CallMeetsFinalWay r α c e b' Ξ l' t) (hb : b' ≠ 0) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (e1 : plc r α c (t + 1) l' = partWay (plc r α c t l') (tgt r α c t l') γ) (e2 : tgt r α c (t + 1) l' = tgt r α c t l') :
    CallMeetsFinalWay r α c e b' Ξ l' (t + 1) ∧ (Rim r α c b' l' t → Rim r α c b' l' (t + 1)) := by
  have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
    rw [e1]; exact offs_mix hb _ _ _
  have rim : Rim r α c b' l' t → Rim r α c b' l' (t + 1) := fun ⟨R1, R2, R3⟩ => by
    unfold Rim
    rw [e2]
    refine ⟨by rw [e3]; exact mix_ge g0 g1 R1 R2, R2, fun h => ?_⟩
    by_contra h4
    have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
    have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
    rw [e3, h5, h6] at h
    simp at h
  refine ⟨?_, rim⟩
  rcases W with R | ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩
  · exact .inl (rim R)
  by_cases neg : offs b' (plc r α c (t + 1) l').1 < 0
  · have e4 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1, part_snd]
    refine .inr ⟨neg, by rw [e1, e2]; exact h2.move g0 g1, by rw [e4]; exact ⟨mix_ge g0 g1 h3 h5, mix_le g0 g1 h4 h6⟩, by rw [e2]; exact ⟨h5, h6⟩⟩
  · rw [not_lt] at neg
    have k : 0 < offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1 := by
      by_contra k
      rw [not_lt] at k
      have := mul_nonpos_of_nonneg_of_nonpos g0 k
      linarith
    have k' : offs b' (plc r α c (t + 1) l').1 ≤ offs b' (tgt r α c t l').1 := by
      rw [e3]; nlinarith
    exact .inl ⟨neg, by rw [e2]; exact neg.trans k', fun h => by rw [e2]; exact h.trans_le k'⟩

/-- **One look of a leader `l'` in case (A)**, some leader being strictly inside. -/
theorem CallMeetsFinalState.look (S : CallMeetsFinalState r α c e b b' Ξ l l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (ig : Inner w.1.n (plc r α c 0 g).1) (hq : Leads (plc r α c t) β p) (hin : offs β (plc r α c t p).1 < 0)
    (high : Ξ - 1 / 3 ≤ (plc r α c t p).2) (hl : r.Looks t l') :
    CallMeetsFinalWay r α c e b' Ξ l' (t + 1) ∧ (Rim r α c b' l' t → Rim r α c b' l' (t + 1)) ∧
      (Rim r α c b' l' (t + 1) ∨ 0 ≤ offs b' (tgt r α c (t + 1) l').1 ∨ CallMeetsFinalPot b' Ξ (tgt r α c (t + 1) l') ≤ CallMeetsFinalPot b' Ξ (plc r α c t l') - δ / α) := by
  have D := Op.duo
  have hρ := D.step_pos
  obtain ⟨-, ep, hT⟩ := D.look hl
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ => absurd (hH.2.1 β p hq).1.1 (not_le.2 hin)
  have rows : ∀ j, Foll w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) Ξ j = 0 := fun j _ hj => (S.rest j (D.inner 0 hj)).2
  have fin : Rim r α c b' l' (t + 1) → CallMeetsFinalWay r α c e b' Ξ l' (t + 1) ∧ (Rim r α c b' l' t → Rim r α c b' l' (t + 1)) ∧
      (Rim r α c b' l' (t + 1) ∨ 0 ≤ offs b' (tgt r α c (t + 1) l').1 ∨ CallMeetsFinalPot b' Ξ (tgt r α c (t + 1) l') ≤ CallMeetsFinalPot b' Ξ (plc r α c t l') - δ / α) := fun R => ⟨.inl R, fun _ => R, .inl R⟩
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · have ins := SevenLooseHalt.inside_of D hS
    have tm := team_le D ins
    have rows' : ∀ j, Foll w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) Ξ j = 0 := fun j hj => rows j hj (inner_of tm hj)
    obtain ⟨d, hd, hI⟩ := callMeetsFinal_seen tm (D.cells t) D.even n8 (D.lead' t) hq hin high rows' hS
    rcases callMeetsFinal_go tm (D.cells t) D.even n8 nh (Op.no_wait ht) ins (D.lead' t) hd hI hT with ⟨h1, h2⟩ | ⟨h1, γ, g0, g1, e1, e2⟩
    · exact fin (rim_base D.b0' (by rw [ep]; exact h1) h2)
    have neg : offs b' (plc r α c t l').1 < 0 := lt_of_le_of_ne (ins b' l' (D.lead' t)) fun h => h1 (base_of_offs D.b0' h)
    obtain ⟨-, h2, ⟨h3, h4⟩, -⟩ := (S.way').resolve_left fun R => absurd R.1 (not_le.2 neg)
    obtain ⟨-, -, disc, -⟩ := ray_of_final tm (D.cells t) D.even (D.lead' t) (D.lead' t) neg hI
    have cm := SevenRowGroups.calm_home D.b0' h2.start (.inr disc)
    have cm' : SevenRowGroups.Calm e w.1.col b' Ξ (plc r α c t l') (tgt r α c (t + 1) l') := fun u u0 u1 => by
      have := cm (u * γ) (mul_nonneg u0 g0) (by nlinarith)
      rw [e1]
      rwa [show partWay (plc r α c t l') (partWay (plc r α c t l') (b', Ξ) γ) u = partWay (plc r α c t l') (b', Ξ) (u * γ) from Prod.ext (by simp only [part_fst]; ring) (by simp only [part_snd]; ring)]
    have e4 : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 + γ * (Ξ - (plc r α c t l').2) := by rw [e1, part_snd]
    refine ⟨.inr ⟨by rw [ep]; exact neg, by rw [ep]; exact cm', by rw [ep]; exact ⟨h3, h4⟩, by rw [e4]; exact ⟨mix_ge g0 g1 h3 (by linarith), mix_le g0 g1 h4 le_rfl⟩⟩, fun R => absurd R.1 (not_le.2 neg), ?_⟩
    rcases e2 with rfl | e2
    · refine .inr (.inl ?_)
      rw [e1, part_fst, offs_mix D.b0', offs_base D.b0']; linarith
    · rw [e1] at e2
      rw [e1]
      exact .inr (.inr (callMeetsFinal_pot D.b0' hρ neg.le h4 g0 e2))
  · by_cases R : Rim r α c b' l' t
    · exact fin (SevenLastMono.rim_quiet D R ⟨nh, hS⟩)
    obtain ⟨neg, h2, ⟨h3, h4⟩, -⟩ := (S.way').resolve_left R
    have hg : (plc r α c t g).2 ≤ Ξ - 3 / 2 := by
      have h5 : (plc r α c t g).2 - rowOf w.1.col Ξ g = 0 := (S.rest g ig).2
      linarith [row_under Ξ w.1.col g]
    have lev : (tgt r α c (t + 1) l').2 = (plc r α c t l').2 ∧ offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c (t + 1) l').1 := by
      rcases callMeetsLeft_bad (Ξ := Ξ) Op ht hl nh hS ig (by linarith) with ⟨h5, -⟩ | ⟨h5, -⟩ | h5 | ⟨-, h5⟩
      · linarith
      · linarith
      · exact h5
      · linarith
    refine ⟨.inr ⟨by rw [ep]; exact neg, by rw [ep]; exact SevenRowGroups.calm_out D.b0' h2.start ((min_le_right _ _).trans lev.2) fun _ => .inl lev.1, by rw [ep]; exact ⟨h3, h4⟩, by rw [lev.1]; exact ⟨h3, h4⟩⟩, fun h => absurd h R, ?_⟩
    rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H, hH, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, W, -, hW, t', γ, g0, g1, hz, hd, hG⟩
    · exact absurd ⟨H, hH⟩ nh
    · exact absurd h (Op.no_wait ht)
    · exact absurd h hS
    rcases SevenMixed.goes_far D.b0' hρ hG g0 g1 neg.le hz hd with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
    · exact .inr (.inl (by linarith))
    · refine .inr (.inr ?_)
      unfold CallMeetsFinalPot
      linarith [lev.1]
    · have := hW g (D.inner t ig)
      have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
      linarith [lev.1]

/-- While not both leaders are on their base columns or outside, some leader is strictly inside, at a quiet point and not lower than `Ξ - 1/3`. -/
theorem CallMeetsFinalState.inside (S : CallMeetsFinalState r α c e b b' Ξ l l' t) (D : Duo r α c e b b' l l') (no : ¬ (Rim r α c b l t ∧ Rim r α c b' l' t)) :
    (∃ β p, Leads (plc r α c t) β p ∧ offs β (plc r α c t p).1 < 0) ∧ ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 < 0 → SevenRowGroups.Quiet e w.1.col β Ξ (plc r α c t p) ∧ Ξ - 1 / 3 ≤ (plc r α c t p).2 := by
  refine ⟨?_, fun β p hp neg => ?_⟩
  · by_cases R : Rim r α c b l t
    · exact ⟨b', l', D.lead' t, ((S.way').resolve_left fun R' => no ⟨R, R'⟩).1⟩
    · exact ⟨b, l, D.lead t, (S.way.resolve_left R).1⟩
  · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, h2, h3, -⟩ := S.way.resolve_left fun R => absurd R.1 (not_le.2 neg)
      exact ⟨h2.start, h3.1⟩
    · obtain ⟨-, h2, h3, -⟩ := (S.way').resolve_left fun R => absurd R.1 (not_le.2 neg)
      exact ⟨h2.start, h3.1⟩

/-- **One event for the leader `l'`** in case (A). -/
theorem CallMeetsFinalState.lead_next (S : CallMeetsFinalState r α c e b b' Ξ l l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (ig : Inner w.1.n (plc r α c 0 g).1) (no : ¬ (Rim r α c b l t ∧ Rim r α c b' l' t)) :
    CallMeetsFinalWay r α c e b' Ξ l' (t + 1) ∧ (Rim r α c b' l' t → Rim r α c b' l' (t + 1)) ∧
      ∀ x, CallMeetsFinalNear r α c b' Ξ l' x t → CallMeetsFinalNear r α c b' Ξ l' x (t + 1) ∧ (r.Looks t l' → CallMeetsFinalNear r α c b' Ξ l' (x - δ / α) (t + 1)) := by
  have D := Op.duo
  obtain ⟨⟨β, p, hp, neg⟩, qu⟩ := S.inside D no
  by_cases hl : r.Looks t l'
  · obtain ⟨h1, h2, h3⟩ := S.look Op ht n8 ig hp neg (qu β p hp neg).2 hl
    refine ⟨h1, h2, fun x h => ?_⟩
    have key : CallMeetsFinalNear r α c b' Ξ l' (x - δ / α) (t + 1) := by
      rcases h with h | h | h
      · exact .inl (h2 h)
      · rw [(D.look hl).1] at h
        exact .inl (h2 ((S.way').resolve_right fun k => absurd k.1 (not_lt.2 h)))
      · rw [(D.look hl).1] at h
        exact h3.imp id (Or.imp id fun k => by linarith)
    exact ⟨key.imp id (Or.imp id fun k => by linarith [D.step_pos]), fun _ => key⟩
  · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨h, -⟩
    swap
    · exact absurd h hl
    obtain ⟨h1, h2⟩ := (S.way').move D.b0' g0 g1 e1 e2
    refine ⟨h1, h2, fun x h => ⟨?_, fun h => absurd h hl⟩⟩
    unfold CallMeetsFinalNear
    rw [e2]
    exact h.imp h2 id

/-- **One event in case (A)**: no follower gets a new target. -/
theorem CallMeetsFinalState.next (S : CallMeetsFinalState r α c e b b' Ξ l l' t) (Op : Opn r α c e b b' l l' T) (ht : t ≤ T) (n8 : 8 ≤ w.1.n) (ig : Inner w.1.n (plc r α c 0 g).1) (no : ¬ (Rim r α c b l t ∧ Rim r α c b' l' t)) :
    CallMeetsFinalState r α c e b b' Ξ l l' (t + 1) := by
  have D := Op.duo
  obtain ⟨⟨β, p, hp, neg⟩, qu⟩ := S.inside D no
  refine ⟨fun i hi => ?_, (S.symm.lead_next Op.symm ht n8 ig fun h => no h.symm).1, (S.lead_next Op ht n8 ig no).1⟩
  obtain ⟨h1, h2⟩ := S.rest i hi
  have hi' := D.inner t hi
  rcases D.one t i with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, ep, hT⟩
  · rw [h1, mix_self] at e1
    exact ⟨by rw [e1, e2]; exact h1, by unfold gap; rw [e1]; exact h2⟩
  refine ⟨?_, by unfold gap; rw [ep]; exact h2⟩
  rw [ep]
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact SevenLastMono.out_stay Op ht hi' hT hp h
  have tm := team_le D fun β p hp => not_lt.1 fun h => out ⟨β, p, hp, h⟩
  exact Prod.ext (same_fst D hi') (callMeetsFinal_stay tm (D.cells t) D.even n8 (Op.no_wait ht) (fun ⟨H, hH⟩ => absurd (hH.2.1 β p hp).1.1 (not_le.2 neg)) hp neg qu
    (fun j hj => (S.rest j (D.inner 0 (inner_of tm hj))).2) hi'.foll hT)

/-- In a stretch of case (A) of `J + 1` epochs in which some leader is strictly inside, `l'` comes out. -/
theorem callMeetsFinal_comes (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hJ : 1 ≤ J * (δ / α)) (ig : Inner w.1.n (plc r α c 0 g).1) (vT : v ≤ T) (hE : r.EpochsBetween (J + 1) s v)
    (S : ∀ τ, s ≤ τ → τ ≤ v → CallMeetsFinalState r α c e b b' Ξ l l' τ ∧ ¬ (Rim r α c b l τ ∧ Rim r α c b' l' τ)) : Rim r α c b' l' v := by
  have D := Op.duo
  have keep : ∀ {x τ τ'}, s ≤ τ → τ ≤ τ' → τ' ≤ v → CallMeetsFinalNear r α c b' Ξ l' x τ → CallMeetsFinalNear r α c b' Ξ l' x τ' := by
    intro x τ τ' h1 h2
    induction τ', h2 using Nat.le_induction with
    | base => exact fun _ B => B
    | succ τ' h2 ih =>
      intro h3 B
      obtain ⟨S1, S2⟩ := S τ' (by omega) (by omega)
      exact ((S1.lead_next Op (by omega) n8 ig S2).2.2 x (ih (by omega) B)).1
  have far : ∀ (j : ℕ) {τ v' : ℕ} {x : ℝ}, s ≤ τ → v' ≤ v → r.EpochsBetween j τ v' → CallMeetsFinalNear r α c b' Ξ l' x τ → CallMeetsFinalNear r α c b' Ξ l' (x - j * (δ / α)) v' := by
    intro j
    induction j with
    | zero => exact fun {τ v' x} h1 h2 E B => by simpa using keep h1 E h2 B
    | succ j ih =>
      intro τ v' x h1 h2 E B
      obtain ⟨v₁, E, E'⟩ := E
      have h4 := epochs_le E'
      obtain ⟨q, q1, q2, q3, -, -⟩ := SevenLooseCut.next_look D E l'
      obtain ⟨S1, S2⟩ := S q (by omega) (by omega)
      have B := keep (by omega) (by omega : q + 1 ≤ v₁) (by omega) (((S1.lead_next Op (by omega) n8 ig S2).2.2 _ (keep h1 q1 (by omega) B)).2 q3)
      have := ih (by omega) h2 E' B
      rwa [show x - ((j + 1 : ℕ) : ℝ) * (δ / α) = x - δ / α - j * (δ / α) by push_cast; ring]
  obtain ⟨u, E, v₁, E₁, h2⟩ := epochs_add J hE
  have h2 : v₁ ≤ v := h2
  have h1 := epochs_le E
  have uv : u ≤ v₁ := E₁.1
  have B₀ : CallMeetsFinalNear r α c b' Ξ l' 1 s := by
    rcases (S s le_rfl (by omega)).1.way' with R | ⟨-, cm, -, h5, h6⟩
    · exact .inl R
    by_cases neg : offs b' (tgt r α c s l').1 < 0
    swap
    · exact .inr (.inl (not_lt.1 neg))
    refine .inr (.inr ?_)
    have qu : SevenRowGroups.Quiet e w.1.col b' Ξ (tgt r α c s l') := by
      have := cm 1 zero_le_one le_rfl
      rwa [show partWay (plc r α c s l') (tgt r α c s l') 1 = tgt r α c s l' from Prod.ext (by rw [part_fst]; ring) (by rw [part_snd]; ring)] at this
    have sq : (offs b' (tgt r α c s l').1) ^ 2 ≤ 1 / 9 := by
      rcases qu with h | h | h | h | ⟨f, hf, ho, h⟩
      · linarith
      · linarith
      · linarith
      · nlinarith [sq_nonneg (Ξ - (tgt r α c s l').2)]
      · have := (SevenRowGroups.sg_point (col := w.1.col) (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 hf ho).2.2.2
        rw [← h] at this
        nlinarith [sq_nonneg (Ξ - (tgt r α c s l').2)]
    unfold CallMeetsFinalPot
    nlinarith
  have B := far J le_rfl (by omega) E B₀
  obtain ⟨q, q1, q2, -, q4, q5⟩ := SevenLooseCut.next_look D E₁ l'
  obtain ⟨S1, -⟩ := S q (by omega) (by omega)
  have R : Rim r α c b' l' q := by
    have eq : tgt r α c q l' = plc r α c q l' := by rw [q4, q5]
    rcases S1.way' with R | ⟨neg, -, -, h5, h6⟩
    · exact R
    rcases keep (by omega) q1 (by omega) B with h | h | h
    · exact h
    · rw [eq] at h; exact absurd neg (not_lt.2 h)
    · rw [eq] at h h6
      unfold CallMeetsFinalPot at h
      linarith
  have : ∀ τ, q ≤ τ → τ ≤ v → Rim r α c b' l' τ := by
    intro τ k1
    induction τ, k1 using Nat.le_induction with
    | base => exact fun _ => R
    | succ τ k1 ih =>
      intro k2
      obtain ⟨S1, S2⟩ := S τ (by omega) (by omega)
      exact (S1.lead_next Op (by omega) n8 ig S2).2.1 (ih (by omega))
  exact this v (by omega) le_rfl

/-- **Case (A)**: within `J + 1` epochs no leader is strictly inside, and all followers still rest on their rows. -/
theorem callMeetsFinal_away (S : CallMeetsFinalState r α c e b b' Ξ l l' s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hJ : 1 ≤ J * (δ / α)) (ig : Inner w.1.n (plc r α c 0 g).1) (vT : v ≤ T) (hE : r.EpochsBetween (J + 1) s v) :
    ∃ u, (s ≤ u ∧ u ≤ v) ∧ CallMeetsFinalState r α c e b b' Ξ l l' u ∧ Rim r α c b l u ∧ Rim r α c b' l' u := by
  by_contra no
  have run : ∀ τ, s ≤ τ → τ ≤ v → CallMeetsFinalState r α c e b b' Ξ l l' τ := by
    intro τ h1
    induction τ, h1 using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ h1 ih => exact fun h2 => (ih (by omega)).next Op (by omega) n8 ig fun R => no ⟨τ, ⟨h1, by omega⟩, ih (by omega), R⟩
  have out : ∀ τ, s ≤ τ → τ ≤ v → ¬ (Rim r α c b l τ ∧ Rim r α c b' l' τ) := fun τ h1 h2 R => no ⟨τ, ⟨h1, h2⟩, run τ h1 h2, R⟩
  have sv := epochs_le hE
  exact out v sv le_rfl ⟨callMeetsFinal_comes Op.symm n8 hJ ig vT hE fun τ h1 h2 => ⟨(run τ h1 h2).symm, fun R => out τ h1 h2 R.symm⟩, callMeetsFinal_comes Op n8 hJ ig vT hE fun τ h1 h2 => ⟨run τ h1 h2, out τ h1 h2⟩⟩

/-! ## 3. No leader inside: the end -/

/-- **Both leaders on their base columns or outside, all followers at heights allowed for true callers, with their targets**: the start does not stay open. -/
theorem callMeetsFinal_rim (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (tm : Team (plc r α c s) w.1.col e) (F : Field r α c Ξ (Fit w.1.col (plc r α c s)) t) (R : Rim r α c b l t) (R' : Rim r α c b' l' t) (hE : r.EpochsBetween (haltEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨hB, hR⟩ := Op.rels hH
  obtain ⟨f, f', ⟨hf, hf'⟩, ne⟩ := C.hues
  have K := hold_of Op (by omega) hH hN (held_fit (Ξ := Ξ) tm (D.cells s) (by omega) D.even ⟨f, f', (D.inner s hf.1).foll, (D.inner s hf'.1).foll, ne⟩) F R R'
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold haltEpochs; omega)
  obtain ⟨z1, z1'⟩ := K.symm.zero le_rfl hE'
  obtain ⟨z2, z2'⟩ := K.zero le_rfl hE'
  have tT := epochs_le hE
  have tm' := (K.home le_rfl hE').team
  obtain ⟨k, k', ⟨kk, -⟩, -⟩ := C.kin
  have ik := D.inner t kk.1
  have high : ∀ q, q = l ∨ q = l' → (tgt r α c t q).2 ≤ Ξ + (Hₗ + 4 * (palette w.1.col).card + 5) := fun q hq => by
    have k2 := (abs_le.1 (F k ik).1.1).2
    have k3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette _ _)
    rw [gap_eq] at k2
    rcases hq with rfl | rfl
    · linarith [((hR t tT).1 k ik).2.1]
    · linarith [((hR t tT).2 k ik).2.1]
  obtain ⟨u, h1, h2⟩ := over_of_fit D (by omega) Op.frame hH hN (Ξ := Ξ) (R := Hₗ + 4 * (palette w.1.col).card + 5) (by linarith [hH.1])
    (fun p hp => ⟨k, kk.1, by rw [kk.2]; rcases hp with rfl | rfl; exacts [C.lead.1.symm, C.lead.2.symm]⟩) (fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨base_of_offs D.b0 z1, base_of_offs D.b0 z1', high _ (.inl rfl)⟩
      · exact ⟨base_of_offs D.b0' z2, base_of_offs D.b0' z2', high _ (.inr rfl)⟩)
    (fun i hi => ⟨(F i hi).1.same tm tm', (F i hi).2.same tm tm'⟩) hE
  exact Op.opn u h1 h2

/-! ## 4. The final phase -/

/-- **What is left of the final phase**, a condition on the one state at `t`: some follower is at a height that is not allowed for a true caller (it is off its row, and not within `1/4` on the side on which the closest follower of its colour calls a leader of this colour); or some leader has no
ordinary way. -/
def CallMeetsFinalLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' Ξ : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ ¬ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Ξ f)) ∨ ¬ CallMeetsFinalWay r α c e b Ξ l t ∨ ¬ CallMeetsFinalWay r α c e b' Ξ l' t

/-- **A final phase with a leader strictly inside**: a follower within `1/4` of its row for `Ξ` is exactly on it, if beside every robot some follower is. -/
theorem callMeetsFinal_on_rows (B : CallMeetsLastFinal r α c Ξ t) (D : Duo r α c e b b' l l') (ex : ∀ i, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ (plc r α c t f).2 = rowOf w.1.col Ξ f) (hq : Leads (plc r α c t) β p) (hin : offs β (plc r α c t p).1 < 0)
    (hf : Inner w.1.n (plc r α c 0 f).1) (near : |gap w.1.col (plc r α c t) Ξ f| ≤ 1 / 4) : gap w.1.col (plc r α c t) Ξ f = 0 := by
  obtain ⟨-, i, cc, V, X, ⟨-, cf⟩, -, hI⟩ := B
  have hne : (plc r α c t p).1 ≠ β := fun h1 => by rw [h1, offs_base (ne_zero D.n5 D.even hq.1)] at hin; exact lt_irrefl _ hin
  have right : ∀ j, Foll w.1.n (plc r α c t j).1 → (plc r α c t j).2 - V = X - ((rk (palette w.1.col) (cc j) : ℝ) + 1 / 2) := by
    rcases hI.2 β hq.1 _ (Shown.mem p) hq.2 with h1 | h1 | h1 | ⟨h2, -⟩
    · exact absurd h1.2.1 hne
    · exact absurd (congrArg Prod.fst h1) hne
    · exact absurd h1.1 hne
    · exact fun j hj => h2 _ (Shown.mem j) hj
  have rr : ∀ j, rowOf w.1.col Ξ j = Ξ - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := fun _ => rfl
  obtain ⟨k, ik, ki, ek⟩ := ex i
  have fk := (D.inner t ik).foll
  have e1 := right k fk
  rw [cf k ki fk, ek, rr] at e1
  have e2 := right f (D.inner t hf).foll
  have near : |(plc r α c t f).2 - rowOf w.1.col Ξ f| ≤ 1 / 4 := near
  show (plc r α c t f).2 - rowOf w.1.col Ξ f = 0
  rw [rr] at near ⊢
  obtain ⟨n1, n2⟩ := abs_le.1 near
  rcases lt_trichotomy (rk (palette w.1.col) (cc f)) (rk (palette w.1.col) (w.1.col f)) with h | h | h
  · have : (rk (palette w.1.col) (cc f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast h
    linarith
  · rw [h] at e2; linarith
  · have : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (cc f) := by exact_mod_cast h
    linarith

/-- The epochs after the first time. -/
def callMeetsFinalEpochs (J N S : ℕ) : ℕ := (J + 1) + haltEpochs J N S

/-- **The final phase at `t`, in an open start**: `CallMeetsFinalLeft` at `t`.  No follower has a target above its place or below its row, and beside every robot some follower is exactly on its row. -/
theorem callMeetsFinal_left (B : CallMeetsLastFinal r α c Ξ t) (falls : ∀ i, Inner w.1.n (plc r α c 0 i).1 → (tgt r α c t i).2 ≤ (plc r α c t i).2) (no : ¬ CallMeetsLastSunk r α c Ξ t)
    (ex : ∀ i, ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ f ≠ i ∧ (plc r α c t f).2 = rowOf w.1.col Ξ f) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (hE : r.EpochsBetween (callMeetsFinalEpochs J N (SevenStartEnds.size δ w.1)) t T) : CallMeetsFinalLeft r α c e b b' Ξ l l' t := by
  have D := Op.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  by_contra left
  unfold CallMeetsFinalLeft at left
  push Not at left
  obtain ⟨fit, W, W'⟩ := left
  have tm := team_le D B.1
  have fit' : ∀ f, Inner w.1.n (plc r α c 0 f).1 → Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col Ξ f) := fun f hf => by
    have h1 : 0 ≤ (tgt r α c t f).2 - rowOf w.1.col Ξ f := sub_nonneg.2 (not_lt.1 fun h => no ⟨f, hf, h⟩)
    have h2 : (tgt r α c t f).2 - rowOf w.1.col Ξ f ≤ gap w.1.col (plc r α c t) Ξ f := sub_le_sub_right (falls f hf) _
    generalize (tgt r α c t f).2 - rowOf w.1.col Ξ f = u at h1 h2 ⊢
    have F := fit f hf
    generalize gap w.1.col (plc r α c t) Ξ f = q at F h2
    rcases h1.eq_or_lt with rfl | h1
    · exact .zero
    have q0 : 0 < q := h1.trans_le h2
    have := (Fit.zero (col := w.1.col) (x := plc r α c t) (f := f)).mix F (div_nonneg h1.le q0.le) ((div_le_one q0).2 h2)
    rwa [show (0 : ℝ) + u / q * (q - 0) = u by field_simp; ring] at this
  obtain ⟨u, E, hE⟩ := epochs_add _ hE
  have tu := epochs_le E
  have uT := epochs_le hE
  by_cases both : Rim r α c b l t ∧ Rim r α c b' l' t
  · exact callMeetsFinal_rim Op n8 hH hN hJ C tm (fun f hf => ⟨fit f (D.inner 0 hf), fit' f (D.inner 0 hf)⟩) both.1 both.2 (epochs_earlier tu hE)
  obtain ⟨β, p, hp, neg⟩ : ∃ β p, Leads (plc r α c t) β p ∧ offs β (plc r α c t p).1 < 0 := by
    by_cases R : Rim r α c b l t
    · exact ⟨b', l', D.lead' t, (W'.resolve_left fun R' => both ⟨R, R'⟩).1⟩
    · exact ⟨b, l, D.lead t, (W.resolve_left R).1⟩
  have zero : ∀ f, Inner w.1.n (plc r α c 0 f).1 → gap w.1.col (plc r α c t) Ξ f = 0 := fun f hf => callMeetsFinal_on_rows B D ex hp neg hf (fit f hf).1
  have S : CallMeetsFinalState r α c e b b' Ξ l l' t := ⟨fun i hi => ⟨Prod.ext (SevenLastInsideOld.tgt_fst D (D.inner t hi)) (le_antisymm (falls i hi) ?_), zero i hi⟩, W, W'⟩
  swap
  · have h1 : (plc r α c t i).2 - rowOf w.1.col Ξ i = 0 := zero i hi
    have h2 := not_lt.1 fun h => no ⟨i, hi, h⟩
    linarith
  obtain ⟨g, ig, -, -⟩ := ex l
  obtain ⟨v, ⟨h1, h2⟩, S', R, R'⟩ := callMeetsFinal_away S Op n8 (J := J) (by linarith [hH.1]) ig uT E
  refine callMeetsFinal_rim (Ξ := Ξ) Op n8 hH hN hJ C tm (fun f hf => ?_) R R' (epochs_earlier h2 hE)
  obtain ⟨e1, e2⟩ := S'.rest f (D.inner 0 hf)
  have e3 : (tgt r α c v f).2 - rowOf w.1.col Ξ f = 0 := by rw [e1]; exact e2
  rw [e2, e3]
  exact ⟨.zero, .zero⟩

/-- **What the leaders do in `CallMeetsFinalLeft`** at a final phase: a leader without an ordinary way is exactly on its base column with its target strictly inside; or it is strictly inside, and its way has a point that is not quiet, or place or target is not from `Ξ - 1/3` to `Ξ`. -/
theorem CallMeetsFinalLeft.cases (L : CallMeetsFinalLeft r α c e b b' Ξ l l' t) (B : CallMeetsLastFinal r α c Ξ t) (D : Duo r α c e b b' l l') :
    (∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ ¬ Fit w.1.col (plc r α c t) f (gap w.1.col (plc r α c t) Ξ f)) ∨ ∃ β p, Leads (plc r α c t) β p ∧
      (((plc r α c t p).1 = β ∧ offs β (tgt r α c t p).1 < 0) ∨ offs β (plc r α c t p).1 < 0 ∧
        ¬ (SevenRowGroups.Calm e w.1.col β Ξ (plc r α c t p) (tgt r α c t p) ∧ (Ξ - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Ξ) ∧ Ξ - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ Ξ)) := by
  have key : ∀ {β p}, Leads (plc r α c t) β p → ¬ CallMeetsFinalWay r α c e β Ξ p t → ((plc r α c t p).1 = β ∧ offs β (tgt r α c t p).1 < 0) ∨ offs β (plc r α c t p).1 < 0 ∧
      ¬ (SevenRowGroups.Calm e w.1.col β Ξ (plc r α c t p) (tgt r α c t p) ∧ (Ξ - 1 / 3 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ Ξ) ∧ Ξ - 1 / 3 ≤ (tgt r α c t p).2 ∧ (tgt r α c t p).2 ≤ Ξ) := fun {β p} hp no => by
    rcases (B.1 β p hp).lt_or_eq with neg | z
    · exact .inr ⟨neg, fun h => no (.inr ⟨neg, h⟩)⟩
    · exact .inl ⟨base_of_offs (ne_zero D.n5 D.even hp.1) z, not_le.1 fun h => no (.inl ⟨z.ge, h, fun h' => absurd h' (by rw [z]; exact lt_irrefl _)⟩)⟩
  rcases L with L | L | L
  · exact .inl L
  · exact .inr ⟨b, l, D.lead t, key (D.lead t) L⟩
  · exact .inr ⟨b', l', D.lead' t, key (D.lead' t) L⟩

/-! ## 5. The first time -/

/-- **What follows**, up to `T`: `CallMeetsLastNext` of task 8138, where moreover the final phase is read at the first time only with `CallMeetsFinalLeft`, or while a follower is called lower than its row. -/
def CallMeetsFinalNext (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' Ξ : ℝ) (l l' : Fin w.1.n) (d : Prop) (t T : ℕ) : Prop :=
  ∃ t', (t < t' ∧ t' ≤ T) ∧ (∀ τ, t ≤ τ → τ < t' → CallMeetsLastOnly r α c Ξ τ) ∧ CallMeetsLastTurn r α c b Ξ l t' ∧ (d → CallMeetsLastFinal r α c Ξ t' ∨ CallMeetsLastSunk r α c Ξ t') ∧
    (CallMeetsLastFinal r α c Ξ t' → CallMeetsFinalLeft r α c e b b' Ξ l l' t' ∨ CallMeetsLastSunk r α c Ξ t')

/-- **Containment.** -/
theorem CallMeetsFinalNext.old {d : Prop} (h : CallMeetsFinalNext r α c e b b' Ξ l l' d t T) : CallMeetsLastNext r α c b Ξ l d t T := by
  obtain ⟨t', h1, h2, h3, h4, -⟩ := h
  exact ⟨t', h1, h2, h3, h4⟩

/-- **With `d`**: at the first time a follower is called lower than its row, or the final phase is read with `CallMeetsFinalLeft`. -/
theorem CallMeetsFinalNext.left (h : CallMeetsFinalNext r α c e b b' Ξ l l' True t T) :
    ∃ t', (t < t' ∧ t' ≤ T) ∧ (∀ τ, t ≤ τ → τ < t' → CallMeetsLastOnly r α c Ξ τ) ∧ (CallMeetsLastSunk r α c Ξ t' ∨ CallMeetsLastFinal r α c Ξ t' ∧ CallMeetsFinalLeft r α c e b b' Ξ l l' t') := by
  obtain ⟨t', h1, h2, -, h4, h5⟩ := h
  refine ⟨t', h1, h2, ?_⟩
  rcases h4 trivial with F | sk
  · exact (h5 F).symm.imp id fun L => ⟨F, L⟩
  · exact .inl sk

/-- The epochs from the last call on. -/
def callMeetsFinalMore (n J N S : ℕ) : ℕ := callMeetsLastEpochs n J N + callMeetsFinalEpochs J N S

/-- From the last call, as `callMeetsLast_next` of task 8138, all followers but `z`, `y` and `y'` being exactly on their rows. -/
theorem callMeetsFinal_next {d : Prop} (Z : CallMeetsAloneNone r α c Ξ l g s) (L : CallMeetsAloneLast r α c Ξ g z s) (K : CallMeetsLeftBase r α c Ξ g s) (Lh : CallMeetsLastHigh r α c b Ξ l s)
    (on : ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z → f ≠ y → f ≠ y' → (plc r α c s f).2 = rowOf w.1.col Ξ f) (hd : d → y' = y) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (hE : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) s T) : CallMeetsFinalNext r α c e b b' Ξ l l' d s T := by
  have D := Op.duo
  have hu := callMeetsLast_hues C
  obtain ⟨T₂, hE, hE₂⟩ := epochs_add _ hE
  have le₂ := epochs_le hE₂
  have Op₂ : Opn r α c e b b' l l' T₂ := ⟨D, Op.frame, fun t h => Op.opn t (h.trans le₂)⟩
  obtain ⟨g', i', n1, n2, n3, n4⟩ := callMeetsLast_fifth D n8 (callMeetsLast_team L D) z y y' g
  have o' := on g' i' n1 n2 n3
  have low : CallMeetsLeftDone r α c Ξ g' s := ⟨o'.le, by rw [← o']; exact K.falls g' i'⟩
  have V := callMeetsLast_start L D K ⟨i', n4⟩ low
  obtain ⟨t, ⟨h1, h2⟩, first, keep, no, B⟩ := callMeetsLast_first ⟨K, Z.1.2.2, Z.1.2.1, Lh, ⟨i', n4⟩, low⟩ Op₂ n8 hH hN hJ hu hE
  have run : ∀ τ, s ≤ τ → τ ≤ t → CallMeetsLastSunk r α c Ξ τ ∨ ∀ f, Inner w.1.n (plc r α c 0 f).1 → f ≠ z ∧ f ≠ y ∧ f ≠ y' → (plc r α c τ f).2 = rowOf w.1.col Ξ f := by
    intro τ h3
    induction τ, h3 using Nat.le_induction with
    | base => exact fun _ => .inr fun f hf n => on f hf n.1 n.2.1 n.2.2
    | succ τ h3 ih => exact fun h4 => callMeetsLast_on ((keep τ h3 (by omega)).win (first τ h3 h4) hu) Op (by omega) n8 (ih (by omega))
  have Kt := (keep t h1 le_rfl).toCallMeetsLeftBase
  refine ⟨t, ⟨lt_of_le_of_ne h1 fun h => no (h ▸ V), h2.trans le₂⟩, first, B, fun hd' => ?_, fun F => ?_⟩
  · by_cases sk : CallMeetsLastSunk r α c Ξ t
    · exact .inr sk
    · exact .inl (callMeetsLast_final B D C Kt (fun f hf n => (run t h1 le_rfl).resolve_left sk f hf ⟨n.1, n.2, by rw [hd hd']; exact n.2⟩) sk)
  · by_cases sk : CallMeetsLastSunk r α c Ξ t
    · exact .inr sk
    refine .inl (callMeetsFinal_left F Kt.falls sk (fun i => ?_) Op n8 hH hN hJ C (epochs_earlier h2 hE₂))
    obtain ⟨f, hf, m1, m2, m3, m4⟩ := callMeetsLast_fifth D n8 (team_le D F.1) z y y' i
    exact ⟨f, hf, m4, (run t h1 le_rfl).resolve_left sk f hf ⟨m1, m2, m3⟩⟩

/-- **From `CallMeetsLeftCore`**, as `callMeetsLast_core` of task 8138, with `CallMeetsFinalNext`. -/
theorem callMeetsFinal_core {T₁ : ℕ} (K : CallMeetsLeftCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s) (L : CallMeetsLastHigh r α c b Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T₁) (hE' : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) :
    ∃ t, (s ≤ t ∧ t ≤ T₁) ∧ CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsFinalNext r α c e b b' Ξ l l' True t T := by
  have le := epochs_le hE'
  have Op₁ : Opn r α c e b b' l l' T₁ := ⟨Op.duo, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨t, h, ⟨I, I'⟩, Z | ⟨ex, -, -, d, X, V⟩⟩ := callMeetsAlone_last (I := fun t => CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsLastHigh r α c b Ξ l t) Op₁ n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.1.toCallMeetsLeftBase)
    (fun t _ h2 I ex _ => ⟨I.1.next Op₁ h2.le n8 C ex, callMeetsLast_high_ex I.2 Op₁.symm h2.le I.1.toCallMeetsLeftBase ex⟩) ⟨K, L⟩ ex P F hE
  · obtain ⟨z, Lz⟩ := Z.2.1
    obtain ⟨y, hy⟩ := Lz.two Z.1 I Op.duo
    exact ⟨t, h, I, Z, callMeetsFinal_next (y := y) (y' := y) Z Lz I.toCallMeetsLeftBase I' (fun f hf n1 n2 _ => hy f hf n1 n2) (fun _ => rfl) Op n8 hH hN hJ C (epochs_earlier h.2 hE')⟩
  · exact absurd V (I.no_views Op.duo C ex)

/-- **From `CallMeetsDropCore`**, as `callMeetsLast_dropCore` of task 8138, with `CallMeetsFinalNext`. -/
theorem callMeetsFinal_dropCore {T₁ : ℕ} (K : CallMeetsDropCore r α c b b' Ξ l l' g s) (ex : CallMeetsLeftEx r α c Ξ g s) (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (P : CallMeetsServeTop r α c Ξ l s) (L : CallMeetsLastHigh r α c b Ξ l s)
    (F : ∀ i, Inner w.1.n (plc r α c 0 i).1 → Ξ - 2 * (palette w.1.col).card - 1 ≤ (plc r α c s i).2 ∧ Ξ - 2 * (palette w.1.col).card - 1 ≤ (tgt r α c s i).2) (hE : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) s T₁) (hE' : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) :
    ∃ t, (s ≤ t ∧ t ≤ T₁) ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsFinalNext r α c e b b' Ξ l l' False t T ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t) := by
  have le := epochs_le hE'
  have D := Op.duo
  have Op₁ : Opn r α c e b b' l l' T₁ := ⟨Op.duo, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨t, h, ⟨I, I'⟩, k⟩ := callMeetsAlone_last (I := fun t => CallMeetsDropCore r α c b b' Ξ l l' g t ∧ CallMeetsLastHigh r α c b Ξ l t) Op₁ n8 hH hN hJ (callMeetsServe_hues C) (fun _ I => I.1.toCallMeetsLeftBase)
    (fun t _ h2 I ex stay => ⟨I.1.next Op₁ h2.le n8 stay ex, callMeetsLast_high_ex I.2 Op₁.symm h2.le I.1.toCallMeetsLeftBase ex⟩) ⟨K, L⟩ ex P F hE
  refine ⟨t, h, I, k.imp (fun Z => ⟨Z, ?_⟩) ?_⟩
  · obtain ⟨z, Lz⟩ := Z.2.1
    obtain ⟨y, y', hy⟩ := Lz.three Z.1 I D
    exact callMeetsFinal_next Z Lz I.toCallMeetsLeftBase I' hy False.elim Op n8 hH hN hJ C (epochs_earlier h.2 hE')
  rintro ⟨⟨z, ⟨iz, zg⟩, hz⟩, R⟩
  obtain ⟨-, -, d, X, V⟩ := id R
  refine ⟨R, I.fits D C iz zg hz V.mem (fun f fg hf => (V.others f fg (D.inner t hf).foll).1) V.own.1 fun h1 h2 => ?_⟩
  obtain ⟨β, p, hp, e1, -⟩ := (V.others z zg (D.inner t iz).foll).2 (sub_ne_zero.2 h1)
  obtain ⟨β', p', hp', e2, -⟩ := V.own.2 (sub_ne_zero.2 h2)
  rw [← e1, ← e2, C.leads D β p hp, C.leads D β' p' hp']

/-! ## 6. The smaller residual -/

/-- **The states that are left**: `CallMeetsLastState` of task 8138, with `CallMeetsFinalNext` in place of `CallMeetsLastNext`. -/
def CallMeetsFinalStates (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (u t T : ℕ) : Prop :=
  (CallMeetsLeftCore r α c b b' Ξ l l' g t ∧ CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsFinalNext r α c e b b' Ξ l l' True t T) ∨
    CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropCore r α c b b' Ξ l l' g t ∧ (CallMeetsAloneNone r α c Ξ l g t ∧ CallMeetsFinalNext r α c e b b' Ξ l l' False t T ∨ CallMeetsServeReads r α c g t ∧ CallMeetsDropFits r α c b b' Ξ a g t)

/-- **Containment.** -/
theorem CallMeetsFinalStates.old {u : ℕ} (h : CallMeetsFinalStates r α c e b b' Ξ a l l' g u t T) : CallMeetsLastState r α c b b' Ξ a l l' g u t T :=
  h.imp (fun h => ⟨h.1, h.2.1, h.2.2.old⟩) fun h => ⟨h.1, h.2.1, h.2.2.imp (fun k => ⟨k.1, k.2.old⟩) id⟩

/-- **What follows the coincidence**, up to `T`: `CallMeetsLastAfter` of task 8138, with `CallMeetsFinalStates` in place of `CallMeetsLastState`. -/
def CallMeetsFinalAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' Ξ : ℝ) (a : Fin w.1.m) (l l' g : Fin w.1.n) (v T : ℕ) : Prop :=
  ∃ u, v < u ∧ CallHitLeftMeets r α c b b' Ξ l l' g u ∧
    (∃ t, (u ≤ t ∧ t ≤ T) ∧ (CallMeetsLeftState r α c b b' Ξ l l' g t ∨ CallMeetsLeftDrop r α c b' Ξ l' u ∧ CallMeetsDropState r α c b b' Ξ a l l' g t)) ∧ ∃ t, (u ≤ t ∧ t ≤ T) ∧ CallMeetsFinalStates r α c e b b' Ξ a l l' g u t T

/-- **Containment**: it implies the condition of task 8138. -/
theorem CallMeetsFinalAfter.old (h : CallMeetsFinalAfter r α c e b b' Ξ a l l' g v T) : CallMeetsLastAfter r α c b b' Ξ a l l' g v T := by
  obtain ⟨u, h1, h2, h3, t, h4, h5⟩ := h
  exact ⟨u, h1, h2, h3, t, h4, h5.old⟩

/-- **The exact hit, any place and target of `l'`**: the start is over in time, or `CallMeetsFinalAfter`. -/
theorem callMeetsFinal_exact {T₀ T₁ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (dn : PartedCallsDown r α c Ξ b O v g) (A : CallHitLeftExact r α c b Ξ l O v g) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀)
    (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T₁) (hE₁ : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) : CallMeetsFinalAfter r α c e b b' Ξ a l l' g v T := by
  have D := Op.duo
  have le₁ := epochs_le hE₁
  have le := (epochs_le hE').trans le₁
  have Op₀ : Opn r α c e b b' l l' T₀ := ⟨D, Op.frame, fun t h => Op.opn t (h.trans le)⟩
  obtain ⟨u, ⟨vu, E⟩, M, Mo, P, fall, lev, neg, near⟩ := callMeetsLeft_meets Op₀ n8 hH hN hJ C V dn A hE
  have E' := epochs_earlier (epochs_le E) hE'
  have Lh := callMeetsLast_high_meets M D lev.1
  have top : CallMeetsServeTop r α c Ξ l u := ⟨Mo.high.2.le, by rw [lev.1]; exact Mo.high.2.le⟩
  have ex : CallMeetsLeftEx r α c Ξ g u := by
    obtain ⟨z, ⟨mz, zg⟩, hz⟩ := Mo.ex
    exact ⟨z, ⟨mz.1, zg⟩, hz⟩
  by_cases drop : CallMeetsLeftDrop r α c b' Ξ l' u
  · have tm := team_le D fun β p hp => by
      rcases D.third hp with ⟨k, k'⟩ | ⟨k, k'⟩
      · rw [k, k']; exact neg.le
      · rw [k, k']; exact drop.1.1.le
    have K := callMeetsDrop_start D n8 fall M tm lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsDrop_state Op₀ n8 hH hN hJ C M.first.1 Mo near K E
    obtain ⟨t', h4, h5⟩ := callMeetsFinal_dropCore K ex Op n8 hH hN hJ C top Lh Mo.floor E' hE₁
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inr ⟨drop, h3⟩⟩, t', ⟨h4.1, h4.2.trans le₁⟩, .inr ⟨drop, h5⟩⟩
  · have inside : ∀ β p, Leads (plc r α c u) β p → offs β (plc r α c u p).1 ≤ 0 := fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact neg.le
      · obtain ⟨-, -, -, -, -, -, h | ⟨k', s', p', ⟨mk, -⟩, ⟨⟨s0, -⟩, p1, p2⟩, e1, -⟩⟩ := M.rays
        · rw [h]; exact (SevenOver.offs_self _).le
        · have sp := SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D mk.1) mk.2 mk.1.foll p1 p2
          rw [e1, parted_offs_ray D.b0']
          nlinarith [sp.1]
    have K := callMeetsLeft_start D n8 fall P M (team_le D inside) lev drop
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := callMeetsLeft_state Op₀ n8 hH hN hJ C M Mo P fall lev neg near drop E
    obtain ⟨t', h4, h5⟩ := callMeetsFinal_core K ex Op n8 hH hN hJ C top Lh Mo.floor E' hE₁
    exact ⟨u, vu, M, ⟨t, ⟨h1, h2.trans le⟩, .inl h3⟩, t', ⟨h4.1, h4.2.trans le₁⟩, .inl h5⟩

/-- **After every exact hit `CallMeetsFinalAfter` holds**, up to `T`, for either leader. -/
def CallMeetsFinalAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' Ξ : ℝ) (a : Fin w.1.m) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v T : ℕ) : Prop :=
  ∀ β p β' p' g, PartedCallsLead b b' l l' β p → PartedCallsLead b b' l l' β' p' → p' ≠ p → PartedCallsDown r α c Ξ β O v g → CallHitLeftExact r α c β Ξ p O v g →
    CallMeetsFinalAfter r α c e β β' Ξ a p p' g v T

/-- It contains the condition of task 8138. -/
theorem CallMeetsFinalAll.old (h : CallMeetsFinalAll r α c e b b' Ξ a l l' O v T) : CallMeetsLastAll r α c b b' Ξ a l l' O v T := fun β p β' p' g h1 h2 h3 h4 h5 => (h β p β' p' g h1 h2 h3 h4 h5).old

/-- **In a start that stays open `CallMeetsFinalAll` holds at every departure**, girt team or not. -/
theorem callMeetsFinal_all {T₀ T₁ : ℕ} (Op : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (callMeetsEpochs J N) v T₀) (hE' : r.EpochsBetween (callMeetsServeEpochs w.1.n J N) T₀ T₁) (hE₁ : r.EpochsBetween (callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) T₁ T) : CallMeetsFinalAll r α c e b b' Ξ a l l' O v T := by
  rintro β p β' p' g (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) ne dn A
  · exact (ne rfl).elim
  · exact callMeetsFinal_exact Op n8 hH hN hJ C V dn A hE hE' hE₁
  · exact callMeetsFinal_exact Op.symm n8 hH.symm hN hJ C.symm (V.symm Op.duo) dn A hE hE' hE₁
  · exact (ne rfl).elim

/-- **The residual**: `CallMeetsLastRest` of task 8138, with `CallMeetsFinalAll` after the departure. -/
def CallMeetsFinalRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v O, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v ∧ PartedOff r α c b b' H Ξ a e l l' O v ∧
    CallRayRest r α c b b' H Ξ a l l' O v T ∧ CallRestFree r α c b b' Ξ l l' O v ∧ CallLastFree r α c b b' Ξ l l' O v ∧ CallHitFree r α c b b' Ξ a l l' O v ∧ CallMeetsFinalAll r α c e b b' Ξ a l l' O v T

/-- **Containment**: the new residual implies the one of task 8138. -/
theorem CallMeetsFinalRest.old (h : CallMeetsFinalRest r α c b b' H Ξ a e l l' s t T) : CallMeetsLastRest r α c b b' H Ξ a e l l' s t T := by
  obtain ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, u, v, O, h2, h3, h4, h5, h6, h7, h8, h9, h10.old⟩

/-- The epochs of the join: those of task 8043 with `J` larger by the epochs of the stretches after the exact hit. -/
def callMeetsFinalJoin (n J N S : ℕ) : ℕ := callMeetsJoin (J + (callMeetsServeEpochs n J N + callMeetsFinalMore n J N S)) N

/-- **From `Cast`, `Sides` and `Sinks`** the start is over within `2 + callMeetsFinalJoin` epochs, or in the first two epochs a leader calls and `CallMeetsFinalRest` holds. -/
theorem callMeetsFinal_over_or (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callMeetsFinalJoin w.1.n J N (SevenStartEnds.size δ w.1)) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsFinalRest r α c b b' H Ξ a e l l' s t T := by
  have hJ' : Hₗ + 8 * (palette w.1.col).card + 10 ≤ ((J + (callMeetsServeEpochs w.1.n J N + callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1)) : ℕ) : ℝ) * (δ / α) := by
    have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (callMeetsServeEpochs w.1.n J N + callMeetsFinalMore w.1.n J N (SevenStartEnds.size δ w.1))) D.step_pos.le
    push_cast at h0 ⊢
    linarith
  refine callMeetsLeft_over_or_of D n8 hF hH hN hJ' C S F hk hE fun Op _ _ _ V h => ?_
  obtain ⟨T₀, E, E'⟩ := epochs_add _ (epochs_fewer h (callMeetsServe_more J _ N))
  obtain ⟨T₁, E', E₁⟩ := epochs_add _ E'
  exact callMeetsFinal_all Op n8 hH hN hJ C V E E' E₁

/-- **The join, from a rest**, `n ≥ 8`: as `callMeetsLast_over_or_never` of task 8138, with `CallMeetsFinalRest` in place of `CallMeetsLastRest`, and `callMeetsFinalJoin` epochs in place of `callMeetsLastJoin`.
The clause with `CallMeetsFinalRest` speaks only of rounds with `callMeetsFinalJoin` epochs left before `T`; the hypothesis on the epochs does not promise that there are such rounds. -/
theorem callMeetsFinal_over_or_never (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callMeetsFinalJoin w.1.n J N (SevenStartEnds.size δ w.1)) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ CallMeetsFinalRest r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (callMeetsServe_over_or_never D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (callMeetsFinal_over_or D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs
end SevenLastManyEightCallMeetsFinal
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
