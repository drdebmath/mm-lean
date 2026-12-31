module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightMove

/-!
# Even teams, C1 with three or more colours: `OldLoose` made smaller, at the first departure

Hub task 7865, after 7854 (`SevenLastManyEightMove.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: none of the three alternatives of `OldLoose` is closed in full.  All three are cut down together,
to `LooseParted`; so the join keeps an alternative.**

## The result, inside `Cast`

At `t` a leader calls at the common height `Ξ`: all followers are at `Ξ`, both leaders on top, `H ≤ Ξ ≤ H + 1/4`, and a follower has an **old target** (another one than its place).

* **The first departure** (`LooseOff.of`).  Within one epoch, at a time `v`, a robot with an old target has left its place, for the first time.  Until then nobody can tell these robots from robots at rest, and they do not look.  So the run is a
  service in order of the level `Ξ` in which they rest (`LooseRow`), whether one leader calls or both, one after the other; and followers farther from the base than one with an old target, in the same half, are not served (`LooseFar`).
* **A jam** (`LooseJam`) **ends the start** in `darkEpochs` epochs, at any time of the run and whatever old targets there are (`LooseJam.ends`).  In a jam a follower `z` rests at `Ξ`; the *team* is girt at a `θ`, with all followers less than
  `1/2` above `θ`; and one leader is blocked.  Girt is `LooseGuards`: beside every robot two followers have place and target at `θ` or higher, the first of the last colour `a`, or the two of different colours.  **They may be of either half**; in
  task 7854 the half of the leader had to be girt.  A leader is blocked (`LooseBlock`) if
  * (A) it is at most `1/10` above `Ξ`, a follower `g` of its half is under `Ξ` and more than `1/2` above its row, and a nearer one is above `Ξ - 1`: `g` was **skipped** in the order of the service; or
  * (B) it is at most `1/10` above `Ξ`, two followers of its half rest at `Ξ`, and some follower of the team is above `Ξ`; or
  * (C) it is under its home line to `Ξ`;

  each time with the targets.
* **`over_or_parted`**, **`over_or_never_parted`**: `over_or_loose` and `over_or_never_loose` with `LooseParted` in place of `OldLoose`: `OldLoose`, and at the first departure `v` neither leader is blocked, if the team is girt at some
  `θ > H - 1/4` and a follower rests at `Ξ`.  This is a condition on one state, at `v`, within one epoch.
* **What this leaves** (`LooseParted.shape`), if at `v` the team is girt at some `θ > H - 1/4` and a follower rests at `Ξ`:
  1. a leader that heads under its home line is still on top, so the first departure is that of a follower;
  2. if a follower is with its target above `Ξ`, no two followers of one half rest at `Ξ`;
  3. if a follower has left `Ξ` downwards (its old target is `H`, or it has the colour `a`), every nearer follower of its half is with place or target not above `Ξ - 1`: it has been served or called, or goes far down itself.  **So it is the next
     in the order of the service.**
* Both hypotheses on `v` follow from conditions at `t` (`LooseOff.held`): a follower counts as a guard at `v` if at `t` it has an old target not under `θ`, or if it has none and a nearer one of its half has one (`LooseHeld`); in the second case
  it rests at `Ξ` at `v`.

## The proof

* **A jam.**  The guards exclude every final phase (`final_shut`, by `no_rows_near` of task 7854).  A service of a level `X` that fits has `X ≥ Ξ`, because of `z`, and `X ≤ Ξ + 1/3 + 1/10`, because the leader is on one of its rays.  Under its
  line no leader is on top of a level `X ≥ Ξ` (`under_shut`).  In (B) `X > Ξ`, and the two followers at `Ξ` would both have to be on their way down, but a leader gives a signal for one column only (`one_signal`, `lift_shut`).  In (A) `g` is
  on its way down, so the leader gives the signal for `g`, and then the nearer follower must be on its row (`near_rows`, `SkipX.shut`).
* The robot `g` itself does not see that its shown colour is wrong.  It moves only on a signal of its leader, and in the reading of the signal the nearer follower is on the level or on its row; both contradict the service that must fit
  (`SkipX.shut_self`).
* So every follower keeps its target (`LooseJam.foll`), the leader has no good view and there is no homecoming (`LooseJam.blind`), the jam lasts (`LooseJam.next`), and `SevenLastAloneAfter.dark_over` ends the start.
* **The first departure.**  Induction over the events with `SevenLastHeld.order_look` and `Service.inOrder_stop`; a move of a robot with an old target counts as a move of length `0` (`LooseRow.next`).

**By hand, with no theorem, what the rest needs.**  If the first to leave is the next follower in the order of the service, the service may go on, if its leader holds the signal for it.  If not, the leader is late, can break from its ray and stop on
the steeper ray of another follower, and can signal a wrong rank; and places can fit a service of a lower level, whose signal points are straight under those for `Ξ`.  If no follower rests at `Ξ` at `v`, or the team is not girt, a level under `Ξ` or
a final phase can fit at once.  No run was searched for this file, and no run that reaches `OldLoose` or `LooseParted` is known to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `O : Opn`: Duo, Frame, and the start is not over up to `T`; so what has it is a
step of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and
`hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`, *Tops* is `top`, *Jam* is `M : LooseJam`.  *Old* is `old`: a follower has another target than its place at `t`.  *Off* is `V : LooseOff` from `t` to `v`.  *Flat* is
`flat`: all followers are at `Ξ` at `t`.  *Team* is `tm : Team` with `hl` (`l'` leads `b'`), and `ho : ¬ Odd n` where it is named.  *View* is `hc` (the shown colours are colours of the team).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`LooseJam.ends`** | Open, Low, Sizes, Cast, Jam at `s`, `darkEpochs` epochs | PROVED here, over time: `False` |
| **`LooseOff.of`** | Duo, Cast, Tops at `t`, `old` (some robot, leader or follower, has another target than its place), `E` (an epoch from `t` to `u`) | PROVED here, over time: `LooseOff` from `t` to some `v ≤ u` |
| **`stuck_of_old`** | Open, Low, Sizes, Cast, Sinks, Tops at `t`, Old, `restEpochs` epochs | PROVED here, over time: `LooseStuck` at some `v ≤ T` |
| **`over_or_parted`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `LooseParted` before `v` |
| **`over_or_never_parted`** | Duo, `8 ≤ n`, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `LooseParted` are OPEN |
| **`LooseStuck.shape`** | Duo, Cast, Sinks, Tops at `t`, Old, `S : LooseStuck`, `lead` (`l'` rests at `t` or heads under its home line), `hθ : H - 1/4 < θ`, `G : LooseGuards` at `v`, `hz` (`z` rests at `Ξ` at `v`) | PROVED here, one state |
| **`LooseParted.shape`** | Duo, Cast, Sinks at `t`, `P : LooseParted`; in the conclusion `θ > H - 1/4`, `LooseGuards` and a follower at rest at `Ξ` at `v` | PROVED here, one state, for both leaders |
| **`LooseOff.held`** | Duo, Tops, Off, `hθ : θ ≤ Ξ`; in the conclusion a team girt by `LooseHeld` at `t`, or a `LooseHeld` follower without old target | PROVED here, from `t` to `v` |
| `LooseJam.next`, `LooseJam.foll` | Open, `t ≤ T`, Cast, Jam; for the second `hi` (a follower) | PROVED here, one event |
| `LooseJam.blind` | Duo, Cast, Jam | PROVED here, one state |
| `LooseJam.shut` | Duo, Cast, Jam, `tm : Team`, View, `cf` (the colours of all followers but `i` are right), `hS` (a level fits) | PROVED here, one state: `i` is the skipped follower and a service fits |
| `LooseJam.skip_at` | Duo, `low`, `hk`, `h1`, `h2` (the parts of (A) for the places) | PROVED here, one state |
| `LooseRow.base` | Duo, Cast, Tops at `t` | PROVED here, one state |
| `LooseRow.next` | Duo, `R : LooseRow` at `q`, `still` (robots with old targets have place and target of `t`) | PROVED here, one event |
| `LooseRow.serve` | `R : LooseRow`, `hk`, `kΞ` (a follower counts as standing at `Ξ`) | PROVED here, one state |
| `LooseFar.next` | Duo, Flat, `h : LooseFar` at `q`, `R : LooseRow` at `q + 1` | PROVED here, one event |
| `LooseOff.band` | Duo, Cast, Sinks, Tops at `t`, Off, Old, `hg` (a follower) | PROVED here, one state |
| `LooseOff.lead` | Duo, Tops at `t`, Off, Old, `h` (`l'` rests at `t` or heads under its home line) | PROVED here, one state |
| `LooseOff.under` | Duo, Tops at `t`, Off, `h` (`l'` heads under its home line at `t`), `go` (it has left its place) | PROVED here, one state |
| `LooseStuck.symm` | `h : LooseStuck` | PROVED here |
| `half_above` | Cast, Sinks, Flat, `hg` (a follower), `h` (it has the colour `a`, or the target height `H`) | PROVED here, one state |
| `lead_of_loose` | Duo, `V : OldLoose` | PROVED here, one state |
| `SkipX.shut` | `S : SkipX`, Team, `ho`, `hz` (a follower at `Ξ`), View, `cg` (the shown colour of `g` is right) | PROVED here, one state: no service fits |
| `SkipX.shut_self` | `S : SkipX`, Team, `ho`, `hz`, View, `h1`, `h2`, `hs` (the leader is on a signal point for `g`, of the rank `q` and the level `Y`), `hk` (`k` is on `Y` or on its row for `Y`) | PROVED here, one state: no service fits |
| `lift_shut` | Team, `hf`, `hk`, `ne`, `h1`, `h2` (two followers of the half at `Ξ`), `hg` (a follower above `Ξ`), `low` (the leader is at most `1/10` above `Ξ`), View | PROVED here, one state: no service fits |
| `under_shut` | Team, `ho`, `hu` (the leader is `UnderLine` to `Ξ`), `hz` (a follower at `Ξ`), View | PROVED here, one state: no service fits |
| `final_shut` | `gd : GirtX`, `ceil` (no follower above `ζ`), `hζ : ζ < θ + 1/2`, `last`, `hues` (the colours, as in `Cast`), `cf` (the colours of all followers but `i` are right) | PROVED here, one state: no final phase fits |
| `near_rows` | Team, `ho`, View, `hf`, `of`, `h1`, `h2`, `hs` (the leader is on a signal point for `f`), `hk`, `ok`, `near` (`k` is nearer in its half), `hI` (a service fits) | PROVED here, one state |
| `svc_any` | Team, `hf`, `o` (a follower of the half), `hI` (a service fits) | PROVED here, one state |
| `one_signal` | `hb`, `hf`, `hg`, `of`, `og`, `ff`, `fg` (two followers of the half of `b'`), `h1`, `h2`, `h1'`, `h2'` (ranks from `1` to `κ`), `h` (the signal points are equal) | PROVED here |
| `of_sigOf` | `h` (a signal point in lowered heights) | PROVED here |
| `row_below` | `ha` (a colour of the team) | PROVED here |
| `LooseGuards.at` | Duo, `G : LooseGuards` | PROVED here, one state |
| `plc_mix` | Duo, `hP` (`P` holds between two heights if at both), `h1`, `h2` (`P` for place and target) | PROVED here, one event |
| `SkipX`, `LooseGuards`, `LooseSkip`, `LooseLift`, `LooseBlock`, `LooseJam`, `LooseSpot`, `LooseAim`, `LooseRow`, `LooseFar`, `LooseOff`, `LooseStuck`, `LooseHeld`, `LooseParted` | | DEFINED |
| No state after `Sinks` is a `LooseParted`, or the start is over in time after such a state | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `OldLoose`, `LooseParted` or a `LooseJam` is given in Lean.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`LooseParted`**, in each of the three alternatives of `OldLoose` (half girt at no `θ > H - 1/4`; both leaders call; a second level).  At the first departure `v` one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **no follower rests at `Ξ`**: each one has an old target, or has been served or called;
  3. **the first to leave is the next follower in the order of the service** of its half, downwards: every nearer one is with place or target not above `Ξ - 1`;
  4. **the first to leave goes up**, and no two followers of one half rest at `Ξ`;
  5. **the first to leave is the follower `u` of `Late`**, if its target is neither `H` nor more than `1/2` above its row for `Ξ`.
* So `over_or_parted` and `over_or_never_parted` keep an alternative.
* What happens after `v` in these cases: a call for a wrong rank, a leader on the ray of another follower, a service of a level under `Ξ`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `over_or_never_parted` says nothing about it.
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

namespace SevenLastManyEightLoose

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point ne_zero)
open SevenLastBadInside (Shown reach_ge gate rank_ge)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate lead_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Foe Kin Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightAligned (Tops)
open SevenLastManyEightCalls (UnderLine UnderLine.mix UnderLine.sink UnderLine.weak order_top serve_of_order serve_band callEpochs)
open SevenLastManyEightOld (no_line band_of_sinks)
open SevenLastManyEightMove (GirtX no_rows_near plc_ge cast_last cast_hues shown_eq OldLoose over_or_loose over_or_never_loose above_row ceil_of_sinks)

/-! ## 1. Views that fit nothing -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b' θ ζ Ξ ρ v X Y : ℝ} {l' i f k g : Fin n} {a : Fin m} {c : Fin n → Fin m}
  {z : ℝ × ℝ} {κ q q' : ℕ}

/-- One point is a signal for one column and one level only. -/
theorem one_signal (hb : Base n b') (hf : OnCol n (x f).1) (hg : OnCol n (x g).1) (of : Own b' (x f).1) (og : Own b' (x g).1) (ff : Foll n (x f).1) (fg : Foll n (x g).1)
    (h1 : 1 ≤ q) (h2 : q ≤ κ) (h1' : 1 ≤ q') (h2' : q' ≤ κ) (h : sig n κ b' X (x f).1 q = sig n κ b' Y (x g).1 q') : X = Y ∧ (x f).1 = (x g).1 := by
  obtain ⟨j, s, hj, hjn, hs, hu⟩ := col_offset hb hf of ff
  obtain ⟨j', s', hj', hjn', hs', hu'⟩ := col_offset hb hg og fg
  rw [hu, hu'] at h
  obtain ⟨r1, r2, r3, -⟩ := p4_decode n κ b' X Y j j' q q' s s' hj hj' hjn hjn' h1 h2 h1' h2' hs hs' h
  exact ⟨r1, by rw [hu, hu', r2, r3]⟩

/-- A signal point, with the heights lowered by `v`. -/
theorem of_sigOf (h : ((x l').1, (x l').2 - v) = sigOf n (palette col) b' X (((x f).1, (x f).2 - v), c f)) :
    x l' = sig n (palette col).card b' (X + v) (x f).1 (rk (palette col) (c f)) := by
  have h5 : (x l').1 = (sig n (palette col).card b' X (x f).1 (rk (palette col) (c f))).1 := (Prod.ext_iff.1 h).1
  refine Prod.ext h5 ?_
  have h6 : (x l').2 - v = X - Real.sin (ang n (palette col).card b' (x f).1 (rk (palette col) (c f))) / 3 := congrArg Prod.snd h
  show (x l').2 = X + v - Real.sin (ang n (palette col).card b' (x f).1 (rk (palette col) (c f))) / 3
  linarith

/-- **What a service view says of a follower**, whatever its shown colour is: it is on the level, on the row of this colour, or its leader is on its signal point. -/
theorem svc_any (tm : Team x col e) (hl : Leads x b' l') (hf : Foll n (x f).1) (o : Own b' (x f).1) (hI : InService n (palette col) (Shown x c v) X) :
    (x f).2 = X + v ∨ (x f).2 = row (X + v) (rk (palette col) (c f)) ∨ ((x f).2 < X + v ∧ x l' = sig n (palette col).card b' (X + v) (x f).1 (rk (palette col) (c f))) := by
  rcases hI.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨β, hβ, ho, ⟨-, h4⟩, y, hy, hw, h5⟩
  · have h1 : (x f).2 - v = X := h1
    exact .inl (by linarith)
  · have h1 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h1
    refine .inr (.inl ?_)
    show (x f).2 = X + v - ((rk (palette col) (c f) : ℝ) + 1 / 2)
    linarith
  · obtain ⟨p, rfl⟩ := Shown.ex hy
    have h4 : (x f).2 - v < X := h4
    obtain rfl := own_unique hβ hl.1 (tm.onCol hf) ho o
    obtain rfl := tm.lead_one ⟨hβ, hw⟩ hl
    exact .inr (.inr ⟨by linarith, of_sigOf h5⟩)

/-- **A leader on a signal point for `f`, in a service**: every nearer follower of its half is on the row of its shown colour. -/
theorem near_rows (tm : Team x col e) (ho : ¬ Odd n) (hc : ∀ j, c j ∈ palette col) (hl : Leads x b' l') (hf : Foll n (x f).1) (of : Own b' (x f).1)
    (h1 : 1 ≤ q) (h2 : q ≤ (palette col).card) (hs : x l' = sig n (palette col).card b' (X + v) (x f).1 q) (hk : Foll n (x k).1) (ok : Own b' (x k).1)
    (near : |(x k).1 - b'| < |(x f).1 - b'|) (hI : InService n (palette col) (Shown x c v) X) : (x k).2 = row (X + v) (rk (palette col) (c k)) := by
  have hb := ne_zero tm.n5 ho hl.1
  obtain ⟨s1, -, -, s4⟩ := sig_point (Ξ := X + v) tm.n5 ho hl.1 (tm.onCol hf) of hf h1 h2
  rw [← hs] at s1 s4
  rcases hI.2.2 b' hl.1 _ (Shown.mem l') hl.2 with h | ⟨y, hy, hw, oy, ⟨s, s0, s1', e1, e2⟩, hr⟩
  · exfalso
    have h3 : (x l').1 = b' := (Prod.ext_iff.1 h).1
    rw [h3, SevenOver.offs_self] at s1
    exact lt_irrefl _ s1
  obtain ⟨j, rfl⟩ := Shown.ex hy
  obtain ⟨-, -, -, t4⟩ := sig_point (Ξ := X) tm.n5 ho hl.1 (tm.onCol hw) oy hw (rk_pos (hc j)) (rk_le (palette col) (c j))
  have e1 : (x l').1 - b' = s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 - b') := e1
  have e2 : (x l').2 - v - X = s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).2 - X) := e2
  have e3 : offs b' (x l').1 = s * offs b' (sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 := by
    have h3 : (x l').1 = b' + s * ((sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).1 - b') := by linarith
    rw [h3, offs_mix hb, SevenOver.offs_self]; ring
  have hs1 : s = 1 := by
    have h3 : s ^ 2 = 1 := by
      have h4 : X + v - (x l').2 = s * (X - (sig n (palette col).card b' X (x j).1 (rk (palette col) (c j))).2) := by linarith
      rw [e3, h4] at s4
      nlinarith
    nlinarith
  rw [hs1, one_mul] at e1 e2
  have h3 : x l' = sig n (palette col).card b' (X + v) (x j).1 (rk (palette col) (c j)) := 
    of_sigOf (c := c) (Prod.ext (sub_left_inj.1 e1) (sub_left_inj.1 e2))
  obtain ⟨-, h4⟩ := one_signal hl.1 (tm.onCol hf) (tm.onCol hw) of oy hf hw h1 h2 (rk_pos (hc j)) (rk_le _ _) (hs.symm.trans h3)
  have h5 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := hr _ (Shown.mem k) hk ok (by show |(x k).1 - b'| < |(x j).1 - b'|; rw [← h4]; exact near)
  show (x k).2 = X + v - ((rk (palette col) (c k) : ℝ) + 1 / 2)
  linarith

theorem row_below (Y : ℝ) (a : Fin m) (ha : a ∈ palette col) : row Y (rk (palette col) a) ≤ Y - 3 / 2 := by
  have h : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ha
  show Y - ((rk (palette col) a : ℝ) + 1 / 2) ≤ _
  linarith

/-- **The places of a jam (A)**: `m` is off the level, strictly between `Ξ` and its row and more than `1/2` above the row; `k`, nearer in the same half, is above `Ξ - 1`; the leader is at most `1/10` above `Ξ`. -/
structure SkipX (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b' Ξ : ℝ) (l' k g : Fin n) : Prop where
  fk : Foll n (x k).1 ∧ Own b' (x k).1
  fm : Foll n (x g).1 ∧ Own b' (x g).1
  near : |(x k).1 - b'| < |(x g).1 - b'|
  high : Ξ - 1 < (x k).2
  off : rowOf col Ξ g + 1 / 2 < (x g).2 ∧ (x g).2 < Ξ
  low : (x l').2 ≤ Ξ + 1 / 10

/-- **(A)** No service fits, of any level, if the shown colour of `g` is right. -/
theorem SkipX.shut (S : SkipX x col b' Ξ l' k g) (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hz : Foll n (x f).1 ∧ (x f).2 = Ξ) (hc : ∀ j, c j ∈ palette col)
    (cg : c g = col g) : ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have h1 := foll_le hz.1 (.inl hI)
  have h2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge (hI.2.2 b' hl.1 _ (Shown.mem l') hl.2)
  have h3 := S.low
  rw [hz.2] at h1
  rcases svc_any tm hl S.fm.1 S.fm.2 hI with h | h | ⟨-, h⟩
  · linarith [S.off.2]
  · have h4 : (x g).2 = X + v - ((rk (palette col) (c g) : ℝ) + 1 / 2) := h
    have h5 : Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) + 1 / 2 < (x g).2 := S.off.1
    rw [cg] at h4; linarith
  · have h4 := near_rows tm ho hc hl S.fm.1 S.fm.2 (rk_pos (hc g)) (rk_le _ _) h S.fk.1 S.fk.2 S.near hI
    linarith [row_below (col := col) (X + v) (c k) (hc k), S.high]

/-- **(A), the look of `g` itself**: a leader that is on a signal point for `g`, of any rank and level, with `k` on that level or on its row, fits no service. -/
theorem SkipX.shut_self (S : SkipX x col b' Ξ l' k g) (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hz : Foll n (x f).1 ∧ (x f).2 = Ξ) (hc : ∀ j, c j ∈ palette col)
    (h1 : 1 ≤ q) (h2 : q ≤ (palette col).card) (hs : x l' = sig n (palette col).card b' Y (x g).1 q) (hk : (x k).2 = Y ∨ (x k).2 = rowOf col Y k) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have a1 := foll_le hz.1 (.inl hI)
  have a2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge (hI.2.2 b' hl.1 _ (Shown.mem l') hl.2)
  have a3 := S.low
  have a4 := S.high
  rw [hz.2] at a1
  obtain ⟨-, -, s3, -⟩ := sig_point (Ξ := Y) tm.n5 ho hl.1 (tm.onCol S.fm.1) S.fm.2 S.fm.1 h1 h2
  rw [← hs] at s3
  have kY : (x k).2 = Y := hk.resolve_right fun h => by linarith [rowOf_le col Y k]
  rcases svc_any tm hl S.fk.1 S.fk.2 hI with h | h | ⟨-, h⟩
  · have eY : Y = X + v := by rw [← kY, h]
    rw [eY] at hs
    have h4 := near_rows tm ho hc hl S.fm.1 S.fm.2 h1 h2 hs S.fk.1 S.fk.2 S.near hI
    linarith [row_below (col := col) (X + v) (c k) (hc k)]
  · linarith [row_below (col := col) (X + v) (c k) (hc k)]
  · have h4 := (one_signal hl.1 (tm.onCol S.fk.1) (tm.onCol S.fm.1) S.fk.2 S.fm.2 S.fk.1 S.fm.1 (rk_pos (hc k)) (rk_le _ _) h1 h2 (h.symm.trans hs)).2
    have h5 := S.near
    rw [h4] at h5
    exact lt_irrefl _ h5

/-- **(B)** No service fits, of any level and for any shown colours, if a follower is above `Ξ`, two followers of one half are at `Ξ`, and their leader is at most `1/10` above `Ξ`. -/
theorem lift_shut (tm : Team x col e) (hl : Leads x b' l') (hf : Foll n (x f).1 ∧ Own b' (x f).1) (hk : Foll n (x k).1 ∧ Own b' (x k).1) (ne : f ≠ k)
    (h1 : (x f).2 = Ξ) (h2 : (x k).2 = Ξ) (hg : Foll n (x g).1 ∧ Ξ < (x g).2) (low : (x l').2 ≤ Ξ + 1 / 10) (hc : ∀ j, c j ∈ palette col) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have a1 := foll_le hg.1 (.inl hI)
  have a2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge (hI.2.2 b' hl.1 _ (Shown.mem l') hl.2)
  have key : ∀ {j}, Foll n (x j).1 ∧ Own b' (x j).1 → (x j).2 = Ξ → x l' = sig n (palette col).card b' (X + v) (x j).1 (rk (palette col) (c j)) := fun {j} hj hΞ => by
    rcases svc_any tm hl hj.1 hj.2 hI with h | h | ⟨-, h⟩
    · linarith [hg.2]
    · linarith [row_below (col := col) (X + v) (c j) (hc j)]
    · exact h
  have h4 := (one_signal hl.1 (tm.onCol hf.1) (tm.onCol hk.1) hf.2 hk.2 hf.1 hk.1 (rk_pos (hc f)) (rk_le _ _) (rk_pos (hc k)) (rk_le _ _) ((key hf h1).symm.trans (key hk h2))).2
  exact ne (tm.foll_inj hf.1 hk.1 h4)

/-- **(C)** No service fits, of any level and for any shown colours, if a leader is under its home line to `Ξ` and a follower is at `Ξ`. -/
theorem under_shut (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hu : UnderLine b' Ξ (x l')) (hz : Foll n (x f).1 ∧ (x f).2 = Ξ) (hc : ∀ j, c j ∈ palette col) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have h1 := foll_le hz.1 (.inl hI)
  have h2 := lead_in_service tm ho hl hu.1 hc hI
  have h3 := hu.2
  rw [h2] at h3
  have h3 : X + v < Ξ + min (offs b' b') (2 / 5) / 4 := h3
  rw [SevenOver.offs_self, min_eq_left (by norm_num)] at h3
  rw [hz.2] at h1
  linarith

/-- **No final phase fits over a girt team.** -/
theorem final_shut (gd : GirtX x col a θ) (ceil : ∀ f, Foll n (x f).1 → (x f).2 ≤ ζ) (hζ : ζ < θ + 1 / 2)
    (last : ∀ f, Foll n (x f).1 → col f ≠ a → rk (palette col) (col f) < rk (palette col) a)
    (hues : ∃ f f', ((Foll n (x f).1 ∧ col f ≠ a) ∧ Foll n (x f').1 ∧ col f' ≠ a) ∧ col f ≠ col f') (cf : ∀ f, f ≠ i → Foll n (x f).1 → c f = col f) :
    ¬ InFinal n (palette col) (Shown x c v) X := fun hF => by
  refine no_rows_near (i := i) (Y := X + v) gd ceil hζ last hues fun f hf h => ?_
  have h1 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (hF.1 _ (Shown.mem f) h).1
  rw [cf f hf h] at h1
  rwa [show (x f).2 - (X + v - ((rk (palette col) (col f) : ℝ) + 1 / 2)) = (x f).2 - v - (X - ((rk (palette col) (col f) : ℝ) + 1 / 2)) by ring]

end places

/-! ## 2. Runs: a jam ends the start -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ θ ζ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' k z : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v q u : ℕ}

/-- **The team is girt** at `θ`: beside every robot two followers are at `θ` or higher with place and target (they may be the same), the first of the colour `a`, or the two of different colours.  They may be of either half. -/
def LooseGuards (r : SepERun (axesAt δ) program w.1 w.junk) (α c θ : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop :=
  ∀ i, ∃ k k', ((Inner w.1.n (plc r α c 0 k).1 ∧ θ ≤ (plc r α c t k).2 ∧ θ ≤ (tgt r α c t k).2) ∧ Inner w.1.n (plc r α c 0 k').1 ∧ θ ≤ (plc r α c t k').2 ∧ θ ≤ (tgt r α c t k').2) ∧
    (k ≠ i ∧ k' ≠ i) ∧ (w.1.col k = a ∨ w.1.col k ≠ w.1.col k')

/-- **(A) A skipped follower**: the leader and its target are at most `1/10` above `Ξ`; in its half `g` is, with its target, under `Ξ` and more than `1/2` above its row, and `k`, nearer to the leader, is with its target above `Ξ - 1`. -/
def LooseSkip (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c t l').2 ≤ Ξ + 1 / 10) ∧ ∃ k g, (Mate r α c b' k ∧ Mate r α c b' g ∧ |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'|) ∧
    (Ξ - 1 < (plc r α c t k).2 ∧ Ξ - 1 < (tgt r α c t k).2) ∧
    (rowOf w.1.col Ξ g + 1 / 2 < (plc r α c t g).2 ∧ (plc r α c t g).2 < Ξ) ∧ rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c t g).2 ∧ (tgt r α c t g).2 < Ξ

/-- **(B) A lifted follower**: the leader and its target are at most `1/10` above `Ξ`; two followers of its half rest at `Ξ`; and some follower of the team is, with its target, above `Ξ`. -/
def LooseLift (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c t l').2 ≤ Ξ + 1 / 10) ∧ ∃ f k g, (Mate r α c b' f ∧ Mate r α c b' k ∧ f ≠ k ∧ Inner w.1.n (plc r α c 0 g).1) ∧
    ((plc r α c t f).2 = Ξ ∧ (tgt r α c t f).2 = Ξ) ∧ ((plc r α c t k).2 = Ξ ∧ (tgt r α c t k).2 = Ξ) ∧ Ξ < (plc r α c t g).2 ∧ Ξ < (tgt r α c t g).2

/-- **What blocks every service**: (A), (B), or (C) the leader is with its target under its home line to `Ξ`. -/
def LooseBlock (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  LooseSkip r α c b' Ξ l' t ∨ LooseLift r α c b' Ξ l' t ∨ (UnderLine b' Ξ (plc r α c t l') ∧ UnderLine b' Ξ (tgt r α c t l'))

/-- **A jam**: the follower `z` rests at `Ξ`; all followers are, with their targets, between `κ + 2` under `Ξ` and `ζ`, less than `1/2` above `θ`; the team is girt at `θ`; and one leader is blocked. -/
structure LooseJam (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ θ ζ : ℝ) (a : Fin w.1.m) (l' z : Fin w.1.n) (t : ℕ) : Prop where
  rest : Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c t z).2 = Ξ ∧ (tgt r α c t z).2 = Ξ
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ ζ) ∧
    Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ ζ
  thin : ζ < θ + 1 / 2
  guard : LooseGuards r α c θ a t
  block : LooseBlock r α c b' Ξ l' t

theorem LooseGuards.at (D : Duo r α c e b b' l l') (G : LooseGuards r α c θ a t) : GirtX (plc r α c t) w.1.col a θ := fun i => by
  obtain ⟨k, k', ⟨h1, h2⟩, h3, h4⟩ := G i
  exact ⟨k, k', ⟨⟨(D.inner t h1.1).foll, h1.2.1⟩, (D.inner t h2.1).foll, h2.2.1⟩, h3, h4⟩

theorem LooseJam.skip_at (D : Duo r α c e b b' l l') {g : Fin w.1.n} (low : (plc r α c t l').2 ≤ Ξ + 1 / 10)
    (hk : Mate r α c b' k ∧ Mate r α c b' g ∧ |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'|) (h1 : Ξ - 1 < (plc r α c t k).2)
    (h2 : rowOf w.1.col Ξ g + 1 / 2 < (plc r α c t g).2 ∧ (plc r α c t g).2 < Ξ) : SkipX (plc r α c t) w.1.col b' Ξ l' k g :=
  ⟨⟨(hk.1.at D t).1.foll, (hk.1.at D t).2⟩, ⟨(hk.2.1.at D t).1.foll, (hk.2.1.at D t).2⟩, by rw [D.column t hk.1.1, D.column t hk.2.1.1]; exact hk.2.2, h1, h2, low⟩

/-- **In a jam no view fits** to anybody that shows the colours of the others and, in case (A), the colour of `g`. -/
theorem LooseJam.shut (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : LooseJam r α c b' Ξ θ ζ a l' z t) (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n}
    {cc : Fin w.1.n → Fin w.1.m} (hc : ∀ j, cc j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) {V X : ℝ}
    (hS : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) :
    ∃ k, SkipX (plc r α c t) w.1.col b' Ξ l' k i ∧ InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X := by
  have hz : Foll w.1.n (plc r α c t z).1 ∧ (plc r α c t z).2 = Ξ := ⟨(D.inner t M.rest.1).foll, M.rest.2.1⟩
  rcases hS with hS | hS
  swap
  · exact (final_shut (i := i) (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin (cast_last D tm C) (cast_hues D C t) cf hS).elim
  rcases M.block with ⟨h1, k, g, h2, h3, h4, -⟩ | ⟨h1, f, k, g, h2, h3, h4, h5⟩ | h
  · have K := LooseJam.skip_at D h1.1 h2 h3.1 h4
    by_cases gi : g = i
    · subst gi; exact ⟨k, K, hS⟩
    · exact (K.shut tm D.even (D.lead' t) hz hc (cf g gi K.fm.1) hS).elim
  · exact (lift_shut (f := f) (k := k) (g := g) tm (D.lead' t) ⟨(h2.1.at D t).1.foll, (h2.1.at D t).2⟩ ⟨(h2.2.1.at D t).1.foll, (h2.2.1.at D t).2⟩ h2.2.2.1 h3.1 h4.1
      ⟨(D.inner t h2.2.2.2).foll, h5.1⟩ h1.1 hc hS).elim
  · exact (under_shut tm D.even (D.lead' t) h.1 hz hc hS).elim

/-- **In a jam** there is no homecoming, and the blocked leader has no good view. -/
theorem LooseJam.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : LooseJam r α c b' Ξ θ ζ a l' z t) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  constructor
  · rintro ⟨H', h1, h2, -⟩
    have hz := h1 z (D.inner t M.rest.1)
    rw [M.rest.2.1] at hz
    subst hz
    rcases M.block with ⟨-, k, g, h3, -, h4, -⟩ | ⟨-, f, k, g, h3, -, -, h5⟩ | h
    · linarith [h1 g (h3.2.1.at D t).1, h4.2]
    · linarith [h1 g (D.inner t h3.2.2.2), h5.1]
    · obtain ⟨⟨-, h3⟩, h4⟩ := h2 b' l' (D.lead' t)
      have h5 := h.1.2
      rw [h4, min_eq_left h3] at h5
      exact lt_irrefl _ h5
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  obtain ⟨k, K, -⟩ := M.shut (i := l') D C tm (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h
  exact SevenLooseHalt.ne_of tm K.fm.1 (D.lead' t) rfl

/-- **In a jam every follower keeps its target**, old or not. -/
theorem LooseJam.foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : LooseJam r α c b' Ξ θ ζ a l' z t) {i : Fin w.1.n}
    (hi : Inner w.1.n (plc r α c 0 i).1) : tgt r α c (t + 1) i = tgt r α c t i := by
  have D := O.duo
  have hi' := D.inner t hi
  rcases D.one t i with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  by_cases h : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := h
    exact SevenLastMono.out_stay O ht hi' hT hp h
  have ins : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => h ⟨β, p, hp, h1⟩
  have tm := team_le D ins
  have hW := O.no_wait ht
  have hz : Foll w.1.n (plc r α c t z).1 ∧ (plc r α c t z).2 = Ξ := ⟨(D.inner t M.rest.1).foll, M.rest.2.1⟩
  rcases SevenLastBadInside.gate tm hW (M.blind D C).1 hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  obtain ⟨k, K, hS⟩ := M.shut D C tm hc cf hS
  rcases SevenSeenService.foll_look tm hW (M.blind D C).1 hi'.foll hT with h | home | ⟨β, p, hp, o, Ξ', q, k1, k2, e1, h2, -, -⟩
  · exact h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X', V, -⟩
    · exact h
    · exact (no_rows_near (i := i) (Y := X') (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin (cast_last D tm C) (cast_hues D C t)
        fun f hf h => (V.others f hf h).1).elim
  · obtain rfl := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) o K.fm.2
    obtain rfl := tm.lead_one hp (D.lead' t)
    exact (K.shut_self tm D.even hp hz hc k1 k2 e1 (h2 k K.fk.1 K.fk.2 fun h => by have := K.near; rw [h] at this; exact lt_irrefl _ this) hS).elim

/-- A height between bounds stays there, if the target is kept. -/
theorem plc_mix (D : Duo r α c e b b' l l') {P : ℝ → Prop} (hP : ∀ x y γ : ℝ, 0 ≤ γ → γ ≤ 1 → P x → P y → P (x + γ * (y - x))) (h1 : P (plc r α c t k).2) (h2 : P (tgt r α c t k).2) :
    P (plc r α c (t + 1) k).2 := by
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1]; exact hP _ _ γ g0 g1 h1 h2
  · rw [e1]; exact h1

/-- **One event**: the jam stays, with the same follower at rest. -/
theorem LooseJam.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : LooseJam r α c b' Ξ θ ζ a l' z t) : LooseJam r α c b' Ξ θ ζ a l' z (t + 1) := by
  have D := O.duo
  have keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i := fun hi => M.foll O ht C hi
  have ge : ∀ {i} {A : ℝ}, A ≤ (plc r α c t i).2 → A ≤ (tgt r α c t i).2 → A ≤ (plc r α c (t + 1) i).2 := fun h1 h2 => plc_ge D h1 h2
  have le : ∀ {i} {A : ℝ}, (plc r α c t i).2 ≤ A → (tgt r α c t i).2 ≤ A → (plc r α c (t + 1) i).2 ≤ A := fun {i A} h1 h2 =>
    plc_mix D (P := (· ≤ A)) (fun x y γ g0 g1 h1 h2 => by show x + γ * (y - x) ≤ A; exact mix_le g0 g1 h1 h2) h1 h2
  have gt : ∀ {i} {A : ℝ}, A < (plc r α c t i).2 → A < (tgt r α c t i).2 → A < (plc r α c (t + 1) i).2 := fun h1 h2 => (lt_min h1 h2).trans_le (ge (min_le_left _ _) (min_le_right _ _))
  have lt : ∀ {i} {A : ℝ}, (plc r α c t i).2 < A → (tgt r α c t i).2 < A → (plc r α c (t + 1) i).2 < A := fun h1 h2 => (le (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h1 h2)
  have low : (plc r α c t l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c t l').2 ≤ Ξ + 1 / 10 → (plc r α c (t + 1) l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c (t + 1) l').2 ≤ Ξ + 1 / 10 := fun h => by
    refine ⟨le h.1 h.2, ?_⟩
    rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
    · rw [e2]; exact h.2
    · exact (D.bad_mono hl (M.blind D C)).2.trans h.1
  refine ⟨⟨M.rest.1, le_antisymm (le M.rest.2.1.le M.rest.2.2.le) (ge M.rest.2.1.ge M.rest.2.2.ge), by rw [keep M.rest.1]; exact M.rest.2.2⟩, fun g hg => ?_, M.thin, fun i => ?_, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    rw [keep hg]
    exact ⟨⟨ge h1 h3, le h2 h4⟩, h3, h4⟩
  · obtain ⟨k, k', ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩ := M.guard i
    exact ⟨k, k', ⟨⟨h1, ge h2 h3, by rw [keep h1]; exact h3⟩, h4, ge h5 h6, by rw [keep h4]; exact h6⟩, h7⟩
  · rcases M.block with ⟨h1, k, g, h2, ⟨h3, h3'⟩, ⟨h4, h5⟩, h6, h7⟩ | ⟨h1, f, k, g, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, h5, h5'⟩ | ⟨h1, h2⟩
    · refine .inl ⟨low h1, k, g, h2, ?_⟩
      rw [keep h2.1.1, keep h2.2.1.1]
      exact ⟨⟨gt h3 h3', h3'⟩, ⟨gt h4 h6, lt h5 h7⟩, h6, h7⟩
    · refine .inr (.inl ⟨low h1, f, k, g, h2, ?_⟩)
      rw [keep h2.1.1, keep h2.2.1.1, keep h2.2.2.2]
      exact ⟨⟨le_antisymm (le h3.le h3'.le) (ge h3.ge h3'.ge), h3'⟩, ⟨le_antisymm (le h4.le h4'.le) (ge h4.ge h4'.ge), h4'⟩, gt h5 h5', h5'⟩
    · refine .inr (.inr ?_)
      rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
      · refine ⟨?_, by rw [e2]; exact h2⟩
        rcases g0.eq_or_lt with rfl | g0
        · rw [e1, show partWay (plc r α c t l') (tgt r α c t l') 0 = plc r α c t l' by unfold partWay; simp]
          exact h1
        · rw [e1]; exact .mix D.b0' h1.weak h2 g0 g1
      · have h := D.bad_mono hl (M.blind D C)
        rw [e1]
        exact ⟨h1, h1.sink h.1 h.2⟩

/-- **A jam ends the start**, at any time of the run and whatever old targets there are. -/
theorem LooseJam.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : LooseJam r α c b' Ξ θ ζ a l' z s) (hE : r.EpochsBetween (darkEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → LooseJam r α c b' Ξ θ ζ a l' z t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => M
    | succ t ht ih => exact fun hT => (ih (by omega)).next O (by omega) C
  have top : (plc r α c s l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c s l').2 ≤ Ξ + 1 / 10 := by
    rcases M.block with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · exact h
    · exact ⟨by linarith [h1.2, min_le_right (offs b' (plc r α c s l').1) (2 / 5)], by linarith [h2.2, min_le_right (offs b' (tgt r α c s l').1) (2 / 5)]⟩
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := z) (y := Ξ) (F := Ξ - (palette w.1.col).card - 2) D O.frame hH hN hJ M.rest.1
    ⟨fun τ h1 h2 => ((run τ h1 h2).blind D C).1, fun τ h1 h2 => ((run τ h1 h2).blind D C).2, fun τ h1 h2 i hi => ((run τ h1 h2).band i (D.inner 0 hi)).1.1,
      fun τ h1 h2 => (run τ h1 h2).rest.2⟩ ⟨by linarith [top.1, hH.1], by linarith [top.2, hH.1]⟩ hE
  exact O.opn u₀ h1 h2

/-! ## 3. The first departure -/

/-- The place of `j` at `q`; for a robot with an old target at `t`, its place at `t`. -/
def LooseSpot (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t q : ℕ) (j : Fin w.1.n) : ℝ × ℝ :=
  if tgt r α c t j = plc r α c t j then plc r α c q j else plc r α c t j

/-- The target of `j` at `q`; for a robot with an old target at `t`, its place at `t`. -/
def LooseAim (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t q : ℕ) (j : Fin w.1.n) : ℝ × ℝ :=
  if tgt r α c t j = plc r α c t j then tgt r α c q j else plc r α c t j

/-- **Would the robots with old targets at `t` rest where they stood**, the state at `q` would be a service in order of the level `Ξ`. -/
def LooseRow (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (t q : ℕ) : Prop :=
  Team (LooseSpot r α c t q) w.1.col e ∧ Service.InOrder w.1.col (LooseSpot r α c t q) (LooseAim r α c t q) Ξ

/-- Followers of one half farther from the base than one with an old target at `t`, and without an old target themselves, rest at `q` where they stood at `t`. -/
def LooseFar (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t q : ℕ) : Prop :=
  ∀ β g k, Base w.1.n β → Mate r α c β g → Mate r α c β k → |(plc r α c 0 g).1 - β| < |(plc r α c 0 k).1 - β| → tgt r α c t g ≠ plc r α c t g → tgt r α c t k = plc r α c t k →
    plc r α c q k = plc r α c t k ∧ tgt r α c q k = plc r α c t k

/-- **The first departure** after `t`: at `v` a robot with an old target at `t` has left its place, and before `v` none had. -/
structure LooseOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (t v : ℕ) : Prop where
  after : t < v
  first : ∀ q, t ≤ q → q < v → ∀ j, tgt r α c t j ≠ plc r α c t j → plc r α c q j = plc r α c t j ∧ tgt r α c q j = tgt r α c t j
  gone : ∃ j, tgt r α c t j ≠ plc r α c t j ∧ plc r α c v j ≠ plc r α c t j
  way : ∀ j, tgt r α c t j ≠ plc r α c t j → tgt r α c v j = tgt r α c t j ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c v j = partWay (plc r α c t j) (tgt r α c t j) β
  row : LooseRow r α c Ξ e t v
  far : LooseFar r α c t v

/-- **At a common height the state at `t` itself** is such a service. -/
theorem LooseRow.base (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (top : Tops r α c b b' Ξ l l' t) : LooseRow r α c Ξ e t t := by
  have e1 : LooseSpot r α c t t = plc r α c t := funext fun j => by unfold LooseSpot; split_ifs <;> rfl
  have e2 : LooseAim r α c t t = plc r α c t := funext fun j => by
    unfold LooseAim; split_ifs with h
    · exact h
    · rfl
  have home : ∀ β p, Leads (plc r α c t) β p → plc r α c t p = (β, Ξ) := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact top.2.1
    · exact top.2.2
  have tm := team_le D fun β p hp => by rw [home β p hp]; exact (SevenOver.offs_self β).le
  obtain ⟨f, g, ⟨h1, h2⟩, ne⟩ := C.hues
  unfold LooseRow
  rw [e1, e2]
  exact ⟨tm, order_top tm ⟨f, g, (D.inner t h1.1).foll, (D.inner t h2.1).foll, ne⟩ (fun f hf => top.1 f (inner_of tm hf)) home⟩

/-- **One event** before the first departure. -/
theorem LooseRow.next (D : Duo r α c e b b' l l') (R : LooseRow r α c Ξ e t q)
    (still : ∀ j, tgt r α c t j ≠ plc r α c t j → plc r α c q j = plc r α c t j ∧ tgt r α c q j = tgt r α c t j) : LooseRow r α c Ξ e t (q + 1) := by
  obtain ⟨tm, hC⟩ := R
  have e0 : LooseSpot r α c t q = plc r α c q := funext fun j => by
    unfold LooseSpot; split_ifs with h
    · rfl
    · exact (still j h).1.symm
  by_cases hL : ∃ i, r.Looks q i
  · obtain ⟨i, hi⟩ := hL
    obtain ⟨q1, q2, q3⟩ := D.look hi
    have new : tgt r α c t i = plc r α c t i := by
      by_contra h
      exact h (by rw [← (still i h).2, q1, (still i h).1])
    have oth : ∀ j, j ≠ i → tgt r α c (q + 1) j = tgt r α c q j := fun j hj => by
      rcases D.one q j with ⟨β, -, -, -, h⟩ | ⟨hj', -⟩
      · exact h
      · exact absurd (SevenNoSink.looks_same hj' hi) hj
    have e1 : LooseSpot r α c t (q + 1) = LooseSpot r α c t q := by unfold LooseSpot; rw [q2]
    rw [e0] at tm hC
    have hk := SevenLastHeld.order_look tm hC q3 (by unfold LooseAim; rw [ite_eq_left new]; exact q1)
    have ex : Function.update (LooseAim r α c t q) i (tgt r α c (q + 1) i) = LooseAim r α c t (q + 1) := by
      funext j
      by_cases hj : j = i
      · rw [hj, Function.update_self]; unfold LooseAim; rw [ite_eq_left new]
      · rw [Function.update_of_ne hj]; unfold LooseAim; rw [oth j hj]
    rw [ex] at hk
    unfold LooseRow
    rw [e1, e0]
    exact ⟨tm, hk⟩
  have mv : ∀ i, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (q + 1) i = partWay (plc r α c q i) (tgt r α c q i) β ∧ tgt r α c (q + 1) i = tgt r α c q i :=
    fun i => (D.one q i).resolve_right fun h => hL ⟨i, h.1⟩
  choose β b0 b1 e1 e2 using mv
  have hs := Service.inOrder_stop tm hC (s := β) fun i => ⟨b0 i, b1 i⟩
  have ex : (fun j => partWay (LooseSpot r α c t q j) (LooseAim r α c t q j) (β j)) = LooseSpot r α c t (q + 1) := by
    funext j
    unfold LooseSpot LooseAim
    split_ifs
    · exact (e1 j).symm
    · exact mix_self _ _
  have ey : LooseAim r α c t q = LooseAim r α c t (q + 1) := by unfold LooseAim; simp only [e2]
  rw [ex, ey] at hs
  exact hs

/-- In such a state, with a robot `g` of old target at `Ξ`, the leaders are on rays and the state is a service. -/
theorem LooseRow.serve (R : LooseRow r α c Ξ e t q) (hk : Foll w.1.n (LooseSpot r α c t q k).1) (kΞ : (LooseSpot r α c t q k).2 = Ξ) :
    Serve w.1.col (LooseSpot r α c t q) (LooseAim r α c t q) Ξ ∧ Ord w.1.col (LooseSpot r α c t q) (LooseAim r α c t q) Ξ := by
  rcases R.2.1 with h | F
  · exact h
  exfalso
  have h1 := (abs_le.1 (F.foll k hk).2.1).2
  unfold gap at h1
  linarith [rowOf_le w.1.col Ξ k]

/-- **One event for the farther followers.** -/
theorem LooseFar.next (D : Duo r α c e b b' l l') (flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ) (h : LooseFar r α c t q) (R : LooseRow r α c Ξ e t (q + 1)) :
    LooseFar r α c t (q + 1) := by
  intro β g k hβ hg hk near og nk
  obtain ⟨h1, h2⟩ := h β g k hβ hg hk near og nk
  rcases D.one q k with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, -⟩
  · rw [e1, e2, h1, h2]; exact ⟨mix_self _ _, rfl⟩
  have hp : plc r α c (q + 1) k = plc r α c t k := by rw [e1]; exact h1
  refine ⟨hp, ?_⟩
  have sk : LooseSpot r α c t (q + 1) k = plc r α c t k := by unfold LooseSpot; rw [ite_eq_left nk]; exact hp
  have ak : LooseAim r α c t (q + 1) k = tgt r α c (q + 1) k := by unfold LooseAim; rw [ite_eq_left nk]
  have sg : LooseSpot r α c t (q + 1) g = plc r α c t g := by unfold LooseSpot; rw [ite_eq_right og]
  have cg : (plc r α c t g).1 = (plc r α c 0 g).1 := D.column t hg.1
  have ck : (plc r α c t k).1 = (plc r α c 0 k).1 := D.column t hk.1
  have fg : Foll w.1.n (LooseSpot r α c t (q + 1) g).1 := by rw [sg]; exact (D.inner t hg.1).foll
  have fk : Foll w.1.n (LooseSpot r α c t (q + 1) k).1 := by rw [sk]; exact (D.inner t hk.1).foll
  obtain ⟨S, A⟩ := R.serve fg (by rw [sg]; exact flat g hg.1)
  rcases (S.foll k fk).2 with ⟨h3, -⟩ | ⟨-, -, -, β', p, hp', op, h3, -⟩
  · rw [ak, sk] at h3; exact h3
  exfalso
  have ok : Own β (LooseSpot r α c t (q + 1) k).1 := by rw [sk, ck]; exact hk.2
  have h4 := (A β' p hp').1 k fk op 1 one_pos le_rfl (by rw [onWay_one]; exact h3)
  have eβ : β' = β := own_unique hp'.1 hβ (R.1.onCol fk) op ok
  subst eβ
  have h5 := h4 g fg (by rw [sg, cg]; exact hg.2) (by rw [sg, sk, cg, ck]; exact near)
  rw [sg, flat g hg.1] at h5
  linarith [rowOf_le w.1.col Ξ g]

/-- **The first departure comes within one epoch.** -/
theorem LooseOff.of (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (top : Tops r α c b b' Ξ l l' t) (old : ∃ j, tgt r α c t j ≠ plc r α c t j) (E : r.Epoch t u) :
    ∃ v ≤ u, LooseOff r α c Ξ e t v := by
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  obtain ⟨j, hj⟩ := old
  obtain ⟨v₀, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E j
  have hex : ∃ v, t ≤ v ∧ ∃ j, tgt r α c t j ≠ plc r α c t j ∧ plc r α c v j ≠ plc r α c t j := ⟨v₀, v1, j, hj, by rw [v4]; exact hj⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have vv : Nat.find hex ≤ v₀ := Nat.find_min' hex ⟨v1, j, hj, by rw [v4]; exact hj⟩
  have no : ∀ q, t ≤ q → q < Nat.find hex → ∀ j, tgt r α c t j ≠ plc r α c t j → plc r α c q j = plc r α c t j := fun q h1 h2 j hj => by
    by_contra h
    exact Nat.find_min hex h2 ⟨h1, j, hj, h⟩
  generalize Nat.find hex = v at g1 g2 vv no
  have tv : t < v := g1.lt_of_ne fun h => by
    obtain ⟨j, -, h1⟩ := g2
    exact h1 (by rw [h])
  -- the old targets are kept as long as nobody has left
  have old : ∀ q, t ≤ q → q ≤ v → ∀ j, tgt r α c t j ≠ plc r α c t j → tgt r α c q j = tgt r α c t j := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ _ _ => rfl
    | succ q hq ih =>
      intro h j hj
      rcases D.one q j with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, -⟩
      · rw [e2]; exact ih (by omega) j hj
      · exact absurd (by rw [← ih (by omega) j hj, e0, no q hq (by omega) j hj]) hj
  have run : ∀ q, t ≤ q → q ≤ v → LooseRow r α c Ξ e t q ∧ LooseFar r α c t q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ => ⟨.base D C top, fun _ _ _ _ _ _ _ _ h => ⟨rfl, h⟩⟩
    | succ q hq ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := h1.next D fun j hj => ⟨no q hq (by omega) j hj, old q hq (by omega) j hj⟩
      exact ⟨h3, h2.next D flat h3⟩
  refine ⟨v, by omega, tv, fun q h1 h2 j hj => ⟨no q h1 h2 j hj, old q h1 h2.le j hj⟩, g2, fun j hj => ⟨old v g1 le_rfl j hj, ?_⟩, (run v g1 le_rfl).1, (run v g1 le_rfl).2⟩
  obtain ⟨q, rfl⟩ : ∃ q, v = q + 1 := ⟨v - 1, by omega⟩
  have p1 := no q (by omega) (by omega) j hj
  rcases D.one q j with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · exact ⟨γ, g0, g1, by rw [e1, p1, old q (by omega) (by omega) j hj]⟩
  · exact ⟨0, le_rfl, zero_le_one, by rw [e1, p1]; unfold partWay; simp⟩

/-- **At the first departure** all followers are, with their targets, between `κ + 2` under `Ξ` and `1/4` above `H`. -/
theorem LooseOff.band (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Sinks r α c H a t) (top : Tops r α c b b' Ξ l l' t) (V : LooseOff r α c Ξ e t v)
    (old : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c 0 g).1) :
    (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c v g).2 ∧ (plc r α c v g).2 ≤ H + 1 / 4) ∧ Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c v g).2 ∧ (tgt r α c v g).2 ≤ H + 1 / 4 := by
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  have B := band_of_sinks C F flat
  by_cases og : tgt r α c t g = plc r α c t g
  · obtain ⟨f, hf, of⟩ := old
    have sf : LooseSpot r α c t v f = plc r α c t f := by unfold LooseSpot; rw [ite_eq_right of]
    have sg : LooseSpot r α c t v g = plc r α c v g := by unfold LooseSpot; rw [ite_eq_left og]
    have ag : LooseAim r α c t v g = tgt r α c v g := by unfold LooseAim; rw [ite_eq_left og]
    have S := (V.row.serve (k := f) (by rw [sf]; exact (D.inner t hf).foll) (by rw [sf]; exact flat f hf)).1
    have h := serve_band S (f := g) (by rw [sg]; exact (D.inner v hg).foll)
    rw [sg, ag] at h
    have h1 : rowOf w.1.col Ξ g = Ξ - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2) := rfl
    have h2 : (rk (palette w.1.col) (w.1.col g) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2, B.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2, B.1.2]⟩
  · obtain ⟨e1, β, b0, b1, e2⟩ := V.way g og
    obtain ⟨⟨h1, -⟩, h2, -⟩ := B.2 g hg
    have h3 := ceil_of_sinks F hg
    have h4 := flat g hg
    rw [e1, e2]
    exact ⟨⟨mix_ge b0 b1 h1 h2, mix_le b0 b1 (by rw [h4]; exact B.1.2) h3⟩, h2, h3⟩

/-- **At the first departure** a leader that was on top and rested, or headed under its home line, is at most `1/10` above `Ξ`, with its target. -/
theorem LooseOff.lead (D : Duo r α c e b b' l l') (top : Tops r α c b b' Ξ l l' t) (V : LooseOff r α c Ξ e t v)
    (old : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) (h : tgt r α c t l' = plc r α c t l' ∨ UnderLine b' Ξ (tgt r α c t l')) :
    (plc r α c v l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c v l').2 ≤ Ξ + 1 / 10 := by
  by_cases ol : tgt r α c t l' = plc r α c t l'
  · obtain ⟨f, hf, of⟩ := old
    have sf : LooseSpot r α c t v f = plc r α c t f := by unfold LooseSpot; rw [ite_eq_right of]
    have sl : LooseSpot r α c t v l' = plc r α c v l' := by unfold LooseSpot; rw [ite_eq_left ol]
    have al : LooseAim r α c t v l' = tgt r α c v l' := by unfold LooseAim; rw [ite_eq_left ol]
    have S := (V.row.serve (k := f) (by rw [sf]; exact (D.inner t hf).foll) (by rw [sf]; exact top.1 f (D.inner t hf))).1
    have hl : Leads (LooseSpot r α c t v) b' l' := ⟨(D.lead' v).1, by rw [sl]; exact (D.lead' v).2⟩
    obtain ⟨g, hg, og, s, s', s0, s1, s0', s1', e1, e2, -⟩ := S.lead b' l' hl
    have h1 := (V.row.1.way_facts (col := w.1.col) (Ξ := Ξ) hl.1 hg og s0 s1).2.2.1
    have h2 := (V.row.1.way_facts (col := w.1.col) (Ξ := Ξ) hl.1 hg og s0' s1').2.2.1
    rw [← e1, sl] at h1
    rw [← e2, al] at h2
    exact ⟨by linarith, by linarith⟩
  · have h := h.resolve_left ol
    obtain ⟨e1, β, b0, b1, e2⟩ := V.way l' ol
    have h1 : (tgt r α c t l').2 ≤ Ξ + 1 / 10 := by linarith [h.2, min_le_right (offs b' (tgt r α c t l').1) (2 / 5)]
    rw [e1, e2]
    exact ⟨mix_le b0 b1 (by rw [top.2.2]; show Ξ ≤ _; linarith) h1, h1⟩

/-- **A leader that has left the top** for a point under its home line blocks its half. -/
theorem LooseOff.under (D : Duo r α c e b b' l l') (top : Tops r α c b b' Ξ l l' t) (V : LooseOff r α c Ξ e t v) (h : UnderLine b' Ξ (tgt r α c t l'))
    (go : plc r α c v l' ≠ plc r α c t l') : UnderLine b' Ξ (plc r α c v l') ∧ UnderLine b' Ξ (tgt r α c v l') := by
  have ol : tgt r α c t l' ≠ plc r α c t l' := fun h' => by
    rw [h', top.2.2] at h
    exact SevenLastManyEightCalls.not_underLine_top h
  obtain ⟨e1, β, b0, b1, e2⟩ := V.way l' ol
  have β0 : 0 < β := b0.lt_of_ne fun h' => go (by rw [e2, ← h']; unfold partWay; simp)
  rw [e1, e2]
  refine ⟨.mix D.b0' ?_ h β0 b1, h⟩
  rw [top.2.2]
  show 0 ≤ offs b' b' ∧ Ξ ≤ Ξ + min (offs b' b') (2 / 5) / 4
  rw [SevenOver.offs_self]; norm_num

/-- **What is left at the first departure** `v`: if the team is girt then for some `θ > H - 1/4`, and a follower rests at `Ξ`, neither leader is blocked. -/
structure LooseStuck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (t v : ℕ) : Prop where
  off : LooseOff r α c Ξ e t v
  free : ∀ θ z, H - 1 / 4 < θ → LooseGuards r α c θ a v → Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ →
    ¬ LooseBlock r α c b' Ξ l' v ∧ ¬ LooseBlock r α c b Ξ l v

theorem LooseStuck.symm (h : LooseStuck r α c b b' H Ξ a e l l' t v) : LooseStuck r α c b' b H Ξ a e l' l t v := ⟨h.off, fun θ z h1 h2 h3 => (h.free θ z h1 h2 h3).symm⟩

/-- **The first departure, or the start is over in time**: at a common height in `Sinks`, with an old target of a follower. -/
theorem stuck_of_old (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (F : Sinks r α c H a t) (top : Tops r α c b b' Ξ l l' t)
    (old : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) (hE : r.EpochsBetween (restEpochs J N) t T) : ∃ v ≤ T, LooseStuck r α c b b' H Ξ a e l l' t v := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨f, hf, of⟩ := old
  obtain ⟨v, vu, V⟩ := LooseOff.of D C top ⟨f, of⟩ E
  have hE := epochs_earlier (vu.trans hu) hE
  have jam : ∀ θ z, H - 1 / 4 < θ → LooseGuards r α c θ a v → Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ → ∀ β p, LooseBlock r α c β Ξ p v →
      LooseJam r α c β Ξ θ (H + 1 / 4) a p z v := fun θ z h1 h2 h3 β p h4 => ⟨h3, fun g hg => V.band D C F top ⟨f, hf, of⟩ hg, by linarith, h2, h4⟩
  exact ⟨v, epochs_le hE, V, fun θ z h1 h2 h3 => ⟨fun h => (jam θ z h1 h2 h3 _ _ h).ends O hH hN hJ C hE, fun h => (jam θ z h1 h2 h3 _ _ h).ends O.symm hH.symm hN hJ C.symm hE⟩⟩

/-! ## 4. Which first departures are left -/

/-- **At a common height in `Sinks` an old target is more than `1/2` above the own row for `Ξ`**, if it is `H` or the follower has the colour `a`: so for all followers but the one `u` of `Late`. -/
theorem half_above (C : Cast r α c l l' a) (F : Sinks r α c H a t) (flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ)
    (hg : Inner w.1.n (plc r α c 0 k).1) (h : w.1.col k = a ∨ (tgt r α c t k).2 = H) : rowOf w.1.col Ξ k + 1 / 2 < (tgt r α c t k).2 := by
  have hΞ := (band_of_sinks C F flat).1
  have e1 : rowOf w.1.col Ξ k = Ξ - ((rk (palette w.1.col) (w.1.col k) : ℝ) + 1 / 2) := rfl
  have h1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
  rw [e1]
  rcases h with ga | h
  · rcases F with F | ⟨u, σ, F⟩
    · obtain ⟨f, -, ⟨hf, -⟩, -⟩ := C.hues
      have h2 := ((F.kin k ⟨hg, ga⟩).2 f hf).2
      have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette w.1.col f)
      rw [flat f hf.1] at h2
      unfold SevenLastManyEightLook.lag at h2
      rw [ga]; linarith
    · linarith [(F.kin k ⟨hg, ga⟩).2.1, F.sunk.2, hΞ.2]
  · rw [h]; linarith [hΞ.2]

/-- **In the residual, over a girt team with a follower `z` at rest at `Ξ`:**
(1) a leader with an old target under its home line has not left the top;
(2) if some follower is, with its target, above `Ξ`, then no two followers of one half rest at `Ξ`;
(3) if a follower `g` with an old target under `Ξ` has left `Ξ`, then every nearer follower of its half is, with its place or its target, not above `Ξ - 1`. -/
theorem LooseStuck.shape (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Sinks r α c H a t) (top : Tops r α c b b' Ξ l l' t)
    (old : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) (S : LooseStuck r α c b b' H Ξ a e l l' t v)
    (lead : tgt r α c t l' = plc r α c t l' ∨ UnderLine b' Ξ (tgt r α c t l')) (hθ : H - 1 / 4 < θ) (G : LooseGuards r α c θ a v)
    (hz : Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ) :
    (UnderLine b' Ξ (tgt r α c t l') → plc r α c v l' = (b', Ξ)) ∧
      ((∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ Ξ < (plc r α c v g).2 ∧ Ξ < (tgt r α c v g).2) → ∀ f k, Mate r α c b' f → Mate r α c b' k →
        ((plc r α c v f).2 = Ξ ∧ (tgt r α c v f).2 = Ξ) → ((plc r α c v k).2 = Ξ ∧ (tgt r α c v k).2 = Ξ) → f = k) ∧
      ∀ g k, Mate r α c b' g → Mate r α c b' k → |(plc r α c 0 k).1 - b'| < |(plc r α c 0 g).1 - b'| → (w.1.col g = a ∨ (tgt r α c t g).2 = H) →
        (tgt r α c t g).2 < Ξ → plc r α c v g ≠ plc r α c t g → (plc r α c v k).2 ≤ Ξ - 1 ∨ (tgt r α c v k).2 ≤ Ξ - 1 := by
  have free := (S.free θ z hθ G hz).1
  have low := S.off.lead D top old lead
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  refine ⟨fun h => ?_, fun ⟨g, hg, h1, h2⟩ f k hf hk h3 h4 => ?_, fun g k hg hk near cg lt go => ?_⟩
  · by_contra h'
    exact free (.inr (.inr (S.off.under D top h (by rw [top.2.2]; exact h'))))
  · by_contra ne
    exact free (.inr (.inl ⟨low, f, k, g, ⟨hf, hk, ne, hg⟩, h3, h4, h1, h2⟩))
  · by_contra h
    push Not at h
    have og : tgt r α c t g ≠ plc r α c t g := fun h' => by rw [h', flat g hg.1] at lt; exact lt_irrefl _ lt
    obtain ⟨e1, β, b0, b1, e2⟩ := S.off.way g og
    have β0 : 0 < β := b0.lt_of_ne fun h' => go (by rw [e2, ← h']; unfold partWay; simp)
    have h5 := half_above C F flat hg.1 cg
    have y : (plc r α c v g).2 = Ξ + β * ((tgt r α c t g).2 - Ξ) := by
      rw [e2]
      show (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) = _
      rw [flat g hg.1]
    refine free (.inl ⟨low, k, g, ⟨hk, hg, near⟩, h, ⟨?_, ?_⟩, by rw [e1]; exact ⟨h5, lt⟩⟩)
    · rw [y]; nlinarith
    · rw [y]; nlinarith [mul_pos β0 (sub_pos.2 lt)]

/-- **Not served before the first departure**, a condition at `t` only: `k` has an old target, not under `θ`; or it has none, and a follower nearer to the base in its half has one. -/
def LooseHeld (r : SepERun (axesAt δ) program w.1 w.junk) (α c θ : ℝ) (t : ℕ) (k : Fin w.1.n) : Prop :=
  Inner w.1.n (plc r α c 0 k).1 ∧ ((tgt r α c t k ≠ plc r α c t k ∧ θ ≤ (tgt r α c t k).2) ∨
    (tgt r α c t k = plc r α c t k ∧ ∃ β g, Base w.1.n β ∧ (Mate r α c β g ∧ Mate r α c β k) ∧ |(plc r α c 0 g).1 - β| < |(plc r α c 0 k).1 - β| ∧ tgt r α c t g ≠ plc r α c t g))

/-- **The hypotheses on the time `v` of the first departure follow from the time `t`**: a team girt by held followers is girt at `v`, and a held follower without old target rests at `Ξ` at `v`. -/
theorem LooseOff.held (D : Duo r α c e b b' l l') (top : Tops r α c b b' Ξ l l' t) (V : LooseOff r α c Ξ e t v) (hθ : θ ≤ Ξ) :
    ((∀ i, ∃ k k', (LooseHeld r α c θ t k ∧ LooseHeld r α c θ t k') ∧ (k ≠ i ∧ k' ≠ i) ∧ (w.1.col k = a ∨ w.1.col k ≠ w.1.col k')) → LooseGuards r α c θ a v) ∧
      ∀ z, LooseHeld r α c θ t z → tgt r α c t z = plc r α c t z → Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ := by
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  have rest : ∀ z, LooseHeld r α c θ t z → tgt r α c t z = plc r α c t z → Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ := by
    rintro z ⟨hz, ⟨h, -⟩ | ⟨-, β, g, hβ, ⟨hg, hz'⟩, near, og⟩⟩ nz
    · exact absurd nz h
    · obtain ⟨h1, h2⟩ := V.far β g z hβ hg hz' near og nz
      rw [h1, h2]; exact ⟨hz, flat z hz, flat z hz⟩
  have near : ∀ k, LooseHeld r α c θ t k → Inner w.1.n (plc r α c 0 k).1 ∧ θ ≤ (plc r α c v k).2 ∧ θ ≤ (tgt r α c v k).2 := fun k hk => by
    by_cases ok : tgt r α c t k = plc r α c t k
    · obtain ⟨h1, h2, h3⟩ := rest k hk ok
      exact ⟨h1, by rw [h2]; exact hθ, by rw [h3]; exact hθ⟩
    · have h : θ ≤ (tgt r α c t k).2 := hk.2.elim (fun h => h.2) fun h => absurd h.1 ok
      obtain ⟨e1, β, b0, b1, e2⟩ := V.way k ok
      rw [e1, e2]
      exact ⟨hk.1, mix_ge b0 b1 (by rw [flat k hk.1]; exact hθ) h, h⟩
  refine ⟨fun G i => ?_, rest⟩
  obtain ⟨k, k', ⟨h1, h2⟩, h3⟩ := G i
  exact ⟨k, k', ⟨near k h1, near k' h2⟩, h3⟩

/-! ## 5. The residual and the join -/

/-- **`OldLoose` made smaller**: as in task 7854, and from its first departure on neither leader is blocked over a girt team with a follower at rest at `Ξ`. -/
structure LooseParted (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t T : ℕ) : Prop where
  loose : OldLoose r α c b b' H Ξ a l l' s t T
  stuck : ∃ v ≤ T, LooseStuck r α c b b' H Ξ a e l l' t v

/-- In `OldLoose` each leader rests, or heads under its home line. -/
theorem lead_of_loose (D : Duo r α c e b b' l l') (V : OldLoose r α c b b' H Ξ a l l' s t T) :
    (tgt r α c t l = plc r α c t l ∨ UnderLine b Ξ (tgt r α c t l)) ∧ (tgt r α c t l' = plc r α c t l' ∨ UnderLine b' Ξ (tgt r α c t l')) := by
  rcases V.loose with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨.inl (D.look h).1, h'.imp (fun h => h.1) fun h => h.1⟩
  · exact ⟨h'.imp (fun h => h.1) fun h => h.1, .inl (D.look h).1⟩

/-- **The residual, read**: what `LooseStuck.shape` says, for both leaders. -/
theorem LooseParted.shape (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Sinks r α c H a t) (P : LooseParted r α c b b' H Ξ a e l l' s t T) :
    ∃ v ≤ T, LooseOff r α c Ξ e t v ∧ ∀ θ z, H - 1 / 4 < θ → LooseGuards r α c θ a v → Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ →
      ∀ β p, (β = b ∧ p = l) ∨ (β = b' ∧ p = l') →
        (UnderLine β Ξ (tgt r α c t p) → plc r α c v p = (β, Ξ)) ∧
          ((∃ g, Inner w.1.n (plc r α c 0 g).1 ∧ Ξ < (plc r α c v g).2 ∧ Ξ < (tgt r α c v g).2) → ∀ f k, Mate r α c β f → Mate r α c β k →
            ((plc r α c v f).2 = Ξ ∧ (tgt r α c v f).2 = Ξ) → ((plc r α c v k).2 = Ξ ∧ (tgt r α c v k).2 = Ξ) → f = k) ∧
          ∀ g k, Mate r α c β g → Mate r α c β k → |(plc r α c 0 k).1 - β| < |(plc r α c 0 g).1 - β| → (w.1.col g = a ∨ (tgt r α c t g).2 = H) →
            (tgt r α c t g).2 < Ξ → plc r α c v g ≠ plc r α c t g → (plc r α c v k).2 ≤ Ξ - 1 ∨ (tgt r α c v k).2 ≤ Ξ - 1 := by
  have top := P.loose.move.call.early.top
  have old := P.loose.move.old
  obtain ⟨h1, h2⟩ := lead_of_loose D P.loose
  obtain ⟨v, vT, S⟩ := P.stuck
  refine ⟨v, vT, S.off, fun θ z hθ G hz β p hp => ?_⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact S.symm.shape D.symm C.symm F top.symm old h1 hθ G hz
  · exact S.shape D C F top old h2 hθ G hz

/-- **`OldLoose` made smaller.**  From `Cast`, `Sides` and `Sinks` the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls as `LooseParted` says. -/
theorem over_or_parted (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ LooseParted r α c b b' H Ξ a e l l' s t T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  have hR := epochs_earlier (h2.le.trans ((epochs_le hE₀).trans (epochs_le hE₁))) hE₂
  exact .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V, stuck_of_old O hH hN hJ C F' V.move.call.early.top V.move.old hR⟩

/-- **The join, from a rest**, `n ≥ 8`: as `SevenLastManyEightMove.over_or_never_loose`, with `LooseParted` in place of `OldLoose`. -/
theorem over_or_never_parted (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ LooseParted r α c b b' H Ξ a e l l' τ t T) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (over_or_never_loose D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (over_or_parted D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightLoose

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
