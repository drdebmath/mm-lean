module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightLoose

/-!
# Even teams, C1 with three or more colours: the first departure as a condition on one state, and case 3 made smaller

Hub task 7878, after 7865 (`SevenLastManyEightLoose.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: the residual is now a condition on the places and targets at one time, within one epoch of the call; case 3
of task 7865 is over in time outside `PartedCalls`, and case 4 outside an edge condition.  No case is closed in full, so the join keeps an alternative.**

## The result, inside `Cast`

At `t` a leader calls at the common height `Ξ` (all followers at `Ξ`, both leaders on top, `H ≤ Ξ ≤ H + 1/4`) and a follower has an old target.  Within one epoch, at `v`, a robot with an old target has left its place, for the first time.

* **One state** (`PartedState`, item 1 of the task).  At `v` there is a set `O` of robots on the way from their *tops* (the point at `Ξ`; the base for a leader) to other targets.  With `O` put back on its tops the state is a service in order
  (`PartedOff`).  As it is, it is not in order; and if the team is girt at some `θ > H - 1/4`, there is no jam, of the kind of task 7865 or of the kind below.  Nothing is said of times after `v`.
  `PartedLeft` adds the call at `t` (`OldMove`, times up to `t`) and the bound of one epoch.
* **A jam of the second kind** (`PartedJam`) **ends the start** in `restEpochs` epochs (`PartedJam.ends`), at any time of the run and whatever old targets there are; **no follower has to rest**.  A follower `j` is more than `1/2` above its
  row for `Ξ`; another follower stays above it; the team is girt; and the leader of `j` is *mute* for `j` (`PartedMute`):
  * (edge) it is with its target farther inside than all signal points for `j`, or outside; or
  * (side) another follower of the half rests at `Ξ`, some follower is more than `13/12` under `Ξ`, and the way of the leader meets no signal point of `Ξ` for `j`.
* **Case 3, the first to leave is the next in the order of the service** (`PartedState.half`, first part).  Over a girt team, with a follower that stays above `g`, all that is left is `PartedCalls`: the leader is on the ray to the signal
  point of a follower `f`, not farther than `g`, and it or its target is out at the edge of `g`.  If `g` has the last colour `a`, the leader has the signal point for `g` as its target, or `f` is nearer than `g`.  If a follower is low and
  one rests at `Ξ` in the half, the target is the signal point for `g`.  If `g` is the only robot of `O`, the leader does not rest there: that state is in order, so the start is over at `v` (`PartedOff.served`).
* **Case 4, the first to leave goes up** (`PartedState.half`, second part): the leader, or its target, is out at the edge for every follower that waits in its half.  So a leader that rests on top, with a waiting follower in its half, is excluded; a leader on top whose target is already at the edge is not.

## The proof

* The signal points for one column are at `cos φ / 3` inside the base, and `φ` grows with the rank (`parted_sig_edge`).  A look without a good view never takes a leader farther inside, so a leader past the last rank stays mute.
* A leader more than `3/4` above some follower breaks sideways and outwards (`parted_side_look`).  In the disc of radius `1/3` about `(b, Ξ)` such a way meets the circle, where the signal points are, at most at its start; and the disc is strictly
  convex, so a move on a ray or between two rays meets it at most at its ends (`PartedIn.mix`, `PartedIn.slide`, `PartedLane.go`).
* If the leader is mute for `j`, no service fits to anybody that sees the colour of `j` (`parted_wait_shut`), and `j` itself gets no signal (`PartedDeaf.self`); the guards exclude the final phases (`final_shut`, task 7865).  So all followers keep
  their targets (`PartedJam.foll`), the jam lasts (`PartedJam.next`), after one epoch `j` rests, and `SevenLastAloneAfter.dark_over` ends the start.

**By hand, with no theorem, what the rest needs.**  If `g` has a lower colour, its leader is stopped short of the signal point and nobody is low, the leader drops straight down and can stop on a signal point for `g` of a higher, wrong rank; `g` then
goes under its own row.  If the target of the leader is the signal point for `g`, the service can go on when it arrives, unless the other leader looks before.  No run was searched for this file, and no run that reaches `PartedLeft` is known to us.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Frame* is `hF : IsFrame` (the start is a frame).  *Open* is `O : Opn` or `Op : Opn`: Duo, Frame, and the start is not over up to `T`; so what
has it is a step of a proof by contradiction, and `False` as a conclusion says that the start is over up to `T`.  *Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are
`hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *Sinks* is `F`, *Tops* is `top`.  *Jam* is `M : PartedJam`.  *Off* is `V : PartedOff` at `v` with the set `O`.  *Girt* is `hθ : H - 1/4 < θ` with
`G : LooseGuards` at `v`.  *Team* is `tm : Team` with `hl` (`l'` leads `b'`).  *View* is `hc` (the shown colours are colours of the team).  *Column* is `hn : 5 ≤ n`, `ho : ¬ Odd n`, `hb` (a base), `hu`, `o`, `hf` (a follower's column of its half).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`PartedJam.ends`** | Open, Low, Sizes, Cast, Jam at `s`, `restEpochs` epochs | PROVED here, over time: `False` |
| **`PartedState.half`** | Duo, Cast, `P : PartedState`, Off, Girt; in the first part `g ∈ O` of the half, target under `Ξ` and more than `1/2` above its row, has left, a follower above it; in the second a follower above `Ξ` and `j` waiting | PROVED here, one state |
| **`over_or_state`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Cast, Sides, Sinks at `s`, `hk` (two epochs from `s` to `v`), `callEpochs` epochs from `v` | PROVED here, over time: over, or `PartedLeft` with its call `t` before `v` (its departure may come later) |
| **`over_or_never_state`** | Duo, `8 ≤ n`, Frame, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time; `LeaderLeft`, `EightLeft` and `PartedLeft` are OPEN |
| **`PartedOff.of`** | Duo, Cast, Sinks, Tops at `t`, `V : LooseOff` from `t` to `v`, `old` (a follower has an old target), `hl`, `hl'` (each leader rests at `t` or heads under its home line) | PROVED here, from `t` to `v` |
| **`parted_state_of_off`** | Open, Low, Sizes, Cast, Off, `restEpochs` epochs from `v` | PROVED here, over time: `PartedState` at `v` |
| **`PartedOff.calls`** | Duo, Cast, Off, `hg` (`g ∈ O`), `mg` (in the half of `l'`), `h` (`l'` is not mute for `g`) | PROVED here, one state |
| **`PartedOff.served`** | Duo, Off, `hg`, `only` (`g` is the only robot of `O`), `mg`, `up` (target more than `1/2` above the row), `lt` (target under `Ξ`), `h1`, `h2` (`l'` rests on the signal point for `g`) | PROVED here, one state: in order |
| `PartedOff.ray` | Duo, Off, `hl` (`l' ∉ O`) | PROVED here, one state |
| `PartedOff.low` | Duo, Off | PROVED here, one state |
| `PartedOff.height` | Duo, Off, `hg` (`g ∈ O`), `ig` (a follower) | PROVED here, one state |
| `PartedOff.loud` | Duo, Off, `free` (no jam of the second kind at `v` for `l'`), Girt, `mj` (`j` in the half), `jA` (at most at `A`), `up`, `hh` (a follower above `A`) | PROVED here, one state |
| `PartedState.symm`, `PartedOff.symm`, `PartedTop.symm` | Duo; `P`, or Off, or nothing more | PROVED here |
| `parted_over_of_order` | Duo, `h` (a team in order at `v`) | PROVED here, one state: over at `v` |
| `PartedJam.next`, `PartedJam.foll` | Open, `t ≤ T`, Cast, Jam; for the second `hi` (a follower) | PROVED here, one event |
| `PartedMute.next` | Duo, `hj` (`j` in the half), `hB` (no homecoming, no good view of `l'`), `keep` (followers keep their targets), `h : PartedMute` | PROVED here, one event |
| `PartedJam.blind` | Duo, Cast, Jam | PROVED here, one state |
| `PartedJam.shut` | Duo, Cast, Jam, `tm : Team`, View, `cf` (the colours of all followers but `i` are right), `hS` (a level fits) | PROVED here, one state: `i = j` |
| `PartedMute.deaf` | Duo, `hj`, `h : PartedMute` | PROVED here, one state |
| `parted_wait_shut` | `hD : PartedDeaf`, Team, `hj`, `jA`, `up`, `hh`, `lt` (`j` under a follower and more than `1/2` above its row), `low` (the leader at most `1/10` above `Ξ`), View, `cj` (the shown colour of `j` is right) | PROVED here, one state: no service fits |
| `PartedDeaf.miss` | `hD`, Team, `hj`, `low`, View, `hI` (a service fits) | PROVED here, one state |
| `PartedDeaf.self` | `hD`, Team, `ho`, `hj`, `low`, `h1`, `h2`, `hs` (the leader is on a signal point for `j`), `oth` (the others of the half are on the level or on their rows) | PROVED here, one state: `False` |
| `parted_side_look` | `hn`, `hl`, `hb` (`b ≠ 0`), `hT` (one look), `hH` (no homecoming), `hS` (no good view), `lt` (less than `2/5` outside), `hg`, `low` (more than `3/4` above a follower) | PROVED here, one look |
| `parted_sig_edge`, `parted_edge_neg` | Column; `h1`, `h2` (a rank from `1` to `κ`), or `1 ≤ κ` | PROVED here |
| `PartedIn.mix`, `PartedIn.slide`, `PartedLane.go`, `PartedLane.spot` | Column (not for the last); the points as named in the statement; `g0`, `g1` (`0 ≤ γ ≤ 1`) for the first and third; `h1`, `h2` (sideways, outwards) for the second | PROVED here |
| `parted_col_of_dist`, `parted_offs_ray` | `ho`, `hb`, `hu`, `hu'` (columns), `h` (equal distances); for the second `b ≠ 0` | PROVED here |
| `parted_cast_top` | Duo, Cast | PROVED here |
| `parted_on_col`, `parted_not_lead`, `parted_top_foll`, `parted_spot_foll` | Duo, `hg` (a follower) | PROVED here, one state |
| `PartedEdge`, `PartedMiss`, `PartedIn`, `PartedLane`, `PartedDeaf`, `PartedMute`, `PartedJam`, `PartedTop`, `PartedSpot`, `PartedAim`, `PartedPlain`, `PartedOff`, `PartedCalls`, `PartedState`, `PartedLeft` | | DEFINED |
| `PartedLeft` does not occur, or the start is over in time after it | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks`, `OldMove`, `PartedLeft` or a `PartedJam` is given in Lean.  Every row marked PROVED is a proof; there is no computation in this file.

## Not covered here

* **`PartedLeft`.**  At the first departure `v` one of these holds:
  1. **the team is girt at no `θ > H - 1/4`**, both halves taken together;
  2. **nobody stays above**: a follower has left downwards and every other one is, with its place or its target, not above it; or only leaders have left, and no follower rests at `Ξ`;
  3. **a follower `g` has left downwards**, one stays above it, and `PartedCalls` holds for its leader `l'`:
     (3a) the target of `l'` is the signal point for `g`: `l'` is still on its way, or it rests there and `O` has another robot;
     (3b) `g` has a lower colour than `a`, `l'` or its target is out at the edge of `g`, and nobody is low or no other follower of the half rests at `Ξ`;
     (3c) `g` has the colour `a`, `l'` is on the ray of a nearer follower, and nobody is low or no other follower of the half rests at `Ξ`;
  4. **a follower has left upwards**, and each leader, or its target, is out at the edge for every follower that waits in its half;
  5. **the first to leave is the one follower `u` of `Late`**, with a target at most `1/2` above its row for `Ξ` (`PartedOff.half`, `PartedOff.one`).
* So `over_or_state` and `over_or_never_state` keep an alternative.
* What happens after `v` in these cases: a call for a wrong rank, a look of the other leader while `l'` is on its way, a service of a level under `Ξ`.
* `PartedLeft` does not repeat the conditions of `OldLoose` on times after `t`; `over_or_parted` of task 7865 still gives them, and no theorem here states both for one `t`.
* **Colours outside `Cast`** (another task): leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states.**
* A state `Cast`, `Sides`, `Sinks` with fewer than `2 + callEpochs` epochs left before `T`: `over_or_never_state` says nothing about it.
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

namespace SevenLastManyEightParted

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix offs_inj)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLoosePending (team_le)
open SevenRowGroups (sig_point ne_zero)
open SevenLastPairLost (sig_polar)
open SevenLastBadInside (Shown reach_ge)
open SevenLastManyEightRest (restEpochs foll_le)
open SevenLastManyEightCommon (Mate)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastManyEightLook (Foe Kin Cast Sides Sinks mix_ge mix_le)
open SevenLastManyEightAligned (Tops)
open SevenLastManyEightCalls (UnderLine callEpochs)
open SevenLastManyEightMove (GirtX no_rows_near plc_ge cast_last cast_hues shown_eq over_or_loose over_or_never_loose)
open SevenLastManyEightLoose

/-! ## 1. Signal points of one follower -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' Ξ ρ v X A B u γ : ℝ} {l' i f g h j k : Fin n} {c : Fin n → Fin m}
  {z p t : ℝ × ℝ} {κ q : ℕ}

/-- **The edge** of the column `u`: how far out the signal point for the last rank is, seen from the base `b` (a negative number). -/
def PartedEdge (n κ : ℕ) (b u : ℝ) : ℝ := offs b (sig n κ b 0 u κ).1

/-- **Every signal point for the column `u`**, of any level and rank, is at the edge or farther inside. -/
theorem parted_sig_edge (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (h1 : 1 ≤ q) (h2 : q ≤ κ) :
    offs b (sig n κ b X u q).1 ≤ PartedEdge n κ b u := by
  obtain ⟨i, i1, i2, -, H⟩ := sig_polar hn ho hb hu o hf κ
  unfold PartedEdge
  rw [((H q).2 h1 h2 X).1, ((H κ).2 (h1.trans h2) le_rfl 0).1]
  have h3 : theta n κ i q ≤ theta n κ i κ := by
    unfold theta
    have h4 : (q : ℝ) ≤ κ := by exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4 := Real.cos_le_cos_of_nonneg_of_le_pi (theta_mem i1 i2 h1 h2).1.le (by linarith [(theta_mem i1 i2 (h1.trans h2) le_rfl).2, Real.pi_pos]) h3
  linarith

/-- For even `n` a column is known by its distance from a base. -/
theorem parted_col_of_dist {u' : ℝ} (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (hu' : OnCol n u') (h : |u - b| = |u' - b|) : u = u' := by
  have h1 := abs_le.1 (onCol_abs hu)
  have h2 := abs_le.1 (onCol_abs hu')
  rcases (base_even ho).1 hb with rfl | rfl
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h; linarith
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h; linarith

/-- On the ray to `S`, at the fraction `q`. -/
theorem parted_offs_ray {S : ℝ × ℝ} {q : ℝ} (hb : b ≠ 0) : offs b (onWay b Ξ S q).1 = q * offs b S.1 := by
  show offs b (b + q * (S.1 - b)) = _
  rw [offs_mix hb, SevenOver.offs_self]; ring

theorem parted_edge_neg (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hκ : 1 ≤ κ) : PartedEdge n κ b u < 0 :=
  (sig_point (Ξ := 0) hn ho hb hu o hf hκ le_rfl).1

/-- `p` is on no signal point of the level `Ξ` for the column `u`. -/
def PartedMiss (n κ : ℕ) (b Ξ u : ℝ) (p : ℝ × ℝ) : Prop := ∀ q, 1 ≤ q → q ≤ κ → p ≠ sig n κ b Ξ u q

/-- `p` is at most `1/3` from `(b, Ξ)`, and on no signal point of the level `Ξ` for the column `u`. -/
def PartedIn (n κ : ℕ) (b Ξ u : ℝ) (p : ℝ × ℝ) : Prop := (offs b p.1) ^ 2 + (Ξ - p.2) ^ 2 ≤ 1 / 9 ∧ PartedMiss n κ b Ξ u p

/-- The disc is strictly convex, so the way between two such points is of this kind. -/
theorem PartedIn.mix (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hp : PartedIn n κ b Ξ u p) (ht : PartedIn n κ b Ξ u t)
    (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : PartedIn n κ b Ξ u (partWay p t γ) := by
  have hb0 := ne_zero hn ho hb
  have e1 : offs b (partWay p t γ).1 = offs b p.1 + γ * (offs b t.1 - offs b p.1) := offs_mix hb0 _ _ _
  have e2 : (partWay p t γ).2 = p.2 + γ * (t.2 - p.2) := rfl
  have key : (offs b (partWay p t γ).1) ^ 2 + (Ξ - (partWay p t γ).2) ^ 2 = (1 - γ) * ((offs b p.1) ^ 2 + (Ξ - p.2) ^ 2) + γ * ((offs b t.1) ^ 2 + (Ξ - t.2) ^ 2) -
      γ * (1 - γ) * ((offs b p.1 - offs b t.1) ^ 2 + (p.2 - t.2) ^ 2) := by rw [e1, e2]; ring
  have k1 := mul_le_mul_of_nonneg_left hp.1 (sub_nonneg.2 g1)
  have k2 := mul_le_mul_of_nonneg_left ht.1 g0
  have k3 : 0 ≤ γ * (1 - γ) * ((offs b p.1 - offs b t.1) ^ 2 + (p.2 - t.2) ^ 2) := mul_nonneg (mul_nonneg g0 (sub_nonneg.2 g1)) (by positivity)
  refine ⟨by linarith, fun q h1 h2 hq => ?_⟩
  obtain ⟨-, -, -, s4⟩ := sig_point (Ξ := Ξ) hn ho hb hu o hf h1 h2
  rw [← hq] at s4
  have k4 : γ * (1 - γ) * ((offs b p.1 - offs b t.1) ^ 2 + (p.2 - t.2) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 k4 with k | k
  · rcases mul_eq_zero.1 k with k | k
    · subst k
      exact hp.2 q h1 h2 (by rw [← hq]; unfold partWay; simp)
    · obtain rfl : γ = 1 := by linarith
      exact ht.2 q h1 h2 (by rw [← hq]; unfold partWay; simp)
  · have a1 : offs b p.1 - offs b t.1 = 0 := by nlinarith [sq_nonneg (offs b p.1 - offs b t.1), sq_nonneg (p.2 - t.2)]
    have a2 : p.2 - t.2 = 0 := by nlinarith [sq_nonneg (offs b p.1 - offs b t.1), sq_nonneg (p.2 - t.2)]
    have a3 : p = t := Prod.ext (offs_inj hb0 (by linarith)) (by linarith)
    exact hp.2 q h1 h2 (by rw [← hq, ← a3, mix_self])

/-- Sideways, outwards from such a point: a point of this kind, or not inside the base column. -/
theorem PartedIn.slide (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (hp : 0 ≤ offs b p.1 ∨ PartedIn n κ b Ξ u p) (h1 : t.2 = p.2) (h2 : offs b p.1 ≤ offs b t.1) : 0 ≤ offs b t.1 ∨ PartedIn n κ b Ξ u t := by
  have hb0 := ne_zero hn ho hb
  rcases le_or_gt 0 (offs b t.1) with h | h
  · exact .inl h
  have hp := hp.resolve_left fun h' => by linarith
  rcases h2.eq_or_lt with h3 | h3
  · have : t = p := Prod.ext (offs_inj hb0 h3.symm) h1
    rw [this]; exact .inr hp
  · have h4 : (offs b t.1) ^ 2 < (offs b p.1) ^ 2 := by nlinarith
    have h5 : (offs b t.1) ^ 2 + (Ξ - t.2) ^ 2 < 1 / 9 := by rw [h1]; linarith [hp.1]
    refine .inr ⟨h5.le, fun q k1 k2 hq => ?_⟩
    obtain ⟨-, -, -, s4⟩ := sig_point (Ξ := Ξ) hn ho hb hu o hf k1 k2
    rw [← hq] at s4
    linarith

/-- **The way of a leader that meets no signal point of `Ξ`** for the column `u`, from the place `p` to the target `t`: between two points of the disc; or sideways, outwards; or not inside the base column. -/
def PartedLane (n κ : ℕ) (b Ξ u : ℝ) (p t : ℝ × ℝ) : Prop :=
  (PartedIn n κ b Ξ u p ∧ PartedIn n κ b Ξ u t) ∨ (t.2 = p.2 ∧ offs b p.1 ≤ offs b t.1 ∧ (0 ≤ offs b p.1 ∨ PartedIn n κ b Ξ u p)) ∨ (0 ≤ offs b p.1 ∧ 0 ≤ offs b t.1)

theorem PartedLane.spot (h : PartedLane n κ b Ξ u p t) : 0 ≤ offs b p.1 ∨ PartedIn n κ b Ξ u p := by
  rcases h with h | h | h
  · exact .inr h.1
  · exact h.2.2
  · exact .inl h.1

theorem PartedLane.go (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (o : Own b u) (hf : Foll n u) (h : PartedLane n κ b Ξ u p t) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) :
    PartedLane n κ b Ξ u (partWay p t γ) t := by
  have e1 : offs b (partWay p t γ).1 = offs b p.1 + γ * (offs b t.1 - offs b p.1) := offs_mix (ne_zero hn ho hb) _ _ _
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1.mix hn ho hb hu o hf h2 g0 g1, h2⟩
  · have e2 : (partWay p t γ).2 = p.2 := by show p.2 + γ * (t.2 - p.2) = p.2; rw [h1]; ring
    exact .inr (.inl ⟨by rw [e2, h1], by rw [e1]; exact mix_le g0 g1 h2 le_rfl, PartedIn.slide hn ho hb hu o hf h3 e2 (by rw [e1]; exact mix_ge g0 g1 le_rfl h2)⟩)
  · exact .inr (.inr ⟨by rw [e1]; exact mix_ge g0 g1 h1 h2, h2⟩)

/-- **The break sideways.**  In a look that is neither a homecoming nor sound, a leader less than `2/5` outside, more than `3/4` above some follower, keeps its height and does not go inwards. -/
theorem parted_side_look (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hS : ¬ Snd col x i)
    (lt : offs b (x i).1 < 2 / 5) (hg : Inner n (x g).1) (low : (x g).2 + 3 / 4 < (x i).2) : z.2 = (x i).2 ∧ offs b (x i).1 ≤ offs b z.1 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have flat : ∀ s : ℝ, 2 / 5 ≤ s → t = (b + outward σ b (x i).1 * s, 0) → z.2 = (x i).2 ∧ offs b (x i).1 ≤ offs b z.1 := fun s hs ht => by
    rw [hz, ht]
    refine ⟨by show (x i).2 + β * (0 + (x i).2 - (x i).2) = _; ring, ?_⟩
    show _ ≤ offs b ((x i).1 + β * (b + outward σ b (x i).1 * s - (x i).1))
    rw [offs_mix hb, SevenReturns.offs_out hb]
    exact mix_ge b0 b1 le_rfl (by linarith)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW, ⟨hu, -⟩ | ⟨-, rfl⟩⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd hl.2 (hu b hl.1)
  · rw [hz, SevenSpan.way_self (x i) β]; exact ⟨rfl, le_rfl⟩
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨d, hdK, hS'⟩, -⟩ | ⟨-, w, ⟨-, hlow⟩, hB⟩
  · refine absurd ⟨d, hdK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  have hw : w ≤ (x g).2 - (x i).2 := hlow _ (inner_tidy (hQ.mem fun h : g = i => hg b' hb' (h ▸ hw')) hg) hg.foll
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
  · exact absurd h lt.ne
  · exact flat (2 / 5) le_rfl ht
  · exact flat (1 / 2) (by norm_num) (by rw [ht]; refine Prod.ext ?_ rfl; show _ + _ / 2 = _ + _ * (1 / 2); ring)
  · exact absurd ⟨lt, by linarith⟩ h

/-! ## 2. Views that fit nothing -/

/-- **The leader `l'` is on no signal point for the follower `j`**: of no level at all; or of the level `Ξ`, at which another follower of its half stands. -/
def PartedDeaf (x : Fin n → ℝ × ℝ) (κ : ℕ) (b' Ξ : ℝ) (l' j : Fin n) : Prop :=
  (∀ X, PartedMiss n κ b' X (x j).1 (x l')) ∨ ((∃ z, z ≠ j ∧ (Foll n (x z).1 ∧ Own b' (x z).1) ∧ (x z).2 = Ξ) ∧ PartedMiss n κ b' Ξ (x j).1 (x l'))

/-- In a service of any level such a leader is on no signal point of this level for `j`. -/
theorem PartedDeaf.miss (hD : PartedDeaf x (palette col).card b' Ξ l' j) (tm : Team x col e) (hl : Leads x b' l') (hj : Foll n (x j).1 ∧ Own b' (x j).1)
    (low : (x l').2 ≤ Ξ + 1 / 10) (hc : ∀ j, c j ∈ palette col) (hI : InService n (palette col) (Shown x c v) X) : PartedMiss n (palette col).card b' (X + v) (x j).1 (x l') := by
  rcases hD with h | ⟨⟨z, ne, hz, zΞ⟩, h⟩
  · exact h _
  intro q h1 h2 hq
  have a2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge (hI.2.2 b' hl.1 _ (Shown.mem l') hl.2)
  rcases svc_any tm hl hz.1 hz.2 hI with k | k | ⟨-, k⟩
  · exact h q h1 h2 (by rw [← zΞ, k]; exact hq)
  · linarith [row_below (col := col) (X + v) (c z) (hc z)]
  · exact ne (tm.foll_inj hz.1 hj.1 (one_signal hl.1 (tm.onCol hz.1) (tm.onCol hj.1) hz.2 hj.2 hz.1 hj.1 (rk_pos (hc z)) (rk_le _ _) h1 h2 (k.symm.trans hq)).2)

/-- **No service fits**, of any level, if the shown colour of `j` is right: `j` is under the follower `h` and more than `1/2` above its row for `Ξ`, and its leader is on no signal point for it. -/
theorem parted_wait_shut (hD : PartedDeaf x (palette col).card b' Ξ l' j) (tm : Team x col e) (hl : Leads x b' l') (hj : Foll n (x j).1 ∧ Own b' (x j).1) (jA : (x j).2 ≤ A)
    (up : rowOf col Ξ j + 1 / 2 < (x j).2) (hh : Foll n (x h).1 ∧ B ≤ (x h).2) (lt : A < B) (low : (x l').2 ≤ Ξ + 1 / 10) (hc : ∀ j, c j ∈ palette col) (cj : c j = col j) :
    ¬ InService n (palette col) (Shown x c v) X := by
  intro hI
  have a1 := foll_le hh.1 (.inl hI)
  have a2 : X - 1 / 3 ≤ (x l').2 - v := reach_ge (hI.2.2 b' hl.1 _ (Shown.mem l') hl.2)
  rcases svc_any tm hl hj.1 hj.2 hI with k | k | ⟨-, k⟩
  · linarith [hh.2]
  · have h4 : (x j).2 = X + v - ((rk (palette col) (c j) : ℝ) + 1 / 2) := k
    have h5 : Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2) + 1 / 2 < (x j).2 := up
    rw [cj] at h4; linarith
  · exact hD.miss tm hl hj low hc hI _ (rk_pos (hc j)) (rk_le _ _) k

/-- **The look of `j` itself**: it gets no signal. -/
theorem PartedDeaf.self (hD : PartedDeaf x (palette col).card b' Ξ l' j) (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b' l') (hj : Foll n (x j).1 ∧ Own b' (x j).1)
    (low : (x l').2 ≤ Ξ + 1 / 10) (h1 : 1 ≤ q) (h2 : q ≤ (palette col).card) (hs : x l' = sig n (palette col).card b' X (x j).1 q)
    (oth : ∀ g, Foll n (x g).1 → Own b' (x g).1 → g ≠ j → (x g).2 = X ∨ (x g).2 = rowOf col X g) : False := by
  rcases hD with h | ⟨⟨z, ne, hz, zΞ⟩, h⟩
  · exact h _ q h1 h2 hs
  rcases oth z hz.1 hz.2 ne with k | k
  · exact h q h1 h2 (by rw [← zΞ, k]; exact hs)
  · obtain ⟨-, -, s3, -⟩ := sig_point (Ξ := X) tm.n5 ho hl.1 (tm.onCol hj.1) hj.2 hj.1 h1 h2
    rw [← hs] at s3
    have k : Ξ = row X (rk (palette col) (col z)) := zΞ.symm.trans k
    linarith [row_below (col := col) X (col z) (mem_palette _ _)]

end places

/-! ## 3. Runs: a leader that cannot call ends the start -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ Ξ A B θ ζ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g j : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J v u : ℕ} {O : Finset (Fin w.1.n)}

/-- **A leader that cannot call `j` any more**, places and targets.  (edge) It is with its target farther inside than every signal point for `j`, or outside.  (side) Another follower of the half rests at `Ξ`; some follower is
with its target more than `13/12` under `Ξ`, so that a break goes sideways; and the way of the leader meets no signal point of `Ξ` for `j`. -/
def PartedMute (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (l' j : Fin w.1.n) (t : ℕ) : Prop :=
  (PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 j).1 < offs b' (plc r α c t l').1 ∧ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 j).1 < offs b' (tgt r α c t l').1) ∨
    ((∃ z, z ≠ j ∧ Mate r α c b' z ∧ (plc r α c t z).2 = Ξ ∧ (tgt r α c t z).2 = Ξ) ∧
      (∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c t q).2 < Ξ - 13 / 12 ∧ (tgt r α c t q).2 < Ξ - 13 / 12) ∧
      PartedLane w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 j).1 (plc r α c t l') (tgt r α c t l'))

/-- **A jam of the second kind**, places and targets: the follower `j` is at most at `A` and more than `1/2` above its row for `Ξ`; another follower, of either half, is at `B > A` or higher; the leader of the half of `j`, at most
`1/10` above `Ξ`, cannot call `j`; the team is girt at `θ`, with all followers less than `1/2` above `θ`.  No follower has to rest. -/
structure PartedJam (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ A B θ ζ : ℝ) (a : Fin w.1.m) (l' j : Fin w.1.n) (t : ℕ) : Prop where
  wait : Mate r α c b' j ∧ ((plc r α c t j).2 ≤ A ∧ (tgt r α c t j).2 ≤ A) ∧ rowOf w.1.col Ξ j + 1 / 2 < (plc r α c t j).2 ∧ rowOf w.1.col Ξ j + 1 / 2 < (tgt r α c t j).2
  above : ∃ h, Inner w.1.n (plc r α c 0 h).1 ∧ B ≤ (plc r α c t h).2 ∧ B ≤ (tgt r α c t h).2
  lt : A < B
  low : (plc r α c t l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c t l').2 ≤ Ξ + 1 / 10
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ ζ) ∧
    Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ ζ
  thin : ζ < θ + 1 / 2
  guard : LooseGuards r α c θ a t
  mute : PartedMute r α c b' Ξ l' j t

theorem parted_on_col (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c t g).1) : OnCol w.1.n (plc r α c t g).1 :=
  ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hg⟩

theorem PartedMute.deaf (D : Duo r α c e b b' l l') (hj : Mate r α c b' j) (h : PartedMute r α c b' Ξ l' j t) : PartedDeaf (plc r α c t) (palette w.1.col).card b' Ξ l' j := by
  have cj : (plc r α c t j).1 = (plc r α c 0 j).1 := D.column t hj.1
  unfold PartedDeaf
  rw [cj]
  rcases h with ⟨h, -⟩ | ⟨⟨z, ne, hz, h1, -⟩, -, h2⟩
  · refine .inl fun X q h1 h2 hq => ?_
    have h3 := parted_sig_edge (X := X) D.n5 D.even (D.lead' 0).1 (parted_on_col D hj.1) hj.2 hj.1.foll h1 h2
    rw [← hq] at h3
    linarith
  · refine .inr ⟨⟨z, ne, ⟨(hz.at D t).1.foll, (hz.at D t).2⟩, h1⟩, ?_⟩
    rcases h2.spot with h3 | h3
    · intro q h1 h2 hq
      have h4 := (sig_point (Ξ := Ξ) D.n5 D.even (D.lead' 0).1 (parted_on_col D hj.1) hj.2 hj.1.foll h1 h2).1
      rw [← hq] at h4
      linarith
    · exact h3.2

/-- **In such a jam no view fits** to anybody but `j` that shows the colours of the others. -/
theorem PartedJam.shut (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : PartedJam r α c b' Ξ A B θ ζ a l' j t) (tm : Team (plc r α c t) w.1.col e) {i : Fin w.1.n}
    {cc : Fin w.1.n → Fin w.1.m} (hc : ∀ j, cc j ∈ palette w.1.col) (cf : ∀ f, f ≠ i → Foll w.1.n (plc r α c t f).1 → cc f = w.1.col f) {V X : ℝ}
    (hS : InService w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X ∨ InFinal w.1.n (palette w.1.col) (Shown (plc r α c t) cc V) X) : i = j := by
  rcases hS with hS | hS
  swap
  · exact (final_shut (i := i) (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin (cast_last D tm C) (cast_hues D C t) cf hS).elim
  by_contra ne
  obtain ⟨h, hh, h1, -⟩ := M.above
  have hj := M.wait.1.at D t
  exact parted_wait_shut (M.mute.deaf D M.wait.1) tm (D.lead' t) ⟨hj.1.foll, hj.2⟩ M.wait.2.1.1 M.wait.2.2.1 ⟨(D.inner t hh).foll, h1⟩ M.lt M.low.1 hc (cf j (Ne.symm ne) hj.1.foll) hS

/-- **In such a jam** there is no homecoming, and the leader has no good view. -/
theorem PartedJam.blind (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (M : PartedJam r α c b' Ξ A B θ ζ a l' j t) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' := by
  constructor
  · rintro ⟨H', h1, -⟩
    obtain ⟨h, hh, h2, -⟩ := M.above
    linarith [h1 j (M.wait.1.at D t).1, h1 h (D.inner t hh), M.wait.2.1.1, M.lt]
  intro hS
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  obtain ⟨d, hd, -, X, h⟩ := hS
  rw [← shown_eq] at h
  have h1 := M.shut (i := l') D C tm (fun j => by split_ifs; exacts [hd, mem_palette _ _]) (fun f hf _ => ite_eq_right hf) h
  exact SevenLooseHalt.ne_of tm (M.wait.1.at D t).1.foll (D.lead' t) h1.symm

/-- **In such a jam every follower keeps its target**, old or not. -/
theorem PartedJam.foll (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : PartedJam r α c b' Ξ A B θ ζ a l' j t) {i : Fin w.1.n}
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
  rcases SevenLastBadInside.gate tm hW (M.blind D C).1 hi'.foll hT with h | ⟨cc, hc, cf, X, hS⟩
  · exact h
  obtain rfl := M.shut D C tm hc cf hS
  have hj := M.wait.1.at D t
  rcases SevenSeenService.foll_look tm hW (M.blind D C).1 hi'.foll hT with h | home | ⟨β, p, hp, o, Ξ', q, k1, k2, e1, h2, -, -⟩
  · exact h
  · rcases SevenLastFalls.look_read tm D.even hi'.foll hT home with h | ⟨a', X', V, -⟩
    · exact h
    · exact (no_rows_near (i := i) (Y := X') (M.guard.at D) (fun f hf => (M.band f (D.inner 0 (inner_of tm hf))).1.2) M.thin (cast_last D tm C) (cast_hues D C t)
        fun f hf h => (V.others f hf h).1).elim
  · obtain rfl := own_unique hp.1 (D.lead' t).1 (tm.onCol hi'.foll) o hj.2
    obtain rfl := tm.lead_one hp (D.lead' t)
    exact ((M.mute.deaf D M.wait.1).self tm D.even hp ⟨hj.1.foll, hj.2⟩ M.low.1 k1 k2 e1 h2).elim

/-- **One event for the leader**: if it has no good view, it stays unable to call `j`. -/
theorem PartedMute.next (D : Duo r α c e b b' l l') (hj : Mate r α c b' j) (hB : (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i) (h : PartedMute r α c b' Ξ l' j t) : PartedMute r α c b' Ξ l' j (t + 1) := by
  have oc := parted_on_col D hj.1
  have hb := (D.lead' 0).1
  rcases h with ⟨h1, h2⟩ | ⟨⟨z, ne, hz, h1, h2⟩, ⟨q, hq, h3, h4⟩, h5⟩
  · left
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · refine ⟨?_, by rw [e2]; exact h2⟩
      rw [e1]
      show _ < offs b' ((plc r α c t l').1 + γ * ((tgt r α c t l').1 - (plc r α c t l').1))
      rw [offs_mix D.b0']
      exact (lt_min h1 h2).trans_le (mix_ge g0 g1 (min_le_left _ _) (min_le_right _ _))
    · rw [e1]
      have hκ : 1 ≤ (palette w.1.col).card := le_trans (rk_pos (mem_palette w.1.col j)) (rk_le _ _)
      have h3 := parted_edge_neg D.n5 D.even hb oc hj.2 hj.1.foll hκ
      exact ⟨h1, (lt_min (by linarith) h1).trans_le (D.bad_mono hl hB).1⟩
  · refine .inr ⟨⟨z, ne, hz, ?_, by rw [keep hz.1]; exact h2⟩, ⟨q, hq, ?_, by rw [keep hq]; exact h4⟩, ?_⟩
    · exact plc_mix D (P := (· = Ξ)) (fun x y γ _ _ hx hy => by show x + γ * (y - x) = Ξ; rw [hx, hy]; ring) h1 h2
    · exact plc_mix D (P := (· < Ξ - 13 / 12)) (fun x y γ g0 g1 hx hy => (mix_le g0 g1 (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt hx hy)) h3 h4
    · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
      · rw [e1, e2]; exact h5.go D.n5 D.even hb oc hj.2 hj.1.foll g0 g1
      · rw [e1]
        rcases le_or_gt 0 (offs b' (plc r α c t l').1) with k | k
        · exact .inr (.inr ⟨k, (le_min (by norm_num) k).trans (D.bad_mono hl hB).1⟩)
        · have k1 := h5.spot.resolve_left (not_le.2 k)
          have k2 : (plc r α c t q).2 + 3 / 4 < (plc r α c t l').2 := by nlinarith [k1.1, sq_nonneg (offs b' (plc r α c t l').1)]
          have k3 := parted_side_look D.n5 (D.lead' t) D.b0' hT hB.1 hB.2 (by linarith) (D.inner t hq) k2
          exact .inr (.inl ⟨k3.1, k3.2, .inr k1⟩)

/-- **One event**: such a jam stays. -/
theorem PartedJam.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (M : PartedJam r α c b' Ξ A B θ ζ a l' j t) : PartedJam r α c b' Ξ A B θ ζ a l' j (t + 1) := by
  have D := O.duo
  have keep : ∀ {i}, Inner w.1.n (plc r α c 0 i).1 → tgt r α c (t + 1) i = tgt r α c t i := fun hi => M.foll O ht C hi
  have ge : ∀ {i} {A : ℝ}, A ≤ (plc r α c t i).2 → A ≤ (tgt r α c t i).2 → A ≤ (plc r α c (t + 1) i).2 := fun h1 h2 => plc_ge D h1 h2
  have le : ∀ {i} {A : ℝ}, (plc r α c t i).2 ≤ A → (tgt r α c t i).2 ≤ A → (plc r α c (t + 1) i).2 ≤ A := fun {i A} h1 h2 =>
    plc_mix D (P := (· ≤ A)) (fun x y γ g0 g1 h1 h2 => mix_le g0 g1 h1 h2) h1 h2
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := M.wait
  obtain ⟨h, hh, k1, k2⟩ := M.above
  refine ⟨⟨h1, ⟨le h2 h3, by rw [keep h1.1]; exact h3⟩, (lt_min h4 h5).trans_le (ge (min_le_left _ _) (min_le_right _ _)), by rw [keep h1.1]; exact h5⟩,
    ⟨h, hh, ge k1 k2, by rw [keep hh]; exact k2⟩, M.lt, ⟨le M.low.1 M.low.2, ?_⟩, fun g hg => ?_, M.thin, fun i => ?_, M.mute.next D h1 (M.blind D C) keep⟩
  · rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, -, -, -⟩
    · rw [e2]; exact M.low.2
    · exact (D.bad_mono hl (M.blind D C)).2.trans M.low.1
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := M.band g hg
    rw [keep hg]
    exact ⟨⟨ge h1 h3, le h2 h4⟩, h3, h4⟩
  · obtain ⟨k, k', ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, h7⟩ := M.guard i
    exact ⟨k, k', ⟨⟨h1, ge h2 h3, by rw [keep h1]; exact h3⟩, h4, ge h5 h6, by rw [keep h4]; exact h6⟩, h7⟩

/-- **A jam of the second kind ends the start**, at any time of the run and whatever old targets there are. -/
theorem PartedJam.ends (O : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (M : PartedJam r α c b' Ξ A B θ ζ a l' j s) (hE : r.EpochsBetween (restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have run : ∀ t, s ≤ t → t ≤ T → PartedJam r α c b' Ξ A B θ ζ a l' j t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => M
    | succ t ht ih => exact fun hT => (ih (by omega)).next O (by omega) C
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E j
  have hj := M.wait.1.1
  have rest : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ j).2 = (plc r α c v j).2 ∧ (tgt r α c τ j).2 = (plc r α c v j).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨rfl, by rw [(D.look v3).1]⟩
    | succ τ hτ ih =>
      intro hT
      obtain ⟨h1, h2⟩ := ih (by omega)
      exact ⟨plc_mix D (P := (· = (plc r α c v j).2)) (fun x y γ _ _ hx hy => by show x + γ * (y - x) = _; rw [hx, hy]; ring) h1 h2,
        by rw [(run τ (by omega) (by omega)).foll O (by omega) C hj]; exact h2⟩
  have L := (run v v1 (by omega)).low
  obtain ⟨u₀, h1, h2⟩ := dark_over (k := j) (y := (plc r α c v j).2) (F := Ξ - (palette w.1.col).card - 2) D O.frame hH hN hJ hj
    ⟨fun τ h1 h2 => ((run τ (by omega) h2).blind D C).1, fun τ h1 h2 => ((run τ (by omega) h2).blind D C).2, fun τ h1 h2 i hi => ((run τ (by omega) h2).band i (D.inner 0 hi)).1.1, rest⟩
    ⟨by linarith [L.1, hH.1], by linarith [L.2, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact O.opn u₀ h1 h2

/-! ## 4. The first departure as a condition on one state -/

/-- **The top** of a robot for the level `Ξ`: `(b, Ξ)`, `(b', Ξ)` for the leaders, the point of its column at `Ξ` for a follower. -/
def PartedTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (v : ℕ) (j : Fin w.1.n) : ℝ × ℝ :=
  if j = l then (b, Ξ) else if j = l' then (b', Ξ) else ((plc r α c v j).1, Ξ)

/-- The places at `v` with the robots of `O` put back on their tops. -/
def PartedSpot (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (j : Fin w.1.n) : ℝ × ℝ :=
  if j ∈ O then PartedTop r α c b b' Ξ l l' v j else plc r α c v j

/-- The targets at `v` with the robots of `O` at rest on their tops. -/
def PartedAim (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Ξ : ℝ) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (j : Fin w.1.n) : ℝ × ℝ :=
  if j ∈ O then PartedTop r α c b b' Ξ l l' v j else tgt r α c v j

/-- The follower `g` has the colour `a` or the target height `H`. -/
def PartedPlain (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (a : Fin w.1.m) (v : ℕ) (g : Fin w.1.n) : Prop := w.1.col g = a ∨ (tgt r α c v g).2 = H

/-- **A departure**, places and targets at the one time `v`: the robots of `O` are on the way from their tops to other targets, one of them is a follower, and one has left; were they at rest on their tops, the state would be a service in
order of the level `Ξ`. -/
structure PartedOff (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) : Prop where
  foll : ∃ f ∈ O, Inner w.1.n (plc r α c 0 f).1
  gone : ∃ j ∈ O, plc r α c v j ≠ PartedTop r α c b b' Ξ l l' v j
  way : ∀ j ∈ O, tgt r α c v j ≠ PartedTop r α c b b' Ξ l l' v j ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c v j = partWay (PartedTop r α c b b' Ξ l l' v j) (tgt r α c v j) β
  row : Team (PartedSpot r α c b b' Ξ l l' O v) w.1.col e ∧ Service.InOrder w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ
  far : ∀ β g k, Base w.1.n β → Mate r α c β g → Mate r α c β k → |(plc r α c 0 g).1 - β| < |(plc r α c 0 k).1 - β| → g ∈ O → k ∉ O →
    (plc r α c v k).2 = Ξ ∧ (tgt r α c v k).2 = Ξ
  lead : (l ∈ O → UnderLine b Ξ (tgt r α c v l)) ∧ (l' ∈ O → UnderLine b' Ξ (tgt r α c v l'))
  half : ∀ g ∈ O, Inner w.1.n (plc r α c 0 g).1 → PartedPlain r α c H a v g → rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c v g).2
  one : ∃ u, ∀ g ∈ O, Inner w.1.n (plc r α c 0 g).1 → g ≠ u → PartedPlain r α c H a v g
  band : ∀ g, Inner w.1.n (plc r α c 0 g).1 → (Ξ - (palette w.1.col).card - 2 ≤ (plc r α c v g).2 ∧ (plc r α c v g).2 ≤ H + 1 / 4) ∧
    Ξ - (palette w.1.col).card - 2 ≤ (tgt r α c v g).2 ∧ (tgt r α c v g).2 ≤ H + 1 / 4

theorem PartedTop.symm (D : Duo r α c e b b' l l') : PartedTop r α c b b' Ξ l l' v = PartedTop r α c b' b Ξ l' l v := by
  funext j
  unfold PartedTop
  have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
  by_cases h1 : j = l
  · subst h1; rw [ite_eq_left rfl, ite_eq_right ne, ite_eq_left rfl]
  · by_cases h2 : j = l'
    · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]

theorem PartedOff.symm (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) : PartedOff r α c b' b H Ξ a e l' l O v := by
  have h := PartedTop.symm (Ξ := Ξ) (v := v) D
  have h1 : PartedSpot r α c b b' Ξ l l' O v = PartedSpot r α c b' b Ξ l' l O v := by unfold PartedSpot; rw [h]
  have h2 : PartedAim r α c b b' Ξ l l' O v = PartedAim r α c b' b Ξ l' l O v := by unfold PartedAim; rw [h]
  exact ⟨V.foll, by rw [← h]; exact V.gone, by rw [← h]; exact V.way, by rw [← h1, ← h2]; exact V.row, V.far, V.lead.symm, V.half, V.one, V.band⟩

theorem parted_not_lead (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c 0 g).1) : g ≠ l ∧ g ≠ l' :=
  ⟨fun h => hg b (D.lead 0).1 (h ▸ (D.lead 0).2), fun h => hg b' (D.lead' 0).1 (h ▸ (D.lead' 0).2)⟩

theorem parted_top_foll (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c 0 g).1) : PartedTop r α c b b' Ξ l l' v g = ((plc r α c v g).1, Ξ) := by
  unfold PartedTop; rw [ite_eq_right (parted_not_lead D hg).1, ite_eq_right (parted_not_lead D hg).2]

/-- A robot of `O` that is a follower stands at `Ξ` in the state put back; the columns of all followers are the true ones. -/
theorem parted_spot_foll (D : Duo r α c e b b' l l') (hg : Inner w.1.n (plc r α c 0 g).1) :
    (PartedSpot r α c b b' Ξ l l' O v g).1 = (plc r α c v g).1 ∧ (g ∈ O → (PartedSpot r α c b b' Ξ l l' O v g).2 = Ξ) := by
  unfold PartedSpot
  rw [parted_top_foll D hg]
  exact ⟨by split_ifs <;> rfl, fun h => by rw [ite_eq_left h]⟩

/-- **The first departure of task 7865 is such a state.** -/
theorem PartedOff.of (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Sinks r α c H a t) (top : Tops r α c b b' Ξ l l' t) (V : LooseOff r α c Ξ e t v)
    (old : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ tgt r α c t f ≠ plc r α c t f) (hl : tgt r α c t l = plc r α c t l ∨ UnderLine b Ξ (tgt r α c t l))
    (hl' : tgt r α c t l' = plc r α c t l' ∨ UnderLine b' Ξ (tgt r α c t l')) :
    PartedOff r α c b b' H Ξ a e l l' (Finset.univ.filter fun j => tgt r α c t j ≠ plc r α c t j) v := by
  have flat : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := fun f hf => top.1 f (D.inner t hf)
  have mem : ∀ {j}, j ∈ (Finset.univ.filter fun j => tgt r α c t j ≠ plc r α c t j) ↔ tgt r α c t j ≠ plc r α c t j := fun {j} => by simp
  have ht : ∀ j, PartedTop r α c b b' Ξ l l' v j = plc r α c t j := fun j => by
    rcases Settle.inner_or D.n5 (D.cells 0) j with hj | ⟨β, hj⟩
    · rw [parted_top_foll D hj, D.column v hj, ← D.column t hj]
      exact Prod.ext rfl (flat j hj).symm
    · have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
      unfold PartedTop
      rcases D.third hj with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [ite_eq_left rfl]; exact top.2.1.symm
      · rw [ite_eq_right ne.symm, ite_eq_left rfl]; exact top.2.2.symm
  have e1 : PartedSpot r α c b b' Ξ l l' (Finset.univ.filter fun j => tgt r α c t j ≠ plc r α c t j) v = LooseSpot r α c t v := funext fun j => by
    unfold PartedSpot LooseSpot
    by_cases h : tgt r α c t j = plc r α c t j
    · rw [ite_eq_left h, ite_eq_right fun h' => mem.1 h' h]
    · rw [ite_eq_right h, ite_eq_left (mem.2 h), ht]
  have e2 : PartedAim r α c b b' Ξ l l' (Finset.univ.filter fun j => tgt r α c t j ≠ plc r α c t j) v = LooseAim r α c t v := funext fun j => by
    unfold PartedAim LooseAim
    by_cases h : tgt r α c t j = plc r α c t j
    · rw [ite_eq_left h, ite_eq_right fun h' => mem.1 h' h]
    · rw [ite_eq_right h, ite_eq_left (mem.2 h), ht]
  obtain ⟨f, hf, of⟩ := old
  obtain ⟨j, oj, gj⟩ := V.gone
  refine ⟨⟨f, mem.2 of, hf⟩, ⟨j, mem.2 oj, by rw [ht]; exact gj⟩, fun j hj => ?_, by rw [e1, e2]; exact V.row, fun β g k hβ hg hk near og ok => ?_, ⟨fun h => ?_, fun h => ?_⟩, fun g og hg h => ?_, ?_,
    fun g hg => V.band D C F top ⟨f, hf, of⟩ hg⟩
  · rw [ht, (V.way j (mem.1 hj)).1]; exact ⟨mem.1 hj, (V.way j (mem.1 hj)).2⟩
  · have ok : tgt r α c t k = plc r α c t k := by by_contra h; exact ok (mem.2 h)
    obtain ⟨h1, h2⟩ := V.far β g k hβ hg hk near (mem.1 og) ok
    rw [h1, h2]; exact ⟨flat k hk.1, flat k hk.1⟩
  · rw [(V.way l (mem.1 h)).1]; exact hl.resolve_left (mem.1 h)
  · rw [(V.way l' (mem.1 h)).1]; exact hl'.resolve_left (mem.1 h)
  · unfold PartedPlain at h
    rw [(V.way g (mem.1 og)).1] at h ⊢
    exact half_above C F flat hg h
  · rcases F with F | ⟨u, σ, F⟩
    · refine ⟨l, fun g og hg _ => ?_⟩
      unfold PartedPlain
      rw [(V.way g (mem.1 og)).1]
      by_cases ga : w.1.col g = a
      · exact .inl ga
      · exact .inr (F.foe g ⟨hg, ga⟩).2
    · refine ⟨u, fun g og hg gu => ?_⟩
      unfold PartedPlain
      rw [(V.way g (mem.1 og)).1]
      by_cases ga : w.1.col g = a
      · exact .inl ga
      · exact .inr (F.foe g ⟨hg, ga⟩ gu).2

/-! ## 5. The leader at a departure -/

/-- The place of a robot of `O`, a follower, is on the way from `Ξ` to its target. -/
theorem PartedOff.height (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hg : g ∈ O) (ig : Inner w.1.n (plc r α c 0 g).1) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ (plc r α c v g).2 = Ξ + β * ((tgt r α c v g).2 - Ξ) ∧ (plc r α c v g ≠ PartedTop r α c b b' Ξ l l' v g → 0 < β) := by
  obtain ⟨-, β, b0, b1, h⟩ := V.way g hg
  refine ⟨β, b0, b1, ?_, fun go => b0.lt_of_ne fun h' => go (by rw [h, ← h']; unfold partWay; simp)⟩
  have h2 := congrArg Prod.snd h
  rw [parted_top_foll D ig] at h2
  exact h2

/-- **A leader that is not in `O` is on the ray to the signal point of a follower** `f` of its half, with its target; on the way back only if `f` is not in `O`; and no follower of `O` in this half is nearer than `f`, unless the leader rests
on top. -/
theorem PartedOff.ray (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hl : l' ∉ O) :
    ∃ f s s', Mate r α c b' f ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧ plc r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s ∧
      tgt r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s' ∧ (s' < s → f ∉ O) ∧
      (0 < s ∨ 0 < s' → ∀ g ∈ O, Mate r α c b' g → |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 g).1 - b'|) := by
  obtain ⟨tm, hC⟩ := V.row
  obtain ⟨F, hF, iF⟩ := V.foll
  have sF := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D iF
  have SA : Serve w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ ∧ Ord w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h
    exfalso
    have h1 := (abs_le.1 (F'.foll F (by rw [sF.1]; exact (D.inner v iF).foll)).2.1).2
    unfold gap at h1
    rw [sF.2 hF] at h1
    linarith [rowOf_le w.1.col Ξ F]
  obtain ⟨S, A⟩ := SA
  have p1 : PartedSpot r α c b b' Ξ l l' O v l' = plc r α c v l' := by unfold PartedSpot; rw [ite_eq_right hl]
  have p2 : PartedAim r α c b b' Ξ l l' O v l' = tgt r α c v l' := by unfold PartedAim; rw [ite_eq_right hl]
  have hL : Leads (PartedSpot r α c b b' Ξ l l' O v) b' l' := ⟨(D.lead' v).1, by rw [p1]; exact (D.lead' v).2⟩
  obtain ⟨f, hf, of, s, s', s0, s1, s0', s1', e1, e2, -, back⟩ := S.lead b' l' hL
  have tr : Inner w.1.n (PartedSpot r α c b b' Ξ l l' O v f).1 := inner_of tm hf
  have fi : Inner w.1.n (plc r α c 0 f).1 := by
    rcases Settle.inner_or D.n5 (D.cells 0) f with h | ⟨β, h⟩
    · exact h
    exfalso
    have hs : (PartedSpot r α c b b' Ξ l l' O v f).1 = β ∨ PartedSpot r α c b b' Ξ l l' O v f = plc r α c v f := by
      unfold PartedSpot
      split_ifs
      · left
        unfold PartedTop
        rcases D.third h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_left rfl]
        · have ne : l ≠ f := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
          rw [ite_eq_right ne.symm, ite_eq_left rfl]
      · exact .inr rfl
    rcases hs with hs | hs
    · refine hf β h.1 ?_
      rw [hs]; unfold Near; norm_num
    · rw [hs] at tr
      have hv := D.inner 0 tr
      exact hv β h.1 h.2
  have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D fi
  have mf : Mate r α c b' f := ⟨fi, by rw [← D.column v fi, ← sf.1]; exact of⟩
  have es : signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) b' Ξ f = signalFor w.1.col (plc r α c v) b' Ξ f := by unfold signalFor; rw [sf.1]
  refine ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, by rw [← p1, e1, es], by rw [← p2, e2, es], fun h hfO => ?_, fun h g hg mg => ?_⟩
  · have h1 := back h
    rw [sf.2 hfO] at h1
    linarith [rowOf_le w.1.col Ξ f]
  · by_contra lt
    have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
    have clear : Clear w.1.col (PartedSpot r α c b b' Ξ l l' O v) b' Ξ f := by
      rcases h with h | h
      · exact (A b' l' hL).1 f hf of s h s1 e1
      · exact (A b' l' hL).2 f hf of s' h s1' e2
    have h1 := clear g (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sg.1, D.column v mg.1]; exact mg.2)
      (by rw [sg.1, sf.1, D.column v mg.1, D.column v fi]; exact not_le.1 lt)
    rw [sg.2 hg] at h1
    linarith [rowOf_le w.1.col Ξ g]

/-- **At a departure a leader** is with its target at most `1/10` above `Ξ`. -/
theorem PartedOff.low (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) : (plc r α c v l').2 ≤ Ξ + 1 / 10 ∧ (tgt r α c v l').2 ≤ Ξ + 1 / 10 := by
  by_cases hl : l' ∈ O
  · have h := V.lead.2 hl
    have h1 : (tgt r α c v l').2 ≤ Ξ + 1 / 10 := by linarith [h.2, min_le_right (offs b' (tgt r α c v l').1) (2 / 5)]
    obtain ⟨-, β, b0, b1, h2⟩ := V.way l' hl
    have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
    refine ⟨?_, h1⟩
    rw [h2]
    unfold PartedTop
    rw [ite_eq_right ne.symm, ite_eq_left rfl]
    exact mix_le b0 b1 (by show Ξ ≤ _; linarith) h1
  · obtain ⟨f, s, s', mf, ⟨⟨s0, -⟩, s0', -⟩, e1, e2, -⟩ := V.ray D hl
    have h := (sig_point (Ξ := Ξ) D.n5 D.even (D.lead' v).1 (parted_on_col D (mf.at D v).1) (mf.at D v).2 (mf.at D v).1.foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _)).2.1
    rw [e1, e2]
    constructor
    · show Ξ + s * ((sig _ _ _ _ _ _).2 - Ξ) ≤ _; nlinarith
    · show Ξ + s' * ((sig _ _ _ _ _ _).2 - Ξ) ≤ _; nlinarith

/-- In `Cast` the last colour has the highest rank. -/
theorem parted_cast_top (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) : rk (palette w.1.col) a = (palette w.1.col).card := by
  refine le_antisymm (rk_le _ _) ?_
  have key : ∀ p, rk (palette w.1.col) (w.1.col p) ≤ rk (palette w.1.col) a := fun p => by
    by_cases hp : w.1.col p = a
    · rw [hp]
    rcases Settle.inner_or D.n5 (D.cells 0) p with h | ⟨β, h⟩
    · exact (C.last p ⟨h, hp⟩).le
    · rcases D.third h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd C.lead.1 hp
      · exact absurd C.lead.2 hp
  obtain ⟨q, hq, h⟩ := SevenColumnReturns.top_colour w.1.col l
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
  rw [← h]; exact key p

/-- **What is left for the leader `l'` when the follower `g` of its half has left `Ξ` downwards**: it is not in `O`, its place or its target is out at the edge of `g`, it is on the ray to the signal point of a follower `f`, not farther than `g`, and
* if `g` has the last colour, the target of `l'` is the signal point for `g`, or `f` is nearer than `g`;
* if another follower of the half rests at `Ξ`, and some follower is with its target more than `13/12` under `Ξ`, the target of `l'` is the signal point for `g`. -/
def PartedCalls (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' Ξ : ℝ) (a : Fin w.1.m) (l' : Fin w.1.n) (O : Finset (Fin w.1.n)) (v : ℕ) (g : Fin w.1.n) : Prop :=
  l' ∉ O ∧ (offs b' (plc r α c v l').1 ≤ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 g).1 ∨ offs b' (tgt r α c v l').1 ≤ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 g).1) ∧
    ∃ f s s', (Mate r α c b' f ∧ |(plc r α c 0 f).1 - b'| ≤ |(plc r α c 0 g).1 - b'|) ∧ ((0 ≤ s ∧ s ≤ 1) ∧ 0 ≤ s' ∧ s' ≤ 1) ∧
      (plc r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s ∧ tgt r α c v l' = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) s') ∧
      (w.1.col g = a → tgt r α c v l' = signalFor w.1.col (plc r α c v) b' Ξ g ∨ |(plc r α c 0 f).1 - b'| < |(plc r α c 0 g).1 - b'|) ∧
      ((∃ z, z ≠ g ∧ Mate r α c b' z ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ) → (∃ q, Inner w.1.n (plc r α c 0 q).1 ∧ (plc r α c v q).2 < Ξ - 13 / 12 ∧ (tgt r α c v q).2 < Ξ - 13 / 12) →
        tgt r α c v l' = signalFor w.1.col (plc r α c v) b' Ξ g)

/-- **A leader that is not mute** for a follower `g` of `O`. -/
theorem PartedOff.calls (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hg : g ∈ O) (mg : Mate r α c b' g)
    (h : ¬ PartedMute r α c b' Ξ l' g v) : PartedCalls r α c b' Ξ a l' O v g := by
  have hb := (D.lead' v).1
  have oc := parted_on_col D mg.1
  have hκ : 1 ≤ (palette w.1.col).card := le_trans (rk_pos (mem_palette w.1.col g)) (rk_le _ _)
  have en := parted_edge_neg D.n5 D.even hb oc mg.2 mg.1.foll hκ
  have out : offs b' (plc r α c v l').1 ≤ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 g).1 ∨ offs b' (tgt r α c v l').1 ≤ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 g).1 := by
    by_contra h'
    push Not at h'
    exact h (.inl h')
  have hl : l' ∉ O := fun hl => by
    have h1 := (V.lead.2 hl).1
    obtain ⟨-, β, b0, b1, h2⟩ := V.way l' hl
    have ne : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead 0).1 (D.lead' 0).1 (D.lead 0).2 (h ▸ (D.lead' 0).2))
    have h3 : 0 ≤ offs b' (plc r α c v l').1 := by
      rw [h2]
      unfold PartedTop
      rw [ite_eq_right ne.symm, ite_eq_left rfl]
      show 0 ≤ offs b' (b' + β * ((tgt r α c v l').1 - b'))
      rw [offs_mix D.b0', SevenOver.offs_self]
      exact mix_ge b0 b1 le_rfl h1
    rcases out with h | h <;> linarith
  obtain ⟨f, s, s', mf, ⟨⟨s0, s1⟩, s0', s1'⟩, e1, e2, back, near⟩ := V.ray D hl
  have cf : (plc r α c v f).1 = (plc r α c 0 f).1 := D.column v mf.1
  have cg : (plc r α c v g).1 = (plc r α c 0 g).1 := D.column v mg.1
  have ocf := parted_on_col D mf.1
  have P := sig_point (Ξ := Ξ) D.n5 D.even hb ocf mf.2 mf.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le (palette w.1.col) (w.1.col f))
  have eS : signalFor w.1.col (plc r α c v) b' Ξ f = sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f)) := by unfold signalFor; rw [cf]
  have o1 : offs b' (plc r α c v l').1 = s * offs b' (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f))).1 := by rw [e1, eS, parted_offs_ray D.b0']
  have o2 : offs b' (tgt r α c v l').1 = s' * offs b' (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f))).1 := by rw [e2, eS, parted_offs_ray D.b0']
  have pos : 0 < s ∨ 0 < s' := by
    by_contra h'
    push Not at h'
    rw [le_antisymm h'.1 s0, zero_mul] at o1
    rw [le_antisymm h'.2 s0', zero_mul] at o2
    rcases out with h | h <;> linarith
  have fg := near pos g hg mg
  -- a robot is known by its column
  have one : (plc r α c 0 f).1 = (plc r α c 0 g).1 → f = g := fun h => by
    have sf := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mf.1
    have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
    exact V.row.1.foll_inj (by rw [sf.1]; exact (D.inner v mf.1).foll) (by rw [sg.1]; exact (D.inner v mg.1).foll) (by rw [sf.1, sg.1, cf, cg, h])
  -- at the signal point for `g`, or on the way to it
  have fin : f = g → s = 1 ∨ s' = 1 → tgt r α c v l' = signalFor w.1.col (plc r α c v) b' Ξ g := fun h1 h2 => by
    subst h1
    have : s' = 1 := h2.elim (fun h2 => by
      by_contra h3
      exact back (by rw [h2]; exact lt_of_le_of_ne s1' h3) hg) id
    rw [e2, this, onWay_one]
  refine ⟨hl, out, f, s, s', ⟨mf, fg⟩, ⟨⟨s0, s1⟩, s0', s1'⟩, ⟨e1, e2⟩, fun ga => ?_, fun hz hq => ?_⟩
  · rcases fg.lt_or_eq with h1 | h1
    · exact .inr h1
    have h2 := one (parted_col_of_dist D.even hb ocf oc h1)
    refine .inl (fin h2 ?_)
    have eE : PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 g).1 = offs b' (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f))).1 := by
      rw [h2, ga, parted_cast_top D C]; rfl
    rw [eE] at out
    rcases out with h | h
    · left; rw [o1] at h; nlinarith [P.1]
    · right; rw [o2] at h; nlinarith [P.1]
  · by_contra no
    -- a point of the ray is in the disc, and on a signal point only at its end
    have disc : ∀ {p : ℝ × ℝ} {q : ℝ}, 0 ≤ q → q ≤ 1 → p = onWay b' Ξ (signalFor w.1.col (plc r α c v) b' Ξ f) q → (f = g → q ≠ 1) →
        PartedIn w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 g).1 p := fun {p q} q0 q1 hp nq => by
      have h1 : offs b' p.1 = q * offs b' (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f))).1 := by rw [hp, eS, parted_offs_ray D.b0']
      have h2 : Ξ - p.2 = q * (Ξ - (sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f))).2) := by
        rw [hp, eS]; show Ξ - (Ξ + q * (_ - Ξ)) = _; ring
      have h3 : (offs b' p.1) ^ 2 + (Ξ - p.2) ^ 2 = q ^ 2 * (1 / 9) := by rw [h1, h2, ← P.2.2.2]; ring
      refine ⟨by rw [h3]; nlinarith, fun k k1 k2 hk => ?_⟩
      have h4 := (sig_point (Ξ := Ξ) D.n5 D.even hb oc mg.2 mg.1.foll k1 k2).2.2.2
      rw [← hk, h3] at h4
      have h5 : q = 1 := by nlinarith
      have h6 : p = sig w.1.n (palette w.1.col).card b' Ξ (plc r α c 0 f).1 (rk (palette w.1.col) (w.1.col f)) := by rw [hp, h5, onWay_one, eS]
      exact nq (one (one_signal hb (x := plc r α c 0) ocf oc mf.2 mg.2 mf.1.foll mg.1.foll (rk_pos (mem_palette w.1.col f)) (rk_le _ _) k1 k2 (h6.symm.trans hk)).2) h5
    exact h (.inr ⟨hz, hq, .inl ⟨disc s0 s1 e1 fun h1 h2 => no (fin h1 (.inl h2)), disc s0' s1' e2 fun h1 h2 => no (fin h1 (.inr h2))⟩⟩)

/-- **The leader rests on the signal point for the only robot with an old move**: the state is in order as it is. -/
theorem PartedOff.served (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v) (hg : g ∈ O) (only : ∀ i ∈ O, i = g) (mg : Mate r α c b' g)
    (up : rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c v g).2) (lt : (tgt r α c v g).2 < Ξ) (h1 : plc r α c v l' = signalFor w.1.col (plc r α c v) b' Ξ g) (h2 : tgt r α c v l' = plc r α c v l') :
    Team (plc r α c v) w.1.col e ∧ Service.InOrder w.1.col (plc r α c v) (tgt r α c v) Ξ := by
  obtain ⟨tm, hC⟩ := V.row
  have sg := parted_spot_foll (O := O) (v := v) (Ξ := Ξ) D mg.1
  have p1 : ∀ j, j ≠ g → PartedSpot r α c b b' Ξ l l' O v j = plc r α c v j := fun j hj => by unfold PartedSpot; rw [ite_eq_right fun h => hj (only j h)]
  have p2 : ∀ j, j ≠ g → PartedAim r α c b b' Ξ l l' O v j = tgt r α c v j := fun j hj => by unfold PartedAim; rw [ite_eq_right fun h => hj (only j h)]
  have c1 : ∀ j, (PartedSpot r α c b b' Ξ l l' O v j).1 = (plc r α c v j).1 := fun j => by
    by_cases hj : j = g
    · rw [hj]; exact sg.1
    · rw [p1 j hj]
  have es : ∀ β f, signalFor w.1.col (PartedSpot r α c b b' Ξ l l' O v) β Ξ f = signalFor w.1.col (plc r α c v) β Ξ f := fun β f => by unfold signalFor; rw [c1]
  have ld : ∀ {β p}, Leads (plc r α c v) β p → p ≠ g ∧ Leads (PartedSpot r α c b b' Ξ l l' O v) β p := fun {β p} h =>
    ⟨fun h' => (D.inner v mg.1) β h.1 (h' ▸ h.2), h.1, by rw [c1]; exact h.2⟩
  have gΞ := sg.2 hg
  have gr := rowOf_le w.1.col Ξ g
  obtain ⟨β, b0, b1, y, -⟩ := V.height D hg mg.1
  have tm' : Team (plc r α c v) w.1.col e := ⟨tm.n5, fun j => by rw [← c1]; exact tm.cell j, tm.two, tm.twice⟩
  have fg := (D.inner v mg.1).foll
  obtain ⟨S, A⟩ : Serve w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ ∧ Ord w.1.col (PartedSpot r α c b b' Ξ l l' O v) (PartedAim r α c b b' Ξ l l' O v) Ξ := by
    rcases hC.1 with h | F'
    · exact h
    exfalso
    have h1 := (abs_le.1 (F'.foll g (by rw [c1]; exact fg)).2.1).2
    unfold gap at h1
    rw [gΞ] at h1
    linarith
  refine ⟨tm', .inl ⟨⟨?_, fun f hf => ?_, fun β p hp => ?_⟩, fun β p hp => ?_⟩, fun β p hp no hβ => ?_⟩
  · obtain ⟨f, f', h1, h2, h3⟩ := S.two
    rw [c1] at h1 h2
    exact ⟨f, f', h1, h2, h3⟩
  · by_cases hfg : f = g
    · subst hfg
      refine ⟨SevenLastManyEightCalls.target_on_column D mg.1 v, .inr ⟨by linarith, ?_, ?_, b', l', D.lead' v, (mg.at D v).2, h1, h2⟩⟩
      · rw [y]; nlinarith
      · rw [y]; nlinarith
    · have h := S.foll f (by rw [c1]; exact hf)
      rw [p1 f hfg, p2 f hfg] at h
      refine ⟨h.1, h.2.imp id fun ⟨h1, h2, h3, β, p, hp, o, h4, h5⟩ => ⟨h1, h2, h3, β, p, ?_⟩⟩
      have hp' : Leads (plc r α c v) β p := ⟨hp.1, by rw [← c1]; exact hp.2⟩
      rw [p1 p (ld hp').1, es] at h4
      rw [p1 p (ld hp').1, p2 p (ld hp').1] at h5
      exact ⟨hp', o, h4, h5⟩
  · obtain ⟨f, hf, o, s, s', h1, h2, h3, h4, h5, h6, h7, h8⟩ := S.lead β p (ld hp).2
    rw [c1] at hf o
    rw [p1 p (ld hp).1, es] at h5
    rw [p2 p (ld hp).1, es] at h6
    refine ⟨f, hf, o, s, s', h1, h2, h3, h4, h5, h6, fun h => ?_, fun h => ?_⟩
    · by_cases hfg : f = g
      · subst hfg
        have : rowOf w.1.col Ξ f < (plc r α c v f).2 := by rw [y]; nlinarith
        exact this.ne'
      · have := h7 h; rwa [p1 f hfg] at this
    · have h9 := h8 h
      by_cases hfg : f = g
      · subst hfg; rw [gΞ] at h9; linarith
      · rwa [p1 f hfg] at h9
  · have clear : ∀ f, Clear w.1.col (PartedSpot r α c b b' Ξ l l' O v) β Ξ f → Clear w.1.col (plc r α c v) β Ξ f := fun f h f' hf' o near => by
      have k := h f' (by rw [c1]; exact hf') (by rw [c1]; exact o) (by rw [c1, c1]; exact near)
      by_cases hfg : f' = g
      · subst hfg; rw [gΞ] at k; linarith
      · rwa [p1 f' hfg] at k
    obtain ⟨A1, A2⟩ := A β p (ld hp).2
    rw [p1 p (ld hp).1] at A1
    rw [p2 p (ld hp).1] at A2
    exact ⟨fun f hf o s s0 s1 h => clear f (A1 f (by rw [c1]; exact hf) (by rw [c1]; exact o) s s0 s1 (by rw [es]; exact h)),
      fun f hf o s s0 s1 h => clear f (A2 f (by rw [c1]; exact hf) (by rw [c1]; exact o) s s0 s1 (by rw [es]; exact h))⟩
  · have h := hC.2 β p (ld hp).2 (fun f hf => no f (by rw [← c1]; exact hf)) (by rw [c1]; exact hβ)
    rwa [p1 p (ld hp).1] at h

/-- **A state in order is over.** -/
theorem parted_over_of_order (D : Duo r α c e b b' l l') (h : Team (plc r α c v) w.1.col e ∧ Service.InOrder w.1.col (plc r α c v) (tgt r α c v) Ξ) : Over r α c v :=
  .inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay v).framed, fun β q hq =>
    ((Five.orderly_sound h.1 h.2.1).1 β hq.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) hq.2).1, Ξ, h.2⟩)

/-! ## 6. The residual on one state, and the join -/

/-- **The residual, on the places and targets at `v` alone**: a departure (`PartedOff`) that is not in order as it is; and if the team is girt at some `θ > H - 1/4`, no leader is blocked in the sense of task 7865 over a follower at rest at
`Ξ`, and there is no jam of the second kind. -/
structure PartedState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (v : ℕ) : Prop where
  off : ∃ O, PartedOff r α c b b' H Ξ a e l l' O v
  wild : ¬ (Team (plc r α c v) w.1.col e ∧ Service.InOrder w.1.col (plc r α c v) (tgt r α c v) Ξ)
  free : ∀ θ, H - 1 / 4 < θ → LooseGuards r α c θ a v →
    (∀ z, Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ → ¬ LooseBlock r α c b' Ξ l' v ∧ ¬ LooseBlock r α c b Ξ l v) ∧
    ∀ A B j, ¬ PartedJam r α c b' Ξ A B θ (H + 1 / 4) a l' j v ∧ ¬ PartedJam r α c b Ξ A B θ (H + 1 / 4) a l j v

/-- **In the residual the leader of a waiting follower `j` is not mute**, if some follower stays above `j`. -/
theorem PartedOff.loud (D : Duo r α c e b b' l l') (V : PartedOff r α c b b' H Ξ a e l l' O v)
    (free : ∀ A B j, ¬ PartedJam r α c b' Ξ A B θ (H + 1 / 4) a l' j v) (hθ : H - 1 / 4 < θ) (G : LooseGuards r α c θ a v) (mj : Mate r α c b' j)
    (jA : (plc r α c v j).2 ≤ A ∧ (tgt r α c v j).2 ≤ A) (up : rowOf w.1.col Ξ j + 1 / 2 < (plc r α c v j).2 ∧ rowOf w.1.col Ξ j + 1 / 2 < (tgt r α c v j).2)
    (hh : ∃ h, Inner w.1.n (plc r α c 0 h).1 ∧ A < (plc r α c v h).2 ∧ A < (tgt r α c v h).2) : ¬ PartedMute r α c b' Ξ l' j v := fun M => by
  obtain ⟨h, ih, h1, h2⟩ := hh
  exact free A (min (plc r α c v h).2 (tgt r α c v h).2) j ⟨⟨mj, jA, up⟩, ⟨h, ih, min_le_left _ _, min_le_right _ _⟩, lt_min h1 h2, V.low D, V.band, by linarith, G, M⟩

/-- **The residual, read, for the leader `l'`** over a girt team.
(down) If a follower `g` of `O` in its half, with its target more than `1/2` above its row for `Ξ` (`PartedOff.half`: all of `O` but one), has left `Ξ` downwards, and some follower stays above it, then `PartedCalls`; and if `g` is the only robot of `O`, the leader does not rest on the signal point for `g`.
(up) If some follower is with its target above `Ξ`, then `l'` or its target is out at the edge, for every follower `j` that waits in its half: place and target of `j` at `Ξ` or lower, and both more than `1/2` above its row for `Ξ`. -/
theorem PartedState.half (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (P : PartedState r α c b b' H Ξ a e l l' v) (V : PartedOff r α c b b' H Ξ a e l l' O v)
    (hθ : H - 1 / 4 < θ) (G : LooseGuards r α c θ a v) :
    (∀ g ∈ O, Mate r α c b' g → rowOf w.1.col Ξ g + 1 / 2 < (tgt r α c v g).2 → (tgt r α c v g).2 < Ξ → plc r α c v g ≠ PartedTop r α c b b' Ξ l l' v g →
      (∃ h, Inner w.1.n (plc r α c 0 h).1 ∧ max (plc r α c v g).2 (tgt r α c v g).2 < (plc r α c v h).2 ∧ max (plc r α c v g).2 (tgt r α c v g).2 < (tgt r α c v h).2) →
      PartedCalls r α c b' Ξ a l' O v g ∧ ((∀ i ∈ O, i = g) → ¬ (plc r α c v l' = signalFor w.1.col (plc r α c v) b' Ξ g ∧ tgt r α c v l' = plc r α c v l'))) ∧
    ((∃ h, Inner w.1.n (plc r α c 0 h).1 ∧ Ξ < (plc r α c v h).2 ∧ Ξ < (tgt r α c v h).2) → ∀ j, Mate r α c b' j → ((plc r α c v j).2 ≤ Ξ ∧ (tgt r α c v j).2 ≤ Ξ) →
      (rowOf w.1.col Ξ j + 1 / 2 < (plc r α c v j).2 ∧ rowOf w.1.col Ξ j + 1 / 2 < (tgt r α c v j).2) →
      offs b' (plc r α c v l').1 ≤ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 j).1 ∨ offs b' (tgt r α c v l').1 ≤ PartedEdge w.1.n (palette w.1.col).card b' (plc r α c 0 j).1) := by
  have free : ∀ A B j, ¬ PartedJam r α c b' Ξ A B θ (H + 1 / 4) a l' j v := fun A B j => ((P.free θ hθ G).2 A B j).1
  refine ⟨fun g hg mg h5 lt go hh => ⟨V.calls D C hg mg ?_, fun only h => P.wild (V.served D hg only mg h5 lt h.1 h.2)⟩, fun hh j mj jΞ up => ?_⟩
  · obtain ⟨β, b0, b1, y, -⟩ := V.height D hg mg.1
    exact V.loud D free hθ G mg ⟨le_max_left _ _, le_max_right _ _⟩ ⟨by rw [y]; nlinarith, h5⟩ hh
  · by_contra h
    push Not at h
    exact V.loud D free hθ G mj jΞ up hh (.inl h)

theorem PartedState.symm (D : Duo r α c e b b' l l') (P : PartedState r α c b b' H Ξ a e l l' v) : PartedState r α c b' b H Ξ a e l' l v := by
  obtain ⟨O, V⟩ := P.off
  exact ⟨⟨O, V.symm D⟩, P.wild, fun θ h1 h2 => ⟨fun z hz => ((P.free θ h1 h2).1 z hz).symm, fun A B j => ((P.free θ h1 h2).2 A B j).symm⟩⟩

/-- **The first departure is a residual state**, or the start is over in time. -/
theorem parted_state_of_off (Op : Opn r α c e b b' l l' T) (hH : Low r α c Hₗ l l') (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (C : Cast r α c l l' a) (V : PartedOff r α c b b' H Ξ a e l l' O v) (hE : r.EpochsBetween (restEpochs J N) v T) :
    PartedState r α c b b' H Ξ a e l l' v := by
  have D := Op.duo
  obtain ⟨u, hu, hE'⟩ := epochs_add 1 hE
  have hE' := epochs_earlier (epochs_le hu) hE'
  have jam : ∀ θ z, H - 1 / 4 < θ → LooseGuards r α c θ a v → Inner w.1.n (plc r α c 0 z).1 ∧ (plc r α c v z).2 = Ξ ∧ (tgt r α c v z).2 = Ξ → ∀ β p, LooseBlock r α c β Ξ p v →
      LooseJam r α c β Ξ θ (H + 1 / 4) a p z v := fun θ z h1 h2 h3 β p h4 => ⟨h3, fun g hg => V.band g hg, by linarith, h2, h4⟩
  exact ⟨⟨O, V⟩, fun h => Op.opn v (epochs_le hE) (parted_over_of_order D h), fun θ h1 h2 =>
    ⟨fun z h3 => ⟨fun h => (jam θ z h1 h2 h3 _ _ h).ends Op hH hN hJ C hE', fun h => (jam θ z h1 h2 h3 _ _ h).ends Op.symm hH.symm hN hJ C.symm hE'⟩,
      fun A B j => ⟨fun h => h.ends Op hH hN hJ C hE, fun h => h.ends Op.symm hH.symm hN hJ C.symm hE⟩⟩⟩

/-- **The residual**: at `t` a leader calls at the common height `Ξ` with an old target of a follower (`OldMove`, which says nothing of times after `t`); and at a time `v`, **within one epoch** of `t`, the places and targets are a
`PartedState`. -/
def PartedLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' H Ξ : ℝ) (a : Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (l l' : Fin w.1.n) (s t : ℕ) : Prop :=
  SevenLastManyEightOld.OldMove r α c b b' Ξ a l l' s t ∧ ∃ u v, r.Epoch t u ∧ (t < v ∧ v ≤ u) ∧ PartedState r α c b b' H Ξ a e l l' v

/-- **The residual on one state.**  From `Cast`, `Sides` and `Sinks` the start is over within `2 + callEpochs` epochs, or in the first two epochs a leader calls, and within one more epoch a `PartedState` comes. -/
theorem over_or_state (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hk : r.EpochsBetween 2 s v) (hE : r.EpochsBetween (callEpochs J N) v T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t Ξ, ((s ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ PartedLeft r α c b b' H Ξ a e l l' s t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have Op : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  obtain ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V⟩ := (over_or_loose D n8 hF hH hN hJ C S F hk hE).resolve_left hO
  obtain ⟨u, hE₀, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hE₁, hE₂⟩ := epochs_add _ hE
  obtain ⟨u', E, hu⟩ := epochs_earlier h2.le hE₀
  have hu : u' ≤ u := hu
  have top := V.move.call.early.top
  obtain ⟨f, hf, of⟩ := V.move.old
  obtain ⟨q, qu, W⟩ := LooseOff.of D C top ⟨f, of⟩ E
  obtain ⟨hl, hl'⟩ := lead_of_loose D V
  have W' := PartedOff.of D C F' top W ⟨f, hf, of⟩ hl hl'
  exact .inr ⟨t, Ξ, ⟨⟨h1, h2⟩, h3⟩, ⟨S', F'⟩, V.move, u', q, E, ⟨W.after, qu⟩, parted_state_of_off Op hH hN hJ C W' (epochs_earlier (by have := epochs_le hE₁; omega) hE₂)⟩

/-- **The join, from a rest**, `n ≥ 8`: as `SevenLastManyEightLoose.over_or_never_parted`, with `PartedLeft` in place of `LooseParted`. -/
theorem over_or_never_state (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      (((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ τ v, r.EpochsBetween 2 τ v → r.EpochsBetween (callEpochs J N) v T → ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ →
            ∃ t Ξ, ((τ ≤ t ∧ t < v) ∧ H ≤ Ξ ∧ Ξ ≤ H + 1 / 4) ∧ (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧ PartedLeft r α c b b' H Ξ a e l l' τ t) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  obtain ⟨⟨h1, -⟩, h2⟩ := (over_or_never_loose D n8 hF hH hN hJ K hE).resolve_left hO
  exact .inr ⟨⟨h1, fun τ v h3 h4 a H C S F => (over_or_state D n8 hF hH hN hJ C S F h3 h4).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightParted
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
