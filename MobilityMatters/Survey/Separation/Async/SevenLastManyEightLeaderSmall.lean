module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightLeaderLeft
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInPerchJoin

/-!
# Even teams, eight robots, C1 with three or more colours: the residual `LeaderLeftSmall`; a smaller residual, and a run that reaches the case of a leader's last step

Hub task 8120, after 8102 (`SevenLastManyEightLeaderLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, `n = 8`, three or more colours, the class `HomeLed`.**

* **Item (1), `Astray` with `HomeSmall`: smaller.**  From a rest the start is over in time, or `HomeRayLeft` (other tasks), or `LeaderSmallLeft`, which is part of `LeaderLeftSmall` and OPEN.  In the case `Astray` the new residual asks for `SevenLastHomeInPerchJoin.Joined` too, a condition
  on the state at the first last step `t`.  What this takes out is over in time.
* **Item (2), `LeadStep` with `LeaderLeftClose`, the first kind of `LeadBad`: it occurs.**  An admitted run from a rest, with three colours and in `HomeLed`, comes to a `Stop` with `LeadStep` and `LeaderLeftClose`, and the start is not over up to then.  So this case cannot be shown to be impossible in an open run.
  Whether the start is over in time after it stays OPEN.

`t` is the first last step after a rest, and `X` the level that is read at `t`.  A target is *old* if it is not the place of the robot.  `offRows` is the set of the followers with a target more than `1/4` off the row under `X`.

## Item (1): which files apply at `n = 8`

| Files | Apply with three or more colours? | Joined here? |
|---|---|---|
| `SevenLastHomeInPerchJoin` and the files it imports | yes, any palette | yes, `over_or_joined` |
| `SevenLastHomeInPerchFirmHigh`, `SevenLastHomeInFitLooseCall` (a target strictly inside) | yes, any palette | no: with them the closure is over the limit 265 of the task |
| `SevenLastHomeOutCutsOccur`, `-PithWeave`, `-MeetsView`, `-RelapseInLeft`, `-CallBelow`, `-NextStalled`, `-FarNone`, `-Dropped` (a target outside) | yes; their residuals speak of the run, not of one state | no, for the same reason |
| the files `HalfWrong*`, `EightFlat`, `FlatRest`, `FlatDeep`, `FlatPending`, `FlatLow*`, `DroppedReach` of the same two families | no: two colours only | no |

The table names the last files of each branch; the files before them are among their imports.  `SevenLastHomeInFitLooseFalse`, `SevenLastHomeOutMeetsServed` and `SevenLastHomeOutRelapseUp` were not accepted when this file was written and are not used.
A file of the two families that is neither named here nor imported by a named one was not examined.

## Item (2): the run

Eight robots with the colours `hueₕ`, that is `2 0 1 2 2 1 0 2` from the left leader `0` to the right leader `7`; ranks `3 1 2 3 3 2 1 3`.  Every least move `0 < δ ≤ 1/50`.

1. From the start `sameLastFirst c₁` the run of `SevenLastManyEightSameLast.sameLast_home` brings both leaders home; then all followers are on the rows of their own colours under the height `0`, and all have the target `-7/2`.
2. Follower `1` goes on from `-3/2` to `-7/4`, `1/4` below its row.
3. The left leader looks.  It does not know its own colour.  If it takes the colour `0`, it sees a final phase under `0` in which follower `1` calls it, and gets the target `-3/2`.  This is the first last step `t`.

At `t` the followers `1`, `2`, `5`, `6` have old targets and are `offRows`; `3` and `4` rest on their rows and are `First`; the target of `2` is `1` below its row, so it is forbidden (`Fit`).

**Why it is a `Stop`.**  `Stop` asks for the order of the calls at every time up to `t`.  In each state of the run each half is in one of two kinds (`LeaderSmallHalf`): the leader is still at the distance `c₁ = cos (π/8) / 3`, only its nearest follower is called and the two others rest;
or the leader and its target are at most `1/4` inside and the nearest follower is low.  The first gives `Fit`, the second `Kept` of `SevenLooseHalves`.  The run of `SevenLastManyEightSameLast` did not carry this, so its steps are repeated here with it.

## Status

*Duo* is `D : Duo` (an admitted run of an even team with two leaders `l`, `l'` on the bases `b`, `b'`).  *Bounds* are `hF : IsFrame` at the start, `hH : Low` with the bound `H`, and `hN`, `hJ` (`N`, `J` large for `H`, the number `κ` of colours and `δ / α`); *Bounds+* are the same with `H + 1` in `hN`, `hJ`.
*Rooted* is `K : RestRooted` at `s`.  *Run* is `Z : LeaderSmallRun r t`.  *Last state* is `ex`, `ey`: the places at `t` are `leaderSmallPlace` and the targets `sameLastTarget (-(7/2))`.  *Small* is `hδ : 0 < δ` and `hδ' : δ ≤ 1/50`.  "Over in time" is `Over` at some `u ≤ T`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_leaderSmall`** (item 1) | Duo, `n8 : n = 8`, Bounds+, Rooted, `W : HomeLed`, `c3 : 3 ≤ κ`, `hE` (`leaderSmallEpochs` epochs from `s` to `T`) | PROVED here, over time: over, or `LeaderSmallLeft`, or `HomeRayLeft`; the last two are OPEN |
| **`leaderSmall_join`** (what is taken out) | Duo, `n8 : 8 ≤ n`, Bounds, Rooted, `h : LeaderLeftSmall` up to `T₁`, `hE` (`crestEpochs` epochs from `T₁` to `T`) | PROVED here, over time, from `over_or_joined`: over, or `LeaderSmallLeft` |
| **`LeaderSmallLeft.old`** | `h : LeaderSmallLeft` | PROVED here: it is part of `LeaderLeftSmall` |
| **`leaderSmall_reached`** (item 2) | Small | PROVED here: a run with `LeaderSmallRun`, `Stop`, `LeadStep`, `LeaderLeftClose`, and `LeaderSmallLeft` and `LeaderLeftSmall` up to every `T ≥ t` |
| `LeaderSmallRun.stop`, `.home`, `.quiet`, `.leadStep`, `.two`, `.not_mono`, `.close` | Run | PROVED here, for such a run |
| `LeaderSmallRun.left` | Run, `hT : t ≤ T` | PROVED here, for such a run |
| `leaderSmall_kept` | `S : Side`, `hc : Cells`, `tm : Team`, `lx`, `ly`, `e1`, `e1'`, `e2`, `e3`, `q2`, `q3` (names for places and targets), `H : LeaderSmallHalf` | PROVED here, one state |
| `leaderSmall_far` | `hv`, `hh`, `hp` (heights) | PROVED here, one state |
| `leaderSmall_out` | `hu`, `hv`, `hh`, `hp`, `low` (distance and heights) | PROVED here, one state |
| `leaderSmall_low` | `e`, `e'`, `hu`, `hh`, `hv` (distances and heights) | PROVED here, one state |
| `leaderSmall_mk` | `HL`, `HR` (both halves) | PROVED here, one state |
| `leaderSmall_order` | `H : LeaderSmallOrder` | PROVED here, one state: `Indoors` and `LooseOrder` |
| `leaderSmall_half_1`, `_half_2`, `leaderSmall_half`, `leaderSmall_home_1`, `_home_2`, `leaderSmall_home`, `leaderSmall_sunk` | Small | PROVED here: the steps of the run |
| `LeaderSmallComes.zero` | none | PROVED here |
| `LeaderSmallComes.move` | `a` (the state before), `hp`, `hg`, `h`, `hx'`, `hc`, `h1` (the state after is allowed) | PROVED here, one step |
| `LeaderSmallComes.look` | `a`, `hp`, `hy`, `hd : Destₕ`, `hcd`, `h`, `hy'`, `hc`, `h1` | PROVED here, one look |
| `leaderSmall_final`, `leaderSmall_snd`, `leaderSmall_look`, `leaderSmall_cells`, `_near`, `_team`, `_base`, `_forbidden` | none | PROVED here, about the last state |
| `leaderSmall_home0`, `leaderSmall_in` | `hp` or `hl` (a leader) | PROVED here, about the last state |
| `leaderSmall_foll`, `_inner`, `_gaps`, `_guess`, `_six` | the robot is a follower | PROVED here, about the last state |
| `leaderSmall_dest` | `hc : Cells` | PROVED here |
| `leaderSmall_quiet`, `leaderSmall_open` | `h : LeaderSmallNow` | PROVED here, one state |
| `leaderSmall_no_last` | `hr` (a look moves nobody, and the robot is at its target), `h`, `h' : LeaderSmallNow` now and next | PROVED here, one step |
| `leaderSmall_off`, `leaderSmall_kin` | Last state | PROVED here, one state |
| `leaderSmall_rest`, `leaderSmall_firsts` | Last state, `hj` and `h`, or `hk` (which follower) | PROVED here, one state |
| `LeaderSmallLeft`, `leaderSmallEpochs`, `LeaderSmallHalf`, `LeaderSmallOrder`, `leaderSmallPlace`, `LeaderSmallNow`, `LeaderSmallComes`, `leaderSmallGuess`, `LeaderSmallRun` | | DEFINED |

The proofs about the last state follow those of `SevenLastReachStep.lean`, which has two colours and proves no `Stop`.  No search and no simulation was made for this file; the run was found by hand, and everything is a proof.

## Not covered here

* **`LeaderSmallLeft`**, OPEN, in both parts:
  * **(B)** `Astray` with `HomeSmall` and `Joined`: both leaders home, a target of a leader off its base column, and `OutRest` or `InPerchJoin` for one of the leaders.  The later reductions named above are not joined in, and no run is given that reaches this part;
  * **(L)** `LeadStep` with `LeaderLeftClose`: it occurs (`leaderSmall_reached`), but **what follows it is open**, in every run and also in the run of this file.  It is not proved that the start is over in time after `t`, nor is a run given that is never over.
* That no run reaches (L) with the second alternative of `LeaderLeftClose` only: neither shown nor excluded.  `leaderSmall_reached` uses the first alternative.
* That `LeaderSmallLeft` is strictly smaller than `LeaderLeftSmall` as a statement on runs: only the containment, and that the difference is over in time, are proved.
* **`HomeRayLeft`**: OPEN, of other tasks.  So it is not proved that the start is over in the class `HomeLed`.
* For item (2): other colourings, starts and teams, more than three colours, `δ > 1/50`.
* Outside `HomeLed`; two colours only (`κ ≤ 2`) and `n ≥ 10` in `over_or_leaderSmall`; starts that are not `RestRooted`; a start with a leader outside.
* The numbers of epochs are not claimed to be sharp.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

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

namespace SevenLastManyEightLeaderSmall

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff)
open SevenMixed (Snd Duo)
open SevenRowGroups (ne_zero offs_base fol_iff at_col)
open SevenRowsNear (foll_of)
open SevenPoor (In)
open SevenNotRich (points framed_points)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half below sigD)
open SevenHaltSix (Fit)
open SevenLooseCut (inA sig_num)
open SevenLooseInner (LastStep LooseOrder Indoors)
open SevenLooseHalves (Nearest nearest_ex FitAt KeptAt folls mem_folls)
open SevenLoosePending (HalfKept)
open SevenLooseBreak (Low Opn)
open SevenLooseRun (Run Norm vis init look_ext move_ext fair_run even_run part_one)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (five8 odd8 baseL s₁ c₁ nums cell_l cell_r fol8)
open SevenLastPending (leftEpochs)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyRoot (Side sideL sideR offs_pt q₀ in_of st upd st_ends st_foll cells_st lead_or inL_pt at_f endL endR cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 o₁ stops wv wh wv' wh' full full' near_BR in_c more BL BR ends_B dists)
open SevenLastManyEightWearers (more₃ sg₁₃ sg₂₃ way_down)
open SevenLastManyEightHomeState
open SevenLastManyEightSameLast
open SevenLastJoined (Stop TwoPending LeadStep Astray stop_of_first first_same)
open SevenLastBareJoin (HomeSmall bareEpochs)
open SevenLastStepLeft (Mono stepEpochs)
open SevenLastHueAfterOld (over_or_huesEight)
open SevenLastManyEightTwoWear (HomeLed)
open SevenLastManyEightHomeNext (HomeRayLeft)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInPerchJoin (Joined over_or_joined)
open SevenLastManyEightLeaderLeft (LeaderLeftSmall LeaderLeftClose rayEpochs leaderLeft_step leaderLeft_ray leaderLeft_present)

export SevenLastManyRoot (pt)

/-! ## 1. Item (1): the reduction of `Astray` joined in -/

section join

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s T N J : ℕ} {H : ℝ}

/-- **What is left of `LeaderLeftSmall`**: at the first last step `t` one of these is true.
1. Both leaders are home, a target of a leader is off its base column (`Astray`), `HomeSmall` holds for one of the leaders, and also `SevenLastHomeInPerchJoin.Joined`, a condition on the state at `t`.
2. As before: two old targets of followers, no follower called, both leaders home with their targets, a leader makes the last step, and `LeaderLeftClose`. -/
def LeaderSmallLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t) ∧ Joined r α c b b' l l' t) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeaderLeftClose r α c b b' l l' t))

/-- **Containment**: it is part of `LeaderLeftSmall`. -/
theorem LeaderSmallLeft.old (h : LeaderSmallLeft r α c b b' l l' s T) : LeaderLeftSmall r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h⟩ := h
  exact ⟨s₀, t, tT, S, h.imp (fun h => ⟨h.1, h.2.1⟩) id⟩

/-- **What is taken out is over in time**, every even `n ≥ 8`, any palette: `LeaderLeftSmall` up to `T₁` and `crestEpochs` epochs more give over, or `LeaderSmallLeft`. -/
theorem leaderSmall_join {T₁ : ℕ} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (h : LeaderLeftSmall r α c b b' l l' s T₁) (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) T₁ T) : (∃ u ≤ T, Over r α c u) ∨ LeaderSmallLeft r α c b b' l l' s T := by
  have T1 := epochs_le hE
  obtain ⟨s₀, t, tT, S, ⟨A, small⟩ | h⟩ := h
  · have off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b' := by
      obtain ⟨β, p, hp, h1, -⟩ := A.off
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl h1, .inr h1]
    exact (over_or_joined D n8 hF hH hN hJ K S.late (fun v h1 h2 => S.first v (S.root.trans h1) h2) S.step (A.home _ _ (D.lead t)) (A.home _ _ (D.lead' t)) off (epochs_earlier tT hE)).imp id
      fun j => ⟨s₀, t, tT.trans T1, S, .inl ⟨A, small, j⟩⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inr h⟩

/-- The epochs of `over_or_leaderSmall`. -/
def leaderSmallEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  (bareEpochs n κ ρ H J N S + SevenLastHueAfter.afterEpochs J N) + ((leftEpochs n κ ρ H J N S + (N + 2 + 1)) + (rayEpochs J N S + (stepEpochs J N S + crestEpochs J N S)))

/-- **From a rest, eight robots, the class `HomeLed`, three colours or more**: the start is over in time, or `LeaderSmallLeft`, or `HomeRayLeft`.  The proof is the one of `over_or_leaderLeft`, with `over_or_joined` for the case `Astray`. -/
theorem over_or_leaderSmall (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (leaderSmallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderSmallLeft r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  have hN₀ : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hJ₀ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α) := by linarith
  have hues := fun T' => over_or_huesEight (T := T') D n8.ge hF hH hN₀ hJ₀ K
  have step := fun s₀ t => leaderLeft_step (s₀ := s₀) (s := s) (t := t) (T := T) D n8.ge hF hH hN₀ hJ₀ W
  have ray := fun s₀ t g a X => leaderLeft_ray (s₀ := s₀) (t := t) (T := T) (g := g) (a := a) (X := X) D n8 hF hH hN hJ K W c3
  have join := fun T₁ => leaderSmall_join (T := T) (T₁ := T₁) D n8.ge hF hH hN₀ hJ₀ K
  unfold leaderSmallEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastHueAfter.afterEpochs J N = L₁ at hE hues
  generalize leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 2 + 1) = L₂ at hE ray
  generalize rayEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE ray
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₄ at hE step
  generalize crestEpochs J N (SevenStartEnds.size δ w.1) = L₅ at hE join
  have hL : r.EpochsBetween L₂ s T := epochs_fewer hE (by omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases hues T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, (h | h) | C⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact (join T₁ ⟨s₀, t, tT, S, .inl h⟩ (epochs_fewer hE₂ (by omega))).imp id .inl
  · exact (step s₀ t S h (epochs_earlier tT (epochs_fewer hE₂ (by omega)))).imp id fun k => .inl ⟨s₀, t, tT.trans T1, S, .inr ⟨h.two, h.quiet, k⟩⟩
  · obtain ⟨-, t', h1, -, h3, h4, -, g, a, X, call, V, -, c1, -⟩ := C.eight
    obtain rfl := first_same S.late S.step (fun v h1 h2 => S.first v (S.root.trans h1) h2) h1 h3 h4
    exact (ray s₀ t' g a X S C.home call V c1 hL (epochs_earlier tT (epochs_fewer hE₂ (by omega)))).imp id .inr

end join

/-! ## 2. Item (2): the order of the calls in one half -/

section half

variable {b u v u' v' h h' g g' k k' X : ℝ} {l f₁ f₂ f₃ : Fin 8} {L L' R R' : ℝ × ℝ} {x y : Fin 8 → ℝ × ℝ}

/-- **What a half of the run keeps**: the leader is at `L` with the target `L'`; `h`, `g`, `k` are the heights of the first, the second and the third follower, counted from the base, and `h'`, `g'`, `k'` their targets.  No follower rises, the leader is not outside, and one of these is true.
1. The leader is at the distance `c₁`, only the first follower is called, and the two others rest at `0`.
2. The leader and its target are less than `1/4` inside, and the first follower is low. -/
def LeaderSmallHalf (b : ℝ) (L L' : ℝ × ℝ) (h h' g g' k k' : ℝ) : Prop :=
  ∃ u v u' v', L = pt b u v ∧ L' = pt b u' v' ∧ ((0 ≤ u ∧ u < 1 / 3) ∧ 0 ≤ u' ∧ u' < 1 / 3) ∧ (h' ≤ h ∧ g' ≤ g ∧ k' ≤ k) ∧
    ((u = c₁ ∧ (v ≤ 1 / 2 ∧ v' ≤ v) ∧ (u' = c₁ ∨ (u' ≤ c₁ ∧ v' = v ∧ h + 3 / 4 < v)) ∧ (h' < h → (h = 0 ∧ v ≤ -s₁) ∨ (h + 3 / 2 ≤ v + 1 / 3 ∧ h + 3 / 2 ≤ v' + 1 / 3)) ∧ (g = 0 ∧ g' = 0) ∧ k = 0 ∧ k' = 0) ∨
      ((u ≤ 1 / 4 ∧ u' ≤ 1 / 4) ∧ h + 3 / 2 ≤ v + 1 / 3 ∧ h + 3 / 2 ≤ v' + 1 / 3))

/-- The first kind, with the leader staying at its distance. -/
theorem leaderSmall_far (hv : v ≤ 1 / 2 ∧ v' ≤ v) (hh : h' ≤ h) (hp : h' < h → (h = 0 ∧ v ≤ -s₁) ∨ (h + 3 / 2 ≤ v + 1 / 3 ∧ h + 3 / 2 ≤ v' + 1 / 3)) :
    LeaderSmallHalf b (pt b c₁ v) (pt b c₁ v') h h' 0 0 0 0 := by
  obtain ⟨-, c0, c1⟩ := nums
  exact ⟨_, _, _, _, rfl, rfl, ⟨⟨by linarith, c1⟩, by linarith, c1⟩, ⟨hh, le_rfl, le_rfl⟩, .inl ⟨rfl, hv, .inl rfl, hp, ⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-- The first kind, with the leader on its way outwards. -/
theorem leaderSmall_out (hu : 0 ≤ u' ∧ u' ≤ 1 / 4) (hv : v ≤ 1 / 2) (hh : h' ≤ h) (hp : h + 3 / 4 < v) (low : h + 3 / 2 ≤ v + 1 / 3) :
    LeaderSmallHalf b (pt b c₁ v) (pt b u' v) h h' 0 0 0 0 := by
  obtain ⟨-, c0, c1⟩ := nums
  exact ⟨_, _, _, _, rfl, rfl, ⟨⟨by linarith, c1⟩, hu.1, by linarith [hu.2]⟩, ⟨hh, le_rfl, le_rfl⟩, .inl ⟨rfl, ⟨hv, le_rfl⟩, .inr ⟨by linarith [hu.2], rfl, hp⟩, fun _ => .inr ⟨low, low⟩, ⟨rfl, rfl⟩, rfl, rfl⟩⟩

/-- The second kind. -/
theorem leaderSmall_low (e : L = pt b u v) (e' : L' = pt b u' v') (hu : (0 ≤ u ∧ u ≤ 1 / 4) ∧ 0 ≤ u' ∧ u' ≤ 1 / 4) (hh : h' ≤ h ∧ g' ≤ g ∧ k' ≤ k) (hv : h + 3 / 2 ≤ v + 1 / 3 ∧ h + 3 / 2 ≤ v' + 1 / 3) :
    LeaderSmallHalf b L L' h h' g g' k k' :=
  ⟨_, _, _, _, e, e', ⟨⟨hu.1.1, by linarith [hu.1.2]⟩, hu.2.1, by linarith [hu.2.2]⟩, hh, .inr ⟨⟨hu.1.2, hu.2.2⟩, hv⟩⟩

theorem leaderSmall_base : BL = pt (-(7 / 2)) 0 0 ∧ BR = pt (7 / 2) 0 0 := by
  unfold BL BR
  rw [SevenLastManyRoot.pt_L, SevenLastManyRoot.pt_R, add_zero, sub_zero]
  exact ⟨rfl, rfl⟩

/-- **Such a half is `HalfKept`**, as a statement on one state. -/
theorem leaderSmall_kept (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (tm : Team x hueₕ (Equiv.refl _)) (lx : x l = L) (ly : y l = L')
    (e1 : (x f₁).2 = h) (e1' : (y f₁).2 = h') (e2 : (x f₂).2 = g) (e3 : (x f₃).2 = k) (q2 : g' = g → y f₂ = x f₂) (q3 : k' = k → y f₃ = x f₃) (H : LeaderSmallHalf b L L' h h' g g' k k') :
    ∃ ν a, Nearest x hueₕ b ν a ∧ ((SevenLooseHalves.Fit (halfOf x b) (folls x) (below hueₕ) (fun g => (x g).2) ν (sigD hueₕ x b ν / inA hueₕ x b ν) a
      (-offs b (x l).1) (x l).2 (-offs b (y l).1) (y l).2 (y ν).2 ∧ ∀ g ∈ halfOf x b, g ≠ ν → y g = x g) ∨
      SevenLooseHalves.Kept (below hueₕ ν) a (-offs b (x l).1) (x l).2 (-offs b (y l).1) (y l).2 (x ν).2) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, ⟨m6, -⟩, -⟩ := more₃
  have hl := S.leads hc
  have i1 : In (Equiv.refl (Fin 8)) b f₁ := S.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have i3 : In (Equiv.refl (Fin 8)) b f₃ := S.mem.2 (.inr (.inr rfl))
  have of : ∀ {g}, g ∈ halfOf x b → g = f₁ ∨ g = f₂ ∨ g = f₃ := fun hg => S.mem.1 (in_of S hc hl (tm.lead_near hl) (mem_half.1 hg).1 (mem_half.1 hg).2)
  have m1 : f₁ ∈ halfOf x b := mem_half.2 (at_f hc i1)
  have m2 : f₂ ∈ halfOf x b := mem_half.2 (at_f hc i2)
  obtain ⟨ν, a, V, -⟩ := nearest_ex tm hc (by norm_num) odd8 S.base
  obtain rfl : ν = f₁ := by
    by_contra ne
    have h1 := V.min f₁ m1 (Ne.symm ne)
    unfold SevenSeenService.far at h1
    obtain ⟨d1, d2, d3⟩ := dists S
    rcases of V.mem with h2 | rfl | rfl
    · exact ne h2
    · rw [at_col five8 hc i1.1, at_col five8 hc i2.1, d1, d2] at h1; norm_num at h1
    · rw [at_col five8 hc i1.1, at_col five8 hc i3.1, d1, d3] at h1; norm_num at h1
  have k1 : hueₕ ν = 0 := (side_huesₕ S).2.1
  have a1 : a ≤ c₁ ∧ c₁ * (sigD hueₕ x b ν / inA hueₕ x b ν) ≤ s₁ := by
    obtain ⟨o1, -, -, o4⟩ := V.own 3 0 (by norm_num) (by rw [cardₕ])
    rw [cardₕ, at_col five8 hc i1.1, (sg₁₃ S).2, offs_pt S, neg_neg] at o1 o4
    refine ⟨o1, ?_⟩
    rcases o4 with o4 | o4
    · rw [k1, rank0ₕ] at o4; exact absurd o4 (by norm_num)
    · have o4 : (0 : ℝ) - s₁ + c₁ * (sigD hueₕ x b ν / inA hueₕ x b ν) ≤ 0 := o4
      linarith
  have a0 : 1 / 4 < a := by
    have o := V.oth f₂ m2 S.ne.1.1.symm 1 0 le_rfl (by rw [cardₕ]; norm_num)
    rw [cardₕ, at_col five8 hc i2.1, (sg₂₃ S).1, offs_pt S, neg_neg] at o
    linarith
  obtain ⟨⟨n1, n2, -⟩, -⟩ := sig_num tm odd8 S.base S.sign.1 m1
  have t0 := (div_pos n2 n1).le
  have bl : below hueₕ ν = 3 / 2 := by unfold below; rw [k1, rank0ₕ]; norm_num
  obtain ⟨u, v, u', v', rfl, rfl, ⟨⟨u0, u1⟩, u0', u1'⟩, -, hk⟩ := H
  have ev : (pt b u v).2 = v := rfl
  have ev' : (pt b u' v').2 = v' := rfl
  refine ⟨ν, a, V, ?_⟩
  rw [lx, ly, offs_pt S, offs_pt S, neg_neg, neg_neg, ev, ev', e1', e1, bl]
  rcases hk with ⟨rfl, ⟨v1, v2⟩, way, pend, ⟨rfl, g0⟩, rfl, k0⟩ | ⟨⟨u2, u2'⟩, w1, w2⟩
  swap
  · exact .inr ⟨w1, w2, by linarith, by linarith⟩
  left
  have oth : ∀ g ∈ halfOf x b, g ≠ ν → (x g).2 = 0 ∧ y g = x g := fun g hg hne => by
    rcases of hg with h2 | rfl | rfl
    exacts [absurd h2 hne, ⟨e2, q2 g0⟩, ⟨e3, q3 k0⟩]
  have le' : u' ≤ c₁ := by rcases way with h | h; exacts [h.le, h.1]
  have nlt : ¬ c₁ < a := not_lt.2 a1.1
  generalize sigD hueₕ x b ν / inA hueₕ x b ν = τ at a1 t0
  refine ⟨⟨.inr ⟨v2, by nlinarith [mul_nonneg (sub_nonneg.2 le') t0], fun h1 => ?_⟩, fun h1 => absurd h1 nlt, fun q hq hne h1 => ?_, fun h1 => ?_⟩, fun q hq hne => (oth q hq hne).2⟩
  · rcases way with h2 | ⟨-, h2, h3⟩
    · exact absurd h2 h1.ne
    · exact ⟨h2, ν, mem_folls.2 ((fol_iff five8 hc).1 i1.1), by simp only [e1]; exact h3⟩
  · simp only [(oth q hq hne).1] at h1; linarith
  · simp only [e1, bl] at h1 ⊢
    rcases pend h1 with ⟨rfl, h2⟩ | ⟨h2, h3⟩
    · exact .inr ⟨0, fun q hq hne => .inl (oth q hq hne).1, le_rfl, by linarith, .inr ⟨by linarith [a1.2], fun h3 => absurd h3 nlt⟩⟩
    · exact .inl ⟨h2, h3, fun h3 => absurd h3 nlt⟩

/-- **The states of the run keep the order in both halves.** -/
def LeaderSmallOrder (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop :=
  ∃ L R L' R' h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆', q = (st L R h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆') ∧
    LeaderSmallHalf (-(7 / 2)) L L' h₁ h₁' h₂ h₂' h₃ h₃' ∧ LeaderSmallHalf (7 / 2) R R' h₆ h₆' h₅ h₅' h₄ h₄'

theorem leaderSmall_mk {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} (HL : LeaderSmallHalf (-(7 / 2)) L L' h₁ h₁' h₂ h₂' h₃ h₃') (HR : LeaderSmallHalf (7 / 2) R R' h₆ h₆' h₅ h₅' h₄ h₄') :
    LeaderSmallOrder (st L R h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆') := ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, HL, HR⟩

theorem leaderSmall_six : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by decide

/-- **No leader is outside, and the order is kept**, in every state of the run. -/
theorem leaderSmall_order {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ} (H : LeaderSmallOrder (plc r 1 0 t, tgt r 1 0 t)) :
    Indoors r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ LooseOrder r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨L, R, L', R', h₁, h₂, h₃, h₄, h₅, h₆, h₁', h₂', h₃', h₄', h₅', h₆', e, HL, HR⟩ := H
  have ex : plc r 1 0 t = _ := congrArg Prod.fst e
  have ey : tgt r 1 0 t = _ := congrArg Prod.snd e
  dsimp only at ex ey
  have HL₀ := HL
  have HR₀ := HR
  obtain ⟨u, v, u', v', rfl, rfl, ⟨ru, ru'⟩, ⟨a1, a2, a3⟩, -⟩ := HL
  obtain ⟨p, w, p', w', rfl, rfl, ⟨rp, rp'⟩, ⟨a6, a5, a4⟩, -⟩ := HR
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 ∧ offs (-(7 / 2)) (tgt r 1 0 t 0).1 ≤ 0 := by
    rw [ex, ey]; exact ⟨(offs_pt sideL).trans_le (by linarith), (offs_pt sideL).trans_le (by linarith)⟩
  have o7 : offs (7 / 2) (plc r 1 0 t 7).1 ≤ 0 ∧ offs (7 / 2) (tgt r 1 0 t 7).1 ≤ 0 := by
    rw [ex, ey]; exact ⟨(offs_pt sideR).trans_le (by linarith), (offs_pt sideR).trans_le (by linarith)⟩
  have hc : Cells (st (pt (-(7 / 2)) u v) (pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆) (Equiv.refl _) := cells_st ⟨endL ⟨by linarith [ru.1], ru.2⟩, endR ⟨by linarith [rp.1], rp.2⟩⟩
  have tm : Team (st (pt (-(7 / 2)) u v) (pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆) hueₕ (Equiv.refl _) := by
    refine ⟨five8, fun j => ?_, hues_threeₕ, each_twiceₕ⟩
    rcases hc j with ⟨hb, hw⟩ | h
    · refine .inl ⟨hb, ?_⟩
      rcases lead_or hc (show Leads _ _ j from ⟨hb, hw⟩) with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rw [h1]
      exacts [SevenLastManyRoot.near_R rp, SevenLastManyRoot.near_L ru]
    · exact .inr h
  refine ⟨⟨o0, o7⟩, ⟨fun g hg => ?_, .inl ⟨o0.1, fun h1 => absurd h1 (not_lt.2 o0.2)⟩, .inl ⟨o7.1, fun h1 => absurd h1 (not_lt.2 o7.2)⟩⟩, ?_, ?_⟩
  · have g0 : (g : Fin 8) ≠ 0 ∧ (g : Fin 8) ≠ 7 := by rw [ex] at hg; exact fol8.1 ((fol_iff five8 hc).2 hg)
    rw [ex, ey]
    have key : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → (st (pt (-(7 / 2)) u' v') (pt (7 / 2) p' w') h₁' h₂' h₃' h₄' h₅' h₆' j).2 ≤ (st (pt (-(7 / 2)) u v) (pt (7 / 2) p w) h₁ h₂ h₃ h₄ h₅ h₆ j).2 := fun j hj => by
      rcases leaderSmall_six hj with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [a1, a2, a3, a4, a5, a6]
    exact key g g0
  · obtain ⟨ν, a, V, F⟩ := leaderSmall_kept (y := st (pt (-(7 / 2)) u' v') (pt (7 / 2) p' w') h₁' h₂' h₃' h₄' h₅' h₆') sideL hc tm rfl rfl rfl rfl rfl rfl
      (fun h => st_foll.1.2.1.trans ((congrArg (Prod.mk _) h).trans st_foll.1.2.1.symm)) (fun h => st_foll.1.2.2.trans ((congrArg (Prod.mk _) h).trans st_foll.1.2.2.symm)) HL₀
    refine ⟨ν, a, by rw [ex]; exact V, ?_⟩
    unfold FitAt KeptAt; rw [ex, ey]; exact F
  · obtain ⟨ν, a, V, F⟩ := leaderSmall_kept (y := st (pt (-(7 / 2)) u' v') (pt (7 / 2) p' w') h₁' h₂' h₃' h₄' h₅' h₆') sideR hc tm rfl rfl rfl rfl rfl rfl
      (fun h => st_foll.2.2.1.trans ((congrArg (Prod.mk _) h).trans st_foll.2.2.1.symm)) (fun h => st_foll.2.1.trans ((congrArg (Prod.mk _) h).trans st_foll.2.1.symm)) HR₀
    refine ⟨ν, a, by rw [ex]; exact V, ?_⟩
    unfold FitAt KeptAt; rw [ex, ey]; exact F

end half

/-! ## 3. The run up to the last step -/

section chain

/-- **The places of the last step**: both leaders on their base points; follower `1` has gone on to `-7/4`, `1/4` below its row; the others are on their rows under `0`.  The targets are `sameLastTarget (-(7/2))`: `-7/2` for all followers. -/
abbrev leaderSmallPlace : Fin 8 → ℝ × ℝ := st BL BR (-(7 / 4)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))

/-- **The states up to the last step**: those of the run of `SevenLastManyEightSameLast.lean` up to both leaders home, and `leaderSmallPlace`; and in each the order is kept. -/
def LeaderSmallNow (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop :=
  (SameLastNow (-(7 / 2)) q ∨ q = (leaderSmallPlace, sameLastTarget (-(7 / 2)))) ∧ LeaderSmallOrder q

variable {δ : ℝ} {x y x' : Fin 8 → ℝ × ℝ} {z g : ℝ × ℝ} {h₀ : Cells (sameLastFirst c₁) (Equiv.refl _)}

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `LeaderSmallNow`. -/
def LeaderSmallComes (h₀ : Cells (sameLastFirst c₁) (Equiv.refl _)) (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst c₁) h₀) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, LeaderSmallNow (vis (r.state s))) ∧ Norm hueₕ (r.state N) x y

theorem LeaderSmallComes.move {p g : ℝ × ℝ} (a : LeaderSmallComes h₀ δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z)
    (hx' : Function.update x i z = x') (hc : Cells x' (Equiv.refl _)) (h1 : LeaderSmallNow (x', y)) : LeaderSmallComes h₀ δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : LeaderSmallNow (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := LeaderSmallNow) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem LeaderSmallComes.look {y' : Fin 8 → ℝ × ℝ} {p : ℝ × ℝ} (a : LeaderSmallComes h₀ δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Destₕ x i g) (hcd : FCol 8 (i : ℕ) g.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : LeaderSmallNow (x, y')) : LeaderSmallComes h₀ δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : LeaderSmallNow (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := LeaderSmallNow) odd8 hues_threeₕ g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem LeaderSmallComes.zero (h₀ : Cells (sameLastFirst c₁) (Equiv.refl _)) (δ : ℝ) : LeaderSmallComes h₀ δ (sameLastFirst c₁) (sameLastFirst c₁) := by
  have K := sameLast_three
  obtain ⟨t0, -, -⟩ := K.depth
  obtain ⟨r, g, m⟩ := init five8 each_twiceₕ δ (sameLastFirst c₁) h₀
  exact ⟨r, 0, g, fun s hs => by
    rw [Nat.le_zero.1 hs, m.vis five8]
    exact ⟨.inl (sameLast_one (inL_pt K.pos K.near.2) (.inl rfl)), leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _))) (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))⟩, m⟩

/-- The right half: the call of follower `6`. -/
theorem leaderSmall_half_1 (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
    (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) := by
  have K := sameLast_three
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a0 := LeaderSmallComes.zero h₀ δ
  have a1 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0)
      (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a0.look 7 st_ends.2 st_ends.2 (sameLast_g1 K) (cell_r (endR in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) ⟨.inl (sameLast_one (inL_pt (by linarith) (by linarith)) (.inl rfl)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _))))⟩
  have a2 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a1.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) ⟨.inl (sameLast_one (inL_pt (by linarith) (by linarith)) (.inr rfl)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _))))⟩
  have a3 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a2.look 6 st_foll.2.2.2 st_foll.2.2.2 (sameLast_g3 K) (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inl ⟨rfl, by linarith⟩)))⟩
  have a4 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inl ⟨rfl, by linarith⟩)))⟩
  have a5 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 (sameLast_g5 K) (cell_l (endL K.cell)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL K.cell, endR in_c.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inl ⟨rfl, by linarith⟩)))⟩
  have a6 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inr ⟨by linarith, by linarith⟩)))⟩
  exact a6

/-- The right half: the call of follower `5`, and the way to the ray of follower `4`. -/
theorem leaderSmall_half_2 (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) := by
  have K := sameLast_three
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a6 := leaderSmall_half_1 (h₀ := h₀) hδ hδ'
  have a7 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a6.look 7 st_ends.2 st_ends.2 (sameLast_g7 K) (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith)))⟩
  have a8 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a7.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a9 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a8.look 5 st_foll.2.2.1 st_foll.2.2.1 (sameLast_g9 K) (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a10 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a11 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a10.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a12 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a11.look 7 st_ends.2 st_ends.2 (sameLast_g12 K) (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  exact a12

/-- **The right half**: the steps of `sameLast_half`, with the order. -/
theorem leaderSmall_half (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ (st (sameLast_park c₁) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  have K := sameLast_three
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a12 := leaderSmall_half_2 (h₀ := h₀) hδ hδ'
  have a13 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a12.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a14 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 4 st_foll.2.1 st_foll.2.1 (sameLast_g14 K) (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a15 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a14.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a16 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a15.look 7 st_ends.2 st_ends.2 (sameLast_g16 K) (cell_r (ends_B.2)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, ends_B.2⟩) ⟨.inl (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low rfl leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a17 : LeaderSmallComes h₀ δ (st (sameLast_park c₁) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a16.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  exact a17

/-- The left half: the call of follower `1`. -/
theorem leaderSmall_home_1 (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  have K := sameLast_three
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a0 := leaderSmall_half (h₀ := h₀) hδ hδ'
  have a1 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun h => absurd h (lt_irrefl _)))
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a2 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 (sameLast_g19 K) (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inl ⟨rfl, by linarith⟩))
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a3 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inl ⟨rfl, by linarith⟩))
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a4 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_far ⟨by linarith, by linarith⟩ (by linarith) (fun _ => .inr ⟨by linarith, by linarith⟩))
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  exact a4

/-- The left half: the call of follower `2`. -/
theorem leaderSmall_home_2 (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  have K := sameLast_three
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a4 := leaderSmall_home_1 (h₀ := h₀) hδ hδ'
  have a5 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 (sameLast_g22 K) (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_out ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by linarith))
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a6 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.1, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a7 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 g24 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a8 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a9 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  exact a9

/-- **The left half**: the steps of `sameLast_home`, with the order. -/
theorem leaderSmall_home (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ sameLastPlace (sameLastTarget (-(7 / 2))) := by
  have K := sameLast_three
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a9 := leaderSmall_home_2 (h₀ := h₀) hδ hδ'
  have a10 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 g27 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a11 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a12 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 g29 (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a13 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a12.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl rfl ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  have a14 : LeaderSmallComes h₀ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 0 st_ends.1 st_ends.1 g31 (cell_l (ends_B.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) ⟨.inl (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith)),
      (leaderSmall_mk (leaderSmall_low rfl leaderSmall_base.1 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩
  exact a14.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) ⟨.inl (.inr rfl), (leaderSmall_mk (leaderSmall_low leaderSmall_base.1 leaderSmall_base.1 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩

/-- **Follower `1` goes on to `-7/4`.** -/
theorem leaderSmall_sunk (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : LeaderSmallComes h₀ δ leaderSmallPlace (sameLastTarget (-(7 / 2))) :=
  (leaderSmall_home hδ hδ').move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by norm_num) (by norm_num) (by norm_num)) (upd (0, 0) _).2.1.1 (cells_st ends_B) ⟨.inr rfl,
      (leaderSmall_mk (leaderSmall_low leaderSmall_base.1 leaderSmall_base.1 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
        (leaderSmall_low leaderSmall_base.2 leaderSmall_base.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith⟩))⟩

end chain

/-! ## 4. The look of the left leader -/

section look

variable {x : Fin 8 → ℝ × ℝ}

theorem leaderSmall_cells : Cells leaderSmallPlace (Equiv.refl _) := cells_st ends_B

/-- Both leaders are on their base points, with their targets. -/
theorem leaderSmall_home0 {β : ℝ} {p : Fin 8} (hp : Leads leaderSmallPlace β p) : leaderSmallPlace p = (β, 0) ∧ sameLastTarget (-(7 / 2)) p = (β, 0) := by
  rcases lead_or leaderSmall_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem leaderSmall_near : ∀ b j, Leads leaderSmallPlace b j → Near (leaderSmallPlace j).1 b := fun b j hl => by
  rcases lead_or leaderSmall_cells hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact near_BR
  · show |(-(7 / 2) : ℝ) - -(7 / 2)| < 1 / 3; norm_num

theorem leaderSmall_team : Team leaderSmallPlace hueₕ (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, hues_threeₕ, each_twiceₕ⟩
  rcases leaderSmall_cells j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, leaderSmall_near _ j ⟨hb, hw⟩⟩
  · exact .inr h

theorem leaderSmall_foll {j : Fin 8} (h : Foll 8 (leaderSmallPlace j).1) : j ≠ 0 ∧ j ≠ 7 :=
  fol8.1 fun hb => leaderSmall_team.not_foll ((Settle.lead_iff five8 leaderSmall_cells).2 ⟨hb, rfl⟩) h

theorem leaderSmall_inner {j : Fin 8} : Inner 8 (leaderSmallPlace j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 leaderSmall_cells).symm.trans fol8

/-- **The followers at the last step**, under the height `0`: follower `1` is `1/4` below its row, the others are on their rows. -/
theorem leaderSmall_gaps {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (j = 1 ∧ gap hueₕ leaderSmallPlace 0 j = -(1 / 4)) ∨ (j ≠ 1 ∧ gap hueₕ leaderSmallPlace 0 j = 0) := by
  by_cases h : j = 1
  · subst h
    refine .inl ⟨rfl, ?_⟩
    unfold gap; rw [(rowsₕ sideL).1]
    show (-(7 / 4) : ℝ) - _ = _; norm_num
  · refine .inr ⟨h, ?_⟩
    have e : (leaderSmallPlace j).2 = (sameLastPlace j).2 := by fin_cases j <;> first | rfl | exact absurd rfl h
    unfold gap rowOf; rw [e, sameLast_rows j hj, sub_self]

/-- The colours, with the wrong colour `0` for the left leader. -/
def leaderSmallGuess : Fin 8 → Fin 3 := ![0, 0, 1, 2, 2, 1, 0, 2]

theorem leaderSmall_guess : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → leaderSmallGuess j = hueₕ j := by decide

/-- **The height `0` is read at the last step** in a final phase by the left leader, if it takes the colour `0` for its own: follower `1` then seems to call it. -/
theorem leaderSmall_final : InFinal 8 (palette hueₕ) (seenBy hueₕ leaderSmallPlace 0 0) 0 := by
  have hg : ∀ j : Fin 8, (if j = 0 then (0 : Fin 3) else hueₕ j) = leaderSmallGuess j := by decide
  have hB : ∀ q ∈ seenBy hueₕ leaderSmallPlace 0 0, ∃ j, q = (leaderSmallPlace j, leaderSmallGuess j) := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨j, Prod.ext rfl ?_⟩
    rw [← hg j]
  have hA : ∀ j, (leaderSmallPlace j, leaderSmallGuess j) ∈ seenBy hueₕ leaderSmallPlace 0 0 := fun j => by
    refine Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext rfl ?_⟩
    rw [← hg j]
  have ho : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → off (palette hueₕ) 0 (leaderSmallPlace j, leaderSmallGuess j) = gap hueₕ leaderSmallPlace 0 j := fun {j} hj => by rw [leaderSmall_guess hj]; rfl
  have n1 : (1 : Fin 8) ≠ 0 ∧ (1 : Fin 8) ≠ 7 := by decide
  have g1 : gap hueₕ leaderSmallPlace 0 1 = -(1 / 4) := by
    rcases leaderSmall_gaps n1 with h | h
    exacts [h.2, absurd rfl h.1]
  have own1 : Own (-(7 / 2)) (leaderSmallPlace 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  have call : Calls 8 (palette hueₕ) (seenBy hueₕ leaderSmallPlace 0 0) 0 (leaderSmallPlace 1, leaderSmallGuess 1) (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf _ => ?_, .inl ⟨by rw [ho n1, g1]; norm_num, own1⟩⟩
    obtain ⟨j, rfl⟩ := hB q hq
    have hj := leaderSmall_foll hf
    show |(-(5 / 2) : ℝ) - -(7 / 2)| ≤ |(leaderSmallPlace j).1 - -(7 / 2)|
    fin_cases j
    · exact absurd rfl hj.1
    · exact le_rfl
    · show _ ≤ |(-(3 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(-(1 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(1 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(3 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · show _ ≤ |(5 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
    · exact absurd rfl hj.2
  have lead : ∀ {b j}, Base 8 b → Wide (leaderSmallPlace j).1 b → (b = 7 / 2 ∧ j = 7) ∨ (b = -(7 / 2) ∧ j = 0) := fun hb hw => lead_or leaderSmall_cells ⟨hb, hw⟩
  refine ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩
  · obtain ⟨j, rfl⟩ := hB q hq
    rw [ho (leaderSmall_foll hf)]
    rcases leaderSmall_gaps (leaderSmall_foll hf) with ⟨rfl, h⟩ | h
    · refine ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨fun q' hq' hf' hne => ?_, ⟨_, _, hA 0, (sideL.leads leaderSmall_cells).2, by decide, call⟩, fun b hb l hl hw => ?_⟩⟩
      · obtain ⟨k, rfl⟩ := hB q' hq'
        rw [ho (leaderSmall_foll hf')] at hne
        rcases leaderSmall_gaps (leaderSmall_foll hf') with ⟨rfl, -⟩ | h'
        · rfl
        · exact absurd h'.2 hne
      · obtain ⟨k, rfl⟩ := hB l hl
        rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h' => by rw [ho n1, h] at h'; norm_num at h', fun h' => absurd h' (by show ¬ leaderSmallGuess 7 < leaderSmallGuess 1; decide), fun _ => .inr rfl⟩
        · exact ⟨fun h' => by rw [ho n1, h] at h'; norm_num at h', fun h' => absurd h' (by show ¬ leaderSmallGuess 0 < leaderSmallGuess 1; decide),
            fun h' => absurd h' (by show ¬ leaderSmallGuess 1 < leaderSmallGuess 0; decide)⟩
    · rw [h.2, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
  · obtain ⟨k, rfl⟩ := hB l hl
    rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .inr (.inl rfl)

theorem leaderSmall_in {b : ℝ} {j : Fin 8} (hl : Leads leaderSmallPlace b j) : ¬ Outside b (leaderSmallPlace j).1 := by
  rw [(leaderSmall_home0 hl).1]
  unfold Outside
  rw [ite_eq_right (ne_zero five8 odd8 hl.1), sub_self, mul_zero]
  exact lt_irrefl _

/-- The left leader has a sound view at the last step. -/
theorem leaderSmall_snd : Snd hueₕ leaderSmallPlace 0 := by
  refine ⟨0, memₕ 0, fun b hb q hq hw => ?_, 0, .inr leaderSmall_final⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  exact ⟨leaderSmall_near b j ⟨hb, hw⟩, leaderSmall_in ⟨hb, hw⟩⟩

/-- The destination, for every least move `ρ`. -/
theorem leaderSmall_dest (hc : Cells x (Equiv.refl _)) (i : Fin 8) (ρ : ℝ) : ∃ d : ℝ × ℝ, Destₕ x i d ∧ SevenMixed.Turn hueₕ x i ρ d := by
  obtain ⟨d, h1, Q, -, -, -, -, hQ, -⟩ := dest_turnₕ hc i
  have hQ' := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hQ'
  exact ⟨d, h1, Q, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, by rw [← h1 Q s₀ hQ h₀, part_one], .inl rfl⟩

/-- **The look of the last step**: the left leader, of colour `2`, goes down to `-3/2`, the row of colour `0`. -/
theorem leaderSmall_look : Destₕ leaderSmallPlace 0 (-(7 / 2), -(3 / 2)) := by
  have hc := leaderSmall_cells
  have hl := sideL.leads hc
  obtain ⟨d, h1, hT⟩ := leaderSmall_dest hc 0 2
  have e0 : leaderSmallPlace 0 = (-(7 / 2), 0) := rfl
  have hW : ¬ ∃ H, WaitX leaderSmallPlace H := fun ⟨H, h⟩ => by have := (h.1 _ _ hl).1; rw [e0, offs_base (ne_zero five8 odd8 baseL)] at this; norm_num at this
  have hH : ¬ ∃ H, HomeX leaderSmallPlace H := fun ⟨H, h⟩ => by obtain ⟨b, j, hj, hne⟩ := h.2.2; exact hne (congrArg Prod.fst (leaderSmall_home0 hj).1)
  have full1 : SevenSeenOver.Full hueₕ leaderSmallPlace (-(7 / 2)) 0 1 := .inl ⟨by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num, by
    rcases leaderSmall_gaps (j := 1) (by decide) with h | h
    exacts [h.2, absurd rfl h.1]⟩
  have f1 : Foll 8 (leaderSmallPlace 1).1 := foll_of five8 hc (fol8.2 (by decide))
  have f2 : Foll 8 (leaderSmallPlace 2).1 := foll_of five8 hc (fol8.2 (by decide))
  have f3 : Foll 8 (leaderSmallPlace 3).1 := foll_of five8 hc (fol8.2 (by decide))
  have g2 : gap hueₕ leaderSmallPlace 0 2 = 0 := by
    rcases leaderSmall_gaps (j := 2) (by decide) with h | h
    exacts [absurd h.1 (by decide), h.2]
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go leaderSmall_team odd8 hl hT hH hW (fun b j hj => leaderSmall_in hj) (memₕ 0) leaderSmall_final ⟨2, f2, g2⟩
  have e : zt = (-(7 / 2), -(3 / 2)) := by
    rcases hzt with ⟨h | ⟨b', l', hl', hb', h⟩, -⟩ | ⟨-, h1, ⟨f, hf, hF, h⟩ | ⟨h, -⟩⟩
    · exact absurd rfl h
    · rcases lead_or hc hl' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd (by decide : hueₕ 3 = hueₕ 7) (h 3 f3)
      · exact absurd rfl hb'
    · have : f = 1 := by
        rcases leaderSmall_gaps (leaderSmall_foll hf) with h' | h'
        · exact h'.1
        · rcases hF with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h'.2] at h2 <;> norm_num at h2
      subst this
      refine Prod.ext h1 ?_
      rw [h, (rowsₕ sideL).1]; norm_num
    · exact absurd ⟨1, f1, full1⟩ h
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    rw [ez, e, e0] at h'
    unfold Service.sqDist partWay at h'
    simp only at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    nlinarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

end look

/-! ## 5. No state is over, and there is no last step before -/

theorem leaderSmall_quiet {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : LeaderSmallNow q) : Cells q.1 (Equiv.refl _) ∧ ((q.1 0).1 = -(7 / 2) → q.2 = sameLastTarget (-(7 / 2))) ∧
    ((q.1 0).1 = -(7 / 2) → q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.2 7 = q.1 7) := by
  rcases h.1 with h | rfl
  · exact ⟨(sameLast_side h).1, fun h0 => congrArg Prod.snd ((sameLast_quiet h).1 h0), (sameLast_quiet h).2⟩
  · exact ⟨leaderSmall_cells, fun _ => rfl, fun _ => (leaderSmall_home0 (sideL.leads leaderSmall_cells)).2.trans (leaderSmall_home0 (sideL.leads leaderSmall_cells)).1.symm,
      fun _ => (leaderSmall_home0 (sideR.leads leaderSmall_cells)).2.trans (leaderSmall_home0 (sideR.leads leaderSmall_cells)).1.symm⟩

section state

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ}

/-- **No state up to the last step is over.** -/
theorem leaderSmall_open (h : LeaderSmallNow (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  rcases h.1 with h | h
  · exact sameLast_open h
  have ex : plc r 1 0 t = leaderSmallPlace := congrArg Prod.fst h
  have ey : tgt r 1 0 t = sameLastTarget (-(7 / 2)) := congrArg Prod.snd h
  rintro (hC | hS | hH)
  · exact low_cleanₕ ends_B (by unfold BR; norm_num) (by norm_num) (by norm_num) ex ey hC
  · have h1 : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 (by show Leads (plc r 1 0 t) _ _; rw [ex]; exact sideL.leads leaderSmall_cells)).1.1
    rw [ex, show leaderSmallPlace 0 = (-(7 / 2), 0) from rfl, offs_base (ne_zero five8 odd8 baseL)] at h1
    norm_num at h1
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    obtain ⟨b, l, hl, hne⟩ := hA.2.2
    rw [ex] at hl hne
    exact hne (congrArg Prod.fst (leaderSmall_home0 hl).1)

/-- **There is no last step before.** -/
theorem leaderSmall_no_last (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : LeaderSmallNow (plc r 1 0 t, tgt r 1 0 t))
    (h' : LeaderSmallNow (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  obtain ⟨hc, k, -⟩ := leaderSmall_quiet h
  obtain ⟨-, k', k2⟩ := leaderSmall_quiet h'
  simp only at hc k k' k2
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    exact hne (by rw [k' (by rw [a1]; exact h0), ← k h0]; exact a2)
  · rw [(hr p hl).1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (k2.2 hb)
    · exact hne (k2.1 hb)

/-- The followers whose targets are off their rows under `0`. -/
theorem leaderSmall_off (ex : plc r 1 0 t = leaderSmallPlace) (ey : tgt r 1 0 t = sameLastTarget (-(7 / 2))) (j : Fin 8) : j ∈ offRows r 1 0 0 t ↔ j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by
  have h : j ∈ offRows r 1 0 0 t ↔ Inner 8 (plc r 1 0 t j).1 ∧ 1 / 4 < |(tgt r 1 0 t j).2 - rowOf hueₕ 0 j| := mem_off
  rw [h, ex, ey, leaderSmall_inner]
  by_cases hj : j ≠ 0 ∧ j ≠ 7
  swap
  · refine iff_of_false (fun h => hj h.1) fun h => hj ?_
    rcases h with rfl | rfl | rfl | rfl <;> decide
  rw [show rowOf hueₕ 0 j = (sameLastPlace j).2 from (sameLast_rows j hj).symm]
  rcases leaderSmall_six hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true ⟨hj, by show (1 / 4 : ℝ) < |-(7 / 2) - -(3 / 2)|; rw [lt_abs]; right; norm_num⟩ (by decide)
  · exact iff_of_true ⟨hj, by show (1 / 4 : ℝ) < |-(7 / 2) - -(5 / 2)|; rw [lt_abs]; right; norm_num⟩ (by decide)
  · exact iff_of_false (fun h => by have h : (1 / 4 : ℝ) < |-(7 / 2) - -(7 / 2)| := h.2; norm_num at h) (by decide)
  · exact iff_of_false (fun h => by have h : (1 / 4 : ℝ) < |-(7 / 2) - -(7 / 2)| := h.2; norm_num at h) (by decide)
  · exact iff_of_true ⟨hj, by show (1 / 4 : ℝ) < |-(7 / 2) - -(5 / 2)|; rw [lt_abs]; right; norm_num⟩ (by decide)
  · exact iff_of_true ⟨hj, by show (1 / 4 : ℝ) < |-(7 / 2) - -(3 / 2)|; rw [lt_abs]; right; norm_num⟩ (by decide)

theorem leaderSmall_rest (ex : plc r 1 0 t = leaderSmallPlace) (ey : tgt r 1 0 t = sameLastTarget (-(7 / 2))) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : j ∉ offRows r 1 0 0 t) : j = 3 ∨ j = 4 := by
  rw [leaderSmall_off ex ey] at h
  revert hj h; revert j; decide

/-- The followers `3` and `4`, which are left beside `offRows`, are `First`. -/
theorem leaderSmall_firsts (ex : plc r 1 0 t = leaderSmallPlace) (ey : tgt r 1 0 t = sameLastTarget (-(7 / 2))) {k : Fin 8} (hk : k = 3 ∨ k = 4) :
    SevenLastPending.First (offRows r 1 0 0 t) hueₕ (plc r 1 0 t) k := by
  rw [ex]
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := sameLast_dist
  have e3 : (leaderSmallPlace 3).1 = (sameLastPlace 3).1 := rfl
  have e4 : (leaderSmallPlace 4).1 = (sameLastPlace 4).1 := rfl
  rcases hk with rfl | rfl
  · refine ⟨-(7 / 2), 0, sideL.leads leaderSmall_cells, (by decide : hueₕ 0 = hueₕ 3), fun j hj hf _ => ?_⟩
    rcases leaderSmall_rest ex ey (leaderSmall_foll hf) hj with rfl | rfl
    · exact le_rfl
    · rw [e3, e4, d1, d2]; norm_num
  · refine ⟨7 / 2, 7, sideR.leads leaderSmall_cells, (by decide : hueₕ 7 = hueₕ 4), fun j hj hf _ => ?_⟩
    rcases leaderSmall_rest ex ey (leaderSmall_foll hf) hj with rfl | rfl
    · rw [e3, e4, d3, d4]; norm_num
    · exact le_rfl

end state

/-! ## 6. The run that reaches the open case -/

/-- **The first last step `t` of a run from rest**, in the state `leaderSmallPlace`; the left leader looks at `t` and gets the target `-3/2`. -/
structure LeaderSmallRun {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} (r : Run five8 each_twiceₕ δ x₀ h₀) (t : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (SevenNotRich.team five8 hueₕ each_twiceₕ x₀ h₀).1 r
  duo : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7
  frame : IsFrame 8 1 0 (Finset.univ.image (points x₀))
  idle : plc r 1 0 0 = x₀ ∧ tgt r 1 0 0 = x₀
  rest : RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0
  led : HomeLed r 1 0 (-(7 / 2)) (7 / 2) 0 7
  hues : (palette hueₕ).card = 3
  notOver : ∀ s ≤ t, ¬ Over r 1 0 s
  first : (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t
  states : ∀ s ≤ t, LeaderSmallNow (plc r 1 0 s, tgt r 1 0 s)
  at_t : plc r 1 0 t = leaderSmallPlace ∧ tgt r 1 0 t = sameLastTarget (-(7 / 2))
  looks : r.Looks t 0
  next : tgt r 1 0 (t + 1) 0 = (-(7 / 2), -(3 / 2))

section state

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t T : ℕ}

/-- **The last step is a `Stop`** with the root `0`. -/
theorem LeaderSmallRun.stop (Z : LeaderSmallRun r t) : Stop r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 0 t := by
  have O : Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 t := ⟨Z.duo, Z.frame, Z.notOver⟩
  exact stop_of_first O le_rfl (Nat.zero_le t) le_rfl (Z.idle.2.trans Z.idle.1.symm) (leaderSmall_order (Z.states 0 (Nat.zero_le t)).2).2 Z.first.2 (fun v _ h => Z.first.1 v h)
    (leaderSmall_order (Z.states t le_rfl).2).2.loose fun _ v _ h => leaderSmall_order (Z.states v h).2

theorem LeaderSmallRun.home (Z : LeaderSmallRun r t) : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
  rw [Z.at_t.1] at hp ⊢
  rw [Z.at_t.2, (leaderSmall_home0 hp).1, (leaderSmall_home0 hp).2]
  exact ⟨rfl, rfl⟩

theorem LeaderSmallRun.quiet (Z : LeaderSmallRun r t) (g : Fin 8) : ¬ SevenLooseCut.Called r 1 0 t g := by
  rintro ⟨hi, hl, -⟩
  rw [Z.at_t.1] at hi
  have e := hl.1.symm.trans Z.looks.1
  injection e with e
  exact (leaderSmall_inner.1 hi).1 e

theorem LeaderSmallRun.leadStep (Z : LeaderSmallRun r t) : LeadStep r 1 0 t := by
  have h0 := leaderSmall_home0 (sideL.leads leaderSmall_cells)
  refine ⟨-(7 / 2), (0 : Fin 8), (0 : Fin 3), 0, by rw [Z.at_t.1]; exact sideL.leads leaderSmall_cells, by rw [Z.at_t.1]; rfl, Z.looks, by rw [Z.at_t.1, Z.at_t.2]; exact h0.2.trans h0.1.symm, memₕ 0,
    by rw [Z.at_t.1]; exact leaderSmall_final, ?_, by rw [Z.next]⟩
  rw [Z.next, Z.at_t.1, h0.1]
  intro h
  have h : (-(3 / 2) : ℝ) = 0 := congrArg Prod.snd h
  norm_num at h

theorem LeaderSmallRun.two (Z : LeaderSmallRun r t) : TwoPending r 1 0 t := by
  refine ⟨(1 : Fin 8), (2 : Fin 8), (by decide : (1 : Fin 8) ≠ 2), by rw [Z.at_t.1]; exact leaderSmall_inner.2 (by decide), by rw [Z.at_t.1]; exact leaderSmall_inner.2 (by decide), ?_, ?_⟩ <;> rw [Z.at_t.1, Z.at_t.2] <;> intro h
  · have h : (-(7 / 2) : ℝ) = -(7 / 4) := congrArg Prod.snd h
    norm_num at h
  · have h : (-(7 / 2) : ℝ) = -(5 / 2) := congrArg Prod.snd h
    norm_num at h

/-- Two followers have different colours. -/
theorem LeaderSmallRun.not_mono (Z : LeaderSmallRun r t) : ¬ Mono r 1 0 0 7 := by
  have inn : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → Inner 8 (plc r 1 0 0 j).1 := fun {j} hj => by rw [Z.idle.1]; exact (fol_iff five8 h₀).1 (fol8.2 hj)
  rintro ⟨a, ha, -, -⟩
  have h2 : hueₕ 2 = a := ha (2 : Fin 8) (inn (by decide))
  have h3 : hueₕ 3 = a := ha (3 : Fin 8) (inn (by decide))
  exact absurd (h2.trans h3.symm) (by decide)

/-- The target of follower `2` is `1` below its row, so it is forbidden. -/
theorem leaderSmall_forbidden : ¬ Fit hueₕ leaderSmallPlace 2 ((sameLastTarget (-(7 / 2)) 2).2 - rowOf hueₕ 0 2) := by
  have e : (sameLastTarget (-(7 / 2)) 2).2 - rowOf hueₕ 0 2 = -1 := by
    rw [(rowsₕ sideL).2.1]; show (-(7 / 2) : ℝ) - (0 - 5 / 2) = -1; norm_num
  rw [e]
  intro hF
  have h2 : |(-1 : ℝ)| ≤ 1 / 4 := hF.1
  norm_num at h2

/-- In each half a follower is outside `offRows`. -/
theorem leaderSmall_kin (ex : plc r 1 0 t = leaderSmallPlace) (ey : tgt r 1 0 t = sameLastTarget (-(7 / 2))) :
    (∃ k ∈ halfOf (plc r 1 0 t) (-(7 / 2)), k ∉ offRows r 1 0 0 t) ∧ ∃ k ∈ halfOf (plc r 1 0 t) (7 / 2), k ∉ offRows r 1 0 0 t := by
  have n3 : ¬ ((3 : Fin 8) = 1 ∨ (3 : Fin 8) = 2 ∨ (3 : Fin 8) = 5 ∨ (3 : Fin 8) = 6) := by decide
  have n4 : ¬ ((4 : Fin 8) = 1 ∨ (4 : Fin 8) = 2 ∨ (4 : Fin 8) = 5 ∨ (4 : Fin 8) = 6) := by decide
  have h3 : (3 : Fin 8) ∈ halfOf leaderSmallPlace (-(7 / 2)) := mem_half.2 ⟨foll_of five8 leaderSmall_cells (fol8.2 (by decide)), by show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num⟩
  have h4 : (4 : Fin 8) ∈ halfOf leaderSmallPlace (7 / 2) := mem_half.2 ⟨foll_of five8 leaderSmall_cells (fol8.2 (by decide)), by show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num⟩
  rw [← ex] at h3 h4
  exact ⟨⟨(3 : Fin 8), h3, fun h => n3 ((leaderSmall_off ex ey 3).1 h)⟩, (4 : Fin 8), h4, fun h => n4 ((leaderSmall_off ex ey 4).1 h)⟩

/-- **`LeaderLeftClose` holds at this step**, by its first alternative, with the level `0`. -/
theorem LeaderSmallRun.close (Z : LeaderSmallRun r t) : LeaderLeftClose r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨kL, kR⟩ := leaderSmall_kin Z.at_t.1 Z.at_t.2
  have first := fun k : Fin 8 => fun (hk : k ∉ offRows r 1 0 0 t) (hi : Inner 8 (plc r 1 0 t k).1) =>
    leaderSmall_firsts Z.at_t.1 Z.at_t.2 (leaderSmall_rest Z.at_t.1 Z.at_t.2 (leaderSmall_inner.1 (by rw [Z.at_t.1] at hi; exact hi)) hk)
  have reads : InFinal 8 (palette hueₕ) (seenBy hueₕ (plc r 1 0 t) 0 0) 0 := by rw [Z.at_t.1]; exact leaderSmall_final
  have bad : ¬ Fit hueₕ (plc r 1 0 t) 2 ((tgt r 1 0 t 2).2 - rowOf hueₕ 0 2) := by rw [Z.at_t.1, Z.at_t.2]; exact leaderSmall_forbidden
  have i2 : Inner 8 (plc r 1 0 t 2).1 := by rw [Z.at_t.1]; exact leaderSmall_inner.2 (by decide : (2 : Fin 8) ≠ 0 ∧ (2 : Fin 8) ≠ 7)
  have l0 : Leads (plc r 1 0 t) (-(7 / 2)) 0 := by rw [Z.at_t.1]; exact sideL.leads leaderSmall_cells
  exact ⟨Z.not_mono, 0, ⟨-(7 / 2), (0 : Fin 8), (0 : Fin 3), l0, memₕ 0, reads⟩, ⟨(2 : Fin 8), i2, bad⟩, kL, kR, .inl ⟨leaderLeft_present Z.led, fun k hk hi _ _ => first k hk hi⟩⟩

/-- **The run is in the open case**: in `LeaderSmallLeft`, so in `LeaderLeftSmall`, from the start to every `T ≥ t`, by the second alternative. -/
theorem LeaderSmallRun.left (Z : LeaderSmallRun r t) (hT : t ≤ T) : LeaderSmallLeft r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 T :=
  ⟨0, t, hT, Z.stop, .inr ⟨Z.two, Z.quiet, Z.home, Z.leadStep, Z.close⟩⟩

end state

/-- **An admitted run that reaches `LeadStep` with `LeaderLeftClose`, at a `Stop`**, eight robots, three colours, the class `HomeLed`, every least move `0 < δ ≤ 1/50`: so the second alternative of `LeaderLeftSmall` is not impossible in an open run. -/
theorem leaderSmall_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst c₁) sameLast_three.cells) (t : ℕ), LeaderSmallRun r t ∧
    Stop r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 0 t ∧ LeadStep r 1 0 t ∧ LeaderLeftClose r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ (∀ T, t ≤ T → LeaderSmallLeft r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 T) ∧
    ∀ T, t ≤ T → LeaderLeftSmall r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 T := by
  obtain ⟨r₁, N₁, g₁, ok, m₁⟩ := leaderSmall_sunk (h₀ := sameLast_three.cells) hδ hδ'
  have still := (leaderSmall_home0 (sideL.leads leaderSmall_cells)).2.trans (leaderSmall_home0 (sideL.leads leaderSmall_cells)).1.symm
  obtain ⟨r₀, N, g, E, -, t, t1, htN, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 0) (d := (-(7 / 2), -(3 / 2))) (β := 1) odd8 hues_threeₕ g₁ m₁ still leaderSmall_look
    (cell_l ⟨by norm_num, by norm_num⟩) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1.1 (cells_st ⟨⟨by norm_num, by norm_num⟩, ends_B.2⟩) trivial trivial
  have hO : ∀ s ≤ t, LeaderSmallNow (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [E.old s h]; exact ok s h
    · rw [hall s h hs, ← m₁.vis five8]; exact ok N₁ le_rfl
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 hues_threeₕ hδ hr
  have hF := (framed_points five8 sameLast_three.cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 0 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, LeaderSmallNow (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = leaderSmallPlace := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = sameLastTarget (-(7 / 2)) := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 0 = (-(7 / 2), -(3 / 2)) := (congrArg (fun q => q.2 0) (V (t + 1) htN)).trans (congrArg (fun q => q.2 0) vt')
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads leaderSmall_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or leaderSmall_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => leaderSmall_open (nw s h)
  have e0 : plc r 1 0 0 = sameLastFirst c₁ := e0
  have O : Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = sameLastFirst c₁ := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => leaderSmall_no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W := (leaderSmall_order (nw 0 (Nat.zero_le t)).2).1
  have R := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) ⟨W.1.1, W.2.1⟩
  have hL : LastStep r 1 0 t := .inr ⟨-(7 / 2), 0, by rw [xt]; exact sideL.leads leaderSmall_cells, by rw [xt]; rfl, L, by rw [xt]; exact leaderSmall_snd, by
    rw [zt, xt, show leaderSmallPlace 0 = (-(7 / 2), 0) from rfl]
    intro h
    have h : (-(3 / 2) : ℝ) = 0 := congrArg Prod.snd h
    norm_num at h, by rw [zt]⟩
  have inn : ∀ {f : Fin 8}, f ≠ 0 ∧ f ≠ 7 → SevenLastManyEightCast.IsFol r 1 0 f := fun {f} hf => by
    show Inner 8 (plc r 1 0 0 f).1
    rw [e0]; exact (fol_iff five8 sameLast_three.cells).1 (fol8.2 hf)
  have led : HomeLed r 1 0 (-(7 / 2)) (7 / 2) 0 7 := by
    refine ⟨⟨(3 : Fin 8), inn (by decide), ?_, by show hueₕ 3 = hueₕ 0; decide⟩, (4 : Fin 8), inn (by decide), ?_, by show hueₕ 4 = hueₕ 7; decide⟩
    · rw [e0]; show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num
    · rw [e0]; show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num
  have Z : LeaderSmallRun r t := ⟨hr, D, hF, ⟨e0, f0⟩, R, led, cardₕ, no, ⟨nl, hL⟩, nw, ⟨xt, yt⟩, L, zt⟩
  exact ⟨r, t, Z, Z.stop, Z.leadStep, Z.close, fun T hT => Z.left hT, fun T hT => (Z.left hT).old⟩

end SevenLastManyEightLeaderSmall

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
