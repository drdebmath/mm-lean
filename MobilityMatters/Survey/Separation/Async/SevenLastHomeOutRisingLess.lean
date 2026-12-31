module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRisingBrim

@[expose] public section

/-!
# Eight robots, both leaders home, the target of `l'` outside: `RisingHueBrim` occurs with `OutLess`, before a homecoming and a false start

Hub task 8149, after 8134 (`SevenLastHomeOutRisingBrim.lean`) and 8119 (`SevenLastHomeOutRisingHue.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.
Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result.**  Item (1) of the task is answered by an admitted run: a `RisingHueBrim` between a first last step with `OutLess` and the homecoming of `RisingHueBack` is *possible*.  The same run has a false start (`SomeFalse`), so this branch cannot be removed as impossible either.
A second part makes the residual smaller: if both leaders have one colour that no follower has, the second kind of the event is impossible.  Case B stays open.

## Results (proofs)

**A. The run** (`risingLess_reached`).  Eight robots, two colours (`risingLessTone`: the right leader `l = 7` and follower `1` have the first colour, the left leader `l' = 0` and the followers `2, ..., 6` the second one), every least move `0 < δ ≤ 1/4`.  There are an admitted run from rest in a frame and times `t < σ < τ` such that

1. no state up to `τ` is over, `t` is the first last step, and at `t` the places and targets are the ones named in the statement: the left leader is at `(-7/2, 7/10)` with a target `1/4` outside, the right leader at `(7/2, 0)` with its old target `(7/2, -1)`, follower `1` is at `-1/4`, the others rest at `0`;
2. at `t` the height `5/2` is read, `OutLess` holds, and the look of follower `1` is a `RisingHueBrim`, of the second kind: `l'` is `7/10` above the row `0`, to which follower `1` is lifted from `-1/4`;
3. at `σ` the left leader is called home on the height `0`, and *all* followers stand there with their targets there (`AllAt`).  So in this run the old targets of the other followers at `t` are exactly on the height of the homecoming;
4. `τ` is a false start on the height `0` (`FalseStart`, hence `SomeFalse`): the left leader looks with a sound view while the right leader still has its old target straight below;
5. for every `T ≥ τ` the run is in the residual `RisingLessHome` below, and in `RisingHueHome` of task 8119.

**B. The smaller residual** (`risingLess_over_or_home`).  Even `n ≥ 8`, any colours, the hypotheses of `risingHue_over_or_home`.

6. **`risingLess_first`**: if both leaders have one colour that no follower has (`CutsOccurHue`), then every look with a `RisingHueBrim` also has one of the first kind (`RisingLessFirst`), for the colour of the leaders and some height, perhaps not the given ones: the target is *exactly* `3/4` under `l'`, `l'` is exactly one row above the row aimed at, both leaders are at the height read or on rows, and the follower takes the colour of the leaders.
   Reason: with a leader of its colour off its row and no leader of a smaller colour, the program gives a last signal and never the exact row (`risingLess_read`).
7. **`RisingLessHome`** is `RisingHueHome` with this condition on the state of the event.  It is contained in the old residual (`RisingLessHome.older`), and what is taken out does not occur in an open run (`risingLessLeaves_of`).
   The condition says nothing for other colours.  In the run of part A the leaders have different colours.

**The run of part A.**  (1) The right leader looks, sees no sound places and dives on its base column; its move will end at `-1`, after `τ`.  (2) The left leader looks; follower `1` is `19/20` under it, so it goes level outwards; its move will end `1/4` outside.  (3) At `t`, before both have moved, follower `1` looks.  It reads `5/2` and takes the second colour for its own.
The right leader has a smaller colour and is not on its row (`LowerOff`), so follower `1` goes exactly to its row `0`.  (4) Follower `1` and the left leader arrive.  (5) The left leader looks from outside, `7/10` above all followers, and goes straight down; its move ends at `1/16`, on the home line of the height `0`.
(6) At `σ` it looks there and goes to its base point `(-7/2, 0)`.  (7) At `τ` it looks again: a service with the height `0`.  The right leader has not looked since `t`, so there are not even three epochs (indeed not one) between `t` and `σ`.
No state is clean up to `τ`: the left leader is more than `2/3` above the right one, for the places or with the right leader at its target; in a service both are at most `1/3` from the height, and in the final phase follower `1` is about a row above follower `2` (`risingLess_blind`).

## Status

Hypotheses with a name.  *Run*: `k : RisingLessAt r t σ₀ τ`, all that is known of the run.  *Early*, *Mid*, *Open*: the state is one of those up to `t`, from `t` to the homecoming, up to `τ` (`RisingLessEarly`, `RisingLessMid`, `RisingLessOpen`).  *Spot*: `hL : RisingLessSpot L`, one of the four places of the left leader; *High*: `hL`, one of the first two.
*Look*: `h : Team`, `ho` (`n` even), `hi` (`i` is a follower), `hT : Turn` (one look of `i`), `home` (the leaders are on their base columns).  *Open run*: `O : Opn`, a run of an even team in a frame, not over up to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`risingLess_reached`** | `hδ : 0 < δ`, `hδ' : δ ≤ 1/4` | PROVED here: a run is given |
| `risingLess_run` | `hδ`, `hδ'` | PROVED here |
| **`RisingLessAt.residual`** | Run, `hT : τ ≤ T` | PROVED here |
| **`RisingLessAt.brim`**, `.outLess`, `.foreign`, `.reads`, `.last`, `.called`, `.first`, `.falseStart`, `.home`, `.isOpen`, `.rooted`, `.fo`, `.x`, `.y`, `.y'` | Run | PROVED here |
| **`risingLess_over_or_home`** | `D : Duo`, `n8 : 8 ≤ n`, `hF : IsFrame`, `hB : Low`, `hN`, `hJ` (sizes of `N`, `J`), `K : RestRooted`, `st : s ≤ t`, `first`, `St` (`t` is the first last step from `s`), `home`, `home'`, `off` (one target is off its base column), `hE` (enough epochs) | PROVED here, over time, from `risingHue_over_or_home` |
| **`risingLess_first`** | Open run, `h : RisingHueBrim`, `k : CutsOccurHue` | PROVED here, one look |
| `risingLessLeaves_of`, `risingLessBack_of` | Open run, `h` (the old residual) | PROVED here |
| `RisingLessLeaves.older`, `RisingLessBack.older`, `RisingLessHome.older` | `h` (the new residual) | PROVED here |
| `risingLess_read` | Look | PROVED here, one look |
| `risingLess_lift` | Look, `hl` (`l` is a leader), `same`, `none` (both leaders have its colour, no other follower has it), `low`, `high` (from more than `3/4` under it to `3/4` or less) | PROVED here, one look |
| **`risingLess_step`** | `hQ : Sight`, what follower `1` sees at `t` | PROVED here, one look |
| `risingLess_look`, `risingLess_dive`, `risingLess_leave`, `risingLess_down`, `risingLess_back` | none; the five looks of the run | PROVED here, one look |
| `risingLess_break` | `S : Side`, `hc : Cells`, `near`, `noH` (no homecoming), `on` (less than `2/5` outside), `blind` (no sound view), `hk`, `low` (`k` is a lowest follower) | PROVED here, one look |
| `risingLess_dest` | `hc : Cells` | PROVED here, one look |
| `risingLess_third` | `hl : Leads`, `hV : Shows`, `hX : InService` | PROVED here, one view |
| `risingLess_blind`, `risingLess_unsnd` | `hc : Cells`, `h` (the left leader more than `2/3` above the right one), `h1` (follower `1` not above `2`), `hj` (a leader looks); `risingLess_blind` also `hV : Shows` | PROVED here, one view |
| `risingLess_sees` | High, `h0 : h ≤ 0`, `hj`, `hV : Shows` | PROVED here, one view |
| `risingLess_snd`, `risingLess_home`, `risingLess_views` | none; the views at `τ`, `σ` and `t` | PROVED here, one state |
| `risingLess_no_home` | High | PROVED here, one state |
| `risingLess_height` | Spot, `hH : HomeX` | PROVED here, one state |
| `risingLess_open` | Open | PROVED here, one state |
| `risingLess_not_clean` | `ex`, `ey` (places and targets), `s`, `hs`, `hz` (a mixture of them), `hB` (it is not sound) | PROVED here, one state |
| `risingLess_none` | Early at `t` and at `t + 1` | PROVED here, one event |
| `RisingLessEarly.opn`, `RisingLessMid.opn` | Early; Mid | PROVED here |
| `RisingLessSpot.nums`, `.cells`, `risingLess_near` | Spot | PROVED here: numbers |
| `risingLess_same`, `_others`, `_row`, `_gap` | the robot is a follower | PROVED here: numbers |
| `risingLess_start_home`, `_isfoll` | the robot is a leader; a follower | PROVED here: numbers |
| `risingLess_start_cells`, `_team`, `_inner`, `_low_ends`, `_two`, `_twice`, `_pal`, `_card`, `_rk0`, `_rk1`, `_mem`, `_foll` | none, or the robot that the statement names | PROVED here: numbers |
| `RisingLessFirst`, `RisingLessLeaves`, `RisingLessBack`, `RisingLessHome`, `RisingLessDest`, `RisingLessSpot`, `RisingLessEarly`, `RisingLessMid`, `RisingLessOpen`, `RisingLessAt`, `risingLessTone`, `risingLessSeen`, `risingLessStart`, `risingLessState`, `risingLessLow`, `risingLessL₀` to `risingLessL₃` | | DEFINED |

No search by computer was made; the run was found by hand.

## Not covered

* **Whether the run of part A is over at some time after `τ`**, and so whether `RisingLessHome` can last for ever.  No theorem here says that the program fails.
* **Item (2)**: whether `Rising` or `Inside` follows a `RisingHueBrim`.  The branch `CutsOccurLeaves` stays in the residual; the run given here enters the residual through the false start, and no run with this other branch is given.
* **Item (3) in general**: that a run with `SomeFalse` is over in time.  Only one run with a false start is given.
* **The first kind of the event** with `OutLess` and a homecoming: no run and no proof.  The second kind when the leaders have different colours, or a follower has their colour, stays in the residual.
* Whether in *every* run of the residual the other followers hold old targets on the height of the homecoming at the event.
* The other parts of the residual: `OldFoll`, `Falsely` (with `Apart`, and the half of `l` not `Mixed`), and `InLess`.
* The run for other teams: `n ≥ 10`, three or more colours, other colourings or starts, and `δ > 1/4`.
* `n = 6`, odd teams, and starts without a frame.
* The correctness of the whole program and the headline row.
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

namespace SevenLastHomeOutRisingLess

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero offs_base Fol Shows fol_iff sig_point shows_lead)
open SevenRowsNear (foll_of shown)
open SevenPoor (In)
open SevenNotRich (points framed_points team)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLooseRun (Run Norm vis Ext init look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 base8 baseR baseL cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastManyRoot (Side sideL sideR offs_pt st upd st_ends st_foll cells_st lead_or BR ends_BR pt_L endL cell_1 part_zero frac way_f)
open SevenLastOutsideOld (RestRooted)
open SevenLastFalls (Views)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OnRow Foreign OutLeft)
open SevenLastHomeRest (Sturdy)
open SevenLastHomeOutLess (Fo FalseStart Hues)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutBack (Falsely)
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutFar (OutLess Snug)
open SevenLastHomeOutCutsOccur (CutsOccurHue CutsOccurLeaves)
open SevenLastHomeOutRisingHue
open SevenLastReach (mix_one one_unit)

/-! ## 1. Both leaders of one colour that no follower has: only the first kind -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}

/-- **One look of a follower while the leaders are on their base columns**, `risingHue_read` with one more fact: if the target is on the way *exactly* to the row of the colour `a` that it takes for its own, while a leader of this colour is off that row and no other follower has it,
then some leader has a smaller colour. -/
theorem risingLess_read (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧
      ((z.2 = (x i).2 + β * (row X (rk (palette col) a) - (x i).2) ∧
        ∀ b l, Leads x b l → col l = a → (∀ f, f ≠ i → Foll n (x f).1 → col f ≠ a) → (x l).2 ≠ row X (rk (palette col) a) → ∃ β' p, Leads x β' p ∧ col p < a) ∨
      z.2 = (x i).2 + β * (row X (rk (palette col) a) - 1 / 4 - (x i).2) ∨
      (z.2 = (x i).2 + β * (row X (rk (palette col) a) + 1 / 4 - (x i).2) ∧
        (∃ b l, Leads x b l ∧ col l = a) ∧ ∀ b l, Leads x b l → (x l).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 = row X k)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := SevenLooseHalt.inner_of h hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀, SevenOver.offs_self] at this
    norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, a, ha, X, hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, X, k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), a) Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  obtain ⟨⟨⟨-, hP, -⟩, -⟩, -, -⟩ := hRd
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  have own : (((x i).1, (0 : ℝ)), a) ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
  have back : ∀ q ∈ W, q = (((x i).1, (0 : ℝ)), a) ∨ ∃ f, f ≠ i ∧ q = (lower (x i).2 x f, col f) := fun q hq => by
    rw [hWd] at hq
    exact (Finset.mem_insert.1 hq).imp id (hQ q).1
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
  · exact .inl (stay ht)
  have hLg : Legit n (palette col) W X := by_contra fun h => hLg ⟨ho, h⟩
  have V : Views col x i a (X + (x i).2) := by
    refine ⟨ha, fun f hfi hf => ?_, ?_⟩
    · have h1 := hP _ (mem hfi) hf
      rw [offs f] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offs f] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc, fun hc => hC.2.1 _ own hi hc⟩
    · have h1 := hP _ own hi
      rw [offi] at h1
      refine ⟨h1.1, fun h0 => ?_⟩
      obtain ⟨β, hC⟩ := h1.2 h0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = a := hLg _ own hi β hC _ (mem hpi) (h.lead_near hp)
      have h2 := hC.2.2
      rw [offi] at h2
      exact ⟨β, p, hp, hpc, h2, fun k hk hkf hc => hC.2.1 _ (mem hk) hkf hc⟩
  rcases hS with ⟨⟨⟨bn, hbn, -, qn, hqn, hnb, hnc, -⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨hNo, ht⟩
  · refine .inr ⟨a, _, V, β, b0, b1, .inr (.inl ?_)⟩
    have := aim (-(1 / 4)) (by rw [ht]; ring)
    rw [this]; ring
  · refine .inr ⟨a, _, V, β, b0, b1, .inr (.inr ⟨aim _ (by rw [ht]), ?_, fun b l hl => ?_⟩)⟩
    · have nr : ∀ {u : ℝ}, u = bn → Near u bn := fun h => by rw [h]; unfold Near; rw [sub_self, abs_zero]; norm_num
      rcases back qn hqn with rfl | ⟨p, -, rfl⟩
      · exact absurd (nr hnb) (hi bn hbn)
      · exact ⟨bn, p, ⟨hbn, wide_of_near (nr hnb)⟩, hnc⟩
    have hli : l ≠ i := fun e' => h.not_foll hl (e' ▸ hi)
    rcases (hSt.1 b hl.1 _ (mem hli) (h.lead_near hl)).2 with k | ⟨k, k1, k2, k3⟩
    · have k : (x l).2 - (x i).2 = X := k
      exact .inl (by linarith)
    · have k3 : (x l).2 - (x i).2 = row X k := k3
      refine .inr ⟨k, k1, k2, ?_⟩
      unfold row at k3 ⊢; linarith
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, b0, b1, .inl ⟨?_, fun b l hl hc none hne => ?_⟩⟩
    · have := aim 0 (by rw [ht, add_zero])
      rw [this]; ring
    · by_contra k
      have hli : l ≠ i := fun e' => h.not_foll hl (e' ▸ hi)
      refine hNo ⟨⟨b, hl.1, fun q hq hf hqc => ?_, _, mem hli, home b l hl, hc, fun k' => hne ?_⟩, ?_⟩
      · rcases back q hq with rfl | ⟨f, hf', rfl⟩
        · exact le_rfl
        · exact absurd hqc (none f hf' hf)
      · have k' : (x l).2 - (x i).2 = row X (rk (palette col) a) := k'
        unfold row at k' ⊢; linarith
      · rintro ⟨b', hb', q, hq, hn, hlt, -⟩
        rcases back q hq with rfl | ⟨p, -, rfl⟩
        · exact hi b' hb' hn
        · exact k ⟨b', p, ⟨hb', wide_of_near hn⟩, hlt⟩

/-- **A look that lifts `i` from more than `3/4` under the height `h` of a leader to `h - 3/4` or higher, when both leaders have one colour that no other follower has**: `i` takes this colour for its own, `h` is exactly one row above that row, the target is exactly
`3/4` below `h`, and the leaders are at `X` or on rows.  The second case of `risingHue_lift` does not occur. -/
theorem risingLess_lift (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) {b : ℝ} {l : Fin n} (hl : Leads x b l)
    (same : ∀ β p, Leads x β p → col p = col l) (none : ∀ f, f ≠ i → Foll n (x f).1 → col f ≠ col l) (low : (x i).2 + 3 / 4 < (x l).2) (high : (x l).2 ≤ z.2 + 3 / 4) :
    ∃ X, Views col x i (col l) X ∧ (x l).2 = row X (rk (palette col) (col l)) + 1 ∧ z.2 + 3 / 4 = (x l).2 ∧
      ∀ b l, Leads x b l → (x l).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x l).2 = row X k := by
  rcases risingLess_read h ho hi hT home with hz | ⟨a, X, V, β, b0, b1, hz⟩
  · rw [hz] at high; linarith
  have h1 := abs_le.1 V.own.1
  have up : ∀ {c : ℝ}, z.2 = (x i).2 + β * (c - (x i).2) → z.2 ≤ c := fun {c} hc => by
    rcases le_total (x i).2 c with k | k
    · nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 k)]
    · nlinarith [mul_nonneg b0 (sub_nonneg.2 k)]
  have own : (x i).2 < row X (rk (palette col) a) → a = col l := fun k => by
    obtain ⟨β', p, hp, hc, -⟩ := V.own.2 (by intro k0; linarith)
    exact hc.symm.trans (same β' p hp)
  rcases hz with ⟨hz, hlt⟩ | hz | ⟨hz, ⟨β', p, hp, hc⟩, hs⟩
  · have k := up hz
    have ha := own (by linarith)
    subst ha
    obtain ⟨β', p, hp, hc⟩ := hlt b l hl rfl none (by intro k0; linarith [h1.1])
    exact absurd (same β' p hp) hc.ne
  · have k := up hz
    linarith [h1.1]
  · have k := up hz
    have r1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos V.mem
    have key : (x l).2 = row X (rk (palette col) a) + 1 := by
      rcases hs b l hl with q | ⟨j, -, -, q⟩
      · unfold row at *; linarith [h1.1]
      · have q1 : (j : ℝ) + 1 / 2 < rk (palette col) a := by unfold row at *; linarith [h1.1]
        have q2 : (rk (palette col) a : ℝ) ≤ j + 1 := by unfold row at *; linarith
        have q3 : j < rk (palette col) a := by exact_mod_cast (by linarith : (j : ℝ) < rk (palette col) a)
        have q4 : rk (palette col) a ≤ j + 1 := by exact_mod_cast q2
        rw [q, show rk (palette col) a = j + 1 by omega]; unfold row; push_cast; ring
    have ha : a = col l := hc.symm.trans (same β' p hp)
    subst ha
    exact ⟨X, V, key, by linarith, hs⟩

end places

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g : Fin w.1.n}
  {s t v T N J σ τ : ℕ} {H B X : ℝ}

/-- **The first kind of the boundary event**: `l'` is exactly one row above the row of `a`, the target of `g` is exactly `3/4` under `l'`, and both leaders are at `X` or on rows. -/
def RisingLessFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  (plc r α c t l').2 = row X (rk (palette w.1.col) a) + 1 ∧ (tgt r α c (t + 1) g).2 + 3 / 4 = (plc r α c t l').2 ∧
    ∀ p, p = l ∨ p = l' → (plc r α c t p).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ (plc r α c t p).2 = row X k

/-- **If both leaders have one colour that no follower has, every look with a boundary event has one of the first kind** (for the colour of the leaders and some height `Y`; nothing is said of the given `a` and `X`), and `g` takes the colour of the leaders for its own. -/
theorem risingLess_first (O : Opn r α c e b b' l l' T) {a : Fin w.1.m} (h : RisingHueBrim r α c b b' l l' g a X t) (k : CutsOccurHue r α c l l') :
    ∃ Y, RisingHueBrim r α c b b' l l' g (w.1.col l') Y t ∧ RisingLessFirst r α c l l' g (w.1.col l') Y t := by
  have D := O.duo
  have z : offs b (plc r α c t l).1 ≤ 0 := by rw [h.home.1, offs_base D.b0]
  have z' : offs b' (plc r α c t l').1 ≤ 0 := by rw [h.home.2, offs_base D.b0']
  have tm := SevenLastMono.team_in D z z'
  have high : (plc r α c t l').2 ≤ (tgt r α c (t + 1) g).2 + 3 / 4 := by
    rcases h.lift with ⟨-, q, -⟩ | ⟨-, -, q, -⟩
    exacts [q.ge, q]
  obtain ⟨Y, V, k1, k2, k3⟩ := risingLess_lift tm D.even (D.inner t h.look.1).foll (D.look h.look.2).2.2
    (fun β p hp => by rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h.home.1, h.home.2]) (D.lead' t)
    (fun β p hp => by rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [k.1, rfl])
    (fun f _ hf => fun q => k.2 f (by
      rcases SevenLastLeft.foll_or_lead D 0 f with k' | rfl | rfl
      · exact k'
      · exact absurd hf (tm.not_foll (D.lead t))
      · exact absurd hf (tm.not_foll (D.lead' t))) (q.trans k.1.symm)) h.low high
  have F : RisingLessFirst r α c l l' g (w.1.col l') Y t := ⟨k1, k2, fun p hp => by
    rcases hp with rfl | rfl
    exacts [k3 b _ (D.lead t), k3 b' _ (D.lead' t)]⟩
  exact ⟨Y, ⟨h.look, h.home, h.out, V, .inr rfl, h.low, .inl F⟩, F⟩

/-! ## 2. The smaller residual -/

/-- **`RisingHueLeaves` with one more condition**: a false start; or `CutsOccurLeaves` after a boundary event, which is of the first kind if both leaders have one colour that no follower has. -/
def RisingLessLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H σ T ∨ ((∃ v, t ≤ v ∧ v < σ ∧ ∃ g a X, RisingHueBrim r α c b b' l l' g a X v ∧ (CutsOccurHue r α c l l' → RisingLessFirst r α c l l' g a X v)) ∧
    CutsOccurLeaves r α c b b' l l' H σ T)

/-- `RisingLessLeaves` is contained in `RisingHueLeaves`. -/
theorem RisingLessLeaves.older (h : RisingLessLeaves r α c b b' l l' H t σ T) : RisingHueLeaves r α c b b' l l' H t σ T :=
  h.imp id fun ⟨⟨v, v1, v2, g, a, X, k, _⟩, h⟩ => ⟨⟨v, v1, v2, g, a, X, k⟩, h⟩

/-- In an open run the two are the same: what is taken out does not occur. -/
theorem risingLessLeaves_of (h : RisingHueLeaves r α c b b' l l' H t σ T) (O : Opn r α c e b b' l l' T) : RisingLessLeaves r α c b b' l l' H t σ T := by
  refine h.imp id fun ⟨⟨v, v1, v2, g, a, X, k⟩, h⟩ => ⟨?_, h⟩
  by_cases hu : CutsOccurHue r α c l l'
  · obtain ⟨Y, k1, k2⟩ := risingLess_first O k hu
    exact ⟨v, v1, v2, g, _, Y, k1, fun _ => k2⟩
  · exact ⟨v, v1, v2, g, a, X, k, fun h => absurd h hu⟩

/-- **`RisingHueBack` with `RisingLessLeaves` in place of `RisingHueLeaves`.** -/
structure RisingLessBack (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ RisingLessLeaves r α c b b' l l' H t σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `RisingLessBack` is contained in `RisingHueBack`. -/
theorem RisingLessBack.older (h : RisingLessBack r α c b b' l l' X t T) : RisingHueBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.older⟩⟩, k'⟩) id⟩

/-- In an open run `RisingHueBack` gives `RisingLessBack`. -/
theorem risingLessBack_of (h : RisingHueBack r α c b b' l l' X t T) (O : Opn r α c e b b' l l' T) : RisingLessBack r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, risingLessLeaves_of a3 O⟩⟩, k'⟩) id⟩

/-- **The residual of case B with both leaders home**: `RisingLessBack`, or `InLess` as it is. -/
def RisingLessHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (RisingLessBack r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`RisingLessHome` is contained in `RisingHueHome`**, the residual of task 8119. -/
theorem RisingLessHome.older (h : RisingLessHome r α c b b' l l' t T) : RisingHueHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp RisingLessBack.older id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `RisingLessHome` for one of the leaders. -/
theorem risingLess_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (risingHueHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ RisingLessHome r α c b b' l l' t T ∨ RisingLessHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (risingHue_over_or_home D n8 hF hB hN hJ K st first St home home' off hE).imp id fun h =>
    h.imp (fun ⟨X, R, k⟩ => ⟨X, R, k.imp (fun k => risingLessBack_of k O) id⟩) fun ⟨X, R, k⟩ => ⟨X, R, k.imp (fun k => risingLessBack_of k O.symm) id⟩

end time

/-! ## 3. Eight robots: the colours and the places -/

/-- The colours of the run: the right leader and follower `1` have the first colour `0`, the left leader and the five other followers the second one. -/
def risingLessTone : Fin 8 → Fin 2 := ![1, 0, 1, 1, 1, 1, 1, 0]

theorem risingLess_two : ∃ i j : Fin 8, risingLessTone i ≠ risingLessTone j := by decide
theorem risingLess_twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ risingLessTone j = risingLessTone i := by decide
theorem risingLess_pal : palette risingLessTone = Finset.univ := by unfold palette; decide
theorem risingLess_card : (palette risingLessTone).card = 2 := by rw [risingLess_pal]; rfl
theorem risingLess_rk0 : rk (palette risingLessTone) 0 = 1 := by rw [risingLess_pal]; unfold rk; decide
theorem risingLess_rk1 : rk (palette risingLessTone) 1 = 2 := by rw [risingLess_pal]; unfold rk; decide
theorem risingLess_mem (a : Fin 2) : a ∈ palette risingLessTone := by rw [risingLess_pal]; exact Finset.mem_univ a
theorem risingLess_foll : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j ≠ 1 → risingLessTone j = 1 := by decide

/-- The place of the left leader at the start: on its base column, at `7/10`. -/
abbrev risingLessL₀ : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) 0 (7 / 10)
/-- `1/4` outside, at `7/10`. -/
abbrev risingLessL₁ : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 4)) (7 / 10)
/-- `1/4` outside, on the home line to the height `0`. -/
abbrev risingLessL₂ : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 4)) (1 / 16)
/-- The base point of the left leader at the height `0`. -/
abbrev risingLessL₃ : ℝ × ℝ := SevenLastManyRoot.pt (-(7 / 2)) 0 0
/-- The old target of the right leader: on its base column, at `-1`. -/
abbrev risingLessLow : ℝ × ℝ := (7 / 2, -1)

/-- Places and targets: the left leader at `L` with the target `L'`, the right leader at its base point with the target `R'`, follower `1` at `h` with the target `h'`, the five others at rest at `0`. -/
abbrev risingLessState (L L' R' : ℝ × ℝ) (h h' : ℝ) : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) := (st L BR h 0 0 0 0 0, st L' R' h' 0 0 0 0 0)

/-- **The start**, which is also the place of all robots at the first last step: the left leader at `(-7/2, 7/10)`, the right one at `(7/2, 0)`, follower `1` at `-1/4`, the others at `0`. -/
abbrev risingLessStart : Fin 8 → ℝ × ℝ := st risingLessL₀ BR (-(1 / 4)) 0 0 0 0 0

/-- One of the four places of the left leader. -/
def RisingLessSpot (L : ℝ × ℝ) : Prop := L = risingLessL₀ ∨ L = risingLessL₁ ∨ L = risingLessL₂ ∨ L = risingLessL₃

theorem risingLess_low_ends : 7 / 2 - 1 / 3 < risingLessLow.1 ∧ risingLessLow.1 ≤ 4 := by constructor <;> norm_num

theorem RisingLessSpot.nums {L : ℝ × ℝ} (h : RisingLessSpot L) : (-4 ≤ L.1 ∧ L.1 < -(7 / 2) + 1 / 3) ∧ 0 ≤ L.2 ∧ (offs (-(7 / 2)) L.1 = 0 ∨ offs (-(7 / 2)) L.1 = 1 / 4) := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨endL ⟨by norm_num, by norm_num⟩, by show (0 : ℝ) ≤ 7 / 10; norm_num, .inl (by rw [offs_pt sideL, neg_zero])⟩
  · exact ⟨endL ⟨by norm_num, by norm_num⟩, by show (0 : ℝ) ≤ 7 / 10; norm_num, .inr (by rw [offs_pt sideL, neg_neg])⟩
  · exact ⟨endL ⟨by norm_num, by norm_num⟩, by show (0 : ℝ) ≤ 1 / 16; norm_num, .inr (by rw [offs_pt sideL, neg_neg])⟩
  · exact ⟨endL ⟨by norm_num, by norm_num⟩, le_rfl, .inl (by rw [offs_pt sideL, neg_zero])⟩

variable {L L' R R' : ℝ × ℝ} {h h' : ℝ}

theorem RisingLessSpot.cells (hL : RisingLessSpot L) : Cells (st L BR h 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨hL.nums.1, ends_BR⟩

section views

variable {b v : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-- In a service the leader is at most `1/3` from the height (any team, any colours). -/
theorem risingLess_third {n m : ℕ} {y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {j p : Fin n} {S : GridView m} {Y : ℝ} (hl : Leads y b p) (hV : Shows col y j v S)
    (hX : InService n (palette col) S Y) : |(y p).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all p
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (y p).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (y p).2 - v - Y = s * ((sigOf n (palette col) b Y q).2 - Y) := e2
    have e3 : (sigOf n (palette col) b Y q).2 - Y = -(Real.sin (ang n (palette col).card b q.1.1 (rk (palette col) q.2)) / 3) := by unfold sigOf sig; ring
    have h1 := abs_le.1 (Real.abs_sin_le_one (ang n (palette col).card b q.1.1 (rk (palette col) q.2)))
    rw [e2, e3, abs_le]
    constructor <;> nlinarith [h1.1, h1.2]

/-- **The left leader more than `2/3` above the right one, and follower `1` not above follower `2`**: not sound.  In a service both leaders are at most `1/3` from the height; in the final phase follower `1` is about one row above follower `2`. -/
theorem risingLess_blind (hc : Cells x (Equiv.refl _)) (h : 2 / 3 < (x 0).2 - (x 7).2) (h1 : (x 1).2 ≤ (x 2).2) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {S : GridView 2} (hV : Shows risingLessTone x j v S) : ¬ Sound 8 (palette risingLessTone) S := by
  have F1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have F2 : Fol (Equiv.refl (Fin 8)) 2 := fol8.2 (by decide)
  have m1 := shown five8 hc hV F1 (by rcases hj with rfl | rfl <;> decide)
  have m2 := shown five8 hc hV F2 (by rcases hj with rfl | rfl <;> decide)
  rintro ⟨-, Y, hX | hX⟩
  · have a0 := abs_le.1 (risingLess_third (sideL.leads hc) hV hX)
    have a7 := abs_le.1 (risingLess_third (sideR.leads hc) hV hX)
    linarith [a0.2, a7.1]
  · have h3 : |(x 1).2 - v - row Y (rk (palette risingLessTone) (risingLessTone 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc F1)).1
    have h4 : |(x 2).2 - v - row Y (rk (palette risingLessTone) (risingLessTone 2))| ≤ 1 / 4 := (hX.1 _ m2 (foll_of five8 hc F2)).1
    rw [show risingLessTone 1 = 0 by decide, risingLess_rk0, r1, abs_le] at h3
    rw [show risingLessTone 2 = 1 by decide, risingLess_rk1, r2, abs_le] at h4
    linarith [h3.1, h4.2]

/-- The same for the view of a leader at its place. -/
theorem risingLess_unsnd (hc : Cells x (Equiv.refl _)) (h : 2 / 3 < (x 0).2 - (x 7).2) (h1 : (x 1).2 ≤ (x 2).2) {j : Fin 8} (hj : j = 0 ∨ j = 7) : ¬ Snd risingLessTone x j := by
  rintro ⟨a, -, hS⟩
  refine risingLess_blind (v := 0) hc h h1 hj ⟨fun q hq => ?_, fun i => ?_⟩ hS
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨i, Prod.ext rfl (sub_zero _).symm, fun _ h => ite_eq_right h⟩
  · exact ⟨_, Finset.mem_image.2 ⟨i, Finset.mem_univ i, Prod.ext (Prod.ext rfl (sub_zero _).symm) rfl⟩, fun _ h => ite_eq_right h⟩

/-- **The last view of the run is sound**: both leaders on their base points at `0` and all followers at `0`, a service with the height `0`. -/
theorem risingLess_snd : Snd risingLessTone (st risingLessL₃ BR 0 0 0 0 0 0) 0 := by
  have hc : Cells (st risingLessL₃ BR 0 0 0 0 0 0) (Equiv.refl _) := RisingLessSpot.cells (.inr (.inr (.inr rfl)))
  have at0 : ∀ {b p}, Leads (st risingLessL₃ BR 0 0 0 0 0 0) b p → st risingLessL₃ BR 0 0 0 0 0 0 p = (b, 0) := fun hp => by
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · show SevenLastManyRoot.pt _ _ _ = _; rw [pt_L, add_zero]
  have zero : ∀ j, (st risingLessL₃ BR 0 0 0 0 0 0 j).2 = 0 := fun j => by fin_cases j <;> rfl
  refine ⟨1, risingLess_mem 1, fun b hb q hq hw => ?_, 0, .inl ⟨?_, fun q hq _ => ?_, fun b hb q hq hw => ?_⟩⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    have e := congrArg Prod.fst (at0 ⟨hb, hw⟩)
    simp only at e ⊢
    rw [e]
    refine ⟨by unfold Near; rw [sub_self, abs_zero]; norm_num, ?_⟩
    unfold Outside
    rw [ite_eq_right (ne_zero five8 odd8 hb), sub_self, mul_zero]
    exact lt_irrefl _
  · exact ⟨_, Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩, _, Finset.mem_image.2 ⟨2, Finset.mem_univ _, rfl⟩, foll_of five8 hc (fol8.2 (by decide)), foll_of five8 hc (fol8.2 (by decide)), by decide⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact .inl (.inl (zero p))
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact .inl (at0 ⟨hb, hw⟩)

/-! ## 4. The looks -/

/-- The destination of the look of `i` at the places `x` is `d`. -/
def RisingLessDest (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) risingLessTone i Q → GridStep 1 8 (palette risingLessTone) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- There is a destination, in the cell of the robot, and some view of the places with a step to it. -/
theorem risingLess_dest (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, RisingLessDest x i d ∧ FCol 8 (i : ℕ) d.1 ∧ ∃ Q, Sight (lower (x i).2 x) risingLessTone i Q := by
  have hQ : Sight (lower (x i).2 x) risingLessTone i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, risingLessTone j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have hd : FCol 8 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, hd, _, hQ⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **A leader breaks** if its view is not sound, the places are not a homecoming, and it is less than `2/5` outside: with the lowest follower `k`, it goes straight down if it is at most `3/4` above `k`, and level outwards otherwise. -/
theorem risingLess_break (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (noH : ¬ ∃ H, HomeX x H) (on : offs b (x l).1 < 2 / 5)
    (blind : ∀ (v : ℝ) (W : GridView 2), Shows risingLessTone x l v W → ¬ Sound 8 (palette risingLessTone) W) {k : Fin 8} (hk : Fol (Equiv.refl _) k) (low : ∀ j, Fol (Equiv.refl _) j → (x k).2 ≤ (x j).2) :
    ((x k).2 < (x l).2 + 6 → (x l).2 ≤ (x k).2 + 3 / 4 → RisingLessDest x l ((x l).1, (x k).2 - 6)) ∧
      ((x k).2 + 3 / 4 < (x l).2 → RisingLessDest x l (SevenLastManyRoot.pt b (-(1 / 2)) (x l).2)) := by
  have hl := S.leads hc
  have nl := SevenLastManyRoot.no_fol0 S.ne.2
  have κ2 : (((palette risingLessTone).card : ℕ) : ℝ) = 2 := by rw [risingLess_card]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) risingLessTone l Q → GridStep 1 8 (palette risingLessTone) Q (x l).1 s →
      BreakAt 1 8 (palette risingLessTone).card Q b (x l).1 ((x k).2 - (x l).2) s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ noH
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      linarith
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k', -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k'))
    have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact near b' j ⟨hb', hw⟩
    rw [hT] at hq hw
    have e : w = (x k).2 - (x l).2 := by
      refine le_antisymm (hw _ (hQ.mem (j := k) fun e => nl (e ▸ hk)) (foll_of five8 hc hk)) ?_
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      rw [← hqw]
      exact sub_le_sub_right (low j fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩))) _
    rw [← e]; exact hB
  constructor
  · intro h6 h34 Q s hQ hs
    have hB := key Q s hQ hs
    unfold BreakAt at hB
    rw [κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · linarith
    · linarith
    · exact Prod.ext rfl (by show (x k).2 - (x l).2 - 2 * 2 - 2 + (x l).2 = _; ring)
  · intro h34 Q s hQ hs
    have hB := key Q s hQ hs
    unfold BreakAt at hB
    rw [κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨on, by linarith⟩ h2

end views

theorem risingLess_near (hL : RisingLessSpot L) : ∀ b j, Leads (st L BR h 0 0 0 0 0) b j → Near (st L BR h 0 0 0 0 0 j).1 b := fun b j hj => by
  rcases lead_or hL.cells hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show |(7 / 2 : ℝ) - 7 / 2| < 1 / 3; rw [sub_self, abs_zero]; norm_num
  · show |L.1 - -(7 / 2)| < 1 / 3
    have := hL.nums.2.2
    rw [offs_l] at this
    rw [abs_lt]
    rcases this with h | h <;> constructor <;> linarith

/-- Follower `2` is at `0`, so a homecoming has the height `0`. -/
theorem risingLess_height {H : ℝ} (hL : RisingLessSpot L) (hH : HomeX (st L BR h 0 0 0 0 0) H) : H = 0 ∧ h = 0 ∧ L.2 = offs (-(7 / 2)) L.1 / 4 := by
  have i : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → Inner 8 (st L BR h 0 0 0 0 0 j).1 := fun hj => (fol_iff five8 hL.cells).1 (fol8.2 hj)
  have h2 : (0 : ℝ) = H := hH.1 2 (i (by decide))
  have h1 : h = H := hH.1 1 (i (by decide))
  have h3 : L.2 = H + offs (-(7 / 2)) L.1 / 4 := (hH.2.1 _ _ (sideL.leads hL.cells)).2
  exact ⟨h2.symm, h1.trans h2.symm, by rw [h3, ← h2, zero_add]⟩

/-- Before the left leader is at `1/16` the places are not a homecoming. -/
theorem risingLess_no_home (hL : L = risingLessL₀ ∨ L = risingLessL₁) : ¬ ∃ H, HomeX (st L BR h 0 0 0 0 0) H := fun ⟨H, hH⟩ => by
  have hs : RisingLessSpot L := hL.imp id .inl
  have h1 := (risingLess_height hs hH).2.2
  have h2 : L.2 = 7 / 10 := by rcases hL with rfl | rfl <;> rfl
  rw [h2] at h1
  rcases hs.nums.2.2 with h | h <;> rw [h] at h1 <;> norm_num at h1

theorem risingLess_sees (hL : L = risingLessL₀ ∨ L = risingLessL₁) (h0 : h ≤ 0) {j : Fin 8} (hj : j = 0 ∨ j = 7) (v : ℝ) (W : GridView 2) (hV : Shows risingLessTone (st L BR h 0 0 0 0 0) j v W) :
    ¬ Sound 8 (palette risingLessTone) W := by
  refine risingLess_blind (RisingLessSpot.cells (hL.imp id .inl)) ?_ h0 hj hV
  show 2 / 3 < L.2 - 0
  have h2 : L.2 = 7 / 10 := by rcases hL with rfl | rfl <;> rfl
  rw [h2]; norm_num

/-- **The right leader dives on its base column**: no view of it is sound, and follower `1`, the lowest one, is `1/4` below it. -/
theorem risingLess_dive : RisingLessDest risingLessStart 7 (7 / 2, -(25 / 4)) := by
  have h := (risingLess_break (k := 1) sideR (RisingLessSpot.cells (.inl rfl)) (risingLess_near (h := -(1 / 4)) (.inl rfl)) (risingLess_no_home (.inl rfl)) (by rw [offs_r]; show (7 / 2 : ℝ) - 7 / 2 < _; norm_num)
    (risingLess_sees (.inl rfl) (by norm_num) (.inr rfl)) (fol8.2 (by decide)) fun j hj => ?_).1 (by show (-(1 / 4) : ℝ) < 0 + 6; norm_num) (by show (0 : ℝ) ≤ -(1 / 4) + 3 / 4; norm_num)
  · have e : ((risingLessStart 7).1, (risingLessStart 1).2 - 6) = ((7 / 2 : ℝ), (-(25 / 4) : ℝ)) := Prod.ext rfl (by show (-(1 / 4) : ℝ) - 6 = _; norm_num)
    rw [e] at h; exact h
  · have := fol8.1 hj
    show (-(1 / 4) : ℝ) ≤ _
    fin_cases j <;> first | exact absurd rfl this.1 | exact absurd rfl this.2 | (show (-(1 / 4) : ℝ) ≤ -(1 / 4); exact le_rfl) | (show (-(1 / 4) : ℝ) ≤ 0; norm_num)

/-- **The left leader goes level outwards**: no view of it is sound, and follower `1` is `19/20` under it. -/
theorem risingLess_leave : RisingLessDest risingLessStart 0 (SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 2)) (7 / 10)) := by
  refine (risingLess_break (k := 1) sideL (RisingLessSpot.cells (.inl rfl)) (risingLess_near (h := -(1 / 4)) (.inl rfl)) (risingLess_no_home (.inl rfl))
    (by show offs _ risingLessL₀.1 < _; rw [offs_pt sideL]; norm_num) (risingLess_sees (.inl rfl) (by norm_num) (.inl rfl)) (fol8.2 (by decide)) fun j hj => ?_).2 (by show (-(1 / 4) : ℝ) + 3 / 4 < 7 / 10; norm_num)
  have := fol8.1 hj
  show (-(1 / 4) : ℝ) ≤ _
  fin_cases j <;> first | exact absurd rfl this.1 | exact absurd rfl this.2 | (show (-(1 / 4) : ℝ) ≤ -(1 / 4); exact le_rfl) | (show (-(1 / 4) : ℝ) ≤ 0; norm_num)

/-- **From outside it goes straight down**: all followers are at `0`, `7/10` under it. -/
theorem risingLess_down : RisingLessDest (st risingLessL₁ BR 0 0 0 0 0 0) 0 (SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 4)) (-6)) := by
  have h := (risingLess_break (k := 1) sideL (RisingLessSpot.cells (.inr (.inl rfl))) (risingLess_near (h := 0) (.inr (.inl rfl))) (risingLess_no_home (.inr rfl))
    (by show offs _ risingLessL₁.1 < _; rw [offs_pt sideL]; norm_num) (risingLess_sees (.inr rfl) le_rfl (.inl rfl)) (fol8.2 (by decide)) fun j hj => ?_).1 (by show (0 : ℝ) < 7 / 10 + 6; norm_num)
      (by show (7 / 10 : ℝ) ≤ 0 + 3 / 4; norm_num)
  · have e : ((st risingLessL₁ BR 0 0 0 0 0 0 0).1, (st risingLessL₁ BR 0 0 0 0 0 0 1).2 - 6) = SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 4)) (-6) := Prod.ext rfl (by show (0 : ℝ) - 6 = -6; norm_num)
    rw [e] at h; exact h
  · have := fol8.1 hj
    fin_cases j <;> first | exact absurd rfl this.1 | exact absurd rfl this.2 | exact le_rfl

/-- The places at the homecoming are one, with the height `0`. -/
theorem risingLess_home : HomeX (st risingLessL₂ BR 0 0 0 0 0 0) 0 := by
  have hs : RisingLessSpot risingLessL₂ := .inr (.inr (.inl rfl))
  refine ⟨fun f hf => ?_, fun b p hp => ?_, -(7 / 2), 0, sideL.leads hs.cells, ?_⟩
  · have := fol8.1 ((fol_iff five8 hs.cells).2 hf)
    fin_cases f <;> first | exact absurd rfl this.1 | exact absurd rfl this.2 | rfl
  · rcases lead_or hs.cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show (0 ≤ offs (7 / 2) (7 / 2) ∧ offs (7 / 2) (7 / 2) ≤ 2 / 5) ∧ (0 : ℝ) = 0 + offs (7 / 2) (7 / 2) / 4
      rw [offs_r]; norm_num
    · show (0 ≤ offs _ risingLessL₂.1 ∧ offs _ risingLessL₂.1 ≤ 2 / 5) ∧ (1 / 16 : ℝ) = 0 + offs _ risingLessL₂.1 / 4
      rw [offs_pt sideL]; norm_num
  · show (SevenLastManyRoot.pt (-(7 / 2)) (-(1 / 4)) (1 / 16)).1 ≠ _
    rw [pt_L]; norm_num

/-- **From the homecoming the left leader goes to its base point at `0`.** -/
theorem risingLess_back : RisingLessDest (st risingLessL₂ BR 0 0 0 0 0 0) 0 risingLessL₃ := by
  have hs : RisingLessSpot risingLessL₂ := .inr (.inr (.inl rfl))
  have hl := sideL.leads (hs.cells (h := 0))
  intro Q s hQ hst
  have hv := view_pts hQ
  rcases hst with ⟨-, H', hH', ⟨hu, -⟩ | ⟨-, b₁, hb₁, hw₁, rfl⟩⟩ | ⟨hno, -⟩
  · exact absurd hl.2 (hu _ hl.1)
  · obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    have h0 := (risingLess_height hs ((homeAt_iff hv).1 hH')).1
    refine Prod.ext ?_ h0
    show -(7 / 2) = (SevenLastManyRoot.pt _ _ _).1
    rw [pt_L, add_zero]
  · exact absurd ⟨0 - (st risingLessL₂ BR 0 0 0 0 0 0 0).2, (homeAt_iff hv).2 (by rw [sub_add_cancel]; exact risingLess_home)⟩ hno

/-! ### The look of the first last step -/

/-- The colours that follower `1` works with: it takes the colour `1` for its own. -/
def risingLessSeen : Fin 8 → Fin 2 := ![1, 1, 1, 1, 1, 1, 1, 0]

theorem risingLess_start_home {β : ℝ} {p : Fin 8} (hp : Leads risingLessStart β p) : (risingLessStart p).1 = β := by
  rcases lead_or (RisingLessSpot.cells (.inl rfl)) hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · show (SevenLastManyRoot.pt _ _ _).1 = _; rw [pt_L, add_zero]

theorem risingLess_start_cells : Cells risingLessStart (Equiv.refl _) := RisingLessSpot.cells (.inl rfl)

theorem risingLess_team : Team risingLessStart risingLessTone (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, risingLess_two, risingLess_twice⟩
  rcases risingLess_start_cells j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, risingLess_near (.inl rfl) _ j ⟨hb, hw⟩⟩
  · exact .inr h

theorem risingLess_inner {j : Fin 8} : Inner 8 (risingLessStart j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 risingLess_start_cells).symm.trans fol8
theorem risingLess_isfoll {j : Fin 8} (h : Foll 8 (risingLessStart j).1) : j ≠ 0 ∧ j ≠ 7 :=
  fol8.1 fun hb => risingLess_team.not_foll ((Settle.lead_iff five8 risingLess_start_cells).2 ⟨hb, rfl⟩) h

/-- The other followers are at `0`, and are not nearer to the left base than follower `1`. -/
theorem risingLess_others {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (j ≠ 1 → (risingLessStart j).2 = 0) ∧ |(risingLessStart 1).1 - -(7 / 2)| ≤ |(risingLessStart j).1 - -(7 / 2)| := by
  have e : |(risingLessStart 1).1 - -(7 / 2)| = 1 := by show |(-(5 / 2) : ℝ) - -(7 / 2)| = 1; rw [abs_of_pos] <;> norm_num
  rw [e]
  have key : ∀ u : ℝ, 1 ≤ u - -(7 / 2) → 1 ≤ |u - -(7 / 2)| := fun u h => h.trans (le_abs_self _)
  fin_cases j
  · exact absurd rfl hj.1
  · exact ⟨fun h => absurd rfl h, key (-(5 / 2)) (by norm_num)⟩
  · exact ⟨fun _ => rfl, key (-(3 / 2)) (by norm_num)⟩
  · exact ⟨fun _ => rfl, key (-(1 / 2)) (by norm_num)⟩
  · exact ⟨fun _ => rfl, key (1 / 2) (by norm_num)⟩
  · exact ⟨fun _ => rfl, key (3 / 2) (by norm_num)⟩
  · exact ⟨fun _ => rfl, key (5 / 2) (by norm_num)⟩
  · exact absurd rfl hj.2

/-- **Follower `1` goes exactly to the row `0` of the colour `1`**, `1/4` above it: it reads the height `11/4` above itself and takes the colour `1` for its own.  The right leader has the smaller colour and is not on its row, so follower `1` gives no last signal. -/
theorem risingLess_step {Q : GridView 2} (hQ : Sight (lower (risingLessStart 1).2 risingLessStart) risingLessTone 1 Q) :
    GridStep 1 8 (palette risingLessTone) Q (risingLessStart 1).1 ((risingLessStart 1).1, 1 / 4) := by
  have hc := risingLess_start_cells
  have tm := risingLess_team
  have F1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have hf1 : Foll 8 (risingLessStart 1).1 := foll_of five8 hc F1
  have hf2 : Foll 8 (risingLessStart 2).1 := foll_of five8 hc (fol8.2 (by decide))
  have h1 : (risingLessStart 1).2 = -(1 / 4) := rfl
  have own1 : Own (-(7 / 2)) (risingLessStart 1).1 := by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
  have near := risingLess_near (h := -(1 / 4)) (L := risingLessL₀) (.inl rfl)
  have hv := view_pts hQ
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (risingLessStart 1).1) H := fun ⟨H, h⟩ => risingLess_no_home (.inl rfl) ⟨_, (homeAt_iff hv).1 h⟩
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (risingLessStart 1).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [risingLess_start_home (sideR.leads hc), offs_base (ne_zero five8 odd8 baseR)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near b' j ⟨hb', hw⟩
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((risingLessStart 1).1, (0 : ℝ)), (1 : Fin 2)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), risingLessSeen j) := fun q => by
    have col : ∀ j : Fin 8, j ≠ 1 → risingLessTone j = risingLessSeen j := by decide
    have own : (((risingLessStart 1).1, (0 : ℝ)), (1 : Fin 2)) = (((risingLessStart 1).1, (risingLessStart 1).2 - (-(1 / 4))), risingLessSeen 1) :=
      Prod.ext (Prod.ext rfl (by rw [h1, sub_self])) (show risingLessSeen 1 = 1 by decide).symm
    rw [hW, Finset.mem_insert, hQ q]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨1, own⟩
      · exact ⟨j, by rw [← col j hj]; rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 1
      · subst hj; exact .inl own.symm
      · exact .inr ⟨j, hj, by rw [← col j hj]; rfl⟩
  -- a view in which the followers and the left leader have the colour `1`
  have view : ∀ (κ : Fin 8 → Fin 2) (V : GridView 2), (∀ j, j ≠ 7 → κ j = 1) →
      (∀ q, q ∈ V ↔ ∃ j, q = (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), κ j)) →
      (∀ j, Foll 8 (risingLessStart j).1 → (j = 1 ∧ off (palette risingLessTone) (11 / 4) (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), κ j) = -(1 / 4)) ∨
        (j ≠ 1 ∧ off (palette risingLessTone) (11 / 4) (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), κ j) = 0)) ∧
      Calls 8 (palette risingLessTone) V (11 / 4) (((risingLessStart 1).1, (risingLessStart 1).2 - (-(1 / 4))), κ 1) (-(7 / 2)) := by
    intro κ V k hV
    have ho : ∀ j, Foll 8 (risingLessStart j).1 → (j = 1 ∧ off (palette risingLessTone) (11 / 4) (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), κ j) = -(1 / 4)) ∨
        (j ≠ 1 ∧ off (palette risingLessTone) (11 / 4) (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), κ j) = 0) := fun j hf => by
      have hj := risingLess_isfoll hf
      by_cases h : j = 1
      · subst h
        refine .inl ⟨rfl, ?_⟩
        unfold off; simp only
        rw [k 1 (by decide), risingLess_rk1, r2, h1]; norm_num
      · refine .inr ⟨h, ?_⟩
        unfold off; simp only
        rw [k j hj.2, risingLess_rk1, r2, (risingLess_others hj).1 h]; norm_num
    refine ⟨ho, baseL, fun q hq hf hcol => ?_, .inl ⟨?_, own1⟩⟩
    · obtain ⟨j, rfl⟩ := (hV q).1 hq
      exact (risingLess_others (risingLess_isfoll hf)).2
    · rcases ho 1 hf1 with h | h
      · rw [h.2]; norm_num
      · exact absurd rfl h.1
  obtain ⟨ho, calls⟩ := view risingLessSeen W (by decide) hI
  have m : ∀ j, (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), risingLessSeen j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have only_off : ∀ {j}, Foll 8 (risingLessStart j).1 → off (palette risingLessTone) (11 / 4) (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), risingLessSeen j) ≠ 0 → j = 1 :=
    fun {j} hf h => ((ho j hf).resolve_right fun h' => h h'.2).1
  have only_calls : ∀ {j b}, Foll 8 (risingLessStart j).1 → Calls 8 (palette risingLessTone) W (11 / 4) (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), risingLessSeen j) b → j = 1 ∧ b = -(7 / 2) := by
    intro j b hf hcl
    obtain rfl := only_off hf (SevenTrueBreaks.calls_off hcl)
    refine ⟨rfl, ?_⟩
    have o1 := ((ho 1 hf).resolve_right fun h => h.1 rfl).2
    rcases hcl.2.2 with ⟨-, h⟩ | ⟨h, -⟩
    · rcases (base8 b).1 hcl.1 with rfl | rfl
      · have h : (0 : ℝ) ≤ -(5 / 2) * (7 / 2) := h
        norm_num at h
      · rfl
    · rw [o1] at h; norm_num at h
  have lead : ∀ {b j}, Base 8 b → Wide (risingLessStart j).1 b → (b = 7 / 2 ∧ j = 7) ∨ (b = -(7 / 2) ∧ j = 0) := fun hb hw => lead_or hc ⟨hb, hw⟩
  -- the gate is open: painted with the colour `1`, the right leader is on its row
  have gate : Gate 8 (palette risingLessTone) Q (risingLessStart 1).1 := by
    refine ⟨1, risingLess_mem 1, fun _ => 1, fun _ => risingLess_mem 1, ?_⟩
    rw [← hW]
    have hP : ∀ q, q ∈ Paint 8 (fun _ => 1) W ↔ ∃ j, q = (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), (1 : Fin 2)) := fun q => by
      have col : ∀ j : Fin 8, (if Inner 8 (risingLessStart j).1 then risingLessSeen j else (1 : Fin 2)) = 1 := fun j => by
        by_cases h : j ≠ 0 ∧ j ≠ 7
        · rw [ite_eq_left (risingLess_inner.2 h)]; revert j; decide
        · rw [ite_eq_right fun h' => h (risingLess_inner.1 h')]
      unfold Paint
      rw [Finset.mem_image]
      constructor
      · rintro ⟨q', hq', rfl⟩
        obtain ⟨j, rfl⟩ := (hI q').1 hq'
        exact ⟨j, Prod.ext rfl (col j)⟩
      · rintro ⟨j, rfl⟩
        exact ⟨_, m j, Prod.ext rfl (col j)⟩
    generalize Paint 8 (fun _ => (1 : Fin 2)) W = V at hP
    obtain ⟨ho', calls'⟩ := view (fun _ => 1) V (fun _ _ => rfl) hP
    have m' : ∀ j, (((risingLessStart j).1, (risingLessStart j).2 - (-(1 / 4))), (1 : Fin 2)) ∈ V := fun j => (hP _).2 ⟨j, rfl⟩
    have o1 := ((ho' 1 hf1).resolve_right fun h => h.1 rfl).2
    refine ⟨fun b hb l hl hw => ?_, 11 / 4, .inr ⟨fun q hq hf => ?_, fun b hb l hl hw => ?_⟩⟩
    · obtain ⟨j, rfl⟩ := (hP l).1 hl
      have hj : Leads risingLessStart b j := ⟨hb, hw⟩
      refine ⟨near b j hj, ?_⟩
      show ¬ Outside b (risingLessStart j).1
      rw [risingLess_start_home hj]
      unfold Outside
      rw [ite_eq_right (ne_zero five8 odd8 hb), sub_self, mul_zero]
      exact lt_irrefl _
    · obtain ⟨j, rfl⟩ := (hP q).1 hq
      rcases ho' j hf with ⟨rfl, h⟩ | ⟨-, h⟩
      · refine ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨fun q' hq' hf' hne => ?_, ⟨_, _, m' 0, (sideL.leads hc).2, rfl, calls'⟩, fun b hb l hl hw => ?_⟩⟩
        · obtain ⟨k, rfl⟩ := (hP q').1 hq'
          rfl
        · obtain ⟨k, rfl⟩ := (hP l).1 hl
          exact ⟨fun h' => by rw [h] at h'; norm_num at h', fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
      · rw [h, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
    · obtain ⟨k, rfl⟩ := (hP l).1 hl
      rcases lead hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine .inl ⟨⟨_, m' 1, hf1, rfl⟩, rfl, ?_⟩
        show (0 : ℝ) - -(1 / 4) = row (11 / 4) (rk (palette risingLessTone) 1)
        rw [risingLess_rk1, r2]; norm_num
      · refine .inr (.inr (.inl ⟨risingLess_start_home (sideL.leads hc), ?_, ?_, _, m' 1, hf1, rfl, calls', by rw [o1, abs_neg, abs_of_pos (by norm_num)]⟩))
        · show row (11 / 4) (rk (palette risingLessTone) 1) ≤ 7 / 10 - -(1 / 4)
          rw [risingLess_rk1, r2]; norm_num
        · show (7 / 10 : ℝ) - -(1 / 4) ≤ 11 / 4; norm_num
  have legit : Legit 8 (palette risingLessTone) W (11 / 4) := fun q hq hf b hcl l hl hn => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    obtain ⟨k, rfl⟩ := (hI l).1 hl
    obtain ⟨rfl, rfl⟩ := only_calls hf hcl
    rcases lead baseL (wide_of_near hn) with ⟨h, -⟩ | ⟨-, rfl⟩
    · norm_num at h
    · decide
  have R : Reading 8 (palette risingLessTone) W (11 / 4) := by
    refine ⟨⟨⟨⟨_, m 2, hf2, sub_eq_zero.1 ((ho 2 hf2).resolve_left fun h => absurd h.1 (by decide)).2⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b h h' => ?_⟩,
      fun q hq q' hq' hf hf' h h' => ?_⟩, .inl legit, ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      rcases ho j hf with ⟨rfl, h⟩ | ⟨-, h⟩
      · exact ⟨by rw [h, abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨_, calls⟩⟩
      · rw [h, abs_zero]; exact ⟨by norm_num, fun h' => absurd rfl h'⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain ⟨rfl, -⟩ := only_calls hf h
      obtain ⟨rfl, -⟩ := only_calls hf' h'
      rfl
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      obtain ⟨j', rfl⟩ := (hI q').1 hq'
      obtain rfl := only_off hf h
      obtain rfl := only_off hf' h'
      rfl
    · rintro Ξ' ⟨⟨-, near, -⟩, -⟩ -
      have h := (abs_le.1 (near _ (m 1) hf1).1).1
      unfold off at h
      simp only at h
      rw [show risingLessSeen 1 = 1 by decide, risingLess_rk1, r2, h1] at h
      linarith
  have rep : Reply 8 (palette risingLessTone) W (risingLessStart 1).1 1 (11 / 4) ((risingLessStart 1).1, 1 / 4) := by
    refine .inr ⟨fun h => h.2 legit, .inr ⟨fun h => h.2 ⟨7 / 2, baseR, _, m 7, near _ _ (sideR.leads hc), by decide, ?_⟩, ?_⟩⟩
    · show (0 : ℝ) - -(1 / 4) ≠ row (11 / 4) (rk (palette risingLessTone) (risingLessSeen 7))
      rw [show risingLessSeen 7 = 0 by decide, risingLess_rk0, r1]; norm_num
    · rw [risingLess_rk1, r2]; exact Prod.ext rfl (by norm_num)
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F1, .inl ⟨gate, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ', k, ⟨hs, k1, k2, ho, -⟩, -⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    have h1 := (sig_point (Ξ := Ξ') five8 odd8 hb (tm.onCol hf1) ho hf1 k1 k2).1
    have h2 : (risingLessStart j).1 = (sig 8 (palette risingLessTone).card b Ξ' (risingLessStart 1).1 k).1 := by
      have hs : lower (risingLessStart 1).2 risingLessStart j = sig 8 (palette risingLessTone).card b Ξ' (risingLessStart 1).1 k := hs
      exact (congrArg Prod.fst hs : (lower (risingLessStart 1).2 risingLessStart j).1 = _)
    rw [← h2, risingLess_start_home ⟨hb, wide_of_near hn⟩, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (risingLess_start_home ⟨hb, hw⟩)
  · rw [hT]; exact ⟨1, risingLess_mem 1, _, hW ▸ R⟩
  · rw [hT]; exact ⟨1, risingLess_mem 1, 11 / 4, hW ▸ R, hW ▸ rep⟩

/-- **The look of the first last step**: follower `1` goes to `0`, exactly `7/10` under the left leader. -/
theorem risingLess_look : RisingLessDest risingLessStart 1 (-(5 / 2), 0) := by
  obtain ⟨d, h1, -, Q, hQ⟩ := risingLess_dest risingLess_start_cells 1
  have h2 := h1 Q _ hQ (risingLess_step hQ)
  have h3 : ((risingLessStart 1).1, 1 / 4 + (risingLessStart 1).2) = ((-(5 / 2) : ℝ), (0 : ℝ)) := Prod.ext rfl (by show (1 / 4 : ℝ) + -(1 / 4) = 0; norm_num)
  rw [← h2, h3] at h1
  exact h1

/-! ## 5. The run -/

/-- The states up to the first last step: all robots are at their places of the start; only the leaders have other targets. -/
def RisingLessEarly (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop := ∃ L' R', q = risingLessState risingLessL₀ L' R' (-(1 / 4)) (-(1 / 4))
/-- The states from the first last step to the homecoming: the right leader has its old target, and the left one is at `7/10`; or the homecoming. -/
def RisingLessMid (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop :=
  (∃ L L' h h', (L = risingLessL₀ ∨ L = risingLessL₁) ∧ h ≤ 0 ∧ q = risingLessState L L' risingLessLow h h') ∨ q = risingLessState risingLessL₂ risingLessL₂ risingLessLow 0 0
/-- All states of the run up to the false start. -/
def RisingLessOpen (q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)) : Prop :=
  ∃ L L' R' h h', RisingLessSpot L ∧ h ≤ 0 ∧ ((L = risingLessL₀ ∧ h = -(1 / 4)) ∨ R' = risingLessLow) ∧ q = risingLessState L L' R' h h'

variable {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)}

theorem RisingLessEarly.opn (k : RisingLessEarly q) : RisingLessOpen q := by
  obtain ⟨L', R', rfl⟩ := k
  exact ⟨_, _, _, _, _, .inl rfl, by norm_num, .inl ⟨rfl, rfl⟩, rfl⟩
theorem RisingLessMid.opn (k : RisingLessMid q) : RisingLessOpen q := by
  rcases k with ⟨L, L', h, h', hL, h0, rfl⟩ | rfl
  · exact ⟨_, _, _, _, _, hL.imp id .inl, h0, .inr rfl, rfl⟩
  · exact ⟨_, _, _, _, _, .inr (.inr (.inl rfl)), le_rfl, .inr rfl, rfl⟩

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 risingLess_twice δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem risingLess_not_clean {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 2), Shows risingLessTone z 0 0 S → ¬ Sound 8 (palette risingLessTone) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) risingLessTone := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨risingLessTone j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- **No state of the run up to the false start is over.** -/
theorem risingLess_open (k : RisingLessOpen (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨L, L', R', h, h', hL, h0, hR, e⟩ := k
  have ex : plc r 1 0 t = st L BR h 0 0 0 0 0 := congrArg Prod.fst e
  have ey : tgt r 1 0 t = st L' R' h' 0 0 0 0 0 := congrArg Prod.snd e
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by rw [ex]; exact hL.cells
  rintro (hC | hS | hH)
  · rcases hR with ⟨rfl, -⟩ | rfl
    · exact risingLess_not_clean ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _) (fun S hV => risingLess_sees (.inl rfl) h0 (.inl rfl) 0 S hV) hC
    · refine risingLess_not_clean ex ey (fun i => if i = 7 then 1 else 0) (one_unit 7) (mix_one 7) (fun S hV => ?_) hC
      have hV : Shows risingLessTone (Function.update (st L BR h 0 0 0 0 0) 7 risingLessLow) 0 0 S := hV
      rw [(upd _ 0).1.2] at hV
      refine risingLess_blind (cells_st ⟨hL.nums.1, risingLess_low_ends⟩) ?_ h0 (.inl rfl) hV
      show 2 / 3 < L.2 - -1
      linarith [hL.nums.2.1]
  · have k : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 (sideL.leads hc)).1.1
    rw [ex] at k
    have k : offs (-(7 / 2)) L.1 = 2 / 5 := k
    rcases hL.nums.2.2 with k' | k' <;> rw [k'] at k <;> norm_num at k
  · obtain ⟨H, hA, -, hl⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rw [ex] at hA
    obtain ⟨a1, a2, -⟩ := risingLess_height hL hA
    rcases hR with ⟨-, rfl⟩ | rfl
    · norm_num at a2
    · have k := hl _ 7 (sideR.leads hc)
      have k1 : 0 ≤ offs (7 / 2) (tgt r 1 0 t 7).1 := k.1.1
      have k2 : (tgt r 1 0 t 7).2 = H + offs (7 / 2) (tgt r 1 0 t 7).1 / 4 := k.2
      rw [ey] at k1 k2
      have k1 : 0 ≤ offs (7 / 2) (7 / 2) := k1
      have k2 : (-1 : ℝ) = H + offs (7 / 2) (7 / 2) / 4 := k2
      linarith

/-- The followers' entries do not depend on the leaders. -/
theorem risingLess_same {A B A' B' : ℝ × ℝ} {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ} {g : Fin 8} (hg : g ≠ 0 ∧ g ≠ 7) : st A B a₁ a₂ a₃ a₄ a₅ a₆ g = st A' B' a₁ a₂ a₃ a₄ a₅ a₆ g := by
  have key : ∀ g : Fin 8, g ≠ 0 ∧ g ≠ 7 → g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 := by decide
  rcases key g hg with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [st_foll.1.1.trans st_foll.1.1.symm, st_foll.1.2.1.trans st_foll.1.2.1.symm, st_foll.1.2.2.trans st_foll.1.2.2.symm, st_foll.2.1.trans st_foll.2.1.symm, st_foll.2.2.1.trans st_foll.2.2.1.symm,
    st_foll.2.2.2.trans st_foll.2.2.2.symm]

/-- **There is no last step before the end of the early states.** -/
theorem risingLess_none (k : RisingLessEarly (plc r 1 0 t, tgt r 1 0 t)) (k' : RisingLessEarly (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  obtain ⟨L, R, e⟩ := k
  obtain ⟨L', R', e'⟩ := k'
  have ex : plc r 1 0 t = risingLessStart := congrArg Prod.fst e
  have ey' : tgt r 1 0 (t + 1) = st L' R' (-(1 / 4)) 0 0 0 0 0 := congrArg Prod.snd e'
  rintro (⟨g, ⟨hg, -, hne⟩, -⟩ | ⟨β, p, hp, -, -, hS, -⟩)
  · rw [ex] at hg hne
    rw [ey'] at hne
    exact hne (risingLess_same (risingLess_inner.1 hg))
  · rw [ex] at hp
    have hS : Snd risingLessTone (plc r 1 0 t) p := hS
    rw [ex] at hS
    refine risingLess_unsnd risingLess_start_cells ?_ ?_ ?_ hS
    · show (2 / 3 : ℝ) < 7 / 10 - 0; norm_num
    · show (-(1 / 4) : ℝ) ≤ 0; norm_num
    · rcases lead_or risingLess_start_cells hp with ⟨-, h⟩ | ⟨-, h⟩
      exacts [.inr h, .inl h]

end run

/-- **What is known of the run**: the first last step `t`, some look `σ₀` of the left leader at the homecoming, and its look `τ` at the false start. -/
structure RisingLessAt {δ : ℝ} (r : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells) (t σ₀ τ : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 risingLessTone risingLess_twice risingLessStart risingLess_start_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0
  start : plc r 1 0 0 = risingLessStart ∧ tgt r 1 0 0 = risingLessStart
  early : ∀ s ≤ t, RisingLessEarly (plc r 1 0 s, tgt r 1 0 s)
  now : (plc r 1 0 t, tgt r 1 0 t) = risingLessState risingLessL₀ risingLessL₁ risingLessLow (-(1 / 4)) (-(1 / 4))
  next : (plc r 1 0 (t + 1), tgt r 1 0 (t + 1)) = risingLessState risingLessL₀ risingLessL₁ risingLessLow (-(1 / 4)) 0
  looks : r.Looks t 1
  mid : ∀ s, t ≤ s → s ≤ σ₀ → RisingLessMid (plc r 1 0 s, tgt r 1 0 s)
  back : t < σ₀ ∧ r.Looks σ₀ 0 ∧ (plc r 1 0 σ₀, tgt r 1 0 σ₀) = risingLessState risingLessL₂ risingLessL₂ risingLessLow 0 0
  opn : ∀ s ≤ τ, RisingLessOpen (plc r 1 0 s, tgt r 1 0 s)
  false : σ₀ < τ ∧ r.Looks τ 0 ∧ (plc r 1 0 τ, tgt r 1 0 τ) = risingLessState risingLessL₃ risingLessL₃ risingLessLow 0 0

/-- **The run exists**, for every least move `0 < δ ≤ 1/4`. -/
theorem risingLess_run {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells) (t σ₀ τ : ℕ), RisingLessAt r t σ₀ τ := by
  have cR := risingLess_low_ends
  have s0 : RisingLessSpot risingLessL₀ := .inl rfl
  have s1 : RisingLessSpot risingLessL₁ := .inr (.inl rfl)
  have s2 : RisingLessSpot risingLessL₂ := .inr (.inr (.inl rfl))
  have s3 : RisingLessSpot risingLessL₃ := .inr (.inr (.inr rfl))
  have cy : ∀ {L : ℝ × ℝ} {h : ℝ}, RisingLessSpot L → Cells (st L risingLessLow h 0 0 0 0 0) (Equiv.refl _) := fun hL => cells_st ⟨hL.nums.1, cR⟩
  obtain ⟨r₀, g₀, m₀⟩ := init five8 risingLess_twice δ risingLessStart risingLess_start_cells
  -- the right leader dives, and will be stopped at `-1`
  obtain ⟨r₁, N₁, g₁, X₁, m₁, -⟩ : ∃ (r' : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells) (N' : ℕ), SevenLooseRun.Good r' ∧ Ext RisingLessEarly r₀ r' 0 N' ∧
      Norm risingLessTone (r'.state N') risingLessStart (st risingLessL₀ risingLessLow (-(1 / 4)) 0 0 0 0 0) ∧ True := by
    obtain ⟨β, b0, b1, e⟩ := frac (v := 0) (v' := -1) (w := -(25 / 4)) (by norm_num) (by norm_num) (by norm_num)
    have hz : risingLessLow = partWay (risingLessStart 7) (7 / 2, -(25 / 4)) β := by
      show _ = partWay ((7 / 2 : ℝ), (0 : ℝ)) _ β; rw [way_f, e]
    obtain ⟨r', N', a1, a2, a3, -⟩ := look_ext (O := RisingLessEarly) (i := 7) odd8 risingLess_two g₀ m₀ (st_ends.2.trans st_ends.2.symm) risingLess_dive (cell_r (by constructor <;> norm_num)) b0 b1 hz
      (.inr (by show δ ^ 2 ≤ Six.Service.sqDist ((7 / 2 : ℝ), (0 : ℝ)) (7 / 2, -1); unfold Six.Service.sqDist; simp only; nlinarith)) (upd _ 0).1.2 (cy s0) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
    exact ⟨r', N', a1, a2, a3, trivial⟩
  -- the left leader starts level outwards, and will be stopped at `1/4` outside
  obtain ⟨r₂, N₂, g₂, X₂, m₂, -⟩ : ∃ (r' : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells) (N' : ℕ), SevenLooseRun.Good r' ∧ Ext RisingLessEarly r₁ r' N₁ N' ∧
      Norm risingLessTone (r'.state N') risingLessStart (st risingLessL₁ risingLessLow (-(1 / 4)) 0 0 0 0 0) ∧ True := by
    obtain ⟨β, b0, b1, e, far⟩ := SevenLastManyRoot.wh' (δ := δ) (v := 7 / 10) (u := 0) (u' := -(1 / 4)) (w := -(1 / 2)) sideL hδ (by norm_num) (by linarith) (by norm_num)
    obtain ⟨r', N', a1, a2, a3, -⟩ := look_ext (O := RisingLessEarly) (i := 0) odd8 risingLess_two g₁ m₁ (st_ends.1.trans st_ends.1.symm) risingLess_leave (cell_l (endL ⟨le_rfl, by norm_num⟩)) b0 b1 e.symm far
      (upd _ 0).1.1 (cy s1) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
    exact ⟨r', N', a1, a2, a3, trivial⟩
  -- the first last step
  obtain ⟨r₃, N₃, g₃, X₃, m₃, t, t1, t2, tl, vt, vt', tall⟩ := look_ext (O := RisingLessMid) (i := 1) (d := (-(5 / 2), 0)) odd8 risingLess_two g₂ m₂ (st_foll.1.1.trans st_foll.1.1.symm) risingLess_look
    (cell_1 0) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.1.1 (cy s1) (.inl ⟨_, _, _, _, .inl rfl, by norm_num, rfl⟩) (.inl ⟨_, _, _, _, .inl rfl, by norm_num, rfl⟩)
  -- follower `1` arrives at `0`, the left leader at `1/4` outside
  obtain ⟨r₄, N₄, g₄, X₄, m₄⟩ := move_ext (O := RisingLessMid) (i := 1) odd8 g₃ m₃ zero_le_one le_rfl (.inl ⟨_, _, _, _, .inl rfl, by norm_num, rfl⟩)
    ((congrArg (Function.update _ 1) (part_one _ _)).trans (upd (0, 0) _).2.1.1) (s0.cells (h := 0)) (.inl ⟨_, _, _, _, .inl rfl, le_rfl, rfl⟩)
  obtain ⟨r₅, N₅, g₅, X₅, m₅⟩ := move_ext (O := RisingLessMid) (i := 0) odd8 g₄ m₄ zero_le_one le_rfl (.inl ⟨_, _, _, _, .inl rfl, le_rfl, rfl⟩)
    ((congrArg (Function.update _ 0) (part_one _ _)).trans (upd _ 0).1.1) (s1.cells (h := 0)) (.inl ⟨_, _, _, _, .inr rfl, le_rfl, rfl⟩)
  -- it goes straight down, and is stopped on the home line
  obtain ⟨r₆, N₆, g₆, X₆, m₆, -⟩ : ∃ (r' : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells) (N' : ℕ), SevenLooseRun.Good r' ∧ Ext RisingLessMid r₅ r' N₅ N' ∧
      Norm risingLessTone (r'.state N') (st risingLessL₁ BR 0 0 0 0 0 0) (st risingLessL₂ risingLessLow 0 0 0 0 0 0) ∧ True := by
    obtain ⟨β, b0, b1, e, far⟩ := SevenLastManyRoot.wv' (δ := δ) (b := -(7 / 2)) (u := -(1 / 4)) (v := 7 / 10) (v' := 1 / 16) (w := -6) hδ (by norm_num) (by linarith) (by norm_num)
    obtain ⟨r', N', a1, a2, a3, -⟩ := look_ext (O := RisingLessMid) (i := 0) odd8 risingLess_two g₅ m₅ (st_ends.1.trans st_ends.1.symm) risingLess_down (cell_l (endL ⟨by norm_num, by norm_num⟩)) b0 b1 e.symm far
      (upd _ 0).1.1 (cy s2) (.inl ⟨_, _, _, _, .inr rfl, le_rfl, rfl⟩) (.inl ⟨_, _, _, _, .inr rfl, le_rfl, rfl⟩)
    exact ⟨r', N', a1, a2, a3, trivial⟩
  obtain ⟨r₇, N₇, g₇, X₇, m₇⟩ := move_ext (O := RisingLessMid) (i := 0) odd8 g₆ m₆ zero_le_one le_rfl (.inl ⟨_, _, _, _, .inr rfl, le_rfl, rfl⟩)
    ((congrArg (Function.update _ 0) (part_one _ _)).trans (upd _ 0).1.1) (s2.cells (h := 0)) (.inr rfl)
  -- the homecoming
  obtain ⟨r₈, N₈, g₈, X₈, m₈, σ₀, c1, c2, cl, vc, -, call⟩ := look_ext (O := RisingLessOpen) (i := 0) odd8 risingLess_two g₇ m₇ (st_ends.1.trans st_ends.1.symm) risingLess_back (cell_l s3.nums.1) zero_le_one le_rfl (part_one _ _).symm (.inl rfl)
    (upd _ 0).1.1 (cy s3) ⟨_, _, _, _, _, s2, le_rfl, .inr rfl, rfl⟩ ⟨_, _, _, _, _, s2, le_rfl, .inr rfl, rfl⟩
  obtain ⟨r₉, N₉, g₉, X₉, m₉⟩ := move_ext (O := RisingLessOpen) (i := 0) odd8 g₈ m₈ zero_le_one le_rfl ⟨_, _, _, _, _, s2, le_rfl, .inr rfl, rfl⟩
    ((congrArg (Function.update _ 0) (part_one _ _)).trans (upd _ 0).1.1) (s3.cells (h := 0)) ⟨_, _, _, _, _, s3, le_rfl, .inr rfl, rfl⟩
  -- the false start
  obtain ⟨d, hd, cd, -⟩ := risingLess_dest (s3.cells (h := 0)) 0
  obtain ⟨r', N', g', X', -, τ, f1, f2, fl, vf, -, fall⟩ := look_ext (O := fun _ => True) (i := 0) (z := d) odd8 risingLess_two g₉ m₉ (st_ends.1.trans st_ends.1.symm) hd cd zero_le_one le_rfl (part_one _ _).symm (.inl rfl)
    rfl (fun j => by
      by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; exact cd
      · rw [Function.update_of_ne hj]; exact cy s3 j) trivial trivial
  obtain ⟨r, hr, hs, he⟩ := fair_run g' N'
  -- the parts, seen in the last run
  have T : ∀ {O : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop} {a a' : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells} {M M' : ℕ}, Ext O a a' M M' → Ext (fun _ => True) a a' M M' :=
    fun h => h.mono fun _ _ => trivial
  have Y9 := T X'
  have Y8 := (T X₉).trans Y9
  have Y7 := (T X₈).trans Y8
  have Y6 := (T X₇).trans Y7
  have Y5 := (T X₆).trans Y6
  have Y4 := (T X₅).trans Y5
  have Y3 := (T X₄).trans Y4
  have Y2 := (T X₃).trans Y3
  have Y1 := (T X₂).trans Y2
  have l1 := X₁.le; have l2 := X₂.le; have l3 := X₃.le; have l4 := X₄.le; have l5 := X₅.le; have l6 := X₆.le; have l7 := X₇.le; have l8 := X₈.le; have l9 := X₉.le; have l10 := X'.le
  have V : ∀ s ≤ N', (plc r 1 0 s, tgt r 1 0 s) = vis (r'.state s) := fun s h => by rw [← hs s h]; rfl
  have LK : ∀ {s i}, s < N' → r'.Looks s i → r.Looks s i := fun h hl => ⟨(he _ h).trans hl.1, by rw [hs _ h.le]; exact hl.2⟩
  have vt : (plc r 1 0 t, tgt r 1 0 t) = risingLessState risingLessL₀ risingLessL₁ risingLessLow (-(1 / 4)) (-(1 / 4)) := by rw [V t (by omega), Y3.old t (by omega)]; exact vt
  have vt' : (plc r 1 0 (t + 1), tgt r 1 0 (t + 1)) = risingLessState risingLessL₀ risingLessL₁ risingLessLow (-(1 / 4)) 0 := by rw [V _ (by omega), Y3.old _ (by omega)]; exact vt'
  have vc : (plc r 1 0 σ₀, tgt r 1 0 σ₀) = risingLessState risingLessL₂ risingLessL₂ risingLessLow 0 0 := by rw [V _ (by omega), Y8.old _ (by omega)]; exact vc
  have vf : (plc r 1 0 τ, tgt r 1 0 τ) = risingLessState risingLessL₃ risingLessL₃ risingLessLow 0 0 := by rw [V _ (by omega)]; exact vf
  have early : ∀ s ≤ t, RisingLessEarly (plc r 1 0 s, tgt r 1 0 s) := fun s h => by
    rw [V s (by omega)]
    rcases le_total s N₁ with h1 | h1
    · rw [Y1.old s h1]; exact X₁.ok s (Nat.zero_le _) h1
    rcases le_total s N₂ with h2 | h2
    · rw [Y2.old s h2]; exact X₂.ok s h1 h2
    · rw [Y3.old s (by omega), tall s h2 h]; exact ⟨_, _, rfl⟩
  have mid : ∀ s, t ≤ s → s ≤ σ₀ → RisingLessMid (plc r 1 0 s, tgt r 1 0 s) := fun s h h' => by
    rw [V s (by omega)]
    rcases le_total s N₃ with h3 | h3
    · rw [Y3.old s h3]; exact X₃.ok s (by omega) h3
    rcases le_total s N₄ with h4 | h4
    · rw [Y4.old s h4]; exact X₄.ok s h3 h4
    rcases le_total s N₅ with h5 | h5
    · rw [Y5.old s h5]; exact X₅.ok s h4 h5
    rcases le_total s N₆ with h6 | h6
    · rw [Y6.old s h6]; exact X₆.ok s h5 h6
    rcases le_total s N₇ with h7 | h7
    · rw [Y7.old s h7]; exact X₇.ok s h6 h7
    · rw [Y8.old s (by omega), call s h7 h']; exact .inr rfl
  have opn : ∀ s ≤ τ, RisingLessOpen (plc r 1 0 s, tgt r 1 0 s) := fun s h => by
    rcases le_total s t with h1 | h1
    · exact (early s h1).opn
    rcases le_total s σ₀ with h2 | h2
    · exact (mid s h1 h2).opn
    rw [V s (by omega)]
    rcases le_total s N₈ with h8 | h8
    · rw [Y8.old s h8]; exact X₈.ok s (by omega) h8
    rcases le_total s N₉ with h9 | h9
    · rw [Y9.old s h9]; exact X₉.ok s h8 h9
    · rw [fall s h9 h]; exact ⟨_, _, _, _, _, s3, le_rfl, .inr rfl, rfl⟩
  obtain ⟨D₀, e0⟩ := even_run odd8 risingLess_two hδ hr
  have e0 : plc r 1 0 0 = risingLessStart := e0
  have xt : plc r 1 0 t = risingLessStart := congrArg Prod.fst vt
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads risingLess_start_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or risingLess_start_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 :=
    ⟨D, (framed_points five8 risingLess_start_cells).isFrame, fun s h => risingLess_open (opn s (by omega))⟩
  exact ⟨r, t, σ₀, τ, hr, D, ⟨e0, O.idle.trans e0⟩, early, vt, vt', LK (by omega) (Y3.looks (by omega) tl), mid, ⟨by omega, LK (by omega) (Y8.looks (by omega) cl), vc⟩, opn, by omega, LK f2 fl, vf⟩

/-! ## 6. The run is in the residual -/

section event

variable {δ : ℝ} {r : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells} {t σ₀ τ σ T : ℕ}

theorem RisingLessAt.x (k : RisingLessAt r t σ₀ τ) : plc r 1 0 t = risingLessStart := congrArg Prod.fst k.now
theorem RisingLessAt.y (k : RisingLessAt r t σ₀ τ) : tgt r 1 0 t = st risingLessL₁ risingLessLow (-(1 / 4)) 0 0 0 0 0 := congrArg Prod.snd k.now
theorem RisingLessAt.y' (k : RisingLessAt r t σ₀ τ) : tgt r 1 0 (t + 1) = st risingLessL₁ risingLessLow 0 0 0 0 0 0 := congrArg Prod.snd k.next
theorem RisingLessAt.fo (k : RisingLessAt r t σ₀ τ) {j : Fin 8} : Fo r 1 0 j ↔ j ≠ 0 ∧ j ≠ 7 := by
  show Inner 8 (plc r 1 0 0 j).1 ↔ _
  rw [k.start.1]; exact risingLess_inner

/-- **The run is open up to the false start.** -/
theorem RisingLessAt.isOpen (k : RisingLessAt r t σ₀ τ) : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 τ :=
  ⟨k.duo, (framed_points five8 risingLess_start_cells).isFrame, fun s h => risingLess_open (k.opn s h)⟩

theorem RisingLessAt.rooted (k : RisingLessAt r t σ₀ τ) : RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 := by
  refine SevenLastOutsideOld.restRooted_rest k.duo (by show 6 ≤ 8; norm_num) (k.start.2.trans k.start.1.symm) ?_
  rw [k.start.1]
  exact ⟨by rw [offs_r]; show (7 / 2 : ℝ) - 7 / 2 ≤ 0; norm_num, by show offs _ risingLessL₀.1 ≤ 0; rw [offs_pt sideL, neg_zero]⟩

theorem RisingLessAt.first (k : RisingLessAt r t σ₀ τ) : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => risingLess_none (k.early s h.le) (k.early (s + 1) h)

theorem RisingLessAt.called (k : RisingLessAt r t σ₀ τ) : SevenLooseCut.Called r 1 0 t (1 : Fin 8) := by
  refine ⟨by rw [k.x]; exact risingLess_inner.2 (by decide), k.looks, ?_⟩
  rw [k.x, k.y']
  intro h
  have h : (0 : ℝ) = -(1 / 4) := congrArg Prod.snd h
  norm_num at h

theorem RisingLessAt.last (k : RisingLessAt r t σ₀ τ) : LastStep r 1 0 t :=
  .inl ⟨1, k.called, fun β p hp => by rw [k.x] at hp ⊢; exact risingLess_start_home hp⟩

/-- The rows under the height `5/2`: `1` for the first colour, `0` for the second one. -/
theorem risingLess_row {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : rowOf risingLessTone (5 / 2) j = if j = 1 then 1 else 0 := by
  unfold rowOf
  by_cases h : j = 1
  · subst h; rw [show risingLessTone 1 = 0 by decide, risingLess_rk0, r1, ite_eq_left rfl]; norm_num
  · rw [risingLess_foll hj h, risingLess_rk1, r2, ite_eq_right h]; norm_num

/-- Follower `1` is `5/4` under its true row; the others are on theirs. -/
theorem risingLess_gap {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : gap risingLessTone risingLessStart (5 / 2) j = if j = 1 then -(5 / 4) else 0 := by
  unfold gap
  rw [risingLess_row hj]
  by_cases h : j = 1
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; show (-(1 / 4) : ℝ) - 1 = _; norm_num
  · rw [ite_eq_right h, ite_eq_right h, (risingLess_others hj).1 h, sub_zero]

/-- What follower `1` reads: the height `5/2`, and the colour `1`, which is not its own. -/
theorem risingLess_views : Views risingLessTone risingLessStart 1 1 (5 / 2) := by
  have e : (risingLessStart 1).2 - row (5 / 2) (rk (palette risingLessTone) 1) = -(1 / 4) := by rw [risingLess_rk1, r2]; show (-(1 / 4) : ℝ) - _ = _; norm_num
  refine ⟨risingLess_mem 1, fun f hf h => ?_, ?_⟩
  · rw [risingLess_gap (risingLess_isfoll h), ite_eq_right hf, abs_zero]; exact ⟨by norm_num, fun k => absurd rfl k⟩
  · rw [e]
    exact ⟨by rw [abs_neg, abs_of_pos (by norm_num)], fun _ => ⟨-(7 / 2), 0, sideL.leads risingLess_start_cells, by decide,
      .inl ⟨by norm_num, by show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num⟩, fun i _ hf _ => (risingLess_others (risingLess_isfoll hf)).2⟩⟩

theorem RisingLessAt.reads (k : RisingLessAt r t σ₀ τ) : Reads r 1 0 t (5 / 2) := .inl ⟨1, 1, k.called, by rw [k.x]; exact risingLess_views⟩

/-- **A foreign colour is read.** -/
theorem RisingLessAt.foreign (k : RisingLessAt r t σ₀ τ) : Foreign r 1 0 (5 / 2) t := by
  refine ⟨1, 1, k.called, by rw [k.x]; exact risingLess_views, by show (1 : Fin 2) ≠ risingLessTone 1; decide, ?_⟩
  rw [k.x]
  show 1 / 2 < |gap risingLessTone risingLessStart (5 / 2) 1|
  rw [risingLess_gap (by decide), ite_eq_left rfl, abs_neg, abs_of_pos (by norm_num)]; norm_num

/-- **The boundary event**, of the second kind, at the first last step: the left leader is `7/10` above the row `0`, to which follower `1` is lifted from `-1/4`. -/
theorem RisingLessAt.brim (k : RisingLessAt r t σ₀ τ) : RisingHueBrim r 1 0 (7 / 2) (-(7 / 2)) 7 0 1 1 (5 / 2) t := by
  have e : row (5 / 2) (rk (palette risingLessTone) 1) = 0 := by rw [risingLess_rk1, r2]; norm_num
  have hl := risingLess_start_home (sideL.leads risingLess_start_cells)
  refine ⟨⟨k.fo.2 (by decide), k.looks⟩, ⟨by rw [k.x]; rfl, by rw [k.x]; exact hl⟩, ⟨?_, by rw [k.y, k.x, st_ends.1, show risingLessStart 0 = risingLessL₀ from st_ends.1]; rfl⟩, by rw [k.x]; exact risingLess_views, .inr (by decide), ?_, .inr ?_⟩
  · rw [k.y]; show 0 < offs _ risingLessL₁.1; rw [offs_pt sideL]; norm_num
  · rw [k.x]; show (-(1 / 4) : ℝ) + 3 / 4 < 7 / 10; norm_num
  · rw [k.x, k.y']
    show row (5 / 2) (rk (palette risingLessTone) 1) + 1 / 2 < 7 / 10 ∧ (7 / 10 : ℝ) ≤ row (5 / 2) (rk (palette risingLessTone) 1) + 3 / 4 ∧ (7 / 10 : ℝ) ≤ 0 + 3 / 4 ∧ (0 : ℝ) ≤ row (5 / 2) (rk (palette risingLessTone) 1)
    rw [e]; norm_num

/-- **The step is in the residual `OutLess`.** -/
theorem RisingLessAt.outLess (k : RisingLessAt r t σ₀ τ) : OutLess r 1 0 (7 / 2) (-(7 / 2)) 7 0 (5 / 2) t := by
  have x0 : (plc r 1 0 t 0).2 = 7 / 10 := by rw [k.x]; rfl
  have on : ∀ {j : Fin 8}, OnRow r 1 0 (7 / 2) (-(7 / 2)) 7 0 (5 / 2) t j → (j ≠ 0 ∧ j ≠ 7) ∧ j ≠ 1 := fun {j} hj => by
    obtain ⟨⟨hi, -⟩, hg⟩ := hj
    rw [k.x] at hi hg
    have hj := risingLess_inner.1 hi
    have hg : gap risingLessTone risingLessStart (5 / 2) j = 0 := hg
    refine ⟨hj, fun h => ?_⟩
    rw [risingLess_gap hj, ite_eq_left h] at hg; norm_num at hg
  have sturdy : ∀ {j : Fin 8}, Sturdy r 1 0 (5 / 2) t j → (j ≠ 0 ∧ j ≠ 7) ∧ j ≠ 1 := fun {j} hj => by
    obtain ⟨hi, hg, -⟩ := hj
    rw [k.x] at hi hg
    have hj := risingLess_inner.1 hi
    have hg : |gap risingLessTone risingLessStart (5 / 2) j| ≤ 1 / 4 := hg
    refine ⟨hj, fun h => ?_⟩
    rw [risingLess_gap hj, ite_eq_left h, abs_neg, abs_of_pos (by norm_num)] at hg; norm_num at hg
  have hue : ∀ {j j' : Fin 8}, ((j ≠ 0 ∧ j ≠ 7) ∧ j ≠ 1) → ((j' ≠ 0 ∧ j' ≠ 7) ∧ j' ≠ 1) → risingLessTone j = risingLessTone j' := fun h h' => (risingLess_foll h.1 h.2).trans (risingLess_foll h'.1 h'.2).symm
  have A : OutLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 (5 / 2) t := by
    refine ⟨k.brim.out.1, k.brim.out.2, by show (plc r 1 0 t 0).2 ≤ _; rw [x0]; norm_num, ⟨(1 : Fin 8), by rw [k.x]; exact risingLess_inner.2 (by decide), k.brim.low⟩, ?_, .inl (.inl k.foreign)⟩
    rintro ⟨j, _, -, hk⟩
    obtain ⟨h1, h2⟩ := hk j (.inl rfl)
    have hj := on h1
    have e : rowOf risingLessTone (5 / 2) j = 0 := by rw [risingLess_row hj.1, ite_eq_right hj.2]
    rcases h2 with h2 | h2
    · have h2 := h2 (1 : Fin 8) (by rw [k.x]; exact risingLess_inner.2 (by decide))
      rw [k.x] at h2
      have h2 : rowOf risingLessTone (5 / 2) j ≤ -(1 / 4) := h2
      rw [e] at h2; norm_num at h2
    · have h2 : rowOf risingLessTone (5 / 2) j + 3 / 4 < (plc r 1 0 t 0).2 := h2
      rw [e, x0] at h2; norm_num at h2
  refine ⟨⟨A, .inl k.foreign, .inl (.inr ⟨fun u u' hu hu' => hue (sturdy hu) (sturdy hu'), fun f hf _ => ?_⟩)⟩, .inr (.inl ⟨?_, fun g g' hg hg' => hue (on hg.1) (on hg'.1), .inl fun g v hg hv B => ?_⟩)⟩
  · show (plc r 1 0 t 0).2 - 3 / 4 ≤ (plc r 1 0 t f).2
    have hj := sturdy hf
    rw [x0, k.x, (risingLess_others hj.1).1 hj.2]; norm_num
  · rw [k.y, offs_r]; show (0 : ℝ) ≤ 7 / 2 - 7 / 2; norm_num
  · have hj := on hg.1
    have B : SevenLastHomeOutFar.Beyond (rowOf risingLessTone (5 / 2) g) (plc r 1 0 t v).2 (tgt r 1 0 t v).2 := B
    rw [risingLess_row hj.1, ite_eq_right hj.2] at B
    rw [k.x] at hv B
    have hv := risingLess_inner.1 hv
    have e : (risingLessStart v).2 = -(1 / 4) ∨ (risingLessStart v).2 = 0 := by
      by_cases h : v = 1
      · subst h; exact .inl rfl
      · exact .inr ((risingLess_others hv).1 h)
    rcases B with ⟨B, -⟩ | ⟨B, -⟩ <;> rcases e with e | e <;> rw [e] at B <;> norm_num at B

/-- **The homecoming**: the first look `σ` of the left leader at a homecoming after `t`. -/
theorem RisingLessAt.home (k : RisingLessAt r t σ₀ τ) : ∃ σ, t < σ ∧ σ ≤ σ₀ ∧ r.Looks σ 0 ∧ (plc r 1 0 σ, tgt r 1 0 σ) = risingLessState risingLessL₂ risingLessL₂ risingLessLow 0 0 ∧
    ∀ v, t ≤ v → v < σ → r.Looks v 0 → ¬ ∃ H, HomeX (plc r 1 0 v) H := by
  have ex : ∃ σ, t ≤ σ ∧ r.Looks σ 0 ∧ ∃ H, HomeX (plc r 1 0 σ) H :=
    ⟨σ₀, k.back.1.le, k.back.2.1, 0, by rw [show plc r 1 0 σ₀ = _ from congrArg Prod.fst k.back.2.2]; exact risingLess_home⟩
  obtain ⟨σ, ⟨a1, a2, H, a3⟩, amin⟩ : ∃ σ, (t ≤ σ ∧ r.Looks σ 0 ∧ ∃ H, HomeX (plc r 1 0 σ) H) ∧ ∀ v < σ, ¬ (t ≤ v ∧ r.Looks v 0 ∧ ∃ H, HomeX (plc r 1 0 v) H) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun v hv => Nat.find_min ex hv⟩
  have le : σ ≤ σ₀ := not_lt.1 fun h => amin σ₀ h ⟨k.back.1.le, k.back.2.1, 0, by rw [show plc r 1 0 σ₀ = _ from congrArg Prod.fst k.back.2.2]; exact risingLess_home⟩
  refine ⟨σ, lt_of_le_of_ne a1 ?_, le, a2, ?_, fun v v1 v2 v3 v4 => amin v v2 ⟨v1, v3, v4⟩⟩
  · rintro rfl
    rw [k.x] at a3
    exact risingLess_no_home (.inl rfl) ⟨H, a3⟩
  · rcases k.mid σ a1 le with ⟨L, L', h, h', hL, -, e⟩ | e
    · rw [show plc r 1 0 σ = _ from congrArg Prod.fst e] at a3
      exact absurd ⟨H, a3⟩ (risingLess_no_home hL)
    · exact e

/-- **The false start** at `τ`: the left leader looks with a sound view, both leaders are on their base points at `0`, all followers are at `0`, and the right leader still has its old target straight below. -/
theorem RisingLessAt.falseStart (k : RisingLessAt r t σ₀ τ) : FalseStart r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 τ := by
  have ex : plc r 1 0 τ = st risingLessL₃ BR 0 0 0 0 0 0 := congrArg Prod.fst k.false.2.2
  have ey : tgt r 1 0 τ = st risingLessL₃ risingLessLow 0 0 0 0 0 0 := congrArg Prod.snd k.false.2.2
  refine ⟨⟨k.false.2.1, ?_⟩, fun f _ => ?_, by rw [ex]; rfl, ?_, by rw [ey]; rfl, by rw [ey]; show (-1 : ℝ) < 0; norm_num⟩
  · show Snd risingLessTone (plc r 1 0 τ) 0
    rw [ex]; exact risingLess_snd
  · rw [ex]
    have all : ∀ j : Fin 8, (st risingLessL₃ BR 0 0 0 0 0 0 j).2 = 0 := fun j => by fin_cases j <;> rfl
    exact all f
  · rw [ex]; show SevenLastManyRoot.pt _ _ _ = _; rw [pt_L, add_zero]

/-- **The run is in the residual** `RisingLessBack`, hence in `RisingHueBack`, for every `T ≥ τ`: the first last step is the boundary event, and the left leader is then called home with all followers at rest, before the right leader has looked. -/
theorem RisingLessAt.residual (k : RisingLessAt r t σ₀ τ) (hT : τ ≤ T) : ∃ σ, t < σ ∧ σ < τ ∧ SevenLastHomeOutBack.Called r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ AllAt r 1 0 0 σ ∧
    SomeFalse r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ τ ∧ RisingLessBack r 1 0 (7 / 2) (-(7 / 2)) 7 0 (5 / 2) t T := by
  have D := k.duo
  obtain ⟨σ, s1, s2, sl, e, calm⟩ := k.home
  have sτ : σ < τ := s2.trans_lt k.false.1
  have ex : plc r 1 0 σ = st risingLessL₂ BR 0 0 0 0 0 0 := congrArg Prod.fst e
  have ey : tgt r 1 0 σ = st risingLessL₂ risingLessLow 0 0 0 0 0 0 := congrArg Prod.snd e
  have foll : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → (plc r 1 0 σ j).2 = 0 ∧ (tgt r 1 0 σ j).2 = 0 := fun j hj => by
    rw [ex, ey]
    fin_cases j <;> first | exact absurd rfl hj.1 | exact absurd rfl hj.2 | exact ⟨rfl, rfl⟩
  have A : AllAt r 1 0 0 σ := fun j hj => foll j (k.fo.1 hj)
  have C : SevenLastHomeOutBack.Called r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ := by
    refine ⟨by rw [ex]; exact risingLess_home, sl, by rw [ex]; show 0 < offs _ risingLessL₂.1; rw [offs_pt sideL]; norm_num,
      .inr ⟨fun f hf => (foll f (k.fo.1 hf)).2, by rw [ex]; rfl, ?_, .inl ⟨(1 : Fin 8), (2 : Fin 8), k.fo.2 (by decide), k.fo.2 (by decide), by show risingLessTone 1 ≠ risingLessTone 2; decide⟩⟩⟩
    rw [ey]
    intro h
    have h : (-1 : ℝ) = 0 := congrArg Prod.snd h
    norm_num at h
  -- the right leader does not look between `t` and `σ`
  have ne : ¬ r.EpochsBetween 3 t σ := by
    rintro ⟨u, ⟨-, hu⟩, hE⟩
    obtain ⟨a, b, a1, a2, a3, a4, -⟩ := hu (7 : Fin 8)
    have hu := epochs_le hE
    have h := (D.look a4).1
    have h7 : (plc r 1 0 a 7).2 = 0 ∧ (tgt r 1 0 a 7).2 = -1 := by
      rcases k.mid a a1 (by omega) with ⟨L, L', h, h', -, -, e⟩ | e <;>
        exact ⟨by rw [show plc r 1 0 a = _ from congrArg Prod.fst e]; rfl, by rw [show tgt r 1 0 a = _ from congrArg Prod.snd e]; rfl⟩
    rw [h, h7.1] at h7
    norm_num at h7
  have F : ∀ {T'}, τ ≤ T' → SomeFalse r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ T' := fun h => ⟨τ, sτ.le, h, .inl k.falseStart⟩
  exact ⟨σ, s1, sτ, C, A, F le_rfl, k.outLess, t, σ, ⟨le_rfl, s1, sτ.le.trans hT⟩, k.brim.rise D, .inl ⟨⟨0, .inr ⟨C, A, .inl (F hT)⟩⟩, calm, ne⟩⟩

end event

/-- **`RisingHueBrim` together with `OutLess` at the first last step, with a homecoming and a false start after it** (eight robots, two colours, any least move `0 < δ ≤ 1/4`): an admitted run from rest in a frame, and times `t < σ < τ`.  No state up to `τ` is over, and `t` is the first last step.  At `t` both leaders
are on their base columns, `5/2` is read, and the look of follower `1` is a `RisingHueBrim`, in `OutLess`; it is lifted from `-1/4` to `0`, and all other followers rest at `0`.  At `σ` the left leader is called home on the height `0` with all followers at rest there, and `τ` is a false start on this height.  The run is in the residual
of `risingLess_over_or_home`, and in that of `risingHue_over_or_home`, for every `T ≥ τ`. -/
theorem risingLess_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : ∃ (r : Run five8 risingLess_twice δ risingLessStart risingLess_start_cells) (t σ τ : ℕ), (t < σ ∧ σ < τ) ∧
    EAdmitted (axesAt δ) (team five8 risingLessTone risingLess_twice risingLessStart risingLess_start_cells).1 r ∧ Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 τ ∧
    RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t ∧
    (plc r 1 0 t = risingLessStart ∧ tgt r 1 0 t = st risingLessL₁ risingLessLow (-(1 / 4)) 0 0 0 0 0 ∧ tgt r 1 0 (t + 1) = st risingLessL₁ risingLessLow 0 0 0 0 0 0) ∧
    Reads r 1 0 t (5 / 2) ∧ OutLess r 1 0 (7 / 2) (-(7 / 2)) 7 0 (5 / 2) t ∧ RisingHueBrim r 1 0 (7 / 2) (-(7 / 2)) 7 0 1 1 (5 / 2) t ∧
    SevenLastHomeOutBack.Called r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ AllAt r 1 0 0 σ ∧ FalseStart r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 τ ∧
    ∀ T ≥ τ, RisingLessHome r 1 0 (7 / 2) (-(7 / 2)) 7 0 t T ∧ RisingHueHome r 1 0 (7 / 2) (-(7 / 2)) 7 0 t T := by
  obtain ⟨r, t, σ₀, τ, k⟩ := risingLess_run hδ hδ'
  obtain ⟨σ, s1, s2, C, A, -, -⟩ := k.residual le_rfl
  refine ⟨r, t, σ, τ, ⟨s1, s2⟩, k.adm, k.isOpen, k.rooted, k.first, k.last, ⟨k.x, k.y, k.y'⟩, k.reads, k.outLess, k.brim, C, A, k.falseStart, fun T hT => ?_⟩
  obtain ⟨-, -, -, -, -, -, B⟩ := k.residual hT
  have R : RisingLessHome r 1 0 (7 / 2) (-(7 / 2)) 7 0 t T := ⟨5 / 2, k.reads, .inl B⟩
  exact ⟨R, R.older⟩

end SevenLastHomeOutRisingLess
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
