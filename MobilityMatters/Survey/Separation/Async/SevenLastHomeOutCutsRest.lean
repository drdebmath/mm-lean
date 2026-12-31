module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutCutsLast

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: the residual `CutsLast` is cut to `CutsRest`

Hub task 7950, after 7933 (`SevenLastHomeOutCutsLast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: of item (1) of the task the case "`l'` at its end with an old target outside" is cut, not closed; "`l'` at rest" and items (2) and (3) are open.
`CutsRest` is not shown to end, nor shown to be impossible, also with exactly two colours.

A follower `f` is called **shielded** from the leader `p` with base `β` if another follower with the colour of `p` is nearer to `β` than `f` (`CutsRestShield`).  This depends only on the columns and colours, so it never changes.  Each follower of the half of `l'`
is shielded from `l` as soon as some follower of the half of `l` has the colour of `l` (`cutsRest_shield`).

## Results

In 1 and 2, `l'` is exactly at its end `(b', H)` with an old target outside, not above `H`.

1. **`cutsRest_high_ends`**: one follower of the half of `l'` is at `H` or higher, with its target, and is shielded from `l`: over in time.  Nothing is asked of any other robot.
2. **`cutsRest_low_ends`**: one follower of the half of `l'` rests `5/4` or more below `H` and is shielded from both leaders; the target of `l'` is less than `1/2` below `H`, and `l` does not go in: over in time.  Nothing is asked of the other followers.
3. **`CutsRest`**, a condition on one state: `CutsLast` (a field, so the containment holds by definition); `high`: if `l'` is at its end with its target outside, a follower of its half on `H` that is shielded from `l` has its target below `H`; `rest`: in the same case
   no follower of its half that is shielded from both leaders rests.  `cutsRest_of`: `CutsLast` is over in time, or it is `CutsRest` at the same time.
4. **`cutsRest_rising`, `cutsRest_rising_two`**: from `Rising`, over in time, or a `Reunion` or `CutsRest`; with exactly two colours only `CutsRest`.
5. **The residual** (`cutsRest_over_or_home`): `cutsLast_over_or_home` with `CutsRest` in place of `CutsLast`.  It is contained in the old one (`CutsRestHome.last`).

**What is smaller.**  `cutsLast_ends` needed two followers that rest in the half of `l'`, one on `H` and one on its row.  Here one shielded follower is enough.  The states taken out are those of `CutsLast` in which `l'` is at its end with its target outside, and a follower
of its half rests and is shielded (on `H`: from `l`; on its row: from both), or is on `H` and shielded from `l` with a target above `H`.  In an open run no state is over, so these are not states that are over already.  No run that reaches one of them is given, and it is not
shown that one exists.

## Why

* **While `l'` stays at its end** (`cutsRest_look`) its half gets no call, since `l'` is at no signal point.  In a homecoming, and while `l` is outside, followers stay.  There is left a look with both leaders on their base columns, in which the follower reads rows under some
  height `X` and takes some colour `a` for its own (`cutsRest_view`).
* **Who moves then.**  By the rule, a follower that is off the row of `a`, or that gives a last signal, is the nearest one of the colour `a` to a leader of colour `a`.  So a follower that is shielded from both leaders is exactly on its row and stays, whatever the
  others do (`cutsRest_shut`).
* **A follower at `H` or higher, shielded from `l`** (`cutsRest_high`) could only call `l'`, which is in its own half.  So it is not above the row of `a`.  It gives a last signal only if `l'` is not on the row of `a`, but at `X` or exactly on another row.  `l'` is not above the
  follower, so that row is a lower one, `1` or more below the row of `a`, and the last signal, `1/4` deep, stays above `H`.
* **When `l'` leaves**, it is outside and not above `H`.  In 1 no homecoming can come any more, as it would need `l'` above the follower (`CutsRestAbove.next`); once the follower rests, `out_ends` applies at its height.  In 2 `l'` is more than `3/4` above a follower that
  rests, and `l` does not go in (`cutsRest_outward`): `high_ends`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with `ht : t ≤ T` where it is named.  *Eight* is `n8 : 8 ≤ n`.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot), `hN`, `hJ` (lower bounds for `N`, `J`).  *Epochs* is `hE`, the number of epochs that is named in the last column.  *End* is `pl` (`l'` is at `(b', H)`) and `P0` (its target is outside and not above `H`).
*View* is `h : Team`, `ho` (`n` is even), `hi` (`i` is a follower), `hT` (a look of `i`), `home` (both leaders on their base columns).

| Statement | Hypotheses | Status |
|---|---|---|
| **`cutsRest_over_or_home`** | Duo, Eight, `hF : IsFrame`, Low, `K : RestRooted` at `s`, `st : s ≤ t`, `first` (no last step from `s` on before `t`), `St : LastStep` at `t`, `home`, `home'` (both leaders exactly on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs | PROVED: over in time, or `CutsRestHome` for one of the two leaders; `cutsRestHomeEpochs` |
| `CutsRestHome.last`, `CutsRestOut.last`, `CutsRestLeaves.last` | `h`, the new residual | PROVED: contained in `CutsLastHome`, `CutsLastOut`, `CutsLastLeaves` |
| `cutsRestOut_of` | `h : CutsLastOut` up to `T₁`, Open, Eight, Low, Epochs from `T₁` | PROVED: `CutsRestOut`; `1 + (1 + goneEpochs)` |
| `cutsRestLeaves_of` | `h : CutsLastLeaves` up to `T₁`, Open, Eight, Low, Epochs from `T₁` | PROVED: `CutsRestLeaves`; `1 + (1 + goneEpochs)` |
| **`cutsRest_rising_two`** | Open, Eight, `h2` (exactly two colours), Low, `h : Rising` at `s`, Epochs | PROVED: `CutsRest` at some `u`; `cutsRestRisingEpochs` |
| **`cutsRest_rising`** | Open, Eight, Low, `h : Rising` at `s`, Epochs | PROVED: `Reunion` or `CutsRest` at some `u`; `cutsRestRisingEpochs` |
| `CutsRest.under_way` | `h : CutsRest`, Duo, Eight, `p`, `o` (`l'` is at its end with its target outside), `hf` (`f` is in its half), `h1`, `h2` (`f` is shielded from both leaders) | PROVED, one state: `f` is on `H` with its target below, or on its row with another target |
| **`cutsRest_of`** | `h : CutsLast` at `t`, Open, Eight, Low, Epochs | PROVED: `CutsRest` at `t`; `1 + (1 + goneEpochs)` |
| `cutsRest_place` | `h : CutsLast`, Duo, Eight, `pl` (`l'` is at `(b', H)`), `hf` (`f` is in its half) | PROVED, one state: `f` is on `H` or on its row |
| **`cutsRest_low_ends`** | Open, End at `s`, `P1` (the target of `l'` is less than `1/2` below `H`), `hk` (`k` is in the half of `l'`), `h1`, `h2` (`k` is shielded from both leaders), `ky` (`k` rests at `y`), `yH : y ≤ H - 5/4`, `o : Outward` (`l` does not go in), Low, Epochs | PROVED: contradiction, so over in time; `1 + goneEpochs` |
| `cutsRest_outward` | `h : Outward`, Duo, `nh` (no homecoming) | PROVED, one event |
| **`cutsRest_high_ends`** | Open, End at `s`, `hf` (`f` is in the half of `l'`), `h1` (`f` is shielded from `l`), `fH` (`f` and its target are not below `H`), Low, Epochs | PROVED: contradiction, so over in time; `1 + (1 + goneEpochs)` |
| `CutsRestAbove.ends` | `S : CutsRestAbove` at `s`, Open, `hf` (`f` is a follower), Low, Epochs | PROVED: contradiction; `1 + goneEpochs` |
| `CutsRestAbove.next` | `S : CutsRestAbove`, Open, `ht`, `hf` | PROVED, one event |
| `cutsRest_leave` | Duo, `pl`, `aim` (the target of `l'` is `P`), `P0` | PROVED, one event |
| `cutsRest_keep` | Open, `ht`, `pl`, `hi` (`i` is in the half of `l'`), `h1` (`i` is shielded from `l`), `hH` (`i` is not below `H`), `hl` (`i` looks) | PROVED, one look |
| `cutsRest_still` | Open, `ht`, `pl`, `hi`, `h1`, `h2` (`i` is shielded from both leaders), `hl` | PROVED, one look |
| `cutsRest_look` | Open, `ht`, `pl`, `hi`, `hl` | PROVED, one look |
| `cutsRest_shield` | Duo, `hj`, `cj` (`j` is in the half of `l` and has the colour of `l`), `hf` (`f` is in the half of `l'`) | PROVED |
| `CutsRestShield.shade` | `h : CutsRestShield`, Duo, `hf` (`f` is a follower) | PROVED |
| `cutsRest_high` | View, `sh` (from each leader `i` is shielded, or it is the leader of the half of `i` and at the height `H`), `hH` (`i` is not below `H`) | PROVED, one look |
| `cutsRest_shut` | View, `sh` (`i` is shielded from each leader) | PROVED, one look |
| `cutsRest_view` | View | PROVED, one look |
| `CutsRestShade`, `CutsRestShield`, `CutsRestAbove`, `CutsRest`, `CutsRestLeaves`, `CutsRestOut`, `CutsRestHome`, `cutsRestRisingEpochs`, `cutsRestHomeEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.  No run that is never over was found, so the revision is not refuted here.

**Proofs that are repeated.**  `cutsRest_view` repeats `SevenLastFalls.look_read` and adds where the called leader is, which that lemma drops.  `cutsRest_look` repeats the first part of `CutsLastParted.look`, and `cutsRest_leave` a part of `CutsLastParted.next`; sections 5
and 6 follow sections 3 and 4 of `SevenLastHomeOutCutsLast.lean` with the new state.  The files before this one are accepted and were not changed.

**Not covered here.**

* **`CutsRest`**: what follows it, and whether it occurs after `Rising`.  Neither a state nor a run with it is given, nor a proof that there is none; so item (3) is open.  In `CutsRest` there are left:
  - `l'` at its end with an old target outside (item (1), first part), an old target of a follower that does not fit, and each follower of the half of `l'` that is shielded from both leaders under way.  A follower that rests there is not shielded from one of the leaders: on
    `H`, it is not shielded from `l`; on its row, it is not shielded from `l` or not from `l'`.  In particular nothing is proved here if all followers of the half of `l'` are under way;
  - `l'` at rest at its end, and an old target of a follower that does not fit (item (1), second part);
  - `l'` at its end with an old target inside, or straight down (while its half does not hold `H`);
  - `l'` strictly inside, whatever its target (item (2)).

  If the half of `l` is not `Mixed`, the look may still be one of `l'` with a follower more than `1/4` below `H`; nothing new is proved for this half.
* **`Reunion`**: taken over from `SevenLastHomeOutHalf.lean`; its own task.
* **`Inside`**: taken over as it is; its own task.
* **A false start** (`SomeFalse`), of either leader, taken over as it is; and `Falsely`, with the leaders `Apart` and the half of `l` not `Mixed`.
* **`OldFoll`**, an old target of a follower, taken over as it is; its own task.
* Whether `CutsRestOut` occurs at a first last step.
* **The target of `l'` strictly inside at `t`**: `InLess` is taken over from `SevenLastHomeInRest.lean` as it is; its own task.  If the targets of both leaders are off their base columns, `CutsRestHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns).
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

namespace SevenLastHomeOutCutsRest

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLooseReturn (LastRise)
open SevenLastFalls (Views)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeOld (in_of_snd)
open SevenRowGroups (offs_base)
open SevenReturns (offs_mix)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutBack (Falsely goneEpochs)
open SevenLastHomeOutCalled (AllAt SomeFalse OldFoll)
open SevenLastHomeOutFalse (Mixed)
open SevenLastHomeOutHalfway (InHalf Apart)
open SevenLastHomeOutArrived (Rising Inside)
open SevenLastHomeOutHalf (Reunion)
open SevenLastHomeOutRegained (no_signal_home)
open SevenLastHomeOutCuts
open SevenLastHomeOutCutsEnd (Outward high_ends course_level row_under)
open SevenLastHomeOutCutsLast (CutsLast CutsLastLeaves CutsLastOut CutsLastHome cutsLast_rising cutsLastRisingEpochs cutsLastHomeEpochs cutsLast_over_or_home)

/-! ## 1. One view -/

section static

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {ρ H b' : ℝ} {i l' : Fin n} {z : ℝ × ℝ}

/-- **`f` is shielded from the leader `p` with base `β`**, in one state: another follower with the colour of `p` is nearer to `β`. -/
def CutsRestShade (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (β : ℝ) (p f : Fin n) : Prop :=
  ∃ j, j ≠ f ∧ Foll n (x j).1 ∧ col j = col p ∧ |(x j).1 - β| < |(x f).1 - β|

/-- **One look of a follower while the leaders are on their base columns**: `SevenLastFalls.look_read`, with one more fact.  If the follower gives a last signal (`s ≠ 0`), then the leader that it calls is not on the row of its colour, and it is at the
height `X` or exactly on some row under `X`. -/
theorem cutsRest_view (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧ |s| ≤ 1 / 4 ∧
      (s ≠ 0 → ∃ β p, Leads x β p ∧ col p = a ∧ (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) ∧
        (x p).2 ≠ row X (rk (palette col) a) ∧ ((x p).2 = X ∨ ∃ k : ℕ, (x p).2 = row X k)) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := inner_of h hi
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
  have offs : ∀ f, off (palette col) X (lower (x i).2 x f, col f) = gap col x (X + (x i).2) f := fun f => by
    unfold off gap rowOf row lower; ring
  have offi : off (palette col) X (((x i).1, (0 : ℝ)), a) = (x i).2 - row (X + (x i).2) (rk (palette col) a) := by
    unfold off row; ring
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → Three.Settled n (palette col) W X a → ∃ β p, Leads x β p ∧ col p = a ∧
      (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ((x p).2 = X + (x i).2 ∨ ∃ k : ℕ, (x p).2 = row (X + (x i).2) k) := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, q3⟩ hSt
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have nr : Near (x p).1 β := by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      refine ⟨β, p, ⟨hβ, wide_of_near nr⟩, q2, fun k hk hf hc => hcl _ (mem hk) hf hc, fun h => q3 (by rw [h]; unfold row; ring), ?_⟩
      have q4 : (x p).2 - (x i).2 = X ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 - (x i).2 = row X k := (hSt.1 β hβ _ hq nr).2
      rcases q4 with q4 | ⟨k, -, -, q4⟩
      · exact .inl (by linarith)
      · exact .inr ⟨k, by unfold row at q4 ⊢; linarith⟩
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
  rcases hS with ⟨⟨⟨β', hN⟩, -⟩, ⟨hSt, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
  · exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), by norm_num [abs_of_pos], fun _ => needs β' hN hSt⟩
  · exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), by norm_num [abs_of_pos], fun _ => needs β' hN hSt⟩
  · exact .inl (stay ht)
  · exact .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), by norm_num, fun h => absurd rfl h⟩

/-- **A follower that is shielded from both leaders keeps its height** in a look with the leaders on their base columns: it is off no row that it reads, and it gives no last signal. -/
theorem cutsRest_shut (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (sh : ∀ β p, Leads x β p → CutsRestShade x col β p i) : z.2 = (x i).2 := by
  rcases cutsRest_view h ho hi hT home with hz | ⟨a, X, V, β, s, -, -, ez, -, hs⟩
  · rw [hz]
  have no : ∀ β p, Leads x β p → col p = a → ¬ ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := fun β p hp hc H => by
    obtain ⟨j, j1, j2, j3, j4⟩ := sh β p hp
    exact absurd (H j j1 j2 (j3.trans hc)) (not_le.2 j4)
  have s0 : s = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, H, -⟩ := hs h0
    exact no β p hp hc H
  have g0 : (x i).2 - row X (rk (palette col) a) = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, hc, -, H⟩ := V.own.2 h0
    exact no β p hp hc H
  rw [ez, s0, add_zero, show row X (rk (palette col) a) - (x i).2 = 0 by linarith]; ring

/-- **A follower at `H` or higher, in the half of the leader `l'` that is at the height `H`, and shielded from the other leader, does not go below `H`**, in a look with the leaders on their base columns. -/
theorem cutsRest_high (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (sh : ∀ β p, Leads x β p → CutsRestShade x col β p i ∨ (Own β (x i).1 ∧ (x p).2 = H)) (hH : H ≤ (x i).2) : H ≤ z.2 := by
  rcases cutsRest_view h ho hi hT home with hz | ⟨a, X, V, β, s, b0, b1, ez, s1, hs⟩
  · rw [hz]; exact hH
  have own : ∀ β p, Leads x β p → col p = a → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) → Own β (x i).1 ∧ (x p).2 = H := fun β p hp hc K => by
    rcases sh β p hp with ⟨j, j1, j2, j3, j4⟩ | h
    · exact absurd (K j j1 j2 (j3.trans hc)) (not_le.2 j4)
    · exact h
  -- it is not above its row
  have g0 : (x i).2 ≤ row X (rk (palette col) a) := by
    by_contra h0
    have h0 := not_le.1 h0
    obtain ⟨β, p, hp, hc, tw, K⟩ := V.own.2 (by linarith)
    rcases tw with ⟨tw, -⟩ | ⟨-, tw⟩
    · linarith
    · exact tw (own β p hp hc K).1
  have aim : H ≤ row X (rk (palette col) a) + s := by
    by_cases h0 : s = 0
    · linarith
    obtain ⟨β, p, hp, hc, K, ne, pl⟩ := hs h0
    rw [(own β p hp hc K).2] at ne pl
    obtain ⟨s2, -⟩ := abs_le.1 s1
    rcases pl with pl | ⟨k, pl⟩
    · exfalso
      have : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
      unfold row at g0; linarith
    · have k0 : rk (palette col) a < k := by
        by_contra k0
        rcases (not_lt.1 k0).eq_or_lt with k0 | k0
        · exact ne (by rw [pl, k0])
        · have k0 : (k : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast k0
          unfold row at pl g0; linarith
      have k0 : (rk (palette col) a : ℝ) + 1 ≤ k := by exact_mod_cast k0
      unfold row at pl ⊢; linarith
  rw [ez]
  nlinarith [mul_nonneg b0 (sub_nonneg.2 aim), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hH)]

end static

section time

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k i j p : Fin w.1.n}
  {s t T T₁ N J : ℕ} {H B X y : ℝ} {P : ℝ × ℝ}

/-! ## 2. Looks while `l'` waits at its end -/

/-- **`f` is shielded from the leader `p` with base `β`**: another follower with the colour of `p` is nearer to `β`.  This depends only on the start. -/
def CutsRestShield (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p f : Fin w.1.n) : Prop :=
  ∃ j, j ≠ f ∧ Fo r α c j ∧ w.1.col j = w.1.col p ∧ |(plc r α c 0 j).1 - β| < |(plc r α c 0 f).1 - β|

theorem CutsRestShield.shade (h : CutsRestShield r α c β p f) (D : Duo r α c e b b' l l') (hf : Fo r α c f) (t : ℕ) : CutsRestShade (plc r α c t) w.1.col β p f := by
  obtain ⟨j, j1, j2, j3, j4⟩ := h
  exact ⟨j, j1, (D.inner t j2).foll, j3, by rw [D.column t j2, D.column t hf]; exact j4⟩

/-- A follower of the half of `l'` is shielded from `l`, if a follower of the half of `l` has the colour of `l`. -/
theorem cutsRest_shield (D : Duo r α c e b b' l l') (hj : InHalf r α c b j) (cj : w.1.col j = w.1.col l) (hf : InHalf r α c b' f) : CutsRestShield r α c b l f := by
  have on : ∀ {g}, Fo r α c g → OnCol w.1.n (plc r α c 0 g).1 := fun hg => ⟨e _, (e _).2, Settle.inner_at D.n5 (D.cells 0) hg⟩
  have no : ¬ Own b (plc r α c 0 f).1 := fun h => D.ne (own_unique (D.lead 0).1 (D.lead' 0).1 (on hf.1) h hf.2)
  exact ⟨j, fun h => no (h ▸ hj.2), hj.1, cj, own_closer (D.lead 0).1 (on hj.1) hj.2 no⟩

/-- **A look of a follower of the half of `l'`, while `l'` is at its end**: it stays, or both leaders are on their base columns. -/
theorem cutsRest_look (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b' i) (hl : r.Looks t i) :
    tgt r α c (t + 1) i = plc r α c t i ∨ (Team (plc r α c t) w.1.col e ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have hi' := D.inner t hi.1
  have z' : offs b' (plc r α c t l').1 = 0 := by rw [pl]; exact offs_base D.b0'
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact .inl (SevenLastHomeOutRising.home_stay hi' hT hH.choose_spec)
  rcases lt_or_ge 0 (offs b (plc r α c t l).1) with z | z
  · exact .inl (SevenLastInsideOld.out_still O ht hi' hT (D.lead t) z)
  have tm := SevenLastMono.team_in D z z'.le
  rcases SevenSeenService.foll_look tm (O.no_wait ht) hH hi'.foll hT with h | h | ⟨β, p, hp, own, Ξ, k', k1, k2, hs, -⟩
  · exact .inl h
  · exact .inr ⟨tm, h⟩
  · -- a call: `l'` at its end is no signal
    exfalso
    have sg := (SevenRowGroups.sig_point (Ξ := Ξ) D.n5 D.even hp.1 (tm.onCol hi'.foll) own hi'.foll k1 k2).1
    rw [← hs] at sg
    rcases D.third hp with ⟨e1, -⟩ | ⟨e1, e2⟩
    · rw [e1] at own
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi'.foll) own (by rw [D.column t hi.1]; exact hi.2))
    · rw [e1, e2, z'] at sg
      exact lt_irrefl _ sg

/-- **A follower that is shielded from both leaders gets no new height** while `l'` is at its end. -/
theorem cutsRest_still (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b' i) (h1 : CutsRestShield r α c b l i) (h2 : CutsRestShield r α c b' l' i)
    (hl : r.Looks t i) : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 := by
  have D := O.duo
  rcases cutsRest_look O ht pl hi hl with h | ⟨tm, home⟩
  · rw [h]
  · refine cutsRest_shut tm D.even (D.inner t hi.1).foll (D.look hl).2.2 home fun β p hp => ?_
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h1.shade D hi.1 t, h2.shade D hi.1 t]

/-- **A follower at `H` or higher that is shielded from `l` stays there**, while `l'` is at its end. -/
theorem cutsRest_keep (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (pl : plc r α c t l' = (b', H)) (hi : InHalf r α c b' i) (h1 : CutsRestShield r α c b l i) (hH : H ≤ (plc r α c t i).2)
    (hl : r.Looks t i) : H ≤ (tgt r α c (t + 1) i).2 := by
  have D := O.duo
  rcases cutsRest_look O ht pl hi hl with h | ⟨tm, home⟩
  · rw [h]; exact hH
  · refine cutsRest_high tm D.even (D.inner t hi.1).foll (D.look hl).2.2 home (fun β p hp => ?_) hH
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (h1.shade D hi.1 t)
    · exact .inr ⟨by rw [D.column t hi.1]; exact hi.2, by rw [pl]⟩

/-- `l'` at its end with its old target outside, not above `H`: after one event it is there, or outside and not above `H`, with its target. -/
theorem cutsRest_leave (D : Duo r α c e b b' l l') (pl : plc r α c t l' = (b', H)) (aim : tgt r α c t l' = P) (P0 : 0 < offs b' P.1 ∧ P.2 ≤ H) :
    tgt r α c (t + 1) l' = P ∧ (plc r α c (t + 1) l' = (b', H) ∨ (0 < offs b' (plc r α c (t + 1) l').1 ∧ P.2 ≤ (plc r α c (t + 1) l').2 ∧ (plc r α c (t + 1) l').2 ≤ H)) := by
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, -, -⟩
  · refine ⟨e2.trans aim, ?_⟩
    rw [aim, pl] at e1
    rcases b0.eq_or_lt with h0 | h0
    · left
      rw [e1, ← h0]
      exact Prod.ext (by show b' + 0 * (P.1 - b') = b'; ring) (by show H + 0 * (P.2 - H) = H; ring)
    · right
      have q := mul_nonneg b0 (sub_nonneg.2 P0.2)
      have q' := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 P0.2)
      rw [e1]
      refine ⟨?_, ?_, ?_⟩
      · show 0 < offs b' (b' + β * (P.1 - b'))
        rw [offs_mix D.b0', offs_base D.b0', zero_add, sub_zero]
        exact mul_pos h0 P0.1
      · show P.2 ≤ H + β * (P.2 - H); linarith
      · show H + β * (P.2 - H) ≤ H; linarith
  · exfalso
    rw [aim, pl] at e0
    have := P0.1
    rw [e0, offs_base D.b0'] at this
    exact lt_irrefl _ this

/-! ## 3. A follower that is not below `H` -/

/-- **`l'` is outside and not above `H`, and `f` is not below `H`**, each with its target. -/
structure CutsRestAbove (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' H : ℝ) (l' f : Fin w.1.n) (t : ℕ) : Prop where
  place : 0 < offs b' (plc r α c t l').1 ∧ (plc r α c t l').2 ≤ H
  aim : 0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 ≤ H
  high : H ≤ (plc r α c t f).2 ∧ H ≤ (tgt r α c t f).2

/-- **The state lasts**: no homecoming can come, so `l'` does not come back. -/
theorem CutsRestAbove.next (S : CutsRestAbove r α c b' H l' f t) (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hf : Fo r α c f) : CutsRestAbove r α c b' H l' f (t + 1) := by
  have D := O.duo
  obtain ⟨⟨p1, p2⟩, ⟨a1, a2⟩, h1, h2⟩ := S
  have hi : H ≤ (plc r α c (t + 1) f).2 ∧ H ≤ (tgt r α c (t + 1) f).2 := by
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e1, hT⟩
    · rw [e1, e2]
      refine ⟨?_, h2⟩
      show H ≤ (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2)
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    · rw [e1, SevenLastInsideOld.out_still O ht (D.inner t hf) hT (D.lead' t) p1]; exact ⟨h1, h1⟩
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · refine ⟨?_, by rw [e2]; exact ⟨a1, a2⟩, hi⟩
    rw [e1]
    refine ⟨?_, ?_⟩
    · show 0 < offs b' (_ + β * (_ - _))
      rw [offs_mix D.b0']; exact SevenGoodForever.lt_mix b0 b1 p1 a1
    · show (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) ≤ H
      nlinarith [mul_nonneg b0 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p2)]
  · have nh : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
      have q1 := hX.1 f (D.inner t hf)
      have q2 := (hX.2.1 b' l' (D.lead' t)).2
      linarith
    obtain ⟨m1, m2⟩ := D.bad_mono hl ⟨nh, SevenMixed.out_not_snd (D.lead' t) p1 D.b0' l'⟩
    exact ⟨by rw [e1]; exact ⟨p1, p2⟩, ⟨(lt_min (by norm_num) p1).trans_le m1, m2.trans p2⟩, hi⟩

/-- **From this state the start is over in time**: once `f` rests, `out_ends` applies at its height. -/
theorem CutsRestAbove.ends (S : CutsRestAbove r α c b' H l' f s) (O : Opn r α c e b b' l l' T) (hf : Fo r α c f) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, x4⟩ := SevenLooseCut.next_look O.duo E f
  have run : ∀ t, s ≤ t → t ≤ T → CutsRestAbove r α c b' H l' f t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => S
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) hf
  have K := run x x1 (by omega)
  exact out_ends (H := (plc r α c x f).2) O hB hN hJ ⟨K.place.1, K.place.2.trans K.high.1⟩ ⟨K.aim.1, K.aim.2.trans K.high.1⟩ hf ⟨rfl, by rw [x3, x4]⟩ (epochs_earlier (by omega : x ≤ u) hE)

/-- **`l'` exactly at its end with an old target outside, not above `H`; one follower of its half is at `H` or higher with its target, and shielded from `l`**: over in time.  Nothing is asked of any other robot. -/
theorem cutsRest_high_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 ≤ H) (hf : InHalf r α c b' f)
    (h1 : CutsRestShield r α c b l f) (fH : H ≤ (plc r α c s f).2 ∧ H ≤ (tgt r α c s f).2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → (plc r α c t l' = (b', H) ∧ tgt r α c t l' = tgt r α c s l' ∧ H ≤ (plc r α c t f).2 ∧ H ≤ (tgt r α c t f).2) ∨ ∃ τ, τ ≤ t ∧ CutsRestAbove r α c b' H l' f τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨pl, rfl, fH⟩
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with ⟨q1, q2, q3, q4⟩ | ⟨τ, k1, k2⟩
      swap
      · exact .inr ⟨τ, by omega, k2⟩
      have hi : H ≤ (plc r α c (t + 1) f).2 ∧ H ≤ (tgt r α c (t + 1) f).2 := by
        rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e1, e2]
          refine ⟨?_, q4⟩
          show H ≤ (plc r α c t f).2 + β * ((tgt r α c t f).2 - (plc r α c t f).2)
          nlinarith [mul_nonneg b0 (sub_nonneg.2 q4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 q3)]
        · rw [e1]; exact ⟨q3, cutsRest_keep O (by omega) q1 hf h1 q3 hl⟩
      obtain ⟨m1, m2 | ⟨m2, -, m3⟩⟩ := cutsRest_leave D q1 q2 P0
      · exact .inl ⟨m2, m1, hi⟩
      · exact .inr ⟨t + 1, le_rfl, ⟨m2, m3⟩, by rw [m1]; exact P0, hi⟩
  rcases all x x1 (by omega) with ⟨q1, -⟩ | ⟨τ, h1, h2⟩
  · rw [x3] at q1
    have h0 := P0.1
    rw [q1, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · exact h2.ends O hf.1 hB hN hJ (epochs_earlier (by omega : τ ≤ u) hE)

/-! ## 4. A follower that rests far below `H` -/

/-- **One event for `l`**, if no homecoming goes on: it still does not go in. -/
theorem cutsRest_outward (h : Outward r α c b l t) (D : Duo r α c e b b' l l') (nh : ¬ ∃ X, HomeX (plc r α c t) X) : Outward r α c b l (t + 1) := by
  rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · exact h.move D.b0 b0 b1 e1 e2
  · intro h0
    rw [e1] at h0 ⊢
    exact (D.symm.bad_mono hl ⟨nh, SevenMixed.out_not_snd (D.lead t) h0 D.b0 l⟩).1

/-- **`l'` exactly at its end with an old target outside, less than `1/2` below `H`; one follower of its half rests `5/4` or more below `H` and is shielded from both leaders; `l` does not go in**: over in time.  Nothing is asked of the other followers. -/
theorem cutsRest_low_ends (O : Opn r α c e b b' l l' T) (pl : plc r α c s l' = (b', H)) (P0 : 0 < offs b' (tgt r α c s l').1 ∧ (tgt r α c s l').2 ≤ H) (P1 : H - 1 / 2 < (tgt r α c s l').2)
    (hk : InHalf r α c b' k) (h1 : CutsRestShield r α c b l k) (h2 : CutsRestShield r α c b' l' k) (ky : (plc r α c s k).2 = y ∧ (tgt r α c s k).2 = y) (yH : y ≤ H - 5 / 4)
    (o : Outward r α c b l s) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + goneEpochs J N) s T) : False := by
  have D := O.duo
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have uT := epochs_le hE
  obtain ⟨x, x1, x2, -, x3, -⟩ := SevenLooseCut.next_look D E l'
  have all : ∀ t, s ≤ t → t ≤ T → (plc r α c t l' = (b', H) ∧ tgt r α c t l' = tgt r α c s l' ∧ ((plc r α c t k).2 = y ∧ (tgt r α c t k).2 = y) ∧ Outward r α c b l t) ∨
      ∃ τ, τ ≤ t ∧ (0 < offs b' (plc r α c τ l').1 ∧ y + 3 / 4 < (plc r α c τ l').2) ∧ tgt r α c τ l' = tgt r α c s l' ∧ ((plc r α c τ k).2 = y ∧ (tgt r α c τ k).2 = y) ∧ Outward r α c b l τ := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => .inl ⟨pl, rfl, ky, o⟩
    | succ t ht ih =>
      intro h
      rcases ih (by omega) with ⟨q1, q2, q3, q4⟩ | ⟨τ, k1, k2⟩
      swap
      · exact .inr ⟨τ, by omega, k2⟩
      have nh : ¬ ∃ X, HomeX (plc r α c t) X := fun ⟨X, hX⟩ => by
        have a1 := hX.1 k (D.inner t hk.1)
        have a2 := (hX.2.1 b' l' (D.lead' t)).2
        rw [q1] at a2
        simp only [offs_base D.b0'] at a2
        linarith [q3.1]
      have hi : (plc r α c (t + 1) k).2 = y ∧ (tgt r α c (t + 1) k).2 = y := by
        rcases D.one t k with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
        · rw [e2, e1]
          exact ⟨by show (plc r α c t k).2 + β * ((tgt r α c t k).2 - (plc r α c t k).2) = y; rw [q3.1, q3.2]; ring, q3.2⟩
        · rw [e1, cutsRest_still O (by omega) q1 hk h1 h2 hl]; exact ⟨q3.1, q3.1⟩
      have ho := cutsRest_outward q4 D nh
      obtain ⟨m1, m2 | ⟨m2, m3, -⟩⟩ := cutsRest_leave D q1 q2 P0
      · exact .inl ⟨m2, m1, hi, ho⟩
      · exact .inr ⟨t + 1, le_rfl, ⟨m2, by linarith⟩, m1, hi, ho⟩
  rcases all x x1 (by omega) with ⟨q1, -⟩ | ⟨τ, h1, h2, h3, h4, h5⟩
  · rw [x3] at q1
    have h0 := P0.1
    rw [q1, offs_base D.b0'] at h0
    exact lt_irrefl _ h0
  · exact high_ends O hB hN hJ h5 h2 (by rw [h3]; exact ⟨P0.1, by linarith⟩) hk.1 h4 (epochs_fewer (epochs_earlier (by omega : τ ≤ u) hE) (by unfold goneEpochs; omega))

/-! ## 5. The cut of `CutsLast` -/

/-- **The residual of `CutsLast`, a condition on one state** (and on the columns and colours, which never change): `CutsLast`; and if `l'` is exactly at its end with its target outside, then in its half
* `high`: a follower on `H` that is shielded from `l` has its target below `H`;
* `rest`: a follower that is shielded from both leaders does not rest. -/
structure CutsRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t : ℕ) : Prop where
  last : CutsLast r α c b b' l l' H t
  high : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f, InHalf r α c b' f → CutsRestShield r α c b l f → (plc r α c t f).2 = H → (tgt r α c t f).2 < H
  rest : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f, InHalf r α c b' f → CutsRestShield r α c b l f → CutsRestShield r α c b' l' f → (tgt r α c t f).2 ≠ (plc r α c t f).2

/-- **In `CutsLast` with `l'` at its end each follower of its half is on `H` or on its own row** under `H`. -/
theorem cutsRest_place (h : CutsLast r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (pl : plc r α c t l' = (b', H)) (hf : InHalf r α c b' f) :
    (plc r α c t f).2 = H ∨ (plc r α c t f).2 = rowOf w.1.col H f := by
  have S := h.ends.cuts.spoilt.toSpoils
  have tm := SevenLastMono.team_in D (by rw [S.rest.1, offs_base D.b0]) (by rw [pl, offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  have ff := (D.inner t hf.1).foll
  rcases S.serv.1 with ⟨Sv, -⟩ | F
  · rcases (Sv.foll f ff).2 with ⟨-, h⟩ | ⟨-, -, -, β, p, hp, ho, hs, -⟩
    · exact h
    · exfalso
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no_signal_home tm D.even hp.1 S.rest.1 ff ho hs
      · exact no_signal_home tm D.even hp.1 pl ff ho hs
  · exfalso
    obtain ⟨g, _, _, C⟩ := SevenLastHomeOutCalled.trio_ex D.symm n8
    have hx := (S.half g ⟨C.foll.1, C.own.1⟩).1
    have h1 := (abs_le.1 (F.foll g (D.inner t C.foll.1).foll).2.1).2
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    have h3 := (abs_le.1 hx).1
    unfold gap rowOf row at h1
    linarith

/-- **`CutsLast` is over in time, or it is `CutsRest`** at the same time. -/
theorem cutsRest_of (h : CutsLast r α c b b' l l' H t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) t T) :
    CutsRest r α c b b' l l' H t := by
  have D := O.duo
  have high : plc r α c t l' = (b', H) → 0 < offs b' (tgt r α c t l').1 → ∀ f, InHalf r α c b' f → CutsRestShield r α c b l f → (plc r α c t f).2 = H → (tgt r α c t f).2 < H := by
    intro p o f hf h1 e1
    by_contra h2
    exact cutsRest_high_ends O p ⟨o, (course_level h.ends.cuts.course D p o).le⟩ hf h1 ⟨e1.ge, not_lt.1 h2⟩ hB hN hJ hE
  refine ⟨h, high, fun p o f hf h1 h2 e1 => ?_⟩
  have q := course_level h.ends.cuts.course D p o
  rcases cutsRest_place h D n8 p hf with e2 | e2
  · exact absurd (high p o f hf h1 e2) (by rw [e1, e2]; exact lt_irrefl _)
  · have k := row_under (w := w) H f
    refine cutsRest_low_ends O p ⟨o, q.le⟩ (by linarith) hf h1 h2 ⟨rfl, e1⟩ (by rw [e2]; linarith) (fun h0 => ?_) hB hN hJ (epochs_fewer hE (by omega))
    rw [h.ends.cuts.spoilt.rest.1, offs_base D.b0] at h0
    exact absurd h0 (lt_irrefl _)

/-- **What `CutsRest` says about a follower of the half of `l'` that is shielded from both leaders**, while `l'` is at its end with its target outside: it is under way, from `H` down, or from its own row. -/
theorem CutsRest.under_way (h : CutsRest r α c b b' l l' H t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (p : plc r α c t l' = (b', H)) (o : 0 < offs b' (tgt r α c t l').1)
    (hf : InHalf r α c b' f) (h1 : CutsRestShield r α c b l f) (h2 : CutsRestShield r α c b' l' f) :
    ((plc r α c t f).2 = H ∧ (tgt r α c t f).2 < H) ∨ ((plc r α c t f).2 = rowOf w.1.col H f ∧ (tgt r α c t f).2 ≠ rowOf w.1.col H f) := by
  rcases cutsRest_place h.last D n8 p hf with e | e
  · exact .inl ⟨e, h.high p o f hf h1 e⟩
  · exact .inr ⟨e, by rw [← e]; exact h.rest p o f hf h1 h2⟩

/-- The epochs of `cutsRest_rising`. -/
@[irreducible] def cutsRestRisingEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsLastRisingEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **From `Rising`: over in time, or a `Reunion`, or `CutsRest`.** -/
theorem cutsRest_rising (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsRestRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ ((∃ X, Reunion r α c b b' l l' X u) ∨ CutsRest r α c b b' l l' H u) := by
  unfold cutsRestRisingEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have h0 := epochs_le hE₂
  obtain ⟨u, h1, h2, h3⟩ := cutsLast_rising (O.mono h0) n8 hB hN hJ h hE₁
  exact ⟨u, h1, h2.trans h0, h3.imp id fun h3 => cutsRest_of h3 O n8 hB hN hJ (epochs_earlier h2 hE₂)⟩

/-- **With exactly two colours only `CutsRest` is left.** -/
theorem cutsRest_rising_two (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (h2 : (palette w.1.col).card = 2) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : Rising r α c b b' l l' H s)
    (hE : r.EpochsBetween (cutsRestRisingEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ CutsRest r α c b b' l l' H u := by
  obtain ⟨u, h1, h3, ⟨X, h4⟩ | h4⟩ := cutsRest_rising O n8 hB hN hJ h hE
  · have := h4.apart.three h.hues
    omega
  · exact ⟨u, h1, h3, h4⟩

/-! ## 6. The residual of case B with both leaders home -/

/-- **`CutsLastLeaves` with `CutsRest` in place of `CutsLast`.** -/
def CutsRestLeaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s T : ℕ) : Prop :=
  SomeFalse r α c b b' l l' H s T ∨ ∃ τ, s ≤ τ ∧ τ ≤ T ∧
    (Inside r α c b b' l l' H τ ∨ (Hues r α c ∧ ((∃ X, Reunion r α c b b' l l' X τ) ∨ CutsRest r α c b b' l l' H τ)))

/-- `CutsRestLeaves` is contained in `CutsLastLeaves`. -/
theorem CutsRestLeaves.last (h : CutsRestLeaves r α c b b' l l' H s T) : CutsLastLeaves r α c b b' l l' H s T :=
  h.imp id fun ⟨τ, h1, h2, h3⟩ => ⟨τ, h1, h2, h3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => k.last⟩⟩

/-- `CutsLastLeaves` up to `T₁`, and `2 + goneEpochs` more: `CutsRestLeaves`. -/
theorem cutsRestLeaves_of (h : CutsLastLeaves r α c b b' l l' H s T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsRestLeaves r α c b b' l l' H s T := by
  have h0 := epochs_le hE
  rcases h with ⟨τ, a1, a2, a3⟩ | ⟨τ, a1, a2, a3⟩
  · exact .inl ⟨τ, a1, a2.trans h0, a3⟩
  · exact .inr ⟨τ, a1, a2.trans h0, a3.imp id fun ⟨hu, k⟩ => ⟨hu, k.imp id fun k => cutsRest_of k O n8 hB hN hJ (epochs_earlier a2 hE)⟩⟩

/-- **`CutsLastOut` with `CutsRestLeaves` in place of `CutsLastLeaves`.** -/
structure CutsRestOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : SevenLastHomeOutFar.OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, OldFoll r α c b b' l l' H σ ∨ (SevenLastHomeOutBack.Called r α c b b' l l' H σ ∧ AllAt r α c H σ ∧ CutsRestLeaves r α c b b' l l' H σ T)) ∧
        (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      (Falsely r α c b b' l l' σ T ∧ Apart r α c l l' ∧ ¬ Mixed r α c b))

/-- `CutsRestOut` is contained in `CutsLastOut`. -/
theorem CutsRestOut.last (h : CutsRestOut r α c b b' l l' X t T) : CutsLastOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, k⟩, k'⟩ => ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3.last⟩⟩, k'⟩) id⟩

/-- `CutsLastOut` up to `T₁`, and `2 + goneEpochs` more: `CutsRestOut`. -/
theorem cutsRestOut_of (h : CutsLastOut r α c b b' l l' X t T₁) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + (1 + goneEpochs J N)) T₁ T) :
    CutsRestOut r α c b b' l l' X t T := by
  have h0 := epochs_le hE
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans h0⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, k⟩, k'⟩ | ⟨⟨H, h5, h6, τ, h7, h8, h9⟩, k2⟩
  · exact .inl ⟨⟨H, k.imp id fun ⟨a1, a2, a3⟩ => ⟨a1, a2, cutsRestLeaves_of a3 O n8 hB hN hJ hE⟩⟩, k'⟩
  · exact .inr ⟨⟨H, h5, h6, τ, h7, h8.trans h0, h9⟩, k2⟩

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `CutsRestOut`, or `InLess` as it is. -/
def CutsRestHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (CutsRestOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`CutsRestHome` is contained in `CutsLastHome`**, the residual of task 7933. -/
theorem CutsRestHome.last (h : CutsRestHome r α c b b' l l' t T) : CutsLastHome r α c b b' l l' t T := h.imp fun _ ⟨R, k⟩ => ⟨R, k.imp CutsRestOut.last id⟩

/-- The epochs of `cutsRest_over_or_home`. -/
def cutsRestHomeEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := cutsLastHomeEpochs n κ ρ B J N S + (1 + (1 + goneEpochs J N))

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `CutsRestHome` for one of the leaders.  This is `cutsLast_over_or_home` with `CutsRest` in place of `CutsLast`. -/
theorem cutsRest_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (cutsRestHomeEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ CutsRestHome r α c b b' l l' t T ∨ CutsRestHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold cutsRestHomeEpochs at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases cutsLast_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => cutsRestOut_of h O n8 hB hN hJ hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => cutsRestOut_of h O.symm n8 hB.symm hN hJ hE₂) id⟩)

end time
end SevenLastHomeOutCutsRest
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
