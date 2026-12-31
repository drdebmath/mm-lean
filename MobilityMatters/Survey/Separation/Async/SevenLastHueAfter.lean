module

public import MobilityMatters.Survey.Separation.Async.SevenLastHueSame
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightAligned

@[expose] public section

/-!
# Even teams, exactly three colours, C2 with the true colour of last rank: what follows `HueSame`

Hub task 7846, after 7839 (`SevenLastHueSame.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (1) of the task is proved in full; items
(2) and (3) are proved up to a smaller residual, `HueAfterLeft`, which is OPEN.**

## Results

1. **Every continuation of the state of `same_reached` is over in time** (`late_over`): in each run from the frame `first` that has the places `late` and the targets `late'` at some time `t`, the start is
   over at most `afterEpochs J N` epochs after `t`.  So the run of `same_reached`, which has `HueSame` at its first last step, is no counterexample: its start is over at a later time (`same_over`).
2. **The general form** (`over_of_loaded`): every even `n ≥ 8`, any number of colours, from the state `Loaded` at one time.
3. **`HueSame` in general** (`loaded_or`): it is `Loaded`, or it is in the smaller residual `HueAfterLeft`.  There a leader is exactly on the row of the called follower `g`, or has a target less than one row
   above this row or above the level (`LeadOld`); or a follower of the colour of the leaders that is not a closest one is on its row and has an old target at most `1/4` under it (`OwnOld`).
4. **The three joins again** with `HueAfterLeft` in place of `HueSame`: `over_or_hueAfter`, `over_or_crowdAfter`, `over_or_huesAfter`.  They ask for `afterEpochs J N` more epochs than those of 7831.

## The argument

`Y` is the row of the last colour `a`, which is the colour of both leaders; every other row is at `Y + 1` or higher.  Up to the first time at which all followers are at `Y` and both leaders are on their
home lines to `Y` (`FlatAt`), one event keeps the state `Deck` (`Hold.next`).  In it a follower `k` rests at `Y`; no follower is more than `1/4` under `Y`, and no target of a follower crosses `Y` from
above; no leader is strictly inside; and a leader is one row or more under `Y` for ever (`Sunk`), or both leaders are `Fine`: on the column; or on the way out, level, more than `1/2` above `Y`; or outside, not at
`2/5`, and on the way straight down.  A leader comes under `Y + 1` on its column only by the call of the closest follower of `a` in its half, exactly at `Y - 1/4`, or by a break.

* Without a `FlatAt` a follower heads `3/4` or more under its own row for ever, so no view is good, and the start is over (`Hold.dark_ends`, by `SevenLastAloneAfter.dark_over`).
* At the first `FlatAt` all followers rest at `Y`.  Both leaders are homeward, and the start is over; or one goes down on its column (`SevenLastManyEightCommon.Below.ends`); or one goes straight down
  outside its base (`slide_ends`).

## Status

The hypotheses that are always the same: **D** `Duo` (an admitted run of an even team with at least five robots and two colours, its two leaders and bases), **n8** `8 ≤ n`, **hF** the start is a frame, **hH** `Low` (the leaders
start at most `H` above each robot), **hN**, **hJ** the sizes of `N` and `J`, **hE** the number of epochs up to `T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `late_over` (item 1) | D, hF, hH, hN, hJ, `ex`, `ey` (places and targets at `t`), hE; `n = 10` | PROVED |
| `same_over` | `0 < δ ≤ 1/50` | PROVED |
| `late_loaded` | `ex`, `ey` | PROVED, one state |
| `first_low` | `e0` (the places at time `0`) | PROVED, one state |
| `over_of_loaded` | D, n8, hF, hH, hN, hJ, `R : Loaded` at `t`, hE | PROVED |
| `loaded_or` (item 2) | `R : SevenLastHueLeft.Root`, `home` (both leaders on their base columns with their targets), `h : HueSame` | PROVED, one state |
| `over_or_hueAfter` (item 3) | D, n8, hF, hH, hN, hJ, `K : RestRooted` at `s`, `st` (`s ≤ t`), `St`, `first` (the first last step since `s` is at `t`), `many` (three or more colours), `home`, `call` (a follower is called at `t`), hE | PROVED |
| `over_or_crowdAfter` (item 3) | the same with `two : TwoPending` in place of `many` | PROVED |
| `over_or_huesAfter` (item 3) | D, n8, hF, hH, hN, hJ, `K : RestRooted` at `s`, hE | PROVED |
| `HueAfterLeft.same`, `CrowdAfter.crowd` | the residuals are parts of those of 7831 | PROVED |
| `Hold.ends` | `A : Hold`, hH, hN, hJ, `S : Deck` at `s`, `hf`, `far` (a follower with a target `3/4` or more under its row), `C`, `C'` (a `Crew` in each half), hE | PROVED |
| `Hold.dark_ends` | `A`, hH, hN, hJ, `S`, `nf` (no `FlatAt` from `s` to `T`), `hf`, `far`, hE | PROVED |
| `Hold.flat_ends` | `A`, hH, hN, hJ, `S`, `h : FlatAt` at `s`, `C`, `C'`, hE | PROVED |
| `slide_ends` | `O : Opn`, hH, hN, hJ, `F` (all followers rest at `Y`), `L` (`l'` on its home line), `o0`, `o1`, `down` (outside its base, with a target straight below), hE | PROVED |
| `Hold.next`, `Hold.keeps` | `A`, `S`, `t ≤ T`, no `FlatAt` at `t`, or from `s` up to `t` | PROVED |
| `Hold.step`, `Hold.foll_next` | `A`, `S`, `t ≤ T`, `hi` (a follower) | PROVED |
| `Hold.fine_foll` | `A`, `S`, `F : FineAt`, `hi`, `E : Step`, `same` (no other robot has the event) | PROVED |
| `Hold.lead_next` | `A`, `S`, `t ≤ T`, no `FlatAt` at `t`, `same` | PROVED |
| `Hold.good_or`, `Hold.zero_of_good` | `A`, `S`, a good view (for the first one of a leader, `hp`) | PROVED, one state |
| `Hold.flat_of_home`, `Hold.sunk_blind` | `A`, `S`, a homecoming; a leader that is `Sunk` | PROVED, one state |
| `Hold.leaves` | `A`, `F : FineAt`, `h : FlatAt` | PROVED, one state |
| `Hold.keel`, `Hold.home_at`, `Hold.is_near`, `Hold.closest_eq`, `Hold.k_at`, `Hold.lead_hue`, `Hold.row_hue`, `Hold.gap_hue`, `Hold.row_other`, `Hold.level_low`, `Hold.home_or_stay` | `A`, and what each one names | PROVED |
| `look_set` | `h : Team`, `n` even, `hi` (a follower), `hT` (one look), `home` | PROVED, one look; it follows the proof of `SevenLastDown.look_why` and adds where the leaders are at a call |
| `foll_cases` | as `look_set`, and `A : Keel`, `both`, `last` (the leaders have the last colour), `half` (it occurs in each half) | PROVED, one look |
| `bad_cases` | `5 ≤ n`, `hl` (a leader), `b ≠ 0`, `hT`, `hH`, `hW`, `hS` (no homecoming, no complete break, no good view) | PROVED, one look; it follows `SevenLooseHalves.break_in` |
| `good_cases` | `h : Team`, `n` even, `hl`, `hT`, `home`, `hW`, `A : Keel`, `kc`, `both`, `last`, `ha'`, `hI` (a final view under `Ξ`), `high` | PROVED, one look |
| `Fine.move`, `Fine.bad`, `Fine.good`, `Fine.foll` | numbers only | PROVED |
| `one_robot`, `outside_stay`, `fine_same`, `nearest_ex`, `Nearest.at` | D or `Opn`, and what each one names | PROVED |
| `Lane`, `Fine`, `FineAt`, `Sunk`, `Deck`, `FlatAt`, `Hold`, `Nearest`, `Step`, `Behind`, `Loaded`, `LeadOld`, `OwnOld`, `HueAfterLeft`, `CrowdAfter`, `HuesAfter`, `afterEpochs` | | DEFINED |

There is no computation behind any statement: no search and no simulation was run for this file.

**Not covered here.**

* **`HueAfterLeft`** (even `n ≥ 10`, exactly three colours): `HueSame` with `LeadOld` or `OwnOld`.  It is not shown that it occurs, nor that it cannot, nor what follows it.
* **`EightLeft`**, C1 with `n = 8` and three or more colours, when none of the four states of `SevenLastManyEightRest.Ready` occurs in time (another task).
* **`StopLeft`**, any palette, as in `SevenLastBareJoin.lean`: `OutFar` and `InLess` (both leaders home, the target of one off its column) and `StepLeft` (a last step of a leader with two or more old
  targets of followers) (another task).
* The cases are not shown to be disjoint, and it is not shown that the state of `same_reached` is outside `HueAfterLeft` for each choice of the called follower and the level in its definition; `late_over` does not need it.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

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

namespace SevenLastHueAfter

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Snd Duo Turn)
open SevenRowGroups (ne_zero offs_base)
open SevenReturns (offs_mix)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of ne_of)
open SevenHaltSix (final_look only_one final_of_good lev_ne towards_lev)
open SevenSeenInside (seenBy final_near final_off)
open SevenLastFalls (Views gap_eq rk_close)
open SevenLastSixBelow (way_lt way_gt way_ge)
open SevenLastTwoOld (Keel way_le)

/-! ## 1. One look of a follower and one look of a leader -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β ρ Ξ : ℝ} {i k j p : Fin n} {a : Fin m} {z : ℝ × ℝ} {M : Finset (Fin n)}

/-- **One look of a follower, with its reason.**  As `SevenLastDown.look_why`, whose proof is followed, but a call says where the leaders are: at the level or on one of the rows. -/
theorem look_set (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) :
    z = x i ∨ ∃ a X, Views col x i a X ∧ ∃ β s : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (row X (rk (palette col) a) + s - (x i).2) ∧
      ((s = -(1 / 4) ∧ (∃ β p, Leads x β p ∧ col p = a ∧ Own β (x i).1 ∧ (x p).2 ≠ row X (rk (palette col) a) ∧ SevenLastDown.Closest x col a i β) ∧
          ∀ β p, Leads x β p → (x p).2 = X ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row X k) ∨
        (s = 1 / 4 ∧ ∃ β p, Leads x β p ∧ col p = a ∧ ¬ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β) ∨
        (s = 0 ∧ ((∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row X (rk (palette col) (col q))) ∨
          ∀ β p, Leads x β p → col p = a → SevenLastDown.Closest x col a i β → (x p).2 = row X (rk (palette col) a)))) := by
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
  have needs : ∀ β, Needs n (palette col) W X (x i).1 a β → ∃ p, Leads x β p ∧ col p = a ∧ (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) ∧
      ∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β| := by
    rintro β ⟨hβ, hcl, q, hq, q1, q2, q3⟩
    have hq' := hq
    rw [hWd] at hq'
    rcases Finset.mem_insert.1 hq' with rfl | hq'
    · have q1 : (x i).1 = β := q1
      exact absurd (by rw [q1]; unfold Near; rw [sub_self, abs_zero]; norm_num) (hi β hβ)
    · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq'
      have q1 : (x p).1 = β := q1
      have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) a) := q3
      exact ⟨p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩, q2, fun h => q3 (by rw [h]; unfold row; ring),
        fun k hk hf hc => hcl _ (mem hk) hf hc⟩
  have back : ∀ β p, Leads x β p → col p = a → (x p).2 ≠ row (X + (x i).2) (rk (palette col) a) → (∀ k, k ≠ i → Foll n (x k).1 → col k = a → |(x i).1 - β| ≤ |(x k).1 - β|) →
      Needs n (palette col) W X (x i).1 a β := fun β p hp hc hne hk => by
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    refine ⟨hp.1, fun q hq hf hqc => ?_, _, mem hpi, home β p hp, hc, fun h => hne ?_⟩
    · rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
        by_cases ji : j = i
        · subst ji; exact le_rfl
        · exact hk j ji hf hqc
    · have h : (x p).2 - (x i).2 = row X (rk (palette col) a) := h
      unfold row at h ⊢; linarith
  have low : LowerOff n (palette col) W X a ↔ ∃ β q, Leads x β q ∧ col q < a ∧ (x q).2 ≠ row (X + (x i).2) (rk (palette col) (col q)) := by
    constructor
    · rintro ⟨β, hβ, q, hq, q1, q2, q3⟩
      rw [hWd] at hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd q1 (hi β hβ)
      · obtain ⟨p, -, rfl⟩ := (hQ q).1 hq
        have q3 : (x p).2 - (x i).2 ≠ row X (rk (palette col) (col p)) := q3
        exact ⟨β, p, ⟨hβ, wide_of_near q1⟩, q2, fun h => q3 (by rw [h]; unfold row; ring)⟩
    · rintro ⟨β, p, hp, q2, q3⟩
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      refine ⟨β, hp.1, _, mem hpi, h.lead_near hp, q2, fun h => q3 ?_⟩
      have h : (x p).2 - (x i).2 = row X (rk (palette col) (col p)) := h
      unfold row at h ⊢; linarith
  have aim : ∀ s, t.2 = row X (rk (palette col) a) + s → z.2 = (x i).2 + β * (row (X + (x i).2) (rk (palette col) a) + s - (x i).2) := by
    intro s hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold row; ring
  have settled : Three.Settled n (palette col) W X a → ∀ {β p}, Leads x β p → (x p).2 = X + (x i).2 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x p).2 = row (X + (x i).2) k := by
    intro hSt β p hp
    have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
    rcases (hSt.1 β hp.1 _ (mem hpi) (h.lead_near hp)).2 with h | ⟨k, k1, k2, h⟩
    · have h : (x p).2 - (x i).2 = X := h
      exact .inl (by linarith)
    · have h : (x p).2 - (x i).2 = row X k := h
      exact .inr ⟨k, k1, k2, by unfold row at h ⊢; linarith⟩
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
  rcases hS with ⟨⟨⟨β', hN⟩, nL⟩, ⟨hSt, ⟨⟨β'', hN', hO⟩, ht⟩ | ⟨nO, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨nN, ht⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β'' hN'
    exact .inr ⟨a, _, V, β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl ⟨rfl, ⟨β'', p, h1, h2, hO, h3, h4⟩, fun β q hq => settled hSt hq⟩⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := needs β' hN
    exact .inr ⟨a, _, V, β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr (.inl ⟨rfl, β', p, h1, h2, fun h => nO ⟨β', hN, h⟩, h4⟩)⟩
  · exact .inl (stay ht)
  · refine .inr ⟨a, _, V, β, 0, b0, b1, aim _ (by rw [ht, add_zero]), .inr (.inr ⟨rfl, ?_⟩)⟩
    by_cases hL : LowerOff n (palette col) W X a
    · exact .inl (low.1 hL)
    · exact .inr fun β p hp hc hk => by_contra fun h => nN ⟨⟨β, back β p hp hc h hk⟩, hL⟩

/-- **One look of a follower beside a `Keel`, if both leaders have the last colour `a`** and each half has a follower of this colour: it keeps its height; or it is within `1/4` under the row of
`a` and calls the leader of its half, which is one row higher or more; or it goes up towards this row, and then each leader that it could call is on the row. -/
theorem foll_cases (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (A : Keel M col x Ξ k j)
    (both : ∀ β p, Leads x β p → col p = a) (last : rk (palette col) a = (palette col).card) (half : ∀ β, Base n β → ∃ q, Foll n (x q).1 ∧ col q = a ∧ Own β (x q).1) :
    z.2 = (x i).2 ∨ Views col x i a Ξ ∧ (row Ξ (rk (palette col) a) - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ row Ξ (rk (palette col) a)) ∧
      (((row Ξ (rk (palette col) a) - 1 / 4 ≤ z.2 ∧ z.2 ≤ (x i).2) ∧ ∃ β p, Leads x β p ∧ Own β (x i).1 ∧ SevenLastDown.Closest x col a i β ∧ row Ξ (rk (palette col) a) + 1 ≤ (x p).2) ∨
        (((x i).2 ≤ z.2 ∧ z.2 ≤ row Ξ (rk (palette col) a)) ∧ ∀ β p, Leads x β p → SevenLastDown.Closest x col a i β → (x p).2 = row Ξ (rk (palette col) a))) := by
  have side : ∀ {β}, Base n β → SevenLastDown.Closest x col a i β → Own β (x i).1 := by
    intro β hβ hc
    by_contra hno
    obtain ⟨q, hq, hqc, hqo⟩ := half β hβ
    have hqi : q ≠ i := fun e' => hno (e' ▸ hqo)
    exact absurd (hc q hqi hq hqc) (not_le.2 (own_closer hβ (h.onCol hq) hqo hno))
  rcases look_set h ho hi hT home with rfl | ⟨a', X, V, β, s, b0, b1, hz, hs⟩
  · exact .inl rfl
  obtain rfl := A.level V hi
  obtain ⟨o1, o2⟩ := V.own
  by_cases ha : a' = a
  swap
  · left
    have h0 : (x i).2 - row X (rk (palette col) a') = 0 := by
      by_contra h0
      obtain ⟨β, p, hp, hc, -⟩ := o2 h0
      exact ha (hc.symm.trans (both β p hp))
    rcases hs with ⟨-, ⟨β, p, hp, hc, -⟩, -⟩ | ⟨-, β, p, hp, hc, -⟩ | ⟨rfl, -⟩
    · exact absurd (hc.symm.trans (both β p hp)) ha
    · exact absurd (hc.symm.trans (both β p hp)) ha
    · rw [hz, add_zero, ← neg_sub, h0]; ring
  subst ha
  have low : (x i).2 ≤ row X (rk (palette col) a') := by
    by_contra hlt
    push Not at hlt
    obtain ⟨β, p, hp, -, ht, hc⟩ := o2 (sub_pos.2 hlt).ne'
    rcases ht with ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · exact h1 (side hp.1 hc)
  obtain ⟨o1, -⟩ := abs_le.1 o1
  refine .inr ⟨V, ⟨by linarith, low⟩, ?_⟩
  rcases hs with ⟨rfl, ⟨β₁, p, hp, hc, hO, hne, hcl⟩, hSt⟩ | ⟨-, β₁, p, hp, -, hO, hcl⟩ | ⟨rfl, hs⟩
  · refine .inl ⟨⟨by rw [hz]; exact way_ge (by linarith) (by linarith) b0 b1, by rw [hz]; exact way_le le_rfl (by linarith) b0 b1⟩, β₁, p, hp, hO, hcl, ?_⟩
    rcases hSt β₁ p hp with h1 | ⟨k', k1, k2, h1⟩
    · have : (1 : ℝ) ≤ rk (palette col) a' := by exact_mod_cast rk_pos V.mem
      rw [h1]; unfold row; linarith
    · have hk : k' < rk (palette col) a' := by
        refine lt_of_le_of_ne (last ▸ k2) fun e' => hne ?_
        rw [h1, e']
      have : (k' : ℝ) + 1 ≤ rk (palette col) a' := by exact_mod_cast hk
      rw [h1]; unfold row; linarith
  · exact absurd (side hp.1 hcl) hO
  · refine .inr ⟨⟨by rw [hz]; exact way_ge le_rfl (by linarith) b0 b1, by rw [hz]; exact way_le low (by linarith) b0 b1⟩, fun β₁ p hp hcl => ?_⟩
    rcases hs with ⟨β₂, q, hq, hlt, -⟩ | hs
    · exact absurd (both β₂ q hq) hlt.ne
    · exact hs β₁ p hp (both β₁ p hp) hcl

/-- **One look of a leader in a view that is not good**, every case with its condition; `W` is the least height of a follower.  At `2/5`: down to the other leader that waits there; or it stays; or out.
Elsewhere: out; or level to `2/5`, deep under all followers; or straight down. -/
theorem bad_cases (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hH : ¬ ∃ H, HomeX x H) (hW : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) :
    ∃ W, ((∃ g, Inner n (x g).1 ∧ (x g).2 = W) ∧ ∀ g, Inner n (x g).1 → W ≤ (x g).2) ∧ ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧
      offs b z.1 = offs b (x i).1 + β * (o₁ - offs b (x i).1) ∧ z.2 = (x i).2 + β * (h₁ - (x i).2) ∧
      ((∃ β' p, Leads x β' p ∧ β' ≠ b ∧ offs β' (x p).1 = 2 / 5 ∧ (x p).2 ≤ W + 1 / 10) ∨
        (o₁ = offs b (x i).1 ∧ h₁ = (x i).2) ∨
        (o₁ = 1 / 2 ∧ h₁ = (x i).2 ∧ ((offs b (x i).1 = 2 / 5 ∧ W + 1 / 10 < (x i).2) ∨ (offs b (x i).1 < 2 / 5 ∧ W + 3 / 4 < (x i).2))) ∨
        (h₁ = (x i).2 ∧ (x i).2 ≤ W - 2 * (palette col).card - 2) ∨
        (offs b (x i).1 ≠ 2 / 5 ∧ o₁ = offs b (x i).1 ∧ h₁ ≤ (x i).2 ∧ (2 / 5 < offs b (x i).1 ∨ (x i).2 ≤ W + 3 / 4))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have back : ∀ S : GridView m, Length.down (-(x i).2) (Length.down (x i).2 S) = S := fun S => by
    unfold Length.down
    rw [Finset.image_image]
    refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
    show (((q.1.1, q.1.2 - (x i).2 - -(x i).2), q.2) : (ℝ × ℝ) × Fin m) = q
    rw [sub_neg_eq_add, sub_add_cancel]
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hlow⟩, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x i).2) hS'
    rwa [back] at h
  refine ⟨w + (x i).2, ⟨?_, fun g hg => ?_⟩, offs b' t.1, t.2 + (x i).2, β, b0, b1, by rw [hz]; exact offs_mix hb _ _ _, by rw [hz]; rfl, ?_⟩
  · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    exact ⟨j, h2, by rw [← hqw]; show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring⟩
  · have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
    change w ≤ (x g).2 - (x i).2 at this
    linarith
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, ⟨⟨l, hlQ, ⟨b'', hb'', hne, hw'', h3, h4, h5⟩⟩, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h5, rfl⟩⟩⟩ | ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · obtain ⟨p, -, rfl⟩ := (hQ l).1 hlQ
    have h5 : (x p).2 - (x i).2 ≤ w + 1 / 10 := h5
    exact .inl ⟨b'', p, ⟨hb'', hw''⟩, hne, h3, by linarith⟩
  · exact .inr (.inl ⟨rfl, zero_add _⟩)
  · exact .inr (.inr (.inl ⟨half, zero_add _, .inl ⟨h, by linarith [not_le.1 h5]⟩⟩))
  · exact .inr (.inr (.inr (.inl ⟨zero_add _, by linarith⟩)))
  · exact .inr (.inr (.inl ⟨half, zero_add _, .inr ⟨h6.1, by linarith [h6.2]⟩⟩))
  · refine .inr (.inr (.inr (.inr ⟨h, rfl, by show w - 2 * _ - 2 + (x i).2 ≤ _; linarith [not_le.1 h5], ?_⟩)))
    rcases lt_or_gt_of_ne h with h7 | h7
    · exact .inr (by by_contra h8; exact h6 ⟨h7, by linarith⟩)
    · exact .inl h7

/-- **One look of a leader at its base in a final view**, if both leaders have the colour `a` and `k` is on its row: it stays on its column and does not go up; and it comes under one row above that
of `a` only if some follower calls exactly `1/4` off its row, or if it is there already. -/
theorem good_cases (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b) (hW : ¬ ∃ H, WaitX x H)
    (A : Keel M col x Ξ k j) (kc : col k = a) (both : ∀ β p, Leads x β p → col p = a) (last : rk (palette col) a = (palette col).card) {a' : Fin m} (ha' : a' ∈ palette col)
    (hI : InFinal n (palette col) (seenBy col x i a') Ξ) (high : row Ξ (rk (palette col) a) + 1 ≤ (x i).2) :
    (z.1 = b ∧ z.2 ≤ (x i).2) ∧ (row Ξ (rk (palette col) a) + 1 ≤ z.2 ∨ ∃ f, Foll n (x f).1 ∧ col f = a ∧ SevenSeenOver.Full col x b Ξ f) := by
  have hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0 := ⟨k, A.fk, A.zero⟩
  obtain ⟨h1, h2⟩ := final_look h ho hl home hT hW ha' hI hex
  refine ⟨⟨h1, h2 fun β p hp => ⟨k, A.fk, kc.trans (both β p hp).symm⟩⟩, ?_⟩
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β p hp => by
    rw [home β p hp]
    unfold Outside
    split_ifs with hb
    · rw [hb, abs_zero]; norm_num
    · rw [sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, p, hp, hne⟩
    exact hne (home β p hp)
  obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h ho hl hT hH hW hin ha' hI hex
  have a1 : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos (kc ▸ mem_palette col k)
  have up : row Ξ (rk (palette col) a) + 1 ≤ zt.2 → row Ξ (rk (palette col) a) + 1 ≤ z.2 := fun h => by
    rw [hz]; exact way_ge high h b0 b1
  have top : row Ξ (rk (palette col) a) + 1 ≤ Ξ := by unfold row; linarith
  rcases hc with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h3⟩ | ⟨-, ⟨h3, -⟩ | ⟨h3, -⟩⟩⟩
  · exact .inl (up top)
  · by_cases hfa : col f = a
    · exact .inr ⟨f, hf, hfa, hF⟩
    left; refine up ?_
    have hr : rk (palette col) (col f) < rk (palette col) a := lt_of_le_of_ne (last ▸ rk_le _ _) fun e' => hfa (rk_eq_of_mem (mem_palette col f) (kc ▸ mem_palette col k) e')
    have : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hr
    rw [h3]; unfold rowOf row; linarith
  · exact .inl (up (by rw [h3]; exact high))
  · exact .inl (up (by rw [h3]; exact top))

end views

/-! ## 2. The state of one leader, in numbers -/

section numbers

variable {Y o h o' h' y y' u u' γ W o₁ h₁ κ : ℝ} {P P' : Prop}

/-- **The lanes of a leader**: it is at distance `o` outside its base and at height `h`, its target at `o'` and `h'`.  On its column; or going out, level, more than `1/2` above `Y`; or outside,
but not at `2/5`, and going straight down. -/
def Lane (Y o h o' h' : ℝ) : Prop := (o = 0 ∧ o' = 0) ∨ (o ≤ o' ∧ h' = h ∧ Y + 1 / 2 < h) ∨ (0 < o ∧ o' = o ∧ o ≠ 2 / 5 ∧ h' ≤ h)

/-- **What holds for a leader before the first common height.**  `Y` is the row of its colour, `y` and `y'` are the heights of the place and of the target of the closest follower of its colour in its
half; `P` says that some follower of the half is at `Y` with a target under it. -/
structure Fine (Y o h o' h' y y' : ℝ) (P : Prop) : Prop where
  lane : Lane Y o h o' h'
  sunk : o = 0 → h ≤ Y → h' ≤ Y
  up : y < y' → h ≤ Y ∧ h' ≤ Y
  call : o = 0 → Y + 1 ≤ h → Y + 1 ≤ h' ∨ (y = Y - 1 / 4 ∧ y' = Y - 1 / 4)
  pend : P → (Y + 1 ≤ h ∧ Y + 1 ≤ h') ∨ (2 / 5 < o ∧ o' = o)

/-- The leader goes on. -/
theorem Fine.move (F : Fine Y o h o' h' y y' P) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (r0 : 0 ≤ o) (r1 : 0 ≤ o') : Fine Y (o + γ * (o' - o)) (h + γ * (h' - h)) o' h' y y' P := by
  have hor : o + γ * (o' - o) = 0 → (h' = h ∧ Y + 1 / 2 < h) ∨ o = 0 := by
    intro h0
    rcases F.lane with ⟨h1, -⟩ | ⟨-, h1, h2⟩ | ⟨h1, h2, -⟩
    · exact .inr h1
    · exact .inl ⟨h1, h2⟩
    · rw [h2, sub_self, mul_zero, add_zero] at h0; exact .inr h0
  refine ⟨?_, fun h0 h1 => ?_, fun h0 => ?_, fun h0 h1 => ?_, fun hp => ?_⟩
  · rcases F.lane with ⟨rfl, rfl⟩ | ⟨h1, rfl, h3⟩ | ⟨h1, rfl, h3, h4⟩
    · exact .inl ⟨by ring, rfl⟩
    · exact .inr (.inl ⟨way_le h1 le_rfl g0 g1, by ring, by rw [sub_self, mul_zero, add_zero]; exact h3⟩)
    · refine .inr (.inr ⟨?_, ?_, ?_, way_ge h4 le_rfl g0 g1⟩) <;> rw [sub_self, mul_zero, add_zero]
      · exact h1
      · exact h3
  · by_contra h2
    push Not at h2
    rcases hor h0 with ⟨h3, h4⟩ | h3
    · rw [h3] at h2; rw [h3, sub_self, mul_zero, add_zero] at h1; linarith
    · rcases le_or_gt h Y with h4 | h4
      · linarith [F.sunk h3 h4]
      · linarith [way_gt h4 h2 g0 g1]
  · obtain ⟨h1, h2⟩ := F.up h0
    exact ⟨way_le h1 h2 g0 g1, h2⟩
  · by_contra h2
    push Not at h2
    rcases hor h0 with ⟨h3, h4⟩ | h3
    · rw [h3, sub_self, mul_zero, add_zero] at h1; linarith [h2.1]
    · rcases le_or_gt (Y + 1) h with h4 | h4
      · rcases F.call h3 h4 with h5 | h5
        · linarith [h2.1]
        · exact h2.2 h5.1 h5.2
      · linarith [way_lt h4 h2.1 g0 g1]
  · rcases F.pend hp with ⟨h1, h2⟩ | ⟨h1, rfl⟩
    · exact .inl ⟨way_ge h1 h2 g0 g1, h2⟩
    · right; rw [sub_self, mul_zero, add_zero]; exact ⟨h1, rfl⟩

/-- The leader looks without a good view, in the cases of `bad_cases` in which the other leader does not wait at `2/5`: it goes far down, or `Fine` lasts. -/
theorem Fine.bad (F : Fine Y o h o h y y' P) (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (r0 : 0 ≤ o) (κ0 : 0 ≤ κ) (W0 : Y - 1 / 4 ≤ W) (W1 : W ≤ Y)
    (hc : (o₁ = o ∧ h₁ = h) ∨ (o₁ = 1 / 2 ∧ h₁ = h ∧ ((o = 2 / 5 ∧ W + 1 / 10 < h) ∨ (o < 2 / 5 ∧ W + 3 / 4 < h))) ∨ (h₁ = h ∧ h ≤ W - 2 * κ - 2) ∨
      (o ≠ 2 / 5 ∧ o₁ = o ∧ h₁ ≤ h ∧ (2 / 5 < o ∨ h ≤ W + 3 / 4))) :
    (h ≤ Y - 1 ∧ h + γ * (h₁ - h) ≤ Y - 1) ∨ Fine Y o h (o + γ * (o₁ - o)) (h + γ * (h₁ - h)) y y' P := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨h1, rfl, h2, h3⟩
  · right; simpa using F
  · right
    have hh : Y + 1 / 2 < h₁ := by
      rcases hc with ⟨h1, h2⟩ | ⟨-, h2⟩
      · rcases F.lane with ⟨h3, -⟩ | ⟨-, -, h3⟩ | ⟨-, -, h3, -⟩
        · linarith
        · exact h3
        · exact absurd h1 h3
      · linarith
    have ho : o ≤ 2 / 5 := by rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    rw [sub_self, mul_zero, add_zero]
    exact ⟨.inr (.inl ⟨way_ge le_rfl (by linarith) g0 g1, rfl, hh⟩), fun _ h => by linarith, F.up, fun _ h => .inl h, fun hp => .inl (by
      rcases F.pend hp with h | h
      · exact h
      · linarith [h.1])⟩
  · left; rw [sub_self, mul_zero, add_zero]; constructor <;> linarith
  · right
    have h4 : h + γ * (h₁ - h) ≤ h := way_le le_rfl h2 g0 g1
    rw [sub_self, mul_zero, add_zero]
    refine ⟨?_, fun _ h => h4.trans h, fun h => ⟨(F.up h).1, h4.trans (F.up h).1⟩, fun h5 h6 => ?_, fun hp => ?_⟩
    · rcases r0.eq_or_lt with h5 | h5
      · exact .inl ⟨h5.symm, h5.symm⟩
      · exact .inr (.inr ⟨h5, rfl, h1, h4⟩)
    · rcases h3 with h3 | h3 <;> linarith
    · rcases F.pend hp with h | h
      · rcases h3 with h3 | h3
        · exact .inr ⟨h3, rfl⟩
        · linarith [h.1]
      · exact .inr ⟨h.1, rfl⟩

/-- The leader looks at its base in a final view, as in `good_cases`. -/
theorem Fine.good (F : Fine Y 0 h 0 h y y' P) (low : Y - 1 / 4 ≤ y') (h1 : h₁ ≤ h) (h2 : Y + 1 ≤ h → Y + 1 ≤ h₁ ∨ (y = Y - 1 / 4 ∧ ¬ P)) : Fine Y 0 h 0 h₁ y y' P := by
  refine ⟨.inl ⟨rfl, rfl⟩, fun _ h => h1.trans h, fun h => ⟨(F.up h).1, h1.trans (F.up h).1⟩, fun _ h3 => ?_, fun hp => ?_⟩
  · refine (h2 h3).imp id fun h4 => ⟨h4.1, le_antisymm (not_lt.1 fun h5 => ?_) low⟩
    linarith [(F.up (h4.1 ▸ h5)).1]
  · rcases F.pend hp with h | h
    · exact .inl ⟨h.1, (h2 h.1).resolve_right fun h => h.2 hp⟩
    · linarith [h.1]

/-- A follower has an event. -/
theorem Fine.foll (F : Fine Y o h o' h' y y' P) (h1 : u < u' → y < y' ∨ (h ≤ Y ∧ h' ≤ Y)) (h2 : y = Y - 1 / 4 → y' = Y - 1 / 4 → o = 0 → Y + 1 ≤ h → u = Y - 1 / 4 ∧ u' = Y - 1 / 4)
    (h3 : P' → P ∨ (Y + 1 ≤ h ∧ Y + 1 ≤ h') ∨ (2 / 5 < o ∧ o' = o)) : Fine Y o h o' h' u u' P' :=
  ⟨F.lane, F.sunk, fun h => (h1 h).elim F.up id, fun h h' => (F.call h h').imp id fun q => h2 q.1 q.2 h h', fun h => (h3 h).elim F.pend id⟩

end numbers

/-! ## 3. The state of the run before the first common height -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p f k q q' i j : Fin w.1.n} {a : Fin w.1.m}
  {s t u T N J : ℕ} {Ξ Y H β : ℝ} {M : Finset (Fin w.1.n)}

/-- `q` is the follower of the colour `a` in the half of `β` that is closest to `β`; this does not depend on the time (`Nearest.at`). -/
structure Nearest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (β : ℝ) (q : Fin w.1.n) (t : ℕ) : Prop where
  foll : Inner w.1.n (plc r α c t q).1
  hue : w.1.col q = a
  own : Own β (plc r α c t q).1
  least : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → |(plc r α c t q).1 - β| ≤ |(plc r α c t i).1 - β|

theorem Nearest.at (h : Nearest r α c a β q s) (D : Duo r α c e b b' l l') (t : ℕ) : Nearest r α c a β q t := by
  refine ⟨D.inner t h.foll, h.hue, by rw [D.column t h.foll]; exact h.own, fun i hi hc => ?_⟩
  have hi' := D.inner s hi
  rw [D.column t h.foll, D.column t hi']
  exact h.least i hi' hc

/-- **What does not change**: the run is open up to `T`; `M` are the followers of other colours than `a`; `a` is the last colour, and both leaders have it; `Y` is its row under `Ξ`; `q` and `q'` are the
closest followers of this colour in the two halves, and `k` is another one. -/
structure Hold (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' k q q' : Fin w.1.n) (a : Fin w.1.m) (M : Finset (Fin w.1.n))
    (Ξ Y : ℝ) (T : ℕ) : Prop where
  opn : Opn r α c e b b' l l' T
  mem : ∀ i, i ∈ M ↔ w.1.col i ≠ a
  last : rk (palette w.1.col) a = (palette w.1.col).card
  both : w.1.col l = a ∧ w.1.col l' = a
  level : Y = row Ξ (rk (palette w.1.col) a)
  kf : Inner w.1.n (plc r α c 0 k).1
  kc : w.1.col k = a
  kq : k ≠ q ∧ k ≠ q'
  near : Nearest r α c a b q 0
  near' : Nearest r α c a b' q' 0

/-- `Fine` for the leader `p` with base `β` and the closest follower `q` of its half. -/
def FineAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c Y β : ℝ) (p q : Fin w.1.n) (t : ℕ) : Prop :=
  Fine Y (offs β (plc r α c t p).1) (plc r α c t p).2 (offs β (tgt r α c t p).1) (tgt r α c t p).2 (plc r α c t q).2 (tgt r α c t q).2
    (∃ f, (Inner w.1.n (plc r α c t f).1 ∧ Own β (plc r α c t f).1) ∧ (plc r α c t f).2 = Y ∧ (tgt r α c t f).2 < Y)

/-- The leader `p` is one row or more under `Y`, place and target. -/
def Sunk (r : SepERun (axesAt δ) program w.1 w.junk) (α c Y : ℝ) (p : Fin w.1.n) (t : ℕ) : Prop := (plc r α c t p).2 ≤ Y - 1 ∧ (tgt r α c t p).2 ≤ Y - 1

/-- **The state that lasts until the first common height** (`FlatAt`). -/
structure Deck (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' q q' : Fin w.1.n) (a : Fin w.1.m) (Ξ Y : ℝ) (t : ℕ) : Prop where
  band : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → (plc r α c t i).2 ≤ Y
  rest : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ≠ q → i ≠ q' → (plc r α c t i).2 = Y ∧ (tgt r α c t i).2 = Y
  cap : ∀ i, Inner w.1.n (plc r α c t i).1 → ((plc r α c t i).2 ≤ Y → (tgt r α c t i).2 ≤ Y) ∧ (Y < (plc r α c t i).2 → Y ≤ (tgt r α c t i).2)
  low : ∀ i, Inner w.1.n (plc r α c t i).1 → (Y - 1 / 4 ≤ (plc r α c t i).2 ∧ Y - 1 / 4 ≤ (tgt r α c t i).2) ∧ (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4
  rim : 0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1
  rim' : 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1
  top : (plc r α c t l).2 ≤ Ξ ∧ (tgt r α c t l).2 ≤ Ξ
  top' : (plc r α c t l').2 ≤ Ξ ∧ (tgt r α c t l').2 ≤ Ξ
  lead : Sunk r α c Y l t ∨ Sunk r α c Y l' t ∨ (FineAt r α c Y b l q t ∧ FineAt r α c Y b' l' q' t)

/-- **A common height**: all followers are at `Y`, and both leaders are on their home lines to `Y`. -/
def FlatAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' Y : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  SevenLastManyEightAligned.Flat r α c Y t ∧ SevenLastManyEightAligned.OnLine r α c b Y l t ∧ SevenLastManyEightAligned.OnLine r α c b' Y l' t

theorem Hold.symm (A : Hold r α c e b b' l l' k q q' a M Ξ Y T) : Hold r α c e b' b l' l k q' q a M Ξ Y T :=
  ⟨A.opn.symm, A.mem, A.last, A.both.symm, A.level, A.kf, A.kc, A.kq.symm, A.near', A.near⟩

theorem Deck.symm (S : Deck r α c b b' l l' q q' a Ξ Y t) : Deck r α c b' b l' l q' q a Ξ Y t :=
  ⟨S.band, fun i hi hc h h' => S.rest i hi hc h' h, S.cap, S.low, S.rim', S.rim, S.top', S.top, by
    rcases S.lead with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h.symm)⟩

theorem FlatAt.symm (h : FlatAt r α c b b' Y l l' t) : FlatAt r α c b' b Y l' l t := ⟨h.1, h.2.2, h.2.1⟩

/-- **One event has one robot.** -/
theorem one_robot (D : Duo r α c e b b' l l') (t : ℕ) : ∃ i, (∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j) ∧
    ((∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
      (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) i = plc r α c t i ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i))) := by
  have key : ∀ i, (∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j) → ∃ i, (∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j) ∧
    ((∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧ tgt r α c (t + 1) i = tgt r α c t i) ∨
      (r.Looks t i ∧ tgt r α c t i = plc r α c t i ∧ plc r α c (t + 1) i = plc r α c t i ∧ Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i))) := fun i h =>
    ⟨i, h, (D.one t i).imp id fun h => ⟨h.1, h.2.1, congrFun h.2.2.1 i, h.2.2.2⟩⟩
  rcases SevenTrueBreaks.run_sees D.adm D.n5 D.two (D.stay t).framed with ⟨h1, h2⟩ | ⟨i, -, -, -, -, h1, h2⟩ | ⟨i, -, h1, h2, -⟩
  · exact key l fun j _ => ⟨congrFun h1 j, congrFun h2 j⟩
  · exact key i fun j hj => ⟨h1 j hj, congrFun h2 j⟩
  · exact key i fun j hj => ⟨congrFun h1 j, h2 j hj⟩

/-- A follower that looks while the leader `p` is outside stays. -/
theorem outside_stay (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hp : Leads (plc r α c t) β p) (h3 : 0 < offs β (plc r α c t p).1) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) : tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have hb := ne_zero D.n5 D.even hp.1
  rcases SevenMixed.rule_foll D.n5 (D.cells t) hi hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
  · exact h
  · exact absurd ⟨h, h'⟩ (O.no_wait ht)
  · exact h
  · refine absurd ?_ (h.1 β p hp).1
    unfold Outside
    rw [ite_eq_right hb, ← SevenReturns.offs_end hb]; exact h3

namespace Hold

variable (A : Hold r α c e b b' l l' k q q' a M Ξ Y T)
include A

theorem lead_hue (hp : Leads (plc r α c t) β p) : w.1.col p = a := by
  rcases A.opn.duo.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact A.both.1
  · exact A.both.2

theorem row_hue (hc : w.1.col i = a) : rowOf w.1.col Ξ i = Y := by unfold rowOf; rw [hc, A.level]

theorem gap_hue (hc : w.1.col i = a) (t : ℕ) : gap w.1.col (plc r α c t) Ξ i = (plc r α c t i).2 - Y := by unfold gap; rw [A.row_hue hc]

/-- The other rows are one or more higher. -/
theorem row_other (hc : w.1.col i ≠ a) : Y + 1 ≤ rowOf w.1.col Ξ i := by
  have h1 : rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a :=
    lt_of_le_of_ne (A.last ▸ rk_le _ _) fun e' => hc (rk_eq_of_mem (mem_palette _ i) (A.kc ▸ mem_palette _ k) e')
  have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h1
  rw [A.level]; unfold rowOf row; linarith

theorem level_low : Y + 1 ≤ Ξ := by
  have : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos (A.kc ▸ mem_palette w.1.col k)
  rw [A.level]; unfold row; linarith

theorem k_at (S : Deck r α c b b' l l' q q' a Ξ Y t) : (plc r α c t k).2 = Y ∧ (tgt r α c t k).2 = Y := S.rest k (A.opn.duo.inner t A.kf) A.kc A.kq.1 A.kq.2

/-- The closest follower of a half is the only one that is closest. -/
theorem is_near (tm : Team (plc r α c t) w.1.col e) (hq : Nearest r α c a β q t) (hβ : Base w.1.n β) (hi : Inner w.1.n (plc r α c t i).1)
    (h : i ≠ q → |(plc r α c t i).1 - β| ≤ |(plc r α c t q).1 - β|) (hc : w.1.col i = a ∨ |(plc r α c t q).1 - β| ≤ |(plc r α c t i).1 - β|) : i = q := by
  by_contra hne
  exact hne (only_one tm A.opn.duo.even hβ hi.foll hq.foll.foll (h hne) (hc.elim (hq.least i hi) id))

theorem keel (S : Deck r α c b b' l l' q q' a Ξ Y t) (tm : Team (plc r α c t) w.1.col e) : Keel M w.1.col (plc r α c t) Ξ k q := by
  have D := A.opn.duo
  have hk := D.inner t A.kf
  have hq := A.near.at D t
  have hq' := A.near'.at D t
  have out : ∀ {i}, w.1.col i = a → i ∉ M := fun h h' => (A.mem _).1 h' h
  refine ⟨out A.kc, hk.foll, ?_, by rw [A.gap_hue A.kc, (A.k_at S).1, sub_self], out hq.hue, hq.foll.foll, A.kq.1.symm, fun i hi hF => ?_⟩
  · rintro ⟨β, p, hp, -, hm⟩
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact A.kq.1 (A.is_near tm hq hp.1 hk (fun _ => hm q (out hq.hue) hq.foll.foll (hq.hue.trans A.kc.symm)) (.inl A.kc))
    · exact A.kq.2 (A.symm.is_near tm hq' hp.1 hk (fun _ => hm q' (out hq'.hue) hq'.foll.foll (hq'.hue.trans A.kc.symm)) (.inl A.kc))
  · have hc : w.1.col i = a := not_not.1 fun h => hi ((A.mem i).2 h)
    have h1 := S.band i (inner_of tm hF) hc
    have h2 := (S.low i (inner_of tm hF)).1.1
    rw [A.gap_hue hc, abs_le]; constructor <;> linarith

theorem home_at (S : Deck r α c b b' l l' q q' a Ξ Y t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧ Keel M w.1.col (plc r α c t) Ξ k q := by
  have K := SevenHaltSix.at_home (Ξ := Ξ) (K := fun _ _ => True) A.opn.duo (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, A.keel S K.team⟩

theorem zero_of_good (S : Deck r α c b b' l l' q q' a Ξ Y t) (hS : Snd w.1.col (plc r α c t) i) : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  exact ⟨le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead t) h D.b0 i hS) S.rim.1,
    le_antisymm (not_lt.1 fun h => SevenMixed.out_not_snd (D.lead' t) h D.b0' i hS) S.rim'.1⟩

/-- A homecoming is a common height. -/
theorem flat_of_home (S : Deck r α c b b' l l' q q' a Ξ Y t) (h : HomeX (plc r α c t) H) : FlatAt r α c b b' Y l l' t := by
  have D := A.opn.duo
  obtain rfl : H = Y := (h.1 k (D.inner t A.kf)).symm.trans (A.k_at S).1
  exact ⟨h.1, h.2.1 b l (D.lead t), h.2.1 b' l' (D.lead' t)⟩

/-- **A good view of a leader is a final one under `Ξ`, or there is a common height.** -/
theorem good_or (S : Deck r α c b b' l l' q q' a Ξ Y t) (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    FlatAt r α c b b' Y l l' t ∨ ∃ a' ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Ξ := by
  have D := A.opn.duo
  obtain ⟨z1, z2⟩ := A.zero_of_good S hS
  obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
  have hk := D.inner t A.kf
  -- a final view is one under `Ξ`
  have fin : (∃ a' ∈ palette w.1.col, ∃ X, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X) →
      ∃ a' ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') Ξ := by
    rintro ⟨a', ha', X, hI⟩
    have k0 : gap w.1.col (plc r α c t) X k = 0 := by
      by_contra h0
      obtain ⟨β₁, p₁, hp₁, -, hm, -⟩ := final_off hI hk (ne_of tm hk.foll hp) (lev_ne h0)
      rcases D.third hp₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have hq := A.near.at D t
        exact A.kq.1 (A.is_near tm hq hp₁.1 hk (fun _ => hm q (ne_of tm hq.foll.foll hp) hq.foll (hq.hue.trans A.kc.symm)) (.inl A.kc))
      · have hq := A.near'.at D t
        exact A.kq.2 (A.symm.is_near tm hq hp₁.1 hk (fun _ => hm q' (ne_of tm hq.foll.foll hp) hq.foll (hq.hue.trans A.kc.symm)) (.inl A.kc))
    have k1 := K.zero
    rw [gap_eq] at k0 k1
    obtain rfl : X = Ξ := by linarith
    exact ⟨a', ha', hI⟩
  obtain ⟨a', ha', -, X, hX | hX⟩ := id hS
  swap
  · exact .inr (fin ⟨a', ha', X, hX⟩)
  have good : ∀ i, Foll w.1.n (plc r α c t i).1 → (plc r α c t i).2 = X ∨ gap w.1.col (plc r α c t) X i = 0 := fun i hi =>
    SevenLastMono.service_good tm hp hX hi fun β q hq _ => home β q hq
  have at_ : ∀ {β p'}, Leads (plc r α c t) β p' → plc r α c t p' = (β, X) := fun hp' => SevenLastMono.service_home tm hp hX hp' (home _ _ hp')
  rcases good k hk.foll with h | h
  · left
    obtain rfl : X = Y := h.symm.trans (A.k_at S).1
    have on : ∀ {β p'}, β ≠ 0 → Leads (plc r α c t) β p' → SevenLastManyEightAligned.OnLine r α c β X p' t := fun h0 hp' => by
      unfold SevenLastManyEightAligned.OnLine
      rw [at_ hp', offs_base h0]; norm_num
    refine ⟨fun f hf => (good f hf.foll).resolve_right fun h => ?_, on D.b0 (D.lead t), on D.b0' (D.lead' t)⟩
    have h1 := rowOf_le w.1.col X f
    have h2 := (S.low f hf).1.1
    unfold gap at h; linarith
  · have k1 := K.zero
    rw [gap_eq] at h k1
    obtain rfl : X = Ξ := by linarith
    refine .inr (fin (final_of_good tm home (Ξ := X) (fun f hf => ?_) hp hS))
    rw [(good f hf).resolve_left fun h => ?_, abs_zero]
    · norm_num
    · linarith [(S.low f (inner_of tm hf)).2.1]

/-- **A leader far under `Y` excludes a common height and every good view.** -/
theorem sunk_blind (S : Deck r α c b b' l l' q q' a Ξ Y t) (h : Sunk r α c Y l t ∨ Sunk r α c Y l' t) : (¬ FlatAt r α c b b' Y l l' t) ∧ (¬ ∃ H, HomeX (plc r α c t) H) ∧
    ∀ β p, Leads (plc r α c t) β p → ¬ Snd w.1.col (plc r α c t) p := by
  have D := A.opn.duo
  have flat : ¬ FlatAt r α c b b' Y l l' t := by
    rintro ⟨-, ⟨⟨h1, -⟩, h2⟩, ⟨h3, -⟩, h4⟩
    rcases h with h | h <;> linarith [h.1]
  refine ⟨flat, fun ⟨H, hH⟩ => flat (A.flat_of_home S hH), fun β p hp hS => ?_⟩
  obtain ⟨a', ha', hI⟩ := (A.good_or S hp hS).resolve_left flat
  obtain ⟨z1, z2⟩ := A.zero_of_good S hS
  obtain ⟨tm, home, -⟩ := A.home_at S z1 z2
  have rows : ∀ k', k' ≤ (palette w.1.col).card → Y ≤ row Ξ k' := fun k' hk' => by
    have : (k' : ℝ) ≤ rk (palette w.1.col) a := by rw [A.last]; exact_mod_cast hk'
    rw [A.level]; unfold row; linarith
  have high : ∀ {β p'}, Leads (plc r α c t) β p' → Y ≤ (plc r α c t p').2 := by
    intro β p' hp'
    rcases SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hI hp' (home β p' hp') with ⟨h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨-, h1, -⟩
    · rw [h1]; exact rows _ (rk_le _ _)
    · rw [h1]; linarith [A.level_low]
    · exact (rows _ (rk_le _ _)).trans h1
    · exact (rows _ le_rfl).trans h1
  rcases h with h | h
  · linarith [h.1, high (D.lead t)]
  · linarith [h.1, high (D.lead' t)]

/-- A follower that looks while a leader is outside stays. -/
theorem home_or_stay (S : Deck r α c b b' l l' q q' a Ξ Y t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1)
    (hT : Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i)) :
    tgt r α c (t + 1) i = plc r α c t i ∨ offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := A.opn.duo
  have out : ∀ {β p}, Leads (plc r α c t) β p → 0 < offs β (plc r α c t p).1 → tgt r α c (t + 1) i = plc r α c t i := fun hp h =>
    outside_stay A.opn ht hp h hi hT
  rcases S.rim.1.eq_or_lt with z1 | z1
  · rcases S.rim'.1.eq_or_lt with z2 | z2
    · exact .inr ⟨z1.symm, z2.symm⟩
    · exact .inl (out (D.lead' t) z2)
  · exact .inl (out (D.lead t) z1)

end Hold

/-! ## 4. One event keeps the state -/

/-- What one event does to the heights of a follower `i`: it goes on, or it keeps them; or it looks and goes towards the row of `a` or `1/4` under it, with the reason. -/
def Step (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (a : Fin w.1.m) (Ξ Y : ℝ) (i : Fin w.1.n) (t : ℕ) : Prop :=
  (∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
  (((plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧ (tgt r α c t i).2 = (plc r α c t i).2) ∧ (offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0) ∧
    Views w.1.col (plc r α c t) i a Ξ ∧ (Y - 1 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ Y) ∧
    (((Y - 1 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ (plc r α c t i).2) ∧ ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t i).1 ∧
        SevenLastDown.Closest (plc r α c t) w.1.col a i β ∧ Y + 1 ≤ (plc r α c t p).2) ∨
      (((plc r α c t i).2 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ Y) ∧
        ∀ β p, Leads (plc r α c t) β p → SevenLastDown.Closest (plc r α c t) w.1.col a i β → (plc r α c t p).2 = Y)))

theorem Step.symm (h : Step r α c b b' l l' a Ξ Y i t) : Step r α c b' b l' l a Ξ Y i t := h.imp id fun h => ⟨h.1, h.2.1.symm, h.2.2⟩

/-- Nothing changes for the leader `p` if it and the followers have no event. -/
theorem fine_same (D : Duo r α c e b b' l l') (F : FineAt r α c Y β p q t) (hq : Inner w.1.n (plc r α c t q).1) (hp : plc r α c (t + 1) p = plc r α c t p ∧ tgt r α c (t + 1) p = tgt r α c t p)
    (hf : ∀ f, Inner w.1.n (plc r α c t f).1 → plc r α c (t + 1) f = plc r α c t f ∧ tgt r α c (t + 1) f = tgt r α c t f) : FineAt r α c Y β p q (t + 1) := by
  unfold FineAt
  rw [hp.1, hp.2, (hf q hq).1, (hf q hq).2]
  refine Fine.foll F .inl (fun h1 h2 _ _ => ⟨h1, h2⟩) ?_
  rintro ⟨f, ⟨h1, h2⟩, h3, h4⟩
  have h1' := D.inner t h1
  rw [(hf f h1').1] at h2 h3
  rw [(hf f h1').2] at h4
  exact .inl ⟨f, ⟨h1', h2⟩, h3, h4⟩

namespace Hold

variable (A : Hold r α c e b b' l l' k q q' a M Ξ Y T)
include A

theorem step (S : Deck r α c b b' l l' q q' a Ξ Y t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) : Step r α c b b' l l' a Ξ Y i t := by
  have D := A.opn.duo
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨γ, g0, g1, by rw [e1]; rfl, by rw [e2]⟩
  have stay : (tgt r α c (t + 1) i).2 = (plc r α c t i).2 → Step r α c b b' l l' a Ξ Y i t := fun h =>
    .inl ⟨0, le_rfl, zero_le_one, by rw [e1]; ring, by rw [h, e0]⟩
  rcases A.home_or_stay S ht hi hT with h | ⟨z1, z2⟩
  · exact stay (by rw [h])
  obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
  have half : ∀ β, Base w.1.n β → ∃ q, Foll w.1.n (plc r α c t q).1 ∧ w.1.col q = a ∧ Own β (plc r α c t q).1 := by
    intro β hβ
    obtain ⟨p, hp⟩ := tm.lead_ex hβ
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have h := A.near.at D t
      exact ⟨q, h.foll.foll, h.hue, h.own⟩
    · have h := A.near'.at D t
      exact ⟨q', h.foll.foll, h.hue, h.own⟩
  have h := foll_cases tm D.even hi.foll hT home K (fun β p hp => A.lead_hue hp) A.last half
  rw [← A.level] at h
  rcases h with h | ⟨V, h1, h2⟩
  · exact stay h
  · exact .inr ⟨⟨by rw [e1], by rw [e0]⟩, ⟨z1, z2⟩, V, h1, h2⟩

/-- Who is closest to a base for the colour `a` in its own view, in its own half, is the closest follower of this colour. -/
theorem closest_eq (tm : Team (plc r α c t) w.1.col e) (hp : Leads (plc r α c t) β p) (hi : Inner w.1.n (plc r α c t i).1) (hc : w.1.col i = a)
    (h : SevenLastDown.Closest (plc r α c t) w.1.col a i β) : i = q ∨ i = q' := by
  have D := A.opn.duo
  rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · have hq := A.near.at D t
    exact .inl (A.is_near tm hq hp.1 hi (fun hne => h q hne.symm hq.foll.foll hq.hue) (.inl hc))
  · have hq := A.near'.at D t
    exact .inr (A.symm.is_near tm hq hp.1 hi (fun hne => h q' hne.symm hq.foll.foll hq.hue) (.inl hc))

/-- **The fields of `Deck` for a follower.** -/
theorem foll_next (S : Deck r α c b b' l l' q q' a Ξ Y t) (ht : t ≤ T) (hi : Inner w.1.n (plc r α c t i).1) :
    (w.1.col i = a → (plc r α c (t + 1) i).2 ≤ Y) ∧ (w.1.col i = a → i ≠ q → i ≠ q' → (plc r α c (t + 1) i).2 = Y ∧ (tgt r α c (t + 1) i).2 = Y) ∧
      (((plc r α c (t + 1) i).2 ≤ Y → (tgt r α c (t + 1) i).2 ≤ Y) ∧ (Y < (plc r α c (t + 1) i).2 → Y ≤ (tgt r α c (t + 1) i).2)) ∧
      (Y - 1 / 4 ≤ (plc r α c (t + 1) i).2 ∧ Y - 1 / 4 ≤ (tgt r α c (t + 1) i).2) ∧ (plc r α c (t + 1) i).2 < Ξ - 1 / 4 ∧ (tgt r α c (t + 1) i).2 < Ξ - 1 / 4 := by
  obtain ⟨c1, c2⟩ := S.cap i hi
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := S.low i hi
  have lv := A.level_low
  rcases A.step S ht hi with ⟨γ, g0, g1, e1, e2⟩ | ⟨⟨e1, e0⟩, ⟨z1, z2⟩, V, ⟨h1, h2⟩, h3⟩
  · rw [e1, e2]
    refine ⟨fun hc => ?_, fun hc n1 n2 => ?_, ⟨fun h => ?_, fun h => ?_⟩, ⟨way_ge l1 l2 g0 g1, l2⟩, way_lt l3 l4 g0 g1, l4⟩
    · have h := S.band i hi hc
      exact way_le h (c1 h) g0 g1
    · obtain ⟨h1, h2⟩ := S.rest i hi hc n1 n2
      rw [h1, h2]; exact ⟨by ring, rfl⟩
    · by_contra h5
      push Not at h5
      rcases le_or_gt (plc r α c t i).2 Y with h6 | h6
      · exact absurd (c1 h6) (not_le.2 h5)
      · exact absurd (way_gt h6 h5 g0 g1) (not_lt.2 h)
    · rcases le_or_gt (plc r α c t i).2 Y with h6 | h6
      · exact absurd (way_le h6 (c1 h6) g0 g1) (not_le.2 h)
      · exact c2 h6
  · rw [e1]
    have h4 : Y - 1 / 4 ≤ (tgt r α c (t + 1) i).2 ∧ (tgt r α c (t + 1) i).2 ≤ Y := by
      rcases h3 with ⟨⟨h3, h4⟩, -⟩ | ⟨⟨h3, h4⟩, -⟩ <;> constructor <;> linarith
    refine ⟨fun _ => h2, fun hc n1 n2 => ?_, ⟨fun _ => h4.2, fun h => absurd h2 (not_le.2 h)⟩, ⟨h1, h4.1⟩, l3, by linarith⟩
    have h5 := (S.rest i hi hc n1 n2).1
    rcases h3 with ⟨-, β, p, hp, -, hcl, -⟩ | ⟨⟨h6, h7⟩, -⟩
    · obtain ⟨tm, -, -⟩ := A.home_at S z1 z2
      exact ((A.closest_eq tm hp hi hc hcl).elim n1 n2).elim
    · exact ⟨h5, le_antisymm h7 (h5 ▸ h6)⟩

/-- **An event of a follower keeps `Fine`**, for the leader `l`. -/
theorem fine_foll (S : Deck r α c b b' l l' q q' a Ξ Y t) (F : FineAt r α c Y b l q t) (hi : Inner w.1.n (plc r α c t i).1) (E : Step r α c b b' l l' a Ξ Y i t)
    (same : ∀ j, j ≠ i → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j) : FineAt r α c Y b l q (t + 1) := by
  have D := A.opn.duo
  have hq := A.near.at D t
  have hl : l ≠ i := fun h => hi b (D.lead t).1 (h ▸ (D.lead t).2)
  have col : (plc r α c (t + 1) i).1 = (plc r α c t i).1 := D.column (t + 1) hi
  unfold FineAt
  rw [(same l hl).1, (same l hl).2]
  -- a follower other than `i` in the last field
  have old : ∀ f, f ≠ i → (Inner w.1.n (plc r α c (t + 1) f).1 ∧ Own b (plc r α c (t + 1) f).1) ∧ (plc r α c (t + 1) f).2 = Y ∧ (tgt r α c (t + 1) f).2 < Y →
      ∃ f, (Inner w.1.n (plc r α c t f).1 ∧ Own b (plc r α c t f).1) ∧ (plc r α c t f).2 = Y ∧ (tgt r α c t f).2 < Y := fun f hf h => by
    rw [(same f hf).1, (same f hf).2] at h; exact ⟨f, h⟩
  rcases E with ⟨γ, g0, g1, e1, e2⟩ | ⟨⟨e1, e0⟩, ⟨z1, z2⟩, V, ⟨h1, h2⟩, h3⟩
  · refine Fine.foll F (fun h => .inl ?_) (fun h4 h5 _ _ => ?_) ?_
    · by_cases hqi : q = i
      · subst hqi
        rw [e1, e2] at h
        by_contra h6
        exact absurd h (not_lt.2 (way_ge (not_lt.1 h6) le_rfl g0 g1))
      · rwa [(same q hqi).1, (same q hqi).2] at h
    · by_cases hqi : q = i
      · subst hqi
        rw [e1, e2, h4, h5]; exact ⟨by ring, rfl⟩
      · rw [(same q hqi).1, (same q hqi).2]; exact ⟨h4, h5⟩
    · rintro ⟨f, h⟩
      by_cases hf : f = i
      · subst hf
        obtain ⟨⟨h4, h5⟩, h6, h7⟩ := h
        rw [e2] at h7
        rw [e1] at h6
        rw [col] at h5
        refine .inl ⟨f, ⟨hi, h5⟩, ?_, h7⟩
        rcases lt_trichotomy (plc r α c t f).2 Y with h8 | h8 | h8
        · exact absurd h6 (way_lt h8 h7 g0 g1).ne
        · exact h8
        · exact absurd ((S.cap f hi).2 h8) (not_le.2 h7)
      · exact .inl (old f hf h)
  obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
  refine Fine.foll F (fun h => ?_) (fun h4 h5 _ h7 => ?_) ?_
  · by_cases hqi : q = i
    · subst hqi
      rw [e1] at h
      rcases h3 with ⟨⟨-, h4⟩, -⟩ | ⟨-, h4⟩
      · exact absurd h (not_lt.2 h4)
      · have h5 := h4 b l (D.lead t) fun k _ hk hc => hq.least k (inner_of tm hk) hc
        exact .inr ⟨h5.le, F.sunk z1 h5.le⟩
    · rw [(same q hqi).1, (same q hqi).2] at h; exact .inl h
  · by_cases hqi : q = i
    · subst hqi
      rw [e1]
      rcases h3 with ⟨⟨h8, h9⟩, -⟩ | ⟨-, h8⟩
      · exact ⟨h4, le_antisymm (h9.trans h4.le) h8⟩
      · have h5 := h8 b l (D.lead t) fun k _ hk hc => hq.least k (inner_of tm hk) hc
        linarith
    · rw [(same q hqi).1, (same q hqi).2]; exact ⟨h4, h5⟩
  · rintro ⟨f, h⟩
    by_cases hf : f = i
    · subst hf
      obtain ⟨⟨-, h5⟩, h6, h7⟩ := h
      rw [e1] at h6
      rw [col] at h5
      rcases h3 with ⟨-, β₁, p₁, hp, hO, hcl, hh⟩ | ⟨⟨h8, -⟩, -⟩
      swap
      · linarith
      obtain rfl := own_unique hp.1 (D.lead t).1 (tm.onCol hi.foll) hO h5
      obtain rfl := tm.lead_one hp (D.lead t)
      refine .inr (.inl ⟨hh, (F.call z1 hh).resolve_right fun h8 => ?_⟩)
      by_cases hqi : q = f
      · rw [hqi, h6] at h8; linarith [h8.1]
      have g : gap w.1.col (plc r α c t) Ξ q = -(1 / 4) := by rw [A.gap_hue hq.hue, h8.1]; ring
      obtain ⟨β₂, p₂, hp₂, -, ht, -, hm⟩ := (V.others q hqi hq.foll.foll).2 (by rw [g]; norm_num)
      have hO₂ : Own β₂ (plc r α c t q).1 := by
        rcases ht with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · rw [g] at h; norm_num at h
      obtain rfl := own_unique hp₂.1 hp.1 (tm.onCol hq.foll.foll) hO₂ hq.own
      exact hqi (A.is_near tm hq hp.1 hi (fun _ => hcl q hqi hq.foll.foll hq.hue) (.inr (hm hq.hue.symm))).symm
    · exact .inl (old f hf h)

/-- **An event of the leader `l'`.** -/
theorem lead_next (S : Deck r α c b b' l l' q q' a Ξ Y t) (ht : t ≤ T) (nf : ¬ FlatAt r α c b b' Y l l' t)
    (same : ∀ j, j ≠ l' → plc r α c (t + 1) j = plc r α c t j ∧ tgt r α c (t + 1) j = tgt r α c t j) :
    (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) ∧ ((plc r α c (t + 1) l').2 ≤ Ξ ∧ (tgt r α c (t + 1) l').2 ≤ Ξ) ∧
      (Sunk r α c Y l (t + 1) ∨ Sunk r α c Y l' (t + 1) ∨ (FineAt r α c Y b l q (t + 1) ∧ FineAt r α c Y b' l' q' (t + 1))) := by
  have D := A.opn.duo
  have hq := A.near'.at D t
  have hll : l ≠ l' := fun h => D.ne (by
    have h1 := D.lead t
    rw [h] at h1
    exact wide_unique D.n5 h1.1 (D.lead' t).1 h1.2 (D.lead' t).2)
  have hfl : ∀ f, Inner w.1.n (plc r α c t f).1 → f ≠ l' := fun f hf h => hf b' (D.lead' t).1 (h ▸ (D.lead' t).2)
  have hP : (∃ f, (Inner w.1.n (plc r α c (t + 1) f).1 ∧ Own b' (plc r α c (t + 1) f).1) ∧ (plc r α c (t + 1) f).2 = Y ∧ (tgt r α c (t + 1) f).2 < Y) →
      ∃ f, (Inner w.1.n (plc r α c t f).1 ∧ Own b' (plc r α c t f).1) ∧ (plc r α c t f).2 = Y ∧ (tgt r α c t f).2 < Y := by
    rintro ⟨f, h⟩
    have h1 := hfl f (D.inner t h.1.1)
    rw [(same f h1).1, (same f h1).2] at h; exact ⟨f, h⟩
  have sunkL : Sunk r α c Y l t → Sunk r α c Y l (t + 1) := fun h => by unfold Sunk; rw [(same l hll).1, (same l hll).2]; exact h
  have fineL : FineAt r α c Y b l q t → FineAt r α c Y b l q (t + 1) := fun F => fine_same D F (A.near.at D t).foll (same l hll) fun f hf => same f (hfl f hf)
  obtain ⟨r1, r2⟩ := S.rim'
  obtain ⟨t1, t2⟩ := S.top'
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, hT⟩
  · have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    have h1 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + γ * ((tgt r α c t l').2 - (plc r α c t l').2) := by rw [e1]; rfl
    rw [o1, h1, e2]
    refine ⟨⟨way_ge r1 r2 g0 g1, r2⟩, ⟨way_le t1 t2 g0 g1, t2⟩, ?_⟩
    rcases S.lead with h | h | ⟨h, F⟩
    · exact .inl (sunkL h)
    · right; left; unfold Sunk; rw [h1, e2]; exact ⟨way_le h.1 h.2 g0 g1, h.2⟩
    · refine .inr (.inr ⟨fineL h, ?_⟩)
      unfold FineAt
      rw [o1, h1, e2, (same q' (hfl q' hq.foll)).1, (same q' (hfl q' hq.foll)).2]
      exact Fine.foll (Fine.move F g0 g1 r1 r2) .inl (fun h1 h2 _ _ => ⟨h1, h2⟩) fun h => .inl (hP h)
  have e1' := congrFun e1 l'
  -- a look without a good view
  have mono : ¬ Snd w.1.col (plc r α c t) l' → 0 ≤ offs b' (tgt r α c (t + 1) l').1 ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := fun hS => by
    have h := D.bad_mono hl ⟨fun ⟨H, h⟩ => nf (A.flat_of_home S h), hS⟩
    exact ⟨(le_min (by norm_num) r1).trans h.1, h.2⟩
  rw [e1']
  rcases S.lead with h | h | ⟨F₀, F⟩
  · obtain ⟨m1, m2⟩ := mono ((A.sunk_blind S (.inl h)).2.2 b' l' (D.lead' t))
    exact ⟨⟨r1, m1⟩, ⟨t1, m2.trans t1⟩, .inl (sunkL h)⟩
  · obtain ⟨m1, m2⟩ := mono ((A.sunk_blind S (.inr h)).2.2 b' l' (D.lead' t))
    refine ⟨⟨r1, m1⟩, ⟨t1, m2.trans t1⟩, .inr (.inl ?_)⟩
    unfold Sunk; rw [e1']; exact ⟨h.1, m2.trans h.1⟩
  have hH : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, h⟩ => nf (A.flat_of_home S h)
  have F := F
  unfold FineAt at F
  rw [e0] at F
  have fine : ∀ {o₁ h₁}, offs b' (tgt r α c (t + 1) l').1 = o₁ → (tgt r α c (t + 1) l').2 = h₁ → Fine Y (offs b' (plc r α c t l').1) (plc r α c t l').2 o₁ h₁ (plc r α c t q').2 (tgt r α c t q').2
      (∃ f, (Inner w.1.n (plc r α c t f).1 ∧ Own b' (plc r α c t f).1) ∧ (plc r α c t f).2 = Y ∧ (tgt r α c t f).2 < Y) → FineAt r α c Y b' l' q' (t + 1) := fun h1 h2 G => by
    unfold FineAt
    rw [e1', h1, h2, (same q' (hfl q' hq.foll)).1, (same q' (hfl q' hq.foll)).2]
    exact Fine.foll G .inl (fun h1 h2 _ _ => ⟨h1, h2⟩) fun h => .inl (hP h)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · obtain ⟨a', ha', hI⟩ := (A.good_or S (D.lead' t) hS).resolve_left nf
    obtain ⟨z1, z2⟩ := A.zero_of_good S hS
    obtain ⟨tm, home, K⟩ := A.home_at S z1 z2
    have hk := D.inner t A.kf
    obtain ⟨k1, k2⟩ := final_look tm D.even (D.lead' t) home hT (A.opn.no_wait ht) ha' hI ⟨k, hk.foll, K.zero⟩
    have k2 := k2 fun β p hp => ⟨k, hk.foll, A.kc.trans (A.lead_hue hp).symm⟩
    have o1 : offs b' (tgt r α c (t + 1) l').1 = 0 := by rw [k1]; exact offs_base D.b0'
    refine ⟨⟨r1, o1.ge⟩, ⟨t1, k2.trans t1⟩, .inr (.inr ⟨fineL F₀, fine o1 rfl ?_⟩)⟩
    rw [z2] at F ⊢
    refine F.good (S.low q' hq.foll).1.2 k2 fun h1 => ?_
    have hc := good_cases tm D.even (D.lead' t) hT home (A.opn.no_wait ht) K A.kc (fun β p hp => A.lead_hue hp) A.last ha' hI (by rw [← A.level]; exact h1)
    rw [← A.level] at hc
    refine hc.2.imp id ?_
    rintro ⟨f, hf, hfc, hF⟩
    have fi := inner_of tm hf
    have h2 := S.band f fi hfc
    have hF : Own b' (plc r α c t f).1 ∧ (plc r α c t f).2 = Y - 1 / 4 := by
      rcases hF with ⟨h3, h4⟩ | ⟨-, h4⟩
      · rw [A.gap_hue hfc] at h4; exact ⟨h3, by linarith⟩
      · rw [A.gap_hue hfc] at h4; linarith
    -- the followers of the colour `a` in this half
    have only : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → Own b' (plc r α c t i).1 → ((plc r α c t i).2 ≠ Y ∨ (tgt r α c t i).2 ≠ Y) → i = q' := by
      intro i hi hc ho hne
      by_contra hiq
      have hiq' : i ≠ q := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol hi.foll) (by rw [h]; exact (A.near.at D t).own) ho)
      obtain ⟨h3, h4⟩ := S.rest i hi hc hiq' hiq
      exact hne.elim (fun h => h h3) fun h => h h4
    obtain rfl := only f fi hfc hF.1 (.inl (by rw [hF.2]; linarith))
    refine ⟨hF.2, ?_⟩
    rintro ⟨i, ⟨hi, ho⟩, h3, h4⟩
    by_cases hic : w.1.col i = a
    · obtain rfl := only i hi hic ho (.inr h4.ne)
      linarith [hF.2]
    · have h5 := A.row_other hic
      refine K.no_final tm hi.foll (le_abs.2 (.inr ?_)) (D.lead' t) hI
      unfold gap; rw [h3]; linarith
  · obtain ⟨m1, m2⟩ := mono hS
    refine ⟨⟨r1, m1⟩, ⟨t1, m2.trans t1⟩, ?_⟩
    obtain ⟨W, ⟨⟨g, hg, hgW⟩, hW⟩, o₁, h₁, γ, g0, g1, h2, h3, hc⟩ := bad_cases D.n5 (D.lead' t) D.b0' hT hH (A.opn.no_wait ht) hS
    have W0 : Y - 1 / 4 ≤ W := by rw [← hgW]; exact (S.low g hg).1.1
    have W1 : W ≤ Y := (hW k (D.inner t A.kf)).trans (A.k_at S).1.le
    rcases hc with ⟨β₁, p₁, hp₁, hne, h4, h5⟩ | hc
    · exfalso
      rcases D.third hp₁ with ⟨rfl, rfl⟩ | ⟨h, -⟩
      · rcases F₀.lane with ⟨h6, -⟩ | ⟨-, -, h6⟩ | ⟨-, -, h6, -⟩
        · rw [h4] at h6; norm_num at h6
        · linarith
        · exact h6 h4
      · exact hne h
    · rcases F.bad g0 g1 r1 (Nat.cast_nonneg (palette w.1.col).card) W0 W1 hc with h | h
      · right; left; unfold Sunk; rw [e1', h3]; exact h
      · exact .inr (.inr ⟨fineL F₀, fine h2 h3 h⟩)

/-- **One event keeps the state**, unless there is a common height. -/
theorem next (S : Deck r α c b b' l l' q q' a Ξ Y t) (ht : t ≤ T) (nf : ¬ FlatAt r α c b b' Y l l' t) : Deck r α c b b' l l' q q' a Ξ Y (t + 1) := by
  have D := A.opn.duo
  have F := fun i (hi : Inner w.1.n (plc r α c (t + 1) i).1) => A.foll_next S ht (D.inner t hi)
  obtain ⟨i, same, -⟩ := one_robot D t
  have hll : l ≠ l' := fun h => D.ne (by
    have h1 := D.lead t
    rw [h] at h1
    exact wide_unique D.n5 h1.1 (D.lead' t).1 h1.2 (D.lead' t).2)
  have mk : (0 ≤ offs b (plc r α c (t + 1) l).1 ∧ 0 ≤ offs b (tgt r α c (t + 1) l).1) → (0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1) →
      ((plc r α c (t + 1) l).2 ≤ Ξ ∧ (tgt r α c (t + 1) l).2 ≤ Ξ) → ((plc r α c (t + 1) l').2 ≤ Ξ ∧ (tgt r α c (t + 1) l').2 ≤ Ξ) →
      (Sunk r α c Y l (t + 1) ∨ Sunk r α c Y l' (t + 1) ∨ (FineAt r α c Y b l q (t + 1) ∧ FineAt r α c Y b' l' q' (t + 1))) → Deck r α c b b' l l' q q' a Ξ Y (t + 1) :=
    fun h1 h2 h3 h4 h5 => ⟨fun i hi => (F i hi).1, fun i hi => (F i hi).2.1, fun i hi => (F i hi).2.2.1, fun i hi => (F i hi).2.2.2, h1, h2, h3, h4, h5⟩
  by_cases h1 : i = l'
  · subst h1
    obtain ⟨h1, h2, h3⟩ := A.lead_next S ht nf same
    exact mk (by rw [(same l hll).1, (same l hll).2]; exact S.rim) h1 (by rw [(same l hll).1, (same l hll).2]; exact S.top) h2 h3
  by_cases h2 : i = l
  · subst h2
    obtain ⟨h1, h2, h3⟩ := A.symm.lead_next S.symm ht (fun h => nf h.symm) same
    refine mk h1 (by rw [(same l' hll.symm).1, (same l' hll.symm).2]; exact S.rim') h2 (by rw [(same l' hll.symm).1, (same l' hll.symm).2]; exact S.top') ?_
    rcases h3 with h3 | h3 | h3
    · exact .inr (.inl h3)
    · exact .inl h3
    · exact .inr (.inr h3.symm)
  have hi : Inner w.1.n (plc r α c t i).1 := fun β hβ hw => by
    rcases D.third ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h2 h
    · exact h1 h
  have s1 := same l (Ne.symm h2)
  have s2 := same l' (Ne.symm h1)
  refine mk (by rw [s1.1, s1.2]; exact S.rim) (by rw [s2.1, s2.2]; exact S.rim') (by rw [s1.1, s1.2]; exact S.top) (by rw [s2.1, s2.2]; exact S.top') ?_
  have E := A.step S ht hi
  rcases S.lead with h | h | ⟨h, h'⟩
  · left; unfold Sunk; rw [s1.1, s1.2]; exact h
  · right; left; unfold Sunk; rw [s2.1, s2.2]; exact h
  · exact .inr (.inr ⟨A.fine_foll S h hi E same, A.symm.fine_foll S.symm h' hi E.symm same⟩)

/-- The state lasts while there is no common height. -/
theorem keeps (S : Deck r α c b b' l l' q q' a Ξ Y s) : ∀ t, s ≤ t → t ≤ T → (∀ τ, s ≤ τ → τ < t → ¬ FlatAt r α c b b' Y l l' τ) → Deck r α c b b' l l' q q' a Ξ Y t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ _ => S
  | succ t ht ih => exact fun h nf => A.next (ih (by omega) fun τ h1 h2 => nf τ h1 (by omega)) (by omega) (nf t ht (by omega))

end Hold

/-! ## 5. The end of the start -/

/-- **Without a common height** a follower that heads `3/4` or more under its row excludes every good view, and the start does not stay open. -/
theorem Hold.dark_ends (A : Hold r α c e b b' l l' k q q' a M Ξ Y T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Deck r α c b b' l l' q q' a Ξ Y s) (nf : ∀ τ, s ≤ τ → τ ≤ T → ¬ FlatAt r α c b b' Y l l' τ)
    (hf : Inner w.1.n (plc r α c 0 f).1) (far : (tgt r α c s f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4)) (hE : r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) s T) : False := by
  have D := A.opn.duo
  have run := fun t h1 h2 => A.keeps S t h1 h2 fun τ h3 h4 => nf τ h3 (by omega)
  have high : Y + 1 ≤ rowOf w.1.col Ξ f := by
    refine A.row_other fun hc => ?_
    rw [A.row_hue hc] at far
    linarith [(S.low f (D.inner s hf)).1.2]
  have aim : ∀ t, s ≤ t → t ≤ T → (tgt r α c t f).2 ≤ rowOf w.1.col Ξ f - 3 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by linarith
    | succ t ht ih =>
      intro hT
      rcases A.step (run t ht (by omega)) (by omega) (D.inner t hf) with ⟨-, -, -, -, h⟩ | ⟨-, -, -, ⟨-, h1⟩, ⟨⟨-, h2⟩, -⟩ | ⟨⟨-, h2⟩, -⟩⟩
      · rw [h]; exact ih (by omega)
      · linarith
      · linarith
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E f
  have at_ : ∀ t, v ≤ t → t ≤ T → (plc r α c t f).2 ≤ rowOf w.1.col Ξ f - 3 / 4 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by rw [v4]; exact aim s le_rfl (by omega)
    | succ t ht ih =>
      intro hT
      have h := ih (by omega)
      rcases A.step (run t (by omega) (by omega)) (by omega) (D.inner t hf) with ⟨γ, g0, g1, e1, -⟩ | ⟨⟨e1, -⟩, -⟩
      · rw [e1]; exact way_le h (aim t (by omega) (by omega)) g0 g1
      · rw [e1]; exact h
  have κ1 : (1 : ℝ) ≤ (palette w.1.col).card := by
    have := rk_pos (A.kc ▸ mem_palette w.1.col k)
    rw [A.last] at this; exact_mod_cast this
  have lv : Ξ = Y + (palette w.1.col).card + 1 / 2 := by rw [A.level, A.last]; unfold row; ring
  have S₁ := run v v1 (by omega)
  obtain ⟨u₀, h1, h2⟩ := SevenLastAloneAfter.dark_over (k := k) (y := Y) (F := Y - 1 / 4) (s := v) D A.opn.frame hH hN hJ A.kf
    ⟨fun τ h1 h2 ⟨X, h⟩ => nf τ (by omega) h2 (A.flat_of_home (run τ (by omega) h2) h), fun τ h1 h2 hS => by
        have S' := run τ (by omega) h2
        obtain ⟨a', -, hI⟩ := (A.good_or S' (D.lead' τ) hS).resolve_left (nf τ (by omega) h2)
        obtain ⟨z1, z2⟩ := A.zero_of_good S' hS
        obtain ⟨tm, -, K⟩ := A.home_at S' z1 z2
        refine K.no_final tm (D.inner τ hf).foll (le_abs.2 (.inr ?_)) (D.lead' τ) hI
        unfold gap; linarith [at_ τ h1 h2],
      fun τ h1 h2 i hi => ((run τ (by omega) h2).low i hi).1.1, fun τ h1 h2 => A.k_at (run τ (by omega) h2)⟩
    ⟨by linarith [S₁.top'.1, hH.1], by linarith [S₁.top'.2, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact A.opn.opn u₀ h1 h2

/-- **A leader leaves its home line straight downwards, outside its base**: the followers at rest at `Y` stay, and the start does not stay open. -/
theorem slide_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (F : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c s f).2 = Y ∧ (tgt r α c s f).2 = Y)
    (L : SevenLastManyEightAligned.OnLine r α c b' Y l' s) (o0 : 0 < offs b' (plc r α c s l').1) (o1 : offs b' (tgt r α c s l').1 = offs b' (plc r α c s l').1)
    (down : (tgt r α c s l').2 < (plc r α c s l').2) (hE : r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) s T) : False := by
  have D := O.duo
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨⟨L1, L2⟩, L3⟩ := L
  have run : ∀ t, s ≤ t → t ≤ T → (∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Y ∧ (tgt r α c t f).2 = Y) ∧ SevenLastManyEightAligned.Slant r α c b' Y l' (plc r α c s l') t ∧
      0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨F, ⟨⟨by rw [o1]; exact ⟨L1, L2⟩, by rw [o1]; linarith⟩, .inr ⟨rfl, o1⟩⟩, o0, by rw [o1]; exact o0⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      have fl : SevenLastManyEightAligned.Flat r α c Y t := fun f hf => (i1 f (D.inner 0 hf)).1
      have nS : ¬ Snd w.1.col (plc r α c t) l' := SevenMixed.out_not_snd (D.lead' t) i3 D.b0' l'
      refine ⟨fun f hf => ?_, i2.next O (by omega) fl (fun _ => nS) L3, ?_⟩
      · obtain ⟨h1, h2⟩ := i1 f hf
        rcases D.one t f with ⟨γ, -, -, e1, e2⟩ | ⟨-, -, e1, hTu⟩
        · rw [e1, e2, SevenOver.part_snd, h1, h2]; exact ⟨by ring, rfl⟩
        · rw [e1, outside_stay O (by omega) (D.lead' t) i3 (D.inner t hf) hTu]; exact ⟨h1, h1⟩
      · rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, e0, e1, -⟩
        · have o : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
            rw [e1]; exact offs_mix D.b0' _ _ _
          rw [o, e2]; exact ⟨way_gt i3 i4 g0 g1, i4⟩
        · rw [e1]
          refine ⟨i3, (lt_min (by norm_num) i3).trans_le (D.bad_mono hl ⟨fun ⟨X, h⟩ => ?_, nS⟩).1⟩
          obtain rfl := SevenLastManyEightAligned.home_level D fl h
          have h1 := (h.2.1 b' l' (D.lead' t)).2
          have h2 := i2.1.2
          rw [e0] at h2; linarith
  obtain ⟨u₁, ⟨u₂, E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u₂ ≤ u₁ := hu
  have uT := epochs_le hE
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E l'
  have lost : ∀ t, v ≤ t → t ≤ T → SevenLastManyEightAligned.Lost r α c b' Y l' t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; unfold SevenLastManyEightAligned.Lost; rw [v4]; exact (run s le_rfl (by omega)).2.1.1
    | succ t ht ih => exact fun hT => (ih (by omega)).next O (run t (by omega) (by omega)).2.1
  obtain ⟨k, hk⟩ := SevenSpan.inner_ex D.n5 (D.cells 0)
  have S₁ := (run v v1 (by omega)).2.1.1
  have S₂ := lost v le_rfl (by omega)
  unfold SevenLastManyEightAligned.Lost at S₂
  obtain ⟨u₀, h1, h2⟩ := SevenLastAloneAfter.dark_over (k := k) (y := Y) (F := Y) (s := v) D O.frame hH hN hJ hk
    ⟨fun τ h1 h2 ⟨X, h⟩ => by
        have hr := run τ (by omega) h2
        obtain rfl := SevenLastManyEightAligned.home_level D (fun f hf => (hr.1 f (D.inner 0 hf)).1) h
        exact absurd (h.2.1 b' l' (D.lead' τ)).2 (lost τ h1 h2).2.ne,
      fun τ h1 h2 => SevenMixed.out_not_snd (D.lead' τ) (run τ (by omega) h2).2.2.1 D.b0' l',
      fun τ h1 h2 i hi => ((run τ (by omega) h2).1 i (D.inner 0 hi)).1.ge, fun τ h1 h2 => (run τ (by omega) h2).1 k hk⟩
    ⟨by linarith [S₂.1.2, S₂.2, hH.1], by linarith [S₁.1.2, S₁.2, hH.1]⟩ (epochs_earlier (by omega) hE)
  exact O.opn u₀ h1 h2

/-- What the leader `l'` does at the first common height: homeward; or down on its column; or down outside its base. -/
theorem Hold.leaves (A : Hold r α c e b b' l l' k q q' a M Ξ Y T) (F : FineAt r α c Y b' l' q' t) (h : FlatAt r α c b b' Y l l' t) :
    SevenLastManyEightAligned.Homeward r α c b' Y l' t ∨ SevenLastManyEightCommon.Dives r α c b' Y l' t ∨
      (0 < offs b' (plc r α c t l').1 ∧ offs b' (tgt r α c t l').1 = offs b' (plc r α c t l').1 ∧ (tgt r α c t l').2 < (plc r α c t l').2) := by
  have D := A.opn.duo
  obtain ⟨-, -, ⟨h1, h2⟩, h3⟩ := h
  rcases F.lane with ⟨h4, h5⟩ | ⟨-, -, h4⟩ | ⟨h4, h5, -, h6⟩
  · rw [h4, zero_div, add_zero] at h3
    rcases (F.sunk h4 h3.le).lt_or_eq with h6 | h6
    · exact .inr (.inl ⟨⟨h1, h5.ge⟩, h6, .inr (Prod.ext (SevenHaltSix.base_of_offs D.b0' h4) h3)⟩)
    · left; unfold SevenLastManyEightAligned.Homeward; rw [h5, h6]; exact ⟨⟨le_rfl, h1⟩, by ring⟩
  · linarith
  · rcases h6.lt_or_eq with h6 | h6
    · exact .inr (.inr ⟨h4, h5, h6⟩)
    · left; unfold SevenLastManyEightAligned.Homeward; rw [h5, h6]; exact ⟨⟨h1, le_rfl⟩, h3⟩

/-- **From the first common height the start does not stay open**, if each half has followers of two colours. -/
theorem Hold.flat_ends (A : Hold r α c e b b' l l' k q q' a M Ξ Y T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Deck r α c b b' l l' q q' a Ξ Y s) (h : FlatAt r α c b b' Y l l' s)
    (C : ∃ u, SevenLastManyEightCommon.Crew r α c b u) (C' : ∃ u, SevenLastManyEightCommon.Crew r α c b' u)
    (hE : r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) s T) : False := by
  have D := A.opn.duo
  have sT := epochs_le hE
  obtain ⟨F₁, F₂⟩ : FineAt r α c Y b l q s ∧ FineAt r α c Y b' l' q' s := by
    rcases S.lead with h' | h' | h'
    · exact absurd h (A.sunk_blind S (.inl h')).1
    · exact absurd h (A.sunk_blind S (.inr h')).1
    · exact h'
  have still : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c s f).2 = Y ∧ (tgt r α c s f).2 = Y := by
    intro f hf
    have hf := D.inner s hf
    have h1 := h.1 f hf
    refine ⟨h1, le_antisymm ((S.cap f hf).1 h1.le) (not_lt.1 fun h2 => ?_)⟩
    by_cases ho : Own b (plc r α c s f).1
    · obtain ⟨-, ⟨⟨-, h3⟩, h4⟩, -⟩ := h
      rcases F₁.pend ⟨f, ⟨hf, ho⟩, h1, h2⟩ with h5 | h5 <;> linarith [h5.1]
    · have ho' : Own b' (plc r α c s f).1 := by
        by_contra ho'
        exact D.ne (not_own_one (D.lead s).1 (D.lead' s).1 ho ho')
      obtain ⟨-, -, ⟨-, h3⟩, h4⟩ := h
      rcases F₂.pend ⟨f, ⟨hf, ho'⟩, h1, h2⟩ with h5 | h5 <;> linarith [h5.1]
  obtain ⟨u, C⟩ := C
  obtain ⟨u', C'⟩ := C'
  rcases A.leaves F₂ h with h1 | h1 | ⟨h1, h2, h3⟩
  · rcases A.symm.leaves F₁ h.symm with h4 | h4 | ⟨h4, h5, h6⟩
    · exact A.opn.opn s sT (SevenLastManyEightAligned.over_of_homeward D h.1 (fun f hf => (still f (D.inner 0 hf)).2) h.2.1 h.2.2 h4 h1)
    · exact SevenLastManyEightCommon.Below.ends A.opn.symm hH.symm hN hJ C (SevenLastManyEightAligned.below_of still D.symm h4 u) hE
    · exact slide_ends A.opn.symm hH.symm hN hJ still h.2.1 h4 h5 h6 hE
  · exact SevenLastManyEightCommon.Below.ends A.opn hH hN hJ C' (SevenLastManyEightAligned.below_of still D h1 u') hE
  · exact slide_ends A.opn hH hN hJ still h.2.2 h1 h2 h3 hE

/-- The epochs that the theorems of this file ask for after the state. -/
def afterEpochs (J N : ℕ) : ℕ := SevenLastManyEightRest.restEpochs J N + SevenLastManyEightRest.restEpochs J N

/-- **From a `Deck` the start is over in time**, if some follower heads `3/4` or more under its row and each half has followers of two colours. -/
theorem Hold.ends (A : Hold r α c e b b' l l' k q q' a M Ξ Y T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Deck r α c b b' l l' q q' a Ξ Y s) (hf : Inner w.1.n (plc r α c 0 f).1)
    (far : (tgt r α c s f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4)) (C : ∃ u, SevenLastManyEightCommon.Crew r α c b u) (C' : ∃ u, SevenLastManyEightCommon.Crew r α c b' u)
    (hE : r.EpochsBetween (afterEpochs J N) s T) : False := by
  obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
  have uT := epochs_le E₂
  by_cases hc : ∃ t, s ≤ t ∧ t ≤ u ∧ FlatAt r α c b b' Y l l' t
  · obtain ⟨g1, g2, g3⟩ := Nat.find_spec hc
    have S' := A.keeps S _ g1 (by omega) fun τ h1 h2 h3 => Nat.find_min hc h2 ⟨h1, by omega, h3⟩
    exact A.flat_ends hH hN hJ S' g3 C C' (epochs_earlier g2 E₂)
  · push Not at hc
    have O : Opn r α c e b b' l l' u := ⟨A.opn.duo, A.opn.frame, fun v hv => A.opn.opn v (by omega)⟩
    exact Hold.dark_ends (A := ⟨O, A.mem, A.last, A.both, A.level, A.kf, A.kc, A.kq, A.near, A.near'⟩) hH hN hJ S hc hf far E₁

/-! ## 6. The state at one time -/

/-- For each base some follower of the colour `a` is strictly closer to it than `i`. -/
def Behind {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a : Fin m) (i : Fin n) : Prop :=
  ∀ β, Base n β → ∃ j, Inner n (x j).1 ∧ col j = a ∧ |(x j).1 - β| < |(x i).1 - β|

/-- **The state at one time from which the start is over in time**, places and targets only at `t`, for the last colour `a` and the level `Ξ`.  Both leaders have the colour `a`, are on their base columns
with their targets, one row or more above the row of `a`, and not above `Ξ`.  The followers of the colour `a` are at most `1/4` under their row and do not go up, and who is `Behind` rests on it.  The
other followers are above this row, more than `1/4` under `Ξ`, with targets not under it; and some follower heads `3/4` or more under its own row. -/
structure Loaded (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (Ξ : ℝ) (t : ℕ) : Prop where
  last : rk (palette w.1.col) a = (palette w.1.col).card
  both : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  high : ∀ β p, Leads (plc r α c t) β p → row Ξ (rk (palette w.1.col) a) + 1 ≤ (plc r α c t p).2 ∧ row Ξ (rk (palette w.1.col) a) + 1 ≤ (tgt r α c t p).2
  top : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ Ξ ∧ (tgt r α c t p).2 ≤ Ξ
  own : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → row Ξ (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ (plc r α c t i).2 ∧
    (plc r α c t i).2 ≤ row Ξ (rk (palette w.1.col) a)
  rest : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → Behind (plc r α c t) w.1.col a i → (tgt r α c t i).2 = row Ξ (rk (palette w.1.col) a)
  other : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → (row Ξ (rk (palette w.1.col) a) < (plc r α c t i).2 ∧ row Ξ (rk (palette w.1.col) a) ≤ (tgt r α c t i).2) ∧
    (plc r α c t i).2 < Ξ - 1 / 4 ∧ (tgt r α c t i).2 < Ξ - 1 / 4
  free : ∃ k, Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = a ∧ Behind (plc r α c t) w.1.col a k
  half : ∀ β, Base w.1.n β → ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a ∧ Own β (plc r α c t i).1
  hues : ∀ β, Base w.1.n β → SevenLastManyEightCommon.Hues r α c β t
  far : ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col Ξ f ≤ -(3 / 4)

/-- A half with a follower of the colour `a` has a closest one. -/
theorem nearest_ex (D : Duo r α c e b b' l l') (hβ : Base w.1.n β) (h : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a ∧ Own β (plc r α c t i).1) :
    ∃ q, Nearest r α c a β q t := by
  obtain ⟨i₀, h0, h1, h2⟩ := h
  obtain ⟨q, hq, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a ∧ Own β (plc r α c t i).1) (fun i => |(plc r α c t i).1 - β|)
    ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, h1, h2⟩⟩
  obtain ⟨-, q1, q2, q3⟩ := Finset.mem_filter.1 hq
  refine ⟨q, q1, q2, q3, fun i hi hc => ?_⟩
  by_cases ho : Own β (plc r α c t i).1
  · exact hm i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hc, ho⟩)
  · refine (own_closer hβ ⟨e q, (e q).isLt, ?_⟩ q3 ho).le
    exact Settle.inner_at D.n5 (D.cells t) q1

/-- **From `Loaded` the start is over in time**: every even `n ≥ 8`, any number of colours. -/
theorem over_of_loaded (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (R : Loaded r α c a Ξ t)
    (hE : r.EpochsBetween (afterEpochs J N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  have hl := D.lead t
  have hl' := D.lead' t
  obtain ⟨q, hq⟩ := nearest_ex D hl.1 (R.half b hl.1)
  obtain ⟨q', hq'⟩ := nearest_ex D hl'.1 (R.half b' hl'.1)
  obtain ⟨k, k1, k2, k3⟩ := R.free
  have not : ∀ {β q i}, Base w.1.n β → Nearest r α c a β q t → Behind (plc r α c t) w.1.col a i → i ≠ q := fun hβ hq h e' => by
    obtain ⟨j, j1, j2, j3⟩ := h _ hβ
    exact absurd (hq.least j j1 j2) (not_le.2 (e' ▸ j3))
  have A : Hold r α c e b b' l l' k q q' a (Finset.univ.filter fun i => w.1.col i ≠ a) Ξ (row Ξ (rk (palette w.1.col) a)) T :=
    ⟨O, fun i => by simp, R.last, ⟨R.both b l hl, R.both b' l' hl'⟩, rfl, D.inner 0 k1, k2, ⟨not hl.1 hq k3, not hl'.1 hq' k3⟩, hq.at D 0, hq'.at D 0⟩
  have tm := team_le D fun β p hp => (by rw [(R.home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have beh : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i ≠ q → i ≠ q' → Behind (plc r α c t) w.1.col a i := by
    intro i hi hc n1 n2 β hβ
    obtain ⟨p, hp⟩ := tm.lead_ex hβ
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨q, hq.foll, hq.hue, not_le.1 fun h => n1 (A.is_near tm hq hβ hi (fun _ => h) (.inl hc))⟩
    · exact ⟨q', hq'.foll, hq'.hue, not_le.1 fun h => n2 (A.symm.is_near tm hq' hβ hi (fun _ => h) (.inl hc))⟩
  have lv := A.level_low
  have rim : ∀ {β p}, β ≠ 0 → Leads (plc r α c t) β p → offs β (plc r α c t p).1 = 0 ∧ offs β (tgt r α c t p).1 = 0 := fun h0 hp => by
    rw [(R.home _ _ hp).1, (R.home _ _ hp).2, offs_base h0]; exact ⟨rfl, rfl⟩
  have fine : ∀ {β p q}, β ≠ 0 → Leads (plc r α c t) β p → Nearest r α c a β q t → FineAt r α c (row Ξ (rk (palette w.1.col) a)) β p q t := fun h0 hp hq => by
    obtain ⟨h1, h2⟩ := R.high _ _ hp
    exact ⟨.inl (rim h0 hp), fun _ h => by linarith, fun h => absurd h (not_lt.2 (R.own _ hq.foll hq.hue).2.1), fun _ _ => .inl h2, fun _ => .inl ⟨h1, h2⟩⟩
  have S : Deck r α c b b' l l' q q' a Ξ (row Ξ (rk (palette w.1.col) a)) t := by
    refine ⟨fun i hi hc => (R.own i hi hc).2.2, fun i hi hc n1 n2 => ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, R.top b l hl, R.top b' l' hl', .inr (.inr ⟨fine D.b0 hl hq, fine D.b0' hl' hq'⟩)⟩
    · have h := R.rest i hi hc (beh i hi hc n1 n2)
      obtain ⟨-, h1, h2⟩ := R.own i hi hc
      exact ⟨le_antisymm h2 (h ▸ h1), h⟩
    · by_cases hc : w.1.col i = a
      · obtain ⟨-, h1, h2⟩ := R.own i hi hc
        exact ⟨fun _ => h1.trans h2, fun h => absurd h2 (not_le.2 h)⟩
      · obtain ⟨⟨h1, h2⟩, -⟩ := R.other i hi hc
        exact ⟨fun h => absurd h1 (not_lt.2 h), fun _ => h2⟩
    · by_cases hc : w.1.col i = a
      · obtain ⟨h0, h1, h2⟩ := R.own i hi hc
        exact ⟨⟨h0.trans h1, h0⟩, by linarith, by linarith⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := R.other i hi hc
        exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rw [(rim D.b0 hl).1, (rim D.b0 hl).2]; exact ⟨le_rfl, le_rfl⟩
    · rw [(rim D.b0' hl').1, (rim D.b0' hl').2]; exact ⟨le_rfl, le_rfl⟩
  have on := And.intro (R.home b l hl).1 (R.home b' l' hl').1
  obtain ⟨f, f1, f2⟩ := R.far
  exact A.ends hH hN hJ S (D.inner 0 f1) f2 (SevenLastManyEightCommon.crew_on D n8 on hl.1 (R.hues b hl.1)) (SevenLastManyEightCommon.crew_on D n8 on hl'.1 (R.hues b' hl'.1)) hE

/-! ## 7. `HueSame` in general: a smaller residual -/

open SevenLastHueLeft (Root foreign mem_foreign)
open SevenLastHueLast (BothLast HueSame)
open SevenLastTwoOld (offRows mem_off)
open SevenLastPending (TwoHues)
open SevenSeenService (halfOf mem_half)

/-- A leader is exactly on the row of `g` under `X`, or it has a target less than one row above this row or above `X`. -/
def LeadOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ β p, Leads (plc r α c t) β p ∧ ((plc r α c t p).2 = rowOf w.1.col X g ∨ (tgt r α c t p).2 < rowOf w.1.col X g + 1 ∨ X < (tgt r α c t p).2)

/-- A follower of the colour of `g` that is `Behind` is on its row and has an old target, at most `1/4` under it. -/
def OwnOld (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = w.1.col g ∧ Behind (plc r α c t) w.1.col (w.1.col g) i ∧ (plc r α c t i).2 = rowOf w.1.col X g ∧
    rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 < rowOf w.1.col X g

/-- **What is left of `HueSame`**: a leader is `LeadOld`, or a follower of the colour of the leaders is `OwnOld`. -/
def HueAfterLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ g X, (SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧ ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∧ BothLast r α c g X t) ∧ (LeadOld r α c g X t ∨ OwnOld r α c g X t)

/-- It is part of `HueSame`. -/
theorem HueAfterLeft.same (h : HueAfterLeft r α c t) : HueSame r α c t := by
  obtain ⟨g, X, h, -⟩ := h
  exact ⟨g, X, h⟩

/-- **`HueSame` is `Loaded`, or it is in the smaller residual.** -/
theorem loaded_or {ν ν' : Fin w.1.n} {s₀ : ℕ} (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (h : HueSame r α c t) : (∃ a X, Loaded r α c a X t) ∨ HueAfterLeft r α c t := by
  obtain ⟨g, X, call, V, one, far, B⟩ := h
  by_cases left : LeadOld r α c g X t ∨ OwnOld r α c g X t
  · exact .inr ⟨g, X, ⟨call, V, one, far, B⟩, left⟩
  obtain ⟨nL, nO⟩ := not_or.1 left
  left
  have D := R.opn.duo
  have tm := R.team
  have hg := call.1
  have last : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card := B.last.trans B.three.symm
  have eg : ∀ {i}, w.1.col i = w.1.col g → rowOf w.1.col X i = rowOf w.1.col X g := fun h => by unfold rowOf; rw [h]
  have above : ∀ {i}, w.1.col i ≠ w.1.col g → rowOf w.1.col X g + 1 ≤ rowOf w.1.col X i := fun {i} hc => by
    have h1 : rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) (w.1.col g) := lt_of_le_of_ne (last ▸ rk_le _ _) fun e' => hc (rk_eq_of_mem (mem_palette _ i) (mem_palette _ g) e')
    have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h1
    unfold rowOf row; linarith
  -- in each half there are a follower of the colour of `g` and two others; the three first are not all off their rows
  have three := fun β hβ => SevenLateSignals.half_three tm D.even R.eight (b := β) hβ
  have ownIn : ∀ β, Base w.1.n β → ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = w.1.col g ∧ Own β (plc r α c t i).1 := by
    intro β hβ
    by_contra hno
    push Not at hno
    have h1 : halfOf (plc r α c t) β ⊆ foreign r α c g t ∩ halfOf (plc r α c t) β := fun i hi => by
      obtain ⟨h1, h2⟩ := mem_half.1 hi
      exact Finset.mem_inter.2 ⟨mem_foreign.2 ⟨inner_of tm h1, fun hc => hno i (inner_of tm h1) hc h2⟩, hi⟩
    have h2 := Finset.card_le_card h1
    rw [B.pair β hβ] at h2
    exact absurd (three β hβ) (by omega)
  have two : ∀ β, Base w.1.n β → ∃ x y, ∀ i ∈ halfOf (plc r α c t) β, i ∈ offRows r α c X t → i = x ∨ i = y := by
    intro β hβ
    obtain ⟨p, hp⟩ := tm.lead_ex hβ
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨ν, R.symm.off_two hg.foll V⟩
    · exact ⟨ν', R.off_two hg.foll V⟩
  have calm : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → i ∉ offRows r α c X t := by
    intro i hi hc hoff
    obtain ⟨β, hβ, ho⟩ : ∃ β, Base w.1.n β ∧ i ∈ halfOf (plc r α c t) β := (R.halves hi.foll).elim (fun h => ⟨b, (D.lead t).1, h⟩) fun h => ⟨b', (D.lead' t).1, h⟩
    obtain ⟨x, y, hxy⟩ := two β hβ
    have h1 : insert i (foreign r α c g t ∩ halfOf (plc r α c t) β) ⊆ ({x, y} : Finset (Fin w.1.n)) := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hxy _ ho hoff
      · obtain ⟨h2, h3⟩ := Finset.mem_inter.1 hj
        exact hxy j h3 (R.foreign_off call V one h2)
    have h2 := (Finset.card_le_card h1).trans Finset.card_le_two
    rw [Finset.card_insert_of_notMem fun h => (mem_foreign.1 (Finset.mem_inter.1 h).1).2 hc, B.pair β hβ] at h2
    omega
  -- the places of the followers of the colour of `g`
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → |(plc r α c t i).2 - rowOf w.1.col X g| ≤ 1 / 4 ∧ ((plc r α c t i).2 - rowOf w.1.col X g ≠ 0 →
      ∃ β p, Leads (plc r α c t) β p ∧ Towards (plc r α c t) β i ((plc r α c t i).2 - rowOf w.1.col X g) ∧
        ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = w.1.col g → |(plc r α c t i).1 - β| ≤ |(plc r α c t j).1 - β|) := by
    intro i hi hc
    by_cases hig : i = g
    · subst hig
      refine ⟨V.own.1, fun h => ?_⟩
      obtain ⟨β, p, hp, -, h2, h3⟩ := V.own.2 h
      refine ⟨β, p, hp, h2, fun j hj hjc => ?_⟩
      by_cases hji : j = i
      · rw [hji]
      · exact h3 j hji hj.foll hjc
    · have h := V.others i hig hi.foll
      unfold gap at h
      rw [eg hc] at h
      refine ⟨h.1, fun h0 => ?_⟩
      obtain ⟨β, p, hp, -, h2, h3, h4⟩ := h.2 h0
      refine ⟨β, p, hp, h2, fun j hj hjc => ?_⟩
      by_cases hjg : j = g
      · rw [hjg]; exact h4 hc.symm
      · exact h3 j hjg hj.foll (hjc.trans hc.symm)
  have under : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → (plc r α c t i).2 ≤ rowOf w.1.col X g := by
    intro i hi hc
    by_contra h
    push Not at h
    obtain ⟨β, p, hp, h2, h3⟩ := (near i hi hc).2 (sub_pos.2 h).ne'
    have h4 : ¬ Own β (plc r α c t i).1 := by
      rcases h2 with ⟨h2, -⟩ | ⟨-, h2⟩
      · linarith
      · exact h2
    obtain ⟨j, j1, j2, j3⟩ := ownIn β hp.1
    exact absurd (h3 j j1 j2) (not_le.2 (own_closer hp.1 (tm.onCol j1.foll) j3 h4))
  have onRow : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → Behind (plc r α c t) w.1.col (w.1.col g) i → (plc r α c t i).2 = rowOf w.1.col X g := by
    intro i hi hc hb
    by_contra h
    obtain ⟨β, p, hp, -, h3⟩ := (near i hi hc).2 (sub_ne_zero.2 h)
    obtain ⟨j, j1, j2, j3⟩ := hb β hp.1
    exact absurd (h3 j j1 j2) (not_le.2 j3)
  have own : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g → rowOf w.1.col X g - 1 / 4 ≤ (tgt r α c t i).2 := by
    intro i hi hc
    have h1 : ¬ 1 / 4 < |(tgt r α c t i).2 - rowOf w.1.col X i| := fun h => calm i hi hc (mem_off.2 ⟨hi, h⟩)
    rw [eg hc] at h1
    linarith [(abs_le.1 (not_lt.1 h1)).1]
  obtain ⟨k, j₀, ⟨kf, kc, kb⟩, jf, jc, jk⟩ : ∃ k j, (Inner w.1.n (plc r α c t k).1 ∧ w.1.col k = w.1.col g ∧ Behind (plc r α c t) w.1.col (w.1.col g) k) ∧
      Inner w.1.n (plc r α c t j).1 ∧ w.1.col j = w.1.col g ∧ j ≠ k := by
    have hC := B.free
    unfold SevenLastManyPlaces.C1 at hC
    obtain ⟨k, j, k1, k2, -, k3, j1, j2, j3⟩ := not_not.1 hC
    have hue : ∀ {i}, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → w.1.col i = w.1.col g := fun h1 h2 => by
      by_contra hc
      exact h1 (R.foreign_off call V one (mem_foreign.2 ⟨h2, hc⟩))
    have kc := hue k1 k2
    refine ⟨k, j, ⟨k2, kc, fun β hβ => ?_⟩, j2, hue j1 j2, j3⟩
    obtain ⟨p, hp⟩ := tm.lead_ex hβ
    by_contra hno
    push Not at hno
    exact k3 ⟨β, p, hp, (B.both β p hp).trans kc.symm, fun j _ h2 h3 => hno j (inner_of tm h2) (h3.trans kc)⟩
  -- the look of `g` says where the leaders are
  have lead : ∀ β p, Leads (plc r α c t) β p → rowOf w.1.col X g + 1 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 ≤ X := by
    obtain ⟨-, -, hT⟩ := D.look call.2.1
    have K : Keel (Finset.univ.filter fun i => w.1.col i ≠ w.1.col g) w.1.col (plc r α c t) X k j₀ := by
      refine ⟨by simp [kc], kf.foll, ?_, by unfold gap; rw [eg kc, onRow k kf kc kb, sub_self], by simp [jc], jf.foll, jk, fun i hi hF => ?_⟩
      · rintro ⟨β, p, hp, -, h3⟩
        obtain ⟨j, j1, j2, j3⟩ := kb β hp.1
        exact absurd (h3 j (by simp [j2]) j1.foll (j2.trans kc.symm)) (not_le.2 j3)
      · have hc : w.1.col i = w.1.col g := by simpa using hi
        unfold gap; rw [eg hc]; exact (near i (inner_of tm hF) hc).1
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast rk_pos (mem_palette w.1.col g)
    intro β p hp
    rcases look_set tm D.even hg.foll hT fun β p hp => (home β p hp).1 with h | ⟨a', X', V', γ, σ, -, -, hz, hs⟩
    · exact absurd h call.2.2
    obtain rfl := K.level V' hg.foll
    obtain rfl := K.own V' (by simp) hg.foll
    have cl : ∀ {β}, SevenLastDown.Closest (plc r α c t) w.1.col (w.1.col g) g β → Base w.1.n β → Own β (plc r α c t g).1 := fun {β} h hβ => by
      by_contra hno
      obtain ⟨j, j1, j2, j3⟩ := ownIn β hβ
      exact absurd (h j (fun e' => hno (e' ▸ j3)) j1.foll j2) (not_le.2 (own_closer hβ (tm.onCol j1.foll) j3 hno))
    rcases hs with ⟨-, -, hSt⟩ | ⟨-, β₁, p₁, hp₁, -, hO, hcl⟩ | ⟨rfl, hs⟩
    · have hne : (plc r α c t p).2 ≠ rowOf w.1.col X' g := fun h => nL ⟨β, p, hp, .inl h⟩
      rcases hSt β p hp with h1 | ⟨m, m1, m2, h1⟩
      · rw [h1]; exact ⟨by linarith [rowOf_le w.1.col X' g], le_rfl⟩
      · have m3 : m < rk (palette w.1.col) (w.1.col g) := lt_of_le_of_ne (last ▸ m2) fun e' => hne (by rw [h1, e']; rfl)
        have m4 : (m : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast m3
        have m5 : (1 : ℝ) ≤ m := by exact_mod_cast m1
        rw [h1]; unfold rowOf row; constructor <;> linarith
    · exact absurd (cl hcl hp₁.1) hO
    exfalso
    by_cases h0 : (plc r α c t g).2 - rowOf w.1.col X' g = 0
    · -- `g` is on its row and stays
      have h1 : (tgt r α c (t + 1) g).2 = (plc r α c t g).2 := by
        have h2 : row X' (rk (palette w.1.col) (w.1.col g)) = (plc r α c t g).2 := (sub_eq_zero.1 h0).symm
        rw [hz, h2]; ring
      have cy : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
      have h3 := Settle.inner_at D.n5 cy (Settle.same_inner D.n5 (D.cells t) cy hg)
      exact call.2.2 (Prod.ext (h3.trans (Settle.inner_at D.n5 (D.cells t) hg).symm) h1)
    · obtain ⟨β₁, p₁, hp₁, -, hm⟩ := (near g hg rfl).2 h0
      rcases hs with ⟨β₂, q₂, hq₂, hlt, -⟩ | hs
      · exact absurd (B.both β₂ q₂ hq₂) hlt.ne
      · exact nL ⟨β₁, p₁, hp₁, .inl (hs β₁ p₁ hp₁ (B.both β₁ p₁ hp₁) fun j _ h2 h3 => hm j (inner_of tm h2) h3)⟩
  exact ⟨w.1.col g, X, last, B.both, home, fun β p hp => ⟨(lead β p hp).1, not_lt.1 fun h => nL ⟨β, p, hp, .inr (.inl h)⟩⟩,
    fun β p hp => ⟨(lead β p hp).2, not_lt.1 fun h => nL ⟨β, p, hp, .inr (.inr h)⟩⟩,
    fun i hi hc => ⟨own i hi hc, R.sink i hi, under i hi hc⟩,
    fun i hi hc hb => le_antisymm ((R.sink i hi).trans (under i hi hc)) (not_lt.1 fun h => nO ⟨i, hi, hc, hb, onRow i hi hc hb, own i hi hc, h⟩),
    fun i hi hc => by
      have h1 := B.rows i (mem_foreign.2 ⟨hi, hc⟩)
      have h2 := B.band i (mem_foreign.2 ⟨hi, hc⟩)
      have h3 := above hc
      have h4 := rowOf_le w.1.col X i
      have h5 := R.sink i hi
      unfold gap at h1
      exact ⟨⟨by show rowOf w.1.col X g < _; linarith, h2⟩, by linarith, by linarith⟩,
    ⟨k, kf, kc, kb⟩, ownIn, fun β hβ => by
      obtain ⟨i, h1, h2, h3⟩ := ownIn β hβ
      have h4 : 0 < (foreign r α c g t ∩ halfOf (plc r α c t) β).card := by rw [B.pair β hβ]; norm_num
      obtain ⟨j, hj⟩ := Finset.card_pos.1 h4
      obtain ⟨h5, h6⟩ := Finset.mem_inter.1 hj
      exact ⟨i, j, ⟨⟨h1, h3⟩, (mem_foreign.1 h5).1, (mem_half.1 h6).2⟩, fun h => (mem_foreign.1 h5).2 (h.symm.trans h2)⟩, far⟩

/-! ## 8. The three joins with the smaller residual -/

open SevenLooseInner (LastStep)
open SevenLastJoined (TwoPending Stop)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastBareJoin (StopLeft bareEpochs)

/-- **`SevenLastHueLast.over_or_hueSame` with the smaller residual**: from a rest, every even `n ≥ 8`, three or more colours, the start is over in time, or `HueAfterLeft`, or `EightLeft`. -/
theorem over_or_hueAfter (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (many : 3 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HueAfterLeft r α c t ∨ EightLeft r α c l l' s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  rcases SevenLastHueLast.over_or_hueSame D n8 hF hH hN hJ K st St first many home call (epochs_fewer hE (Nat.le_add_right _ _)) with h | h | h
  · exact .inl h
  · obtain ⟨T₂, hE₁, hE₂⟩ := epochs_add _ hE
    have T2 := epochs_le hE₂
    obtain ⟨ν, ν', s₀, R⟩ := SevenLastHueLast.root_at ⟨D, hF, fun u hu h => hO ⟨u, hu.trans T2, h⟩⟩ n8 hH hN hJ K st St first home call hE₁
    rcases loaded_or R home h with ⟨a, X, h⟩ | h
    · exact .inl (over_of_loaded D n8 hF hH hN hJ h (epochs_earlier R.le hE₂))
    · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- `SevenLastHueLast.CrowdSame` with `HueAfterLeft` in place of `HueSame`. -/
structure CrowdAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (J N s T t : ℕ) : Prop where
  many : 3 ≤ (palette w.1.col).card
  two : TwoPending r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  call : ∃ g, SevenLooseCut.Called r α c t g
  kind : HueAfterLeft r α c t ∨ (EightLeft r α c l l' s T ∧
    ∀ τ, r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) τ T → ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ)

/-- It is part of `CrowdSame`. -/
theorem CrowdAfter.crowd (h : CrowdAfter r α c b b' l l' J N s T t) : SevenLastHueLast.CrowdSame r α c b b' l l' J N s T t :=
  ⟨h.many, h.two, h.home, h.call, h.kind.imp HueAfterLeft.same id⟩

/-- **`SevenLastHueLast.over_or_crowdSame` with the smaller residual**: over in time, or `CrowdAfter`. -/
theorem over_or_crowdAfter (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (two : TwoPending r α c t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ CrowdAfter r α c b b' l l' J N s T t := by
  rcases SevenLastHueLast.over_or_crowdSame D n8 hF hH hN hJ K st St first two home call (epochs_fewer hE (Nat.le_add_right _ _)) with h | C
  · exact .inl h
  rcases C.kind with - | h
  · rcases over_or_hueAfter D n8 hF hH hN hJ K st St first C.many home call hE with h | h | h
    · exact .inl h
    · exact .inr ⟨C.many, two, home, call, .inl h⟩
    · rcases SevenLastManyEightRest.over_or_never_ready D n8 hF hH hN hJ K (epochs_fewer hE (Nat.le_add_right _ _)) with h' | ⟨calm, -⟩
      · exact .inl h'
      · exact .inr ⟨C.many, two, home, call, .inr ⟨h, calm⟩⟩
  · exact .inr ⟨C.many, two, home, call, .inr h⟩

/-- `SevenLastHueLast.HuesSame` with `CrowdAfter` in place of `CrowdSame`. -/
def HuesAfter (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ (StopLeft r α c e b b' l l' s₀ t ∨ CrowdAfter r α c b b' l l' J N s T t)

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesAfter` at the first last step. -/
theorem over_or_huesAfter (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HuesAfter r α c e b b' l l' J N s T := by
  rcases SevenLastHueLast.over_or_huesSame D n8 hF hH hN hJ K (epochs_fewer hE (Nat.le_add_right _ _)) with h | ⟨s₀, t, tT, S, h | C⟩
  · exact .inl h
  · exact .inr ⟨s₀, t, tT, S, .inl h⟩
  have crowd := over_or_crowdAfter (t := t) (T := T) D n8 hF hH hN hJ K S.late S.step (fun v h1 h2 => S.first v (S.root.trans h1) h2) C.two C.home C.call
  unfold bareEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastJoined.joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N = L₂ at hE crowd
  generalize SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE
  generalize afterEpochs J N = L₄ at hE crowd
  exact (crowd (epochs_fewer hE (by omega))).imp_right fun h => ⟨s₀, t, tT, S, .inr h⟩

end run

/-! ## 9. The state of `same_reached` -/

section ten

open SevenLastHueSame

variable {δ : ℝ} {t T N J : ℕ} {H : ℝ} {r : SevenLooseRun.Run five10 twice δ first first_cells}

/-- **The state of `same_reached` is `Loaded`** for the last colour and the level `0`. -/
theorem late_loaded (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late') : Loaded r 1 0 (2 : Fin 3) 0 t := by
  have r2 : row 0 (rk (palette tri) 2) = -(7 / 2) := by rw [rk2]; unfold row; norm_num
  have inn : ∀ {j : Fin 10}, Inner 10 (plc r 1 0 t j).1 ↔ j ≠ 0 ∧ j ≠ 9 := fun {j} => by rw [ex]; exact late_inner
  have lead : ∀ {β : ℝ} {p : Fin 10}, Leads (plc r 1 0 t) β p → (p = 9 ∨ p = 0) ∧ plc r 1 0 t p = (β, 0) ∧ tgt r 1 0 t p = (β, 0) := fun {β p} hp => by
    rw [ex] at hp ⊢
    rw [ey]
    rcases lead_or late_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.inl rfl, rfl, rfl⟩
    · exact ⟨.inr rfl, rfl, rfl⟩
  have pl : ∀ j : Fin 10, j ≠ 0 ∧ j ≠ 9 → (plc r 1 0 t j).2 = rowOf tri 0 j := fun j hj => by rw [ex]; exact late_rows j hj
  have tg : ∀ j : Fin 10, j ≠ 0 ∧ j ≠ 9 → (tgt r 1 0 t j).2 = -(7 / 2) := fun j hj => by rw [ey]; exact late_tgt hj
  have x2 : (plc r 1 0 t (2 : Fin 10)).1 = -(5 / 2) := by rw [ex]; rfl
  have x3 : (plc r 1 0 t (3 : Fin 10)).1 = -(3 / 2) := by rw [ex]; rfl
  have x5 : (plc r 1 0 t (5 : Fin 10)).1 = 1 / 2 := by rw [ex]; rfl
  have x6 : (plc r 1 0 t (6 : Fin 10)).1 = 3 / 2 := by rw [ex]; rfl
  have x7 : (plc r 1 0 t (7 : Fin 10)).1 = 5 / 2 := by rw [ex]; rfl
  refine ⟨show rk (palette tri) 2 = (palette tri).card by rw [rk2, card3], fun β p hp => ?_, fun β p hp => ?_, fun β p hp => ?_, fun β p hp => ?_, fun i hi hc => ?_, fun i hi hc _ => ?_, fun i hi hc => ?_,
    ⟨(5 : Fin 10), inn.2 (by decide), (by decide : tri 5 = 2), fun β hβ => ?_⟩, fun β hβ => ?_, fun β hβ => ?_, ⟨(1 : Fin 10), inn.2 (by decide), ?_⟩⟩
  · rcases (lead hp).1 with rfl | rfl
    · exact (by decide : tri 9 = 2)
    · exact (by decide : tri 0 = 2)
  · obtain ⟨-, h1, h2⟩ := lead hp
    rw [h1, h2]; exact ⟨rfl, rfl⟩
  · obtain ⟨-, h1, h2⟩ := lead hp
    show row 0 (rk (palette tri) 2) + 1 ≤ _ ∧ row 0 (rk (palette tri) 2) + 1 ≤ _
    rw [h1, h2, r2]; norm_num
  · obtain ⟨-, h1, h2⟩ := lead hp
    rw [h1, h2]; exact ⟨le_rfl, le_rfl⟩
  · have hj := inn.1 hi
    show row 0 (rk (palette tri) 2) - 1 / 4 ≤ _ ∧ _ ∧ _ ≤ row 0 (rk (palette tri) 2)
    rw [pl i hj, tg i hj, (row_tri i).2.2 hc, r2]; norm_num
  · show _ = row 0 (rk (palette tri) 2)
    rw [tg i (inn.1 hi), r2]
  · have hj := inn.1 hi
    show (row 0 (rk (palette tri) 2) < _ ∧ row 0 (rk (palette tri) 2) ≤ _) ∧ _
    rw [pl i hj, tg i hj, r2]
    have h3 : tri i = 0 ∨ tri i = 1 ∨ tri i = 2 := by
      generalize tri i = a
      revert a; decide
    rcases h3 with h | h | h
    · rw [(row_tri i).1 h]; norm_num
    · rw [(row_tri i).2.1 h]; norm_num
    · exact absurd h hc
  · rcases (base10 β).1 hβ with rfl | rfl
    · refine ⟨(6 : Fin 10), inn.2 (by decide), (by decide : tri 6 = 2), ?_⟩
      rw [x6, x5, abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
    · refine ⟨(3 : Fin 10), inn.2 (by decide), (by decide : tri 3 = 2), ?_⟩
      rw [x3, x5, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · rcases (base10 β).1 hβ with rfl | rfl
    · exact ⟨(6 : Fin 10), inn.2 (by decide), (by decide : tri 6 = 2), by rw [x6]; unfold Own; norm_num⟩
    · exact ⟨(3 : Fin 10), inn.2 (by decide), (by decide : tri 3 = 2), by rw [x3]; unfold Own; norm_num⟩
  · rcases (base10 β).1 hβ with rfl | rfl
    · exact ⟨(6 : Fin 10), (7 : Fin 10), ⟨⟨inn.2 (by decide), by rw [x6]; unfold Own; norm_num⟩, inn.2 (by decide), by rw [x7]; unfold Own; norm_num⟩, (by decide : tri 6 ≠ tri 7)⟩
    · exact ⟨(3 : Fin 10), (2 : Fin 10), ⟨⟨inn.2 (by decide), by rw [x3]; unfold Own; norm_num⟩, inn.2 (by decide), by rw [x2]; unfold Own; norm_num⟩, (by decide : tri 3 ≠ tri 2)⟩
  · show _ - rowOf tri 0 1 ≤ _
    rw [tg 1 (by decide), (row_tri 1).1 (by decide)]; norm_num

/-- **Item (1), every continuation**: ten robots, three colours, any least move; the run may be any one from a frame that has the places and targets of `same_reached` at some time `t`.  The start is
over at most `afterEpochs J N` epochs later. -/
theorem late_over (D : Duo r 1 0 (Equiv.refl _) (9 / 2) (-(9 / 2)) 9 0) (hF : IsFrame 10 1 0 (Finset.univ.image (SevenNotRich.points first))) (hH : Low r 1 0 H (9 : Fin 10) (0 : Fin 10))
    (hN : H + 6 * (palette tri).card + 9 + 2 * (δ / 1) ≤ N * (δ / 1)) (hJ : H + 8 * (palette tri).card + 10 ≤ J * (δ / 1)) (ex : plc r 1 0 t = late) (ey : tgt r 1 0 t = late')
    (hE : r.EpochsBetween (afterEpochs J N) t T) : ∃ u ≤ T, Over r 1 0 u :=
  over_of_loaded D (by show 8 ≤ 10; norm_num) hF hH hN hJ (late_loaded ex ey) hE

/-- The leaders of the start `first` are less than `1` above every robot. -/
theorem first_low (e0 : plc r 1 0 0 = first) : Low r 1 0 1 (9 : Fin 10) (0 : Fin 10) := by
  obtain ⟨⟨p0, p1⟩, -, -⟩ := stops
  have s1 : sA < 1 / 3 := i_sA.2
  have low : ∀ g : Fin 10, -(1 / 3) ≤ (first g).2 := by
    intro g
    have h0 : (first 0).2 = -tP := rfl
    have h9 : (first 9).2 = 1 / 2 := rfl
    by_cases g0 : g = 0
    · subst g0; rw [h0]; linarith
    by_cases g9 : g = 9
    · subst g9; rw [h9]; norm_num
    · rw [flat_st (fol10.2 ⟨g0, g9⟩)]; norm_num
  refine ⟨zero_le_one, fun g => ?_⟩
  rw [e0]
  have h := low g
  have h0 : (first 0).2 = -tP := rfl
  have h9 : (first 9).2 = 1 / 2 := rfl
  constructor
  · show (first 9).2 ≤ _; rw [h9]; linarith
  · show (first 0).2 ≤ _; rw [h0]; linarith

/-- **`HueSame` occurs, and the start is over later**: the run of `same_reached`, with a time `u > t` at which the start is over. -/
theorem same_over (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : SevenLooseRun.Run five10 twice δ first first_cells) (t u : ℕ),
    EAdmitted (axesAt δ) (SevenNotRich.team five10 tri twice first first_cells).1 r ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ SevenLooseInner.LastStep r 1 0 t ∧ SevenLastHueLast.HueSame r 1 0 t ∧ t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, ⟨hr, D, hF, ⟨e0, -⟩, -⟩, ⟨no, -, St⟩, ⟨ex, ey, -⟩, -, hS⟩ := same_reached hδ hδ'
  have p : 0 < δ / 1 := by rw [div_one]; exact hδ
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 + 6 * ((palette tri).card : ℝ) + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((1 + 8 * ((palette tri).card : ℝ) + 10) / (δ / 1))
  obtain ⟨T, hE⟩ := epochs_exist hr.2.1 (afterEpochs J N) t
  obtain ⟨u, -, hu⟩ := late_over D hF (first_low e0) ((div_le_iff₀ p).1 hN) ((div_le_iff₀ p).1 hJ) ex ey hE
  exact ⟨r, t, u, hr, no, St, hS, not_le.1 fun h => no u h hu, hu⟩

end ten

end SevenLastHueAfter
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
