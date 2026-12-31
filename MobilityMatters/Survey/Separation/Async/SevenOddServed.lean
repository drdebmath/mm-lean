module

public import MobilityMatters.Survey.Separation.Async.SevenOddPending

/-!
# Seventh revision, odd teams: what follows the state `Served` when the others have two or more colours

`SevenOddPending` follows a run in which one call goes to a row below the right row of the called follower `a`.  Within six epochs the start is over, or all
robots rest, or the run is in the state `Served`: the leader is on the middle column, all others rest on their rows under the level `v`, and `a` is not
above its right row.  If all others have one colour, `Served` is no exception (`SevenOddPending.one_pending_colour`).  Here the others have any colours.

**Result** (`pending`, `held`): if the target of `a` is more than `1/4` below its right row, then within fourteen epochs the start is over or all robots
rest, or at some time in the state `Served` the pending follower `a` is **exactly** on its right row.  This last case is open.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.
The program is our seventh revision (`RevisedSeven`), not the program of the paper.  The state after `Served`, the numbers of epochs and the exception
are ours and are not in the paper.

## Why

Let `a` be strictly below its right row `R` in the state `Served`, with its target below `R - 1/4`.  The state `Sv` holds from then on.

* Two of the others have different ranks, and all others are at most `1/4` below their rows under `v`.  So a pattern of the final phase can only be that
  of `v` (`Sv.pin`).  Its last signals move only `a`, down to a lower place, or a follower as far out as `a` and of its colour, by at most `1/4`.
* A view with a signal has a level for which all followers but the called one are good.  This level is `v` and the called one is `a` (`Sv.level`).
  The proof counts ranks and uses that each colour occurs twice.
* Beside the middle column no view of the leader is good (`Sv.no_snd`), so it breaks and goes outwards, and never comes back to the middle column.
* When `a` is more than `1/4` below `R`, no view on the middle column is good either (`Sv.no_snd'`), so the leader leaves this column (`Sv.leave`).

So (`sv_short`): one epoch until `a` has passed `R - 1/4`; two until the leader is beside the middle column; one until all others rest for ever; two
until the leader is farther than `1/3` from `(0, v)`, where no call is possible; one for the last move of `a`; one more *Look* of the leader finds all
robots at rest.

## Status

| statement | status | hypotheses |
|---|---|---|
| `sv_short` | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, admitted run, a frame and a leader `l` from `s` on (`Going`), the state `Sv` at `s`; no state `Sv` before `T` is at rest or a complete break; then fewer than eight epochs from `s` to `T` |
| `pending` | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, admitted run, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target more than `1/4` below its right row, fourteen epochs; **an alternative of the conclusion**: a time with `Served` and `a` exactly on its right row |
| `held` | PROVED | odd `n ≥ 5`, two colours, `0 < δ`, admitted run, a frame at `s`, `Held`, `s ≤ t₁`, at `t₁` the places of a service under `v`, all but `a ≠ l` rest, lowest row `≤` target of `a`, target more than `1/4` below its right row, fourteen epochs from `t₁`; the same alternative; "near the row" is said for a height `ρ'` with `ρ - 1/4 ≤ ρ' ≤ ρ` |
| `held_five` | PROVED | `held` with `n = 5` |
| `Served` with `a` exactly on its right row, others of two or more colours, also for `n = 5` | OPEN | |
| target of `a` at most `1/4` below its right row | OPEN; a bound that does not depend on `δ` may be false (by hand, not proved), and the search does not test very small `δ` | |
| a run reaches the hypotheses of `held` | OPEN | |
| two pending followers, also for `n = 5` | OPEN | |
| `SevenOddHeld.LooseEnds`, also for `n = 5` | OPEN | |

Limits.  "All robots rest" is said of one moment.  In `held` the conclusion counts from the time `s` of the frame, since the start may be over before
`t₁`.  The height `ρ'` is there because after a break the leader can be `3κ + 11/4` below `v`, for `κ` colours, a little more than `Soon` allows
for the old row.  In the open case with `a` exactly on its right row the search below found runs with a **second** wrong call while `a` is
pending.  So the argument given here, that only `a` is called, does not hold there.

## Search

A search came before the proof; it is evidence, not a proof.  Program: the rules of the seventh revision in long double with tolerance `1e-11`, starts
planted in the state `Served`, an adversarial scheduler with early stops, at most 4000 steps, `n = 5` with two colours and `n = 7` with two and three
colours, nine runs of 80 CPU-seconds.  All about 9.5 million starts ended over or at rest.

| start | starts | most completed epochs | starts with a second wrong call while one is pending |
|---|---|---|---|
| `a` strictly below its right row | 3 322 767 | 4 | 0 |
| `a` exactly on its right row | 3 064 203 | 3 | 1571 |
| target at most `1/4` below the right row | 3 156 811 | 4 | 882 |

Import closure: 121 library modules.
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

namespace SevenOddServed

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Srv Out foll_iff on_col sig_facts own_mid offs_mid mix_abs)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv nat_near foll_zero LastSig pat_of)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Dn Fix rad lead_see out_step rad_ge)
open SevenOddPending (Pe Served mid_look top_rank)

/-! ## Three facts on one *Look* -/

section looks

variable {n m : ℕ} {x y x' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l : Fin n} {z : ℝ × ℝ} {ρ c : ℝ}

/-- A move between two heights below `c` stays below `c`. -/
theorem mv_lt (h : Mv x y x') (h1 : (x j).2 < c) (h3 : (y j).2 < c) : (x' j).2 < c := by
  obtain ⟨β, b0, b1, e⟩ := h j
  have : (x' j).2 = (x j).2 + β * ((y j).2 - (x j).2) := by rw [e]; rfl
  rw [this]
  rcases b1.lt_or_eq with hb | hb
  · nlinarith [mul_nonneg b0 (sub_nonneg.2 h3.le), mul_pos (sub_pos.2 hb) (sub_pos.2 h1)]
  · rw [hb]; linarith

/-- **A last signal downwards**: every other follower that is not of the leader's colour is exactly on its row in the pattern. -/
theorem down_colour (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 = 0) (hi : i ≠ l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) (hz : z.2 < (x i).2) :
    ∃ M, Pat col x (fun j => j ≠ l ∧ j ≠ i) M ∧ ∀ j, j ≠ l → j ≠ i → rr col j ≠ rr col l → (x j).2 = M - rr col j := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rw [ez] at hz
  have tneg : t.2 < 0 := by
    by_contra h
    have := mul_nonneg b0 (not_lt.1 h)
    linarith
  have stay : t ≠ ((x i).1, 0) := fun h => by rw [h] at tneg; exact lt_irrefl _ tneg
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd (inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    exact (sig_facts ho (on_col hc (inn hi)) hfo k1 k2 Ξ).2.2.2.1 ((congrArg Prod.fst hsig).symm.trans h0)
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  have hself : (((x i).1, (0 : ℝ)), c') ∈ insert (((x i).1, (0 : ℝ)), c') Q := Finset.mem_insert_self _ _
  have hot : ∀ {j}, j ≠ i → (lower (x i).2 x j, col j) ∈ insert (((x i).1, (0 : ℝ)), c') Q := fun hj =>
    Finset.mem_insert_of_mem (hQ.mem hj)
  have hOne := hR.1
  have hpat := pat_of ho (F := fun j => j ≠ l ∧ j ≠ i) (v := (x i).2) (fun j hj => hot hj.2) (fun j hj => (inn hj.1).foll) hOne
  obtain ⟨-, own2⟩ := hOne.1.2.1 _ hself (inn hi).foll
  have eo : off (palette col) Ξ (((x i).1, (0 : ℝ)), c') = -(row Ξ (rk (palette col) c')) := by unfold off; simp only; ring
  rw [eo] at own2
  have r0 : 0 ≤ row Ξ (rk (palette col) c') := by
    by_contra hneg
    rw [not_le] at hneg
    obtain ⟨b, hb, -, h3⟩ := own2 (by linarith)
    obtain rfl := (base_odd ho).1 hb
    have := (h3.resolve_right fun h => h.2 (own_mid _)).1
    rw [eo] at this; linarith
  obtain ⟨⟨b, hb, -, q, hq, q1, q2, -⟩, hSt⟩ : (∃ b, Needs n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ (x i).1 c' b) ∧
      Three.Settled n (palette col) (insert (((x i).1, (0 : ℝ)), c') Q) Ξ c' := by
    rcases hRep with ⟨h, -⟩ | ⟨-, ⟨hN, ⟨hSt, ⟨-, ht⟩ | ⟨hno, -⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ho h.1
    · exact ⟨hN.1, hSt⟩
    · obtain ⟨⟨b, hN⟩, -⟩ := hN
      exact (hno ⟨b, hN, by rw [(base_odd ho).1 hN.1]; exact own_mid _⟩).elim
    · exact absurd ht stay
    · rw [ht] at tneg; exact absurd tneg (not_lt.2 r0)
  obtain rfl := (base_odd ho).1 hb
  have q2 : col l = c' := by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd q1 (foll_zero ho hn hc hl hi)
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      by_cases hj : j = l
      · rw [← hj]; exact q2
      · exact absurd q1 (foll_zero ho hn hc hl hj)
  refine ⟨_, hpat, fun j hj hji hne => ?_⟩
  have h : (x j).2 - (x i).2 = row Ξ (rk (palette col) (col j)) :=
    hSt.2 _ (hot hji) (inn hj).foll fun h => hne (by unfold rr; rw [show col j = c' from h, q2])
  unfold row at h
  show (x j).2 = Ξ + (x i).2 - 1 / 2 - (rk (palette col) (col j) : ℕ)
  linarith

/-- **A good view of the leader on the middle column**: all followers are at most `1/4` below their rows for one level, or all are good for one level. -/
theorem snd_col (C : Fix col x y e l) (h0 : (x l).1 = 0) (h : Snd col x l) :
    (∃ M : ℝ, ∀ j, j ≠ l → M - rr col j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ M - rr col j) ∨ ∃ Ξ, ∀ j, j ≠ l → Gd col x Ξ j := by
  obtain ⟨c, -, -, Ξ, hS⟩ := h
  have hin : ∀ {j}, j ≠ l → (x j, col j) ∈ Finset.univ.image fun j => (x j, if j = l then c else col j) := fun {j} hj =>
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [ite_eq_right hj]⟩
  rcases hS with ⟨-, hg, -⟩ | ⟨hg, -⟩
  · right
    refine ⟨Ξ, fun j hj => ?_⟩
    rcases hg _ (hin hj) (C.fol hj) with h | ⟨b, hb, -, -, q', hq', hw, e'⟩
    · exact h
    exfalso
    obtain rfl := (base_odd C.ho).1 hb
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq'
    by_cases hgl : g = l
    · subst hgl
      exact (sig_facts C.ho (C.onc hj) (C.fol hj) (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1 ((congrArg Prod.fst e').symm.trans h0)
    · exact C.inn hgl 0 C.hl.1 hw
  · left
    refine ⟨Ξ - 1 / 2, fun j hj => ?_⟩
    obtain ⟨h1, h3⟩ := hg _ (hin hj) (C.fol hj)
    have eo : off (palette col) Ξ (x j, col j) = (x j).2 - (Ξ - 1 / 2 - rr col j) := by unfold off row; simp only; ring
    rw [eo] at h1 h3
    refine ⟨by linarith [(abs_le.1 h1).1], ?_⟩
    by_cases h : (x j).2 - (Ξ - 1 / 2 - rr col j) = 0
    · linarith
    obtain ⟨-, ⟨b, l', -, -, -, hb, -, h5⟩, -⟩ := h3 h
    obtain rfl := (base_odd C.ho).1 hb
    have := (h5.resolve_right fun h => h.2 (own_mid _)).1
    rw [eo] at this; linarith

/-- **What the leader does without a good view**: the rule of the break, written out; `w` is the height of the lowest follower above the leader. -/
theorem breaks (C : Fix col x y e l) (hS : ¬ Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hH : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V) (hT : Turn col x l ρ z) :
    ∃ (β s w : ℝ) (t : ℝ × ℝ), (0 ≤ β ∧ β ≤ 1) ∧ (s = 1 ∨ s = -1) ∧ (∀ j, j ≠ l → w ≤ (x j).2 - (x l).2) ∧
      (z.1 = (x l).1 + β * (t.1 - (x l).1) ∧ z.2 = (x l).2 + β * t.2) ∧ (β = 0 → ρ ^ 2 ≤ 0) ∧
      Sel (|(x l).1| = 2 / 5) (t.2 = 0)
        (Sel (2 * ((palette col).card : ℝ) + 2 ≤ w) (t = (0 + s * (2 / 5), 0))
          (Sel (|(x l).1| < 2 / 5 ∧ w + 3 / 4 < 0) (t = (0 + s / 2, 0)) (t = ((x l).1, w - 2 * (palette col).card - 2)))) := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have hTq : tidy n Q = Q := tidy_eq fun q hq b hb hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact absurd hw (C.inn hj b hb)
  have e1 : z.1 = (x l).1 + β * (t.1 - (x l).1) := by rw [hz]; rfl
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd (fun j hj => by linarith [((SevenSpan.home_iff hA).1 hH').1 j (C.inn hj)]) (hH (H + (x l).2))
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd C.ho).1 hb'
  rcases hs with ⟨⟨c, hcK, hS'⟩, -⟩ | ⟨-, w, hBot, hB⟩
  · refine absurd ⟨c, hcK, ?_⟩ hS
    rw [Length.sight_insert _ hQ rfl] at hS'
    have h := Length.sound_down (-(x l).2) hS'
    have back : ∀ S : GridView m, Length.down (-(x l).2) (Length.down (x l).2 S) = S := fun S => by
      unfold Length.down
      rw [Finset.image_image]
      refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
      show (((q.1.1, q.1.2 - (x l).2 - -(x l).2), q.2) : (ℝ × ℝ) × Fin m) = q
      rw [sub_neg_eq_add, sub_add_cancel]
    rwa [back] at h
  rw [hTq] at hBot
  have hs1 : outward σ 0 (x l).1 = 1 ∨ outward σ 0 (x l).1 = -1 := by
    unfold outward
    rw [ite_eq_left rfl]
    by_cases h0 : (x l).1 = 0
    · rw [ite_eq_left h0]; exact hσ
    · rw [ite_eq_right h0]
      rcases lt_or_gt_of_ne h0 with h | h
      · exact .inr (Real.sign_of_neg h)
      · exact .inl (Real.sign_of_pos h)
  refine ⟨β, outward σ 0 (x l).1, w, t, ⟨b0, b1⟩, hs1, fun j hj => hBot.2 _ (hQ.mem hj) (C.fol hj), ⟨e1, e2⟩, fun h => ?_, ?_⟩
  · rcases hd with hd | hd
    · rw [h] at hd; norm_num at hd
    · have : z = x l := by rw [hz, h]; unfold partWay; simp
      rw [this] at hd
      unfold Service.sqDist at hd
      linarith
  · unfold BreakAt at hB
    rw [offs_mid] at hB
    rcases hB with ⟨h, ⟨-, l', hl', ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | h
    · exact absurd ((base_odd C.ho).1 hb) hne
    · exact .inl ⟨h, by rw [ht]⟩
    · exact .inl ⟨h, by rw [ht]⟩
    · exact .inr h

/-- **A leader less than `2/5` from the middle, without a good view, goes sideways** if some follower is more than `3/4` lower. -/
theorem leaves (C : Fix col x y e l) (hρ : 0 < ρ) (hlt : |(x l).1| < 2 / 5) (hS : ¬ Snd col x l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hH : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V) (hj : j ≠ l) (hlow : (x j).2 < (x l).2 - 3 / 4)
    (hT : Turn col x l ρ z) : z.1 ≠ (x l).1 := by
  obtain ⟨β, s, w, t, -, hs, hw, ⟨e1, -⟩, hβ, hB⟩ := breaks C hS hW hH hT
  have hw := hw j hj
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have ht : t = (0 + s / 2, 0) := by
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
    · exact absurd h hlt.ne
    · linarith
    · exact ht
    · exact absurd ⟨hlt, by linarith⟩ h
  obtain ⟨g1, g3⟩ := abs_lt.1 hlt
  have hne : t.1 - (x l).1 ≠ 0 := fun h => by
    rw [ht] at h; simp only at h
    rcases hs with h' | h' <;> rw [h'] at h <;> linarith
  intro h
  rw [e1] at h
  have := hβ ((mul_eq_zero.1 (by linarith : β * (t.1 - (x l).1) = 0)).resolve_right hne)
  nlinarith

/-- **From outside the leader comes back to `2/5` only far below all followers**, on its height. -/
theorem returns (C : Fix col x y e l) (hlt : 2 / 5 < |(x l).1|) (hS : ¬ Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hH : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V) (hT : Turn col x l ρ z) (hz : |z.1| ≤ 2 / 5) :
    z.2 = (x l).2 ∧ ∀ j, j ≠ l → (x l).2 + 2 * (palette col).card + 2 ≤ (x j).2 := by
  obtain ⟨β, s, w, t, -, hs, hw, ⟨e1, e2⟩, -, hB⟩ := breaks C hS hW hH hT
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ht⟩⟩⟩
  · exact absurd h hlt.ne'
  · exact ⟨by rw [e2, ht]; ring, fun j hj => by linarith [hw j hj]⟩
  · exact absurd h.1 (not_lt.2 hlt.le)
  · rw [e1, ht] at hz; simp only [sub_self, mul_zero, add_zero] at hz; linarith

end looks

/-! ## The state after `Served`, with `a` below its right row -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a p q : Fin n} {z : ℝ × ℝ}
  {v Ξ M ρ : ℝ} {k : ℕ}

/-- **Follower `j` takes part in the last signals together with `a`**: it is as far out as `a`, of its colour, and at most `1/4` below its row. -/
def Mate (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (v : ℝ) (a j : Fin n) : Prop :=
  |(x j).1| = |(x a).1| ∧ rr col j = rr col a ∧ (rowOf col v j - 1 / 4 ≤ (x j).2 ∧ (x j).2 ≤ rowOf col v j) ∧
    rowOf col v j - 1 / 4 ≤ (y j).2 ∧ (y j).2 ≤ rowOf col v j

/-- **The wrong call goes on below the right row of `a`.**  The target of `a` is more than `1/4` below its right row.  All others rest on
their rows, but one as far out as `a` and of its colour can give last signals.  The leader is on the middle column or goes outwards, and not below
the right row of `a` while it is at most `2/5` from the middle, or it comes back from outside to `2/5` far below. -/
structure Sv (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  al : a ≠ l
  lw : ∃ f, (f ≠ l ∧ f ≠ a) ∧ rr col f = (palette col).card
  tr : ∃ p q, (p ≠ l ∧ p ≠ a) ∧ (q ≠ l ∧ q ≠ a) ∧ rr col p ≠ rr col q
  xa : v - (palette col).card - 3 / 4 ≤ (x a).2 ∧ (x a).2 < rowOf col v a
  ya : v - (palette col).card - 3 / 4 ≤ (y a).2 ∧ (y a).2 < rowOf col v a - 1 / 4
  ot : ∀ j, j ≠ l → j ≠ a → Dn col x y v j ∨ Mate col x y v a j
  xl : v - 3 * (palette col).card - 11 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 11 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → (rowOf col v a ≤ (x l).2 ∧ rowOf col v a ≤ (y l).2) ∨
    ((y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4 ∧ 2 / 5 ≤ |(y l).1| ∧ |(y l).1| ≤ |(x l).1|)
  ld : ((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ ((x l).1 = 0 ∧ ((y l).1 = 0 ∨ (y l).2 ≤ (x l).2))

namespace Sv

variable (I : Sv col x y l v a) (C : Fix col x y e l)
include I

theorem rg (h1 : j ≠ l) (h3 : j ≠ a) : (v - rr col j - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2) ∧
    v - rr col j - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 := by
  have hr := row_eq col v j
  rcases I.ot j h1 h3 with ⟨h, h'⟩ | ⟨-, -, ⟨h1, h2⟩, h3, h4⟩
  · rw [h, h', hr]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem lt : rr col a + 1 ≤ (palette col).card := by
  have h1 := I.ya
  rw [row_eq] at h1
  have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith [h1.1, h1.2]
  exact_mod_cast this

theorem lt' : ((rr col a : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast I.lt

/-- A follower at least `1` below the right row of `a`. -/
theorem low : ∃ f, f ≠ l ∧ (x f).2 ≤ rowOf col v a - 1 := by
  obtain ⟨f, ⟨f1, f2⟩, f3⟩ := I.lw
  have := (I.rg f1 f2).1.2
  rw [f3] at this
  exact ⟨f, f1, by rw [row_eq]; linarith [I.lt']⟩

theorem flat (V : ℝ) : ¬ ∀ j, j ≠ l → (x j).2 = V := fun h => by
  obtain ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq⟩ := I.tr
  have h1 := (I.rg p1 p2).1
  have h3 := (I.rg q1 q2).1
  rw [h p p1] at h1
  rw [h q q1] at h3
  exact hpq (nat_near (by linarith [h1.1, h1.2, h3.1, h3.2]) (by linarith [h1.1, h1.2, h3.1, h3.2]))

include C

omit C in
/-- Inside `2/5` the leader is not below the right row of `a`. -/
theorem high (h : |(x l).1| < 2 / 5) : rowOf col v a ≤ (x l).2 ∧ rowOf col v a ≤ (y l).2 :=
  (I.hh (.inl h.le)).resolve_right fun ⟨_, _, h1, h3⟩ => by linarith

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨p1, p2, p3, p4⟩ := (I.hh (.inl h1.le)).resolve_left fun h' => by
    obtain ⟨f, f1, f2⟩ := I.low
    have := h3 f (C.inn f1)
    linarith [h'.1]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact le_antisymm (p4.trans h1.le) p3⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have hf' := (foll_iff C.ho C.hn C.hc C.hl).1 hf
  by_cases hfa : f = a
  · rw [hfa]; linarith [I.ya.1]
  · have : (rr col f : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    linarith [(I.rg hf' hfa).2.1]

/-- One of the others rests on its row, different from `i`. -/
theorem ex_dn (i : Fin n) : ∃ g, g ≠ l ∧ g ≠ a ∧ g ≠ i ∧ (x g).2 = v - rr col g - 1 / 2 := by
  obtain ⟨g, g1, g2, g3, g4⟩ := SevenSpanMid.ex_avoid C.ho C.hn C.hc C.hl I.al i
  have := ((I.ot g g1 g2).resolve_right fun h => g4 h.1).2
  exact ⟨g, g1, g2, g3, by rw [this, row_eq]⟩

/-- **A pattern of last signals is that of `v`.** -/
theorem pin (hi : i ≠ l) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨g, g1, g2, g3, g4⟩ := I.ex_dn C i
  have h1 := (h.1 g ⟨g1, g3⟩).2
  obtain ⟨f, f1, f2, f3⟩ := h.exact C.ho C.hn C.hc C.hl hi
  by_cases hf : f = a
  · have := I.xa.2
    rw [← hf, row_eq] at this; linarith
  · linarith [(I.rg f1 hf).1.2]

/-- **A level for which all followers but one are good**, the one not above it, is `v`, and the one is `a`. -/
theorem level (hi : i ≠ l) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hx : (x i).2 ≤ Ξ) : i = a ∧ Ξ = v := by
  obtain ⟨g, g1, g2, g3, g4⟩ := I.ex_dn C i
  have hv := I.xa.2
  have hlo := I.xa.1
  have ra := rr_one col a
  rw [row_eq] at hv
  have hgG := hG g g1 g3
  simp only [Gd, row_eq] at hgG
  rcases hgG with hΞ | hΞ
  swap
  · have hΞ : Ξ = v := by linarith
    refine ⟨?_, hΞ⟩
    by_contra hia
    have h := hG a I.al fun h => hia h.symm
    simp only [Gd, row_eq] at h
    rcases h with h | h <;> linarith
  exfalso
  -- the level is the row of `g`: all others have its rank
  have same : ∀ j, j ≠ l → j ≠ a → j ≠ i → rr col j = rr col g := fun j j1 j2 j3 => by
    obtain ⟨b1, b2⟩ := (I.rg j1 j2).1
    have h := hG j j1 j3
    have := rr_one col g
    simp only [Gd, row_eq] at h
    rcases h with h | h
    · exact nat_near (by linarith) (by linarith)
    · linarith
  obtain ⟨p, q, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq⟩ := I.tr
  by_cases hia : i = a
  · exact hpq ((same p p1 p2 (by rw [hia]; exact p2)).trans (same q q1 q2 (by rw [hia]; exact q2)).symm)
  have hig : rr col i ≠ rr col g := fun h => by
    have key : ∀ j, j ≠ l → j ≠ a → rr col j = rr col g := fun j j1 j2 => by
      by_cases h' : j = i
      · rw [h']; exact h
      · exact same j j1 j2 h'
    exact hpq ((key p p1 p2).trans (key q q1 q2).symm)
  have hgi : rr col g < rr col i := by
    refine lt_of_le_of_ne ?_ (Ne.symm hig)
    by_contra h
    have : ((rr col i : ℕ) : ℝ) + 1 ≤ rr col g := by exact_mod_cast not_le.1 h
    linarith [(I.rg hi hia).1.1]
  -- the ranks of `a` and of the leader
  have two : ∀ j, rr col j = rr col g ∨ rr col j = rr col i := by
    have mate : ∀ j, ∃ j', j' ≠ j ∧ rr col j' = rr col j := fun j => by
      obtain ⟨j', h1, h3⟩ := C.tw j; exact ⟨j', h1, by unfold rr; rw [h3]⟩
    have fo : ∀ j, j ≠ l → j ≠ a → rr col j = rr col g ∨ rr col j = rr col i := fun j j1 j2 => by
      by_cases h' : j = i
      · right; rw [h']
      · exact .inl (same j j1 j2 h')
    have key : (rr col a = rr col g ∨ rr col a = rr col i) ∧ (rr col l = rr col g ∨ rr col l = rr col i) := by
      obtain ⟨b, b1, b2⟩ := mate i
      obtain ⟨c, c1, c2⟩ := mate a
      obtain ⟨d, d1, d2⟩ := mate l
      have hb : b = l ∨ b = a := by
        by_contra h
        push Not at h
        exact hig (b2.symm.trans (same b h.1 h.2 b1))
      rcases hb with rfl | rfl
      · refine ⟨?_, .inr b2⟩
        by_cases h : c = b
        · right; rw [← c2, h, b2]
        · rw [← c2]; exact fo c h c1
      · refine ⟨.inr b2, ?_⟩
        by_cases h : d = b
        · right; rw [← d2, h, b2]
        · rw [← d2]; exact fo d d1 h
    intro j
    by_cases h1 : j = l
    · rw [h1]; exact key.2
    by_cases h2 : j = a
    · rw [h2]; exact key.1
    · exact fo j h1 h2
  have onto : ∀ k, 1 ≤ k → k ≤ (palette col).card → k = rr col g ∨ k = rr col i := fun k k1 k2 => by
    obtain ⟨c, hc, hk⟩ := SevenManyLooks.rk_onto (palette col) k1 k2
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    have hk : rr col j = k := hk
    rw [← hk]; exact two j
  have c1 : 1 ≤ rr col g := rk_pos (mem_palette col g)
  have c2 : rr col i ≤ (palette col).card := rk_le _ _
  have c3 : 1 ≤ rr col a := rk_pos (mem_palette col a)
  have o1 := onto 1 le_rfl (by omega)
  have o2 := onto 2 (by omega) (by omega)
  have o3 := onto _ (by omega : 1 ≤ (palette col).card) le_rfl
  have hκ : ((palette col).card : ℝ) = 2 := by exact_mod_cast (by omega : (palette col).card = 2)
  have hg1 : ((rr col g : ℕ) : ℝ) = 1 := by exact_mod_cast (by omega : rr col g = 1)
  have h := hG a I.al fun h => hia h.symm
  simp only [Gd, row_eq] at h
  rw [hκ] at hlo
  rcases h with h | h <;> linarith

/-- **Beside the middle column the view is not good.** -/
theorem no_snd (h0 : (x l).1 ≠ 0) : ¬ Snd col x l := fun h => by
  obtain ⟨-, Ξ, -, -, -, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
  have hv := I.xa.2
  have hr := row_eq col v a
  have ra := rr_one col a
  by_cases hd : ∃ d, d ≠ l ∧ ¬ Gd col x Ξ d
  · obtain ⟨d, d1, d2⟩ := hd
    obtain ⟨h1, h2, h3⟩ := ((or_assoc.2 (hf d d1)).resolve_left d2)
    obtain ⟨rfl, rfl⟩ := I.level C d1 (fun j j1 j2 => by
      refine (or_assoc.2 (hf j j1)).resolve_right fun h' => j2 ?_
      exact (C.dec j1 d1 (rk_pos (mem_palette col j)) (rk_le _ _) (rk_pos (mem_palette col d)) (rk_le _ _) h'.2.2 h3).1) h2.le
    linarith
  · push Not at hd
    have ha := hd a I.al
    have hle : (x a).2 ≤ Ξ := by
      rcases ha with h | h
      · exact h.le
      · rw [h, row_eq]; linarith
    obtain ⟨-, rfl⟩ := I.level C I.al (fun j j1 _ => hd j j1) hle
    rcases ha with h | h <;> linarith

/-- **When `a` has passed its row by more than `1/4`, no view of the leader is good.** -/
theorem no_snd' (hx : (x a).2 < rowOf col v a - 1 / 4) : ¬ Snd col x l := fun h => by
  by_cases h0 : (x l).1 = 0
  swap
  · exact I.no_snd C h0 h
  rcases snd_col C h0 h with ⟨M, hM⟩ | ⟨Ξ, hΞ⟩
  · obtain ⟨g, g1, -, -, g4⟩ := I.ex_dn C a
    have h1 := (hM g g1).2
    have h3 := (hM a I.al).1
    rw [row_eq] at hx
    linarith
  · have ra := rr_one col a
    have hr := row_eq col v a
    have ha := hΞ a I.al
    have hle : (x a).2 ≤ Ξ := by
      rcases ha with h | h
      · exact h.le
      · rw [h, row_eq]; linarith
    obtain ⟨-, rfl⟩ := I.level C I.al (fun j j1 _ => hΞ j j1) hle
    rcases ha with h | h <;> linarith

/-- **A move keeps `Sv`.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Sv col x' y l v a := by
  have hs : ∀ {j}, j ≠ l → (x' j).1 = (x j).1 := fun hj => C.same C' hj
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  refine ⟨I.al, I.lw, I.tr, ⟨h.ge I.xa.1 I.ya.1, mv_lt h I.xa.2 (by linarith [I.ya.2])⟩, I.ya, fun j h1 h3 => ?_,
    ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, fun hx => ?_, ?_⟩
  · rcases I.ot j h1 h3 with h' | ⟨b1, b2, b3, b4⟩
    · left; unfold Dn; rw [h.fix h'.1]; exact h'
    · right
      exact ⟨by rw [hs h1, hs I.al]; exact b1, b2, ⟨h.ge b3.1 b4.1, h.le b3.2 b4.2⟩, b4⟩
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      rcases I.ld with ⟨-, h1⟩ | ⟨h0, -⟩
      swap
      · left; rw [h0, abs_zero]; norm_num
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      rw [e1, (mix_abs h1.side b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    rcases I.hh hx' with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩
    · exact .inl ⟨h.ge p1 p2, p2⟩
    · right
      have h1 := (I.ld.resolve_right fun h' => by rw [h'.1, abs_zero] at p4; linarith).2
      have e3 : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact (mix_abs h1.side b0 b1).1
      have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
      exact ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, p3, by rw [e3]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p4)]⟩
  · rcases I.ld with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      have hm := h1.move b0 b1
      rw [← hβ] at hm
      refine ⟨fun h' => ?_, hm.mono fun j hj => hj.elim⟩
      have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
    · rw [h0] at e1
      by_cases h0' : (x' l).1 = 0
      · refine .inr ⟨h0', h1.imp_right fun h1 => ?_⟩
        rw [e2]; nlinarith
      · left
        have y0 : (y l).1 ≠ 0 := fun h' => h0' (by rw [e1, h']; ring)
        have h1 := h1.resolve_left y0
        have hb : 0 < β := lt_of_le_of_ne b0 fun h' => h0' (by rw [e1, ← h']; ring)
        have e1 : (x' l).1 = β * (y l).1 := by rw [e1]; ring
        have hle : |(x' l).1| ≤ |(y l).1| := by rw [e1, abs_mul, abs_of_pos hb]; nlinarith [abs_nonneg (y l).1]
        refine ⟨h0', ?_, fun _ => ⟨hle, by rw [e2]; nlinarith, fun _ _ h => h.elim⟩, fun h' => h'.trans hle⟩
        rw [e1]; have := mul_pos hb (sq_pos_of_ne_zero y0); nlinarith

omit C in
/-- A follower with a new target. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j)
    (h1 : i = a → v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 < rowOf col v a - 1 / 4)
    (h3 : i ≠ a → Dn col x y' v i ∨ Mate col x y' v a i) : Sv col x y' l v a := by
  have hl := hy l hi.symm
  refine ⟨I.al, I.lw, I.tr, I.xa, ?_, fun j j1 j2 => ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.hh, by rw [hl]; exact I.ld⟩
  · by_cases h : a = i
    · rw [← h] at h1; exact h1 rfl
    · rw [hy a h]; exact I.ya
  · by_cases h : j = i
    · rw [h]; exact h3 (by rw [← h]; exact j2)
    · unfold Dn Mate; rw [hy j h]; exact I.ot j j1 j2

/-- **A follower looks**: beside the middle column only `a` can get a new target, and only when the leader is on a signal point. -/
theorem foll_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hL : Look col x i (y' i)) :
    Sv col x y' l v a ∧ ((x l).1 ≠ 0 → y' i = x i ∨ i = a ∧ rad v (x l) = 1 / 9) := by
  have still : y' i = x i → Sv col x y' l v a := fun h => by
    have : y' = y := funext fun j => by
      by_cases hj : j = i
      · rw [hj, h, hyi]
      · exact hy j hj
    rw [this]; exact I
  by_cases h0 : (x l).1 = 0
  · refine ⟨?_, fun h => absurd h0 h⟩
    rcases SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨M, k, h⟩
    · exact still h
    obtain rfl := I.pin C hi h.pat
    obtain ⟨o1, o2⟩ := h.own
    obtain ⟨z1, z2⟩ := h.new
    have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast h.k2
    by_cases hia : i = a
    · refine I.put hi hy (fun _ => ⟨by linarith, ?_⟩) (absurd hia)
      have hya := I.ya.2
      rw [← hia, hyi, hia, row_eq] at hya
      rw [← hia] at hya
      have : rr col i < k := by
        by_contra h'
        have : (k : ℝ) ≤ rr col i := by exact_mod_cast not_lt.1 h'
        linarith
      have : ((rr col i : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast this
      rw [← hia, row_eq]; linarith
    · obtain ⟨⟨r1, r2⟩, -⟩ := I.rg hi hia
      have hki : k = rr col i := nat_near (by linarith) (by linarith)
      have hr := row_eq col v i
      rw [hki] at z1 z2 o1 o2
      by_cases hz : (y' i).2 < (x i).2
      · refine I.put hi hy (fun h => absurd h hia) fun _ => .inr ?_
        obtain ⟨d1, -, d3, -⟩ := h.down hz
        obtain ⟨M, hP, hM⟩ := down_colour C.ho C.hn C.hc C.hl h0 hi hW hL hz
        obtain rfl := I.pin C hi hP
        have hv := I.xa.2
        rw [row_eq] at hv
        have hne : (x a).2 ≠ v - 1 / 2 - rr col a := fun h => by linarith
        refine ⟨(d3 a I.al (fun h => hia h.symm) hne).symm, ?_, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        by_contra hc
        exact hne (hM a I.al (fun h => hia h.symm) fun h => hc (hki.symm.trans (d1.trans h.symm)))
      · rcases I.ot i hi hia with h' | ⟨b1, b2, b3, -⟩
        · refine still (Prod.ext h.side (le_antisymm ?_ (not_lt.1 hz)))
          rw [h'.2]; linarith
        · exact I.put hi hy (fun h => absurd h hia) fun _ => .inr ⟨b1, b2, b3, by linarith, by linarith⟩
  · rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL with h | ⟨Ξ, k, k1, k2, k3, hG, r1, r2, z1, z2, z3⟩
    · exact ⟨still h, fun _ => .inl h⟩
    obtain ⟨rfl, rfl⟩ := I.level C hi hG r2
    refine ⟨I.put hi hy (fun _ => ⟨?_, ?_⟩) (absurd rfl), fun _ => .inr ⟨rfl, (C.facts hi k1 k2 k3).1⟩⟩
    · have hk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
      unfold row at z2; linarith
    · rw [← hyi] at z3; exact z3.trans_lt I.ya.2

/-- **The leader looks**: beside the middle column it goes outwards. -/
theorem lead_look (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) :
    Sv col x y' l v a ∧ ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have hka := I.lt'
  have hr := row_eq col v a
  have ra := rr_one col a
  obtain ⟨f, f1, f2⟩ := I.low
  have build : (v - 3 * (palette col).card - 11 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v) →
      (|(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → (rowOf col v a ≤ (x l).2 ∧ rowOf col v a ≤ (y' l).2) ∨
        ((y' l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4 ∧ 2 / 5 ≤ |(y' l).1| ∧ |(y' l).1| ≤ |(x l).1|)) →
      (((x l).1 ≠ 0 ∧ Out (x l) (y' l) (fun _ : Fin n => False) x) ∨ ((x l).1 = 0 ∧ ((y' l).1 = 0 ∨ (y' l).2 ≤ (x l).2))) →
      Sv col x y' l v a := fun h1 h2 h3 =>
    ⟨I.al, I.lw, I.tr, I.xa, by rw [hy a I.al]; exact I.ya, fun j j1 j2 => by unfold Dn Mate; rw [hy j j1]; exact I.ot j j1 j2,
      I.xl, h1, h2, h3⟩
  by_cases h0 : (x l).1 = 0
  · refine ⟨?_, fun h => absurd h0 h⟩
    have h25 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    have hx := (I.high h25).1
    have hxv := I.xl.2
    have hL : Look col x l (y' l) := by
      obtain ⟨Q, σ, β, s, -, h1, h3, h4, h5, h6, -⟩ := hT
      exact ⟨Q, σ, β, s, h1, h3, h4, h5, h6⟩
    have fin : rowOf col v a ≤ (y' l).2 → (y' l).2 ≤ v → ((y' l).1 = 0 ∨ (y' l).2 ≤ (x l).2) → Sv col x y' l v a := fun h1 h2 h3 =>
      build ⟨by linarith, h2⟩ (fun _ => .inl ⟨hx, h1⟩) (.inr ⟨h0, h3⟩)
    rcases mid_look C h0 hL with h | ⟨-, h1, h3⟩ | ⟨h1, M, hP, β, T, β0, β1, h3, h4⟩ | ⟨⟨Ξ, h1, -⟩, -⟩
    · exact fin (by rw [h]; exact hx) (by rw [h]; exact hxv) (.inr h.le)
    · linarith [h3 f f1]
    · obtain rfl := I.pin C I.al (hP.mono fun j hj => hj.1)
      have T1 : rowOf col v a ≤ T ∧ T ≤ v := by
        rcases h4 with h | h | ⟨j, j1, j2, h⟩
        · rw [h]; constructor <;> linarith
        · rw [h]; exact ⟨hx, hxv⟩
        · have hj : rr col j = rr col a := by
            by_cases hja : j = a
            · rw [hja]
            rcases I.ot j j1 hja with h' | h'
            · have := h'.2
              rw [row_eq] at this; linarith
            · exact h'.2.1
          rw [h, hj]; constructor <;> linarith
      exact fin (by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.1), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 hx)])
        (by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.2), mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 hxv)]) (.inl h1)
    · exfalso
      have ha := h1 a I.al
      have hle : (x a).2 ≤ Ξ := by
        rcases ha with h | h
        · exact h.le
        · rw [h, row_eq]; linarith
      obtain ⟨-, rfl⟩ := I.level C I.al (fun j j1 _ => h1 j j1) hle
      have := I.xa.2
      rcases ha with h | h <;> linarith
  · rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨hS, -⟩
    · exact absurd h1 (I.flat V)
    swap
    · exact absurd hS (I.no_snd C h0)
    have hO := K.out h0
    have hO' : Out (x l) (y' l) (fun _ : Fin n => False) x := hO.mono fun j hj => hj.elim
    refine ⟨build ⟨?_, K.le.trans I.xl.2⟩ (fun hp => ?_) (.inl ⟨h0, hO'⟩), fun _ => hO'⟩
    · have := K.ge (v - (palette col).card - 3 / 4) (fun j hj => ?_) (by linarith [I.xl.1])
      · linarith
      by_cases hja : j = a
      · rw [hja]; exact I.xa.1
      · have : (rr col j : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
        linarith [(I.rg hj hja).1.1]
    · by_cases hx : |(x l).1| ≤ 2 / 5
      swap
      · rw [not_le] at hx
        have hz := hp.resolve_left (not_le.2 hx)
        obtain ⟨h1, h3⟩ := returns C hx (I.no_snd C h0) hW I.flat hT hz
        have hfa := hO.far hx.le
        exact .inr ⟨h1, by linarith [h3 f f1], hfa, hz.trans hx.le⟩
      rcases I.hh (.inl hx) with ⟨p, -⟩ | ⟨-, p2, p3, p4⟩
      swap
      · -- a complete break
        exfalso
        rw [hyl] at p3
        refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun g hg => ?_⟩)
        · obtain ⟨rfl, rfl⟩ := C.ld hb
          exact ⟨by rw [offs_mid]; exact le_antisymm hx p3, rfl⟩
        · have hg' := (foll_iff C.ho C.hn C.hc C.hl).1 hg
          by_cases hga : g = a
          · rw [hga]; linarith [I.xa.1]
          · have : (rr col g : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
            linarith [(I.rg hg' hga).1.1]
      left
      refine ⟨p, ?_⟩
      rcases hx.lt_or_eq with hlt | heq
      · by_contra hlt'
        have := K.dn hlt (by linarith [not_le.1 hlt']) f f1
        linarith
      · rcases K.bk (.inl hx) with h | ⟨h, -⟩ | ⟨-, h, -⟩
        · exact absurd (hO.far heq.ge) (not_le.2 h)
        · rw [h]; exact p
        · rw [h]; exact p

/-- **When `a` has passed its row by more than `1/4`, the leader leaves its column.** -/
theorem leave (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (hx : (x a).2 < rowOf col v a - 1 / 4) (hlt : |(x l).1| < 2 / 5)
    (hT : Turn col x l ρ z) : z.1 ≠ (x l).1 := by
  obtain ⟨f, f1, f2⟩ := I.low
  exact leaves C hρ hlt (I.no_snd' C hx) hW I.flat f1 (by linarith [(I.high hlt).1]) hT

end Sv

/-- **What one event keeps**, `B` a height: `a` stays below `B`; the leader does not come back to the middle column; beside it only `a` can start again, and
only at the distance `1/3` of the leader from `(0, v)`; this distance does not fall below `1/3` again. -/
structure Stp (x y x' y' : Fin n → ℝ × ℝ) (l a : Fin n) (v B : ℝ) : Prop where
  la : (x a).2 < B → (x' a).2 < B
  off : (x l).1 ≠ 0 → (x' l).1 ≠ 0
  aim : (y l).1 ≠ 0 → (y' l).1 ≠ 0
  rest : (x l).1 ≠ 0 → ∀ i, i ≠ l → y i = x i → y' i = x' i ∨ i = a ∧ rad v (x l) = 1 / 9
  r1 : (x l).1 ≠ 0 → 1 / 9 ≤ rad v (x l) → 1 / 9 ≤ rad v (x' l)
  r2 : (x l).1 ≠ 0 → 1 / 9 < rad v (x l) → 1 / 9 < rad v (x' l)
  r3 : (x l).1 ≠ 0 → 1 / 9 < rad v (y l) → 1 / 9 < rad v (y' l)

namespace Sv

variable (I : Sv col x y l v a) (C : Fix col x y e l)
include I

theorem stp_move (h : Mv x y x') : Stp x y x' y l a v (rowOf col v a - 1 / 4) := by
  have key : (x l).1 ≠ 0 → (x' l).1 ≠ 0 ∧ (rad v (x l) ≤ rad v (x' l) ∨ 4 / 25 ≤ rad v (x' l)) := fun h0 => by
    obtain ⟨β, b0, b1, hβ⟩ := h l
    have h1 := (I.ld.resolve_right fun h' => h0 h'.1).2
    have hs := out_step (x := x) h1 b0 b1
    rw [← hβ] at hs
    exact ⟨fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, rad_ge hs I.xl.2⟩
  exact ⟨fun h1 => mv_lt h h1 I.ya.2, fun h0 => (key h0).1, id, fun _ i _ hi => .inl (by rw [h.fix hi, hi]),
    fun h0 h1 => (key h0).2.elim h1.trans fun h => by linarith, fun h0 h1 => (key h0).2.elim h1.trans_le fun h => by linarith, fun _ h => h⟩

include C

theorem stp_foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hL : Look col x i (y' i)) : Stp x y x y' l a v (rowOf col v a - 1 / 4) := by
  have hl := hy l hi.symm
  refine ⟨id, id, by rw [hl]; exact id, fun h0 j _ h => ?_, fun _ h => h, fun _ h => h, by rw [hl]; exact fun _ h => h⟩
  by_cases hj : j = i
  · subst hj; exact (I.foll_look C hW hi hyi hy hL).2 h0
  · exact .inl (by rw [hy j hj]; exact h)

theorem stp_lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j)
    (hT : Turn col x l ρ (y' l)) : Stp x y x y' l a v (rowOf col v a - 1 / 4) := by
  have hO := (I.lead_look C hW hyl hy hT).2
  refine ⟨id, id, fun h0 h' => ?_, fun _ j hj h => .inl (by rw [hy j hj]; exact h), fun _ h => h, fun _ h => h, fun h0 h => ?_⟩
  · rw [hyl] at h0
    have := (hO h0).side
    rw [h', mul_zero] at this; exact lt_irrefl _ this
  · rw [hyl] at h
    exact (rad_ge (hO h0) I.xl.2).elim h.trans_le fun h => by linarith

/-- After a *Look* at the distance at least `1/3` from `(0, v)` the leader goes further away. -/
theorem away (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hρ : 0 < ρ) (hx : (x a).2 < rowOf col v a - 1 / 4) (h0 : (x l).1 ≠ 0)
    (hr : 1 / 9 ≤ rad v (x l)) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) : 1 / 9 < rad v (y' l) := by
  have hO := (I.lead_look C hW hyl hy hT).2 h0
  rcases hr.eq_or_lt with h | h
  swap
  · exact (rad_ge hO I.xl.2).elim h.trans_le fun h => by linarith
  have hlt : |(x l).1| < 2 / 5 := by
    unfold rad at h
    refine abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ((x l).2 - v)]) (by norm_num)
  have hne := I.leave C hW hρ hx hlt hT
  obtain ⟨h1, h3, -⟩ := hO.near hlt
  have hs := hO.side
  have h5 : (x l).1 ^ 2 < (y' l).1 ^ 2 := by
    refine lt_of_le_of_ne (sq_le_sq.2 h1) fun h' => ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h' | h'
    · exact hne h'.symm
    · rw [h'] at hs; nlinarith [sq_nonneg (y' l).1]
  rw [h]; unfold rad
  have := I.xl.2
  nlinarith

end Sv

end states

/-! ## Runs -/

section runs

open SevenReturns (Stay)
open SevenQuiet (looks_in)
open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held rests_of_units near_of_close)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe one_pending_colour held_level)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v θ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a : Fin w.1.n} {s T t u t₁ : ℕ}

/-- The state at time `t` is `Sv`. -/
abbrev SvAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (t : ℕ) : Prop :=
  Sv w.1.col (plc r α c t) (tgt r α c t) l v a

/-- One event keeps `Sv`. -/
theorem sv_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : SvAt r α c v l a t) : SvAt r α c v l a (t + 1) ∧
      Stp (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l a v (rowOf w.1.col v a - 1 / 4) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  unfold SvAt
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · rw [h1] at C' ⊢
    exact ⟨I.move C h3 C', I.stp_move h3⟩
  · rw [h3]
    by_cases hi : i = l
    · subst hi; exact ⟨(I.lead_look C hW h1 h4 hT).1, I.stp_lead C hW h1 h4 hT⟩
    · obtain ⟨Q, σ, β, s', -, hQ, hs, b0, b1, hz, -⟩ := hT
      have hL : Look w.1.col (plc r α c t) i (tgt r α c (t + 1) i) := ⟨Q, σ, β, s', hQ, hs, b0, b1, hz⟩
      exact ⟨(I.foll_look C hW hi h1 h4 hL).1, I.stp_foll C hW hi h1 h4 hL⟩

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T)
  (H : ∀ t, s ≤ t → t ≤ T → SvAt r α c v l a t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
include G H

theorem sv_run (I : SvAt r α c v l a s) (h1 : s ≤ t) (h3 : t ≤ T) : SvAt r α c v l a t := by
  induction t, h1 using Nat.le_induction with
  | base => exact I
  | succ t h1 ih => have I := ih (by omega); exact (sv_step G h1 (H t h1 (by omega) I).2 I).1

/-- **After `Served` with `a` below its right row such a run has fewer than eight epochs.** -/
theorem sv_short (I : SvAt r α c v l a s) (hE : r.EpochsBetween 8 s T) : False := by
  obtain ⟨u1, e1, hE⟩ := epochs_add 1 (b := 7) hE
  obtain ⟨u2, e2, hE⟩ := epochs_add 1 (b := 6) hE
  obtain ⟨u3, e3, hE⟩ := epochs_add 1 (b := 5) hE
  obtain ⟨u4, e4, hE⟩ := epochs_add 1 (b := 4) hE
  obtain ⟨u5, e5, hE⟩ := epochs_add 1 (b := 3) hE
  obtain ⟨u6, e6, hE⟩ := epochs_add 1 (b := 2) hE
  obtain ⟨u7, e7, e8⟩ := epochs_add 1 (b := 1) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have l5 := epochs_le e5
  have l6 := epochs_le e6
  have l7 := epochs_le e7
  have l8 := epochs_le e8
  have look : ∀ {t i}, s ≤ t → r.Looks t i → tgt r α c t i = plc r α c t i ∧
      Turn w.1.col (plc r α c t) i (δ / α) (tgt r α c (t + 1) i) := fun ht h => look_turn G.pos G.adm G.n5 G.two (G.stay _ ht) h
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have at_ : ∀ {t}, s ≤ t → t ≤ T → SvAt r α c v l a t := fun h1 h3 => sv_run G H I h1 h3
  have stp : ∀ {t}, s ≤ t → t ≤ T → Stp (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) l a v (rowOf w.1.col v a - 1 / 4) :=
    fun h1 h3 => (sv_step G h1 (H _ h1 h3 (at_ h1 h3)).2 (at_ h1 h3)).2
  -- a property that every event keeps
  have keep : ∀ (P : ℕ → Prop) {t u}, s ≤ t → t ≤ u → u ≤ T → P t → (∀ q, t ≤ q → q < u → P q → P (q + 1)) → P u := fun P t u _ htu _ h0 hs => by
    induction u, htu using Nat.le_induction with
    | base => exact h0
    | succ u hu ih => exact hs u hu (Nat.lt_succ_self u) (ih (by omega) fun q q1 q2 => hs q q1 (by omega))
  have others : ∀ {t}, s ≤ t → ∀ {q}, r.Looks t q → ∀ j, j ≠ q → tgt r α c (t + 1) j = tgt r α c t j := fun {t} ht {q} hq j hj => by
    have hFr := (G.stay t ht).framed
    have hx := hFr.inj G.n5
    obtain ⟨z, σ, d, β, O, -, -, hg, -⟩ := (run_event G.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 q hq
    unfold tgt shape
    rw [hg, Function.update_of_ne hj]
  -- first epoch: `a` has landed
  obtain ⟨t1, a1, b1, c1⟩ := looks_in e1 a
  have land : ∀ {t}, t1 ≤ t → t ≤ T → (plc r α c t a).2 < rowOf w.1.col v a - 1 / 4 := fun {t} h1 h3 =>
    keep (fun t => (plc r α c t a).2 < rowOf w.1.col v a - 1 / 4) a1 h1 h3 (by rw [← (look a1 c1).1]; exact (at_ a1 (by omega)).ya.2)
      fun q q1 q2 h => (stp (by omega) (by omega)).la h
  -- second epoch: the leader gets a target beside the middle column
  obtain ⟨t2, a2, b2, c2⟩ := looks_in e2 l
  have s2 : s ≤ t2 := by omega
  have aim2 : (tgt r α c (t2 + 1) l).1 ≠ 0 := by
    by_cases h0 : (plc r α c t2 l).1 = 0
    · have := (at_ s2 (by omega)).leave (G.fix s2) (H t2 s2 (by omega) (at_ s2 (by omega))).2 hρ (land (by omega) (by omega))
        (by rw [h0, abs_zero]; norm_num) (look s2 c2).2
      rwa [h0] at this
    · exact (stp s2 (by omega)).aim (by rw [(look s2 c2).1]; exact h0)
  -- third epoch: it is there
  obtain ⟨t3, a3, b3, c3⟩ := looks_in e3 l
  have off : ∀ {t}, t3 ≤ t → t ≤ T → (plc r α c t l).1 ≠ 0 := fun {t} h1 h3 =>
    keep (fun t => (plc r α c t l).1 ≠ 0) (by omega) h1 h3
      (by rw [← (look (by omega) c3).1]
          exact keep (fun t => (tgt r α c t l).1 ≠ 0) (t := t2 + 1) (by omega) (by omega) (by omega) aim2 fun q q1 q2 h => (stp (by omega) (by omega)).aim h)
      fun q q1 q2 h => (stp (by omega) (by omega)).off h
  -- fourth epoch: the others rest for ever, and `a` rests until it is called
  have rest : ∀ i, i ≠ l → i ≠ a → ∀ {t}, u4 ≤ t → t ≤ T → tgt r α c t i = plc r α c t i := fun i hi hia {t} h1 h3 => by
    obtain ⟨q, q1, q2, q3⟩ := looks_in e4 i
    exact keep (fun t => tgt r α c t i = plc r α c t i) (t := q) (by omega) (by omega) h3 (look (by omega) q3).1 fun p p1 p2 h =>
      ((stp (by omega) (by omega)).rest (off (by omega) (by omega)) i hi h).resolve_right fun h => hia h.1
  obtain ⟨t4, a4, b4, c4⟩ := looks_in e4 a
  have call : ∀ {t}, t4 ≤ t → t ≤ T → tgt r α c t a = plc r α c t a ∨ 1 / 9 ≤ rad v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => tgt r α c t a = plc r α c t a ∨ 1 / 9 ≤ rad v (plc r α c t l)) (by omega) h1 h3 (.inl (look (by omega) c4).1) fun q q1 q2 h => by
      have S := stp (t := q) (by omega) (by omega)
      have h0 := off (t := q) (by omega) (by omega)
      rcases h with h | h
      · rcases S.rest h0 a I.al h with h | ⟨-, h⟩
        · exact .inl h
        · exact .inr (S.r1 h0 h.ge)
      · exact .inr (S.r1 h0 h)
  have all : ∀ {t}, u4 ≤ t → t ≤ T → r.Looks t l → tgt r α c t a ≠ plc r α c t a := fun {t} h1 h3 hq h => by
    refine (H t (by omega) h3 (at_ (by omega) h3)).1 (funext fun i => ?_)
    by_cases hi : i = l
    · rw [hi]; exact (look (by omega) hq).1
    by_cases hia : i = a
    · rw [hia]; exact h
    · exact rest i hi hia h1 h3
  -- fifth epoch: the leader goes away from the circle
  obtain ⟨t5, a5, b5, c5⟩ := looks_in e5 l
  have s5 : s ≤ t5 := by omega
  have far5 : 1 / 9 < rad v (tgt r α c (t5 + 1) l) := by
    obtain ⟨h1, h3⟩ := look s5 c5
    have := (at_ s5 (by omega)).away (y' := tgt r α c (t5 + 1)) (G.fix s5) (H t5 s5 (by omega) (at_ s5 (by omega))).2 hρ (land (by omega) (by omega))
      (off (by omega) (by omega)) ((call (by omega) (by omega)).resolve_left (all a5 (by omega) c5)) h1 (others s5 c5) h3
    exact this
  -- sixth epoch: it is outside
  obtain ⟨t6, a6, b6, c6⟩ := looks_in e6 l
  have far : ∀ {t}, t6 ≤ t → t ≤ T → 1 / 9 < rad v (plc r α c t l) := fun {t} h1 h3 =>
    keep (fun t => 1 / 9 < rad v (plc r α c t l)) (by omega) h1 h3
      (by rw [← (look (by omega) c6).1]
          exact keep (fun t => 1 / 9 < rad v (tgt r α c t l)) (t := t5 + 1) (by omega) (by omega) (by omega) far5 fun q q1 q2 h =>
            (stp (by omega) (by omega)).r3 (off (by omega) (by omega)) h)
      fun q q1 q2 h => (stp (by omega) (by omega)).r2 (off (by omega) (by omega)) h
  -- seventh epoch: `a` rests for ever; eighth: all robots rest
  obtain ⟨t7, a7, b7, c7⟩ := looks_in e7 a
  obtain ⟨t8, a8, b8, c8⟩ := looks_in e8 l
  exact all (by omega) (by omega) c8 (keep (fun t => tgt r α c t a = plc r α c t a) (by omega) (by omega) (by omega) (look (by omega) c7).1 fun q q1 q2 h =>
    ((stp (by omega) (by omega)).rest (off (by omega) (by omega)) a I.al h).resolve_right fun h =>
      absurd h.2 (far (by omega) (by omega)).ne')

end after

/-- **From `Served` with `a` below its right row to `Sv`**, if two of the others have different ranks. -/
theorem sv_of {n m : ℕ} {col : Fin n → Fin m} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l a : Fin n} {v : ℝ} (C : Fix col x y e l)
    (I : Pe col x y l v a (1 / 4)) (hS : Served col x y l v a) (hx : (x a).2 ≠ rowOf col v a)
    (h2 : ∃ p q, (p ≠ l ∧ p ≠ a) ∧ (q ≠ l ∧ q ≠ a) ∧ rr col p ≠ rr col q) : Sv col x y l v a := by
  obtain ⟨h0, hD, hle⟩ := hS
  have k1 := rr_one col a
  have hr := row_eq col v a
  obtain ⟨b1, b2, b3⟩ := I.ba.fo a I.al
  have hw := I.wr
  have ne : ∀ g, rr col g = (palette col).card → g ≠ a := fun g hg h => by
    rw [h] at hg
    have : ((rr col a : ℕ) : ℝ) = (palette col).card := by rw [hg]
    linarith
  obtain ⟨j, j1, j2, -⟩ := SevenSpanOdd.fourth C.hn l a a
  obtain ⟨d1, d3⟩ := I.dp ⟨j, ⟨j1, j2⟩, .inl (hD j j1 j2)⟩ (by rw [h0, abs_zero]; norm_num)
  refine ⟨I.al, ?_, h2, ⟨by linarith, lt_of_le_of_ne hle hx⟩, ⟨by linarith, hw⟩, fun j j1 j2 => .inl (hD j j1 j2),
    ⟨by linarith [I.ba.xl.1], I.ba.xl.2⟩, ⟨by linarith [I.ba.yl.1], I.ba.yl.2⟩, fun _ => .inl ⟨by linarith, by linarith⟩, .inr ⟨h0, ?_⟩⟩
  · obtain ⟨g, hg⟩ := top_rank col a
    by_cases h : g = l
    · obtain ⟨g', h1, h3⟩ := C.tw l
      have : rr col g' = (palette col).card := by rw [← hg, h]; unfold rr; rw [h3]
      exact ⟨g', ⟨h1, ne g' this⟩, this⟩
    · exact ⟨g, ⟨h, ne g hg⟩, hg⟩
  · rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 h
    · right
      obtain ⟨-, -, -, c4, -⟩ := sig_facts C.ho (C.onc hq) (C.inn hq).foll (rk_pos (mem_palette col q)) (rk_le _ _) v
      have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [h1]; unfold onWay; simp only; ring
      have ht : t = 0 := by
        rw [h0] at e1; exact (mul_eq_zero.1 e1.symm).resolve_right c4
      have e2 : (x l).2 = v := by rw [h1, ht]; unfold onWay; simp
      rw [e2]; exact I.ba.yl.2
    · exact h.imp_right le_of_eq

/-- **One wrong call is pending, any colours, odd `n ≥ 5`.**  At time `s` the places are those of a service under `v`, all robots but the follower `a`
rest, and the target of `a` is more than `1/4` below its right row, not below the lowest row.  Then within fourteen epochs the start is over or all
robots rest, near the old row; or at some time the leader is on the middle column, all others rest on their rows, and `a` is on its way down
**exactly on its right row**. -/
theorem pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧
      (tgt r α c s a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 14 s T) :
    Soon r α c (ρ * α) s T ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t ∧ (plc r α c t a).2 = rowOf w.1.col v a ∧
      (tgt r α c t a).2 < rowOf w.1.col v a - 1 / 4 := by
  by_contra hno
  push Not at hno
  obtain ⟨hno, hex⟩ := hno
  have hρ' : v ≤ ρ ∧ ρ ≤ v + 1 / 2 := ⟨hρ.1, by linarith [hρ.2]⟩
  obtain ⟨u, e1, e2⟩ := epochs_add 6 (b := 8) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  by_cases hc : ∃ p q, (p ≠ l ∧ p ≠ a) ∧ (q ≠ l ∧ q ≠ a) ∧ rr w.1.col p ≠ rr w.1.col q
  swap
  · push Not at hc
    obtain ⟨t, t1, t2, h⟩ := one_pending_colour hδ hr ho hn h2 hFr hl hSr hρ' hal hrest
      (fun i j i1 i2 j1 j2 => SevenSpanMid.rr_col (hc i j ⟨i1, i2⟩ ⟨j1, j2⟩)) hw e1
    exact hno ⟨t, t1, by omega, h⟩
  obtain ⟨e, G, I⟩ := start_pe (θ := 1 / 4) hδ hr ho hn h2 hFr hl hSr hρ' hal hrest (by norm_num) hw hno
  -- within six epochs the leader is on the middle column and the others are served
  have hS : ∃ t, s ≤ t ∧ t ≤ u ∧ PeAt r α c v (1 / 4) l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s u :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I e1
  obtain ⟨t, t1, t2, J, hS⟩ := hS
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun q hq => G.stay q (by omega), (G.fix t1).hl, G.crew, fun q q1 q2 B => G.goes q (by omega) q2 B⟩
  have hα := (G.stay s le_rfl).1
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  refine sv_short G' (fun q q1 q2 S => ?_)
    (sv_of (G.fix t1) J hS (fun h => absurd J.wr (not_lt.2 (hex t t1 (by omega) hS h))) hc) (epochs_earlier t2 e2)
  have hN : NearRow r α (ρ * α) q := near_of_close (c := c) hα fun i => by
    change |(plc r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c q i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have key : ∀ {z : ℝ}, v - 3 * (palette w.1.col).card - 11 / 4 ≤ z → z ≤ v → |z - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 :=
      fun h1 h3 => abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
    by_cases hia : i = a
    · have := row_eq w.1.col v a
      have := rr_one w.1.col a
      rw [hia]
      exact ⟨key (by linarith [S.xa.1]) (by linarith [S.xa.2]), key (by linarith [S.ya.1]) (by linarith [S.ya.2])⟩
    · obtain ⟨⟨a1, a2⟩, a3, a4⟩ := S.rg hi hia
      have := rr_one w.1.col i
      have : (rr w.1.col i : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
      exact ⟨key (by linarith) (by linarith), key (by linarith) (by linarith)⟩
  exact ⟨fun h => hno ⟨q, by omega, q2, .inr (rests_of_units (c := c) ho hα h), hN⟩,
    fun h => hno ⟨q, by omega, q2, .inl (.inr (.inl (S.settled (G.fix (by omega)) h))), hN⟩⟩

/-- **From a state `Held` with exactly one pending follower, any colours**, odd `n ≥ 5`: `SevenOddPending.held_colour` without its hypothesis on the
colours, and with one exception.  The height `ρ'` that says what "near the row" means is at most `1/4` below the old row `ρ`. -/
theorem held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 14 t₁ T) :
    (∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T) ∨
      ∃ t, t₁ ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t ∧ (plc r α c t a).2 = rowOf w.1.col v a ∧ (tgt r α c t a).2 < rowOf w.1.col v a - 1 / 4 := by
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest (by linarith [hw.2]) (epochs_le hE) with h | ⟨hl, ⟨h1, h3⟩, hle⟩
  · exact .inl ⟨ρ, by linarith, le_rfl, h⟩
  · refine (pending (ρ := max v (ρ - 1 / 4)) hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst) hl hSr
      ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ hal hrest ⟨hw.1, hle, hw.2⟩ hE).imp_left
      fun ⟨u, u1, u2, h⟩ => ⟨_, le_max_right _ _, max_le h1 (by linarith), u, by omega, u2, h⟩

/-- **Five robots**: `held` for `n = 5`, any colours. -/
theorem held_five (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h5 : w.1.n = 5) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a - 1 / 4) (hE : r.EpochsBetween 14 t₁ T) :
    (∃ ρ', ρ - 1 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T) ∨
      ∃ t, t₁ ≤ t ∧ t ≤ T ∧ ServedAt r α c v l a t ∧ (plc r α c t a).2 = rowOf w.1.col v a ∧ (tgt r α c t a).2 < rowOf w.1.col v a - 1 / 4 :=
  held hδ hr (by rw [h5]; decide) h5.ge h2 hFr H hst hSr hal hrest hw hE

end runs


end SevenOddServed

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
