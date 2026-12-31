module

public import MobilityMatters.Survey.Separation.Async.SevenOddMany

/-!
# Seventh revision, odd teams, three colours or more: one pending follower and a leader of the last rank

One wrong call is pending: a follower `a` has a target below its right row, all other robots rest, and the leader is at a place of a service.  `SevenOddMany.pending` ends such a run if the
leader does not have the last rank `κ`.  Here the leader has it, and there are three colours or more.

**Results.**

* `pending_last`: any odd `n ≥ 5`, `κ ≥ 3`, the leader has the last rank, `a` has any rank (for the last rank the hypotheses cannot hold, since its right row is the lowest row, so this says something only for a rank before the last), its target is anywhere below its right row and not below the lowest row, so at most `1/4` below its
  right row (item 1) or further (item 2).  Within `time n (δ / α)` epochs the start is over or all robots rest, near the old row.  Here `time n ρ = 6 + 8 (2 n (⌊5 / (4 ρ)⌋ + 4) + 1)`.
* `bt_soon`: the same from the states `Bt` (with `a` alone) and `Wq`, in which the followers of the last rank and a second called follower can be pending too.
* `many_iff_some`: `SevenOddFresh.LooseMany` holds if and only if `LooseSome` holds.  `LooseSome` is `LooseMany` only for runs that stay in the states `LeftSome`, and these no longer have the
  second kind of `SevenOddMany.LeftMany` (item 3).

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision
(`RevisedSeven`), not the program of the paper.  The states, the counting argument and the numbers of epochs are ours and are not in the paper.

## Why

*Who fixes the level.*  The ranks `1` and `2` are before the last, and each has two followers or more (`two_of`).  So for any three robots there is one more follower before the last rank (`pick`).  Before
a second wrong call all these followers but `a` rest exactly on their rows, and those of the last rank stay within `1/4` of the lowest row (`Bt`).  They fix the pattern (`Bt.pin`) and the level of
every view of all followers but one (`Bt.lev`), at any height of the leader.

*The leader.*  With a target of `a` far below its row the leader can go straight down on the middle column, in several Looks.  These Looks need not be counted: `SevenOddShort.count` counts only new
targets of followers.  `Bt.hh` keeps what makes a complete break settled: a leader that goes out to `1/2` is higher than `v - κ`, and one that goes to `2/5` for a complete break is below all followers
(`least`, `Bt.settled`).

*New targets* (`Bt.turn`, `Bt.foll`).  While the leader is on the middle column only `a` and the followers of the last rank get new targets.  A robot that reads the last rank goes down, except when the
leader is on the lowest row; there it goes up.  All others go up.  The leader comes to the lowest row of this column at most once (`Bt.bp_move`, `Bt.low_move`, `Bt.lead_low`).  So there are at most
three monotone stretches, with the numbers `F1`, `F2`, `F1`.

*A wrong call* of a follower `q` (`Wq`; `q = a` is possible).  The leader is on the signal point of this call.  It has no good view any more (`Wq.snd`), and it leaves the circle of the signals for ever.
As long as it is on this point, only `q` can be called, and only down (`Wq.foll`).  That is one more stretch.

## Status

`Fix` is: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  "A *Look*" is one with no complete break and `0 < ρ`.  `Going`: `0 < δ`, admitted run, odd `n ≥ 5`, two colours or
more, a frame and a leader from `s` on, and no state `SevenOddHeld.Base` up to `T` is at rest or a complete break.  `Bt` and `Wq` contain `κ ≥ 3` and that the leader has the last rank.

| statement | status | hypotheses |
|---|---|---|
| `two_of`, `pick`, `mate` | PROVED | `Fix`, the leader has the last rank; `κ ≥ 3` for `pick`; a rank from `1` to `κ - 1` for `two_of` |
| `least` | PROVED | `Fix`, a *Look* of the leader (also for `ρ ≤ 0`), no good view, not all followers on one height |
| `Bt.lev`, `Bt.lv`, `Bt.pin`, `Bt.settled`, `Bt.snd_off`, `Bt.move`, `Bt.turn`, `Bt.lead` | PROVED | `Bt`, `Fix`; `q = a` for `lev`; `q = a` or a leader near the level for `lv`; `Lv` for `snd_off`, `turn`, `lead`; a complete break for `settled`; a move or a *Look* |
| `Bt.foll`, `Bt.bp_move`, `Bt.low_move`, `Bt.lead_low` | PROVED | `Bt` with `q = a`, `Fix` (not for `bp_move`), a *Look* or a move; the leader on the lowest row of the column for `bp_move`, `Low` for the last two |
| `Wq.snd`, `Wq.move`, `Wq.lead`, `Wq.foll` | PROVED | `Wq`, `Fix`, a move or a *Look* |
| `bt_of` | PROVED | `Fix`, `SevenOddPending.Pe` with `0 ≤ θ`, `Served`, `κ ≥ 3`, the leader has the last rank |
| `wq_short`, `bt_short` | PROVED | `Going`, `Wq` or `Bt` with `q = a` at `s`; no state `Bt` up to `T` is at rest or a complete break |
| `bt_soon` | PROVED | `Going`, `v ≤ ρ ≤ v + 1/4`, `Bt` with `q = a` or `Wq` at `s`, `8 (2 n cap + 1)` epochs from `s` |
| `pending_last` (items 1 and 2) | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, `κ ≥ 3`, **the leader has the last rank**, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a ≠ l` rest, lowest row `≤` target of `a` `≤` its place, target below its right row, `time n (δ / α)` epochs from `s` |
| `soon_or_left` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, `κ ≥ 3`, a frame at `s`, `l` leads, not `LeftSome` at `s`, `SevenOddEqual.time n (δ / α)` epochs from `s` |
| `many_iff_some`, `last_iff_some` (item 3) | PROVED | none |
| `separates_of_some` | PROVED (CONDITIONAL: `SevenOddFresh.LooseLeft`, `LooseSome`) | |
| `LooseSome` | STATED ONLY | |
| `SevenOddFresh.LooseMany`, `LooseLeft`, `SevenOddMany.LooseLast`, `SevenOddExact.LooseAny` | OPEN | |

**The states left** (`LeftSome`).  Neither `SevenOddMany.Handled` nor `HandledLast`, under any level, and one of these (`SevenOddFresh.Left`): all robots rest; the leader is at no place of a service; two
robots are pending; only the leader is; or one follower is pending, with its target above its place, on or above its right row, or below the lowest row.

Limits.  "All robots rest" is said of one moment.  `LeftSome` is not claimed to be reached after an entry in each of its kinds.  Two colours and even teams are not treated.  No search was made for this
file; the entry search is in `SevenOddMany`.

Import closure: 129 library modules.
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

namespace SevenOddBottom

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out Srv offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix rad lead_see out_step rad_ge rad_eq way_ray)
open SevenOddPending (Pe Served)
open SevenOddExact (Go Hm)
open SevenOddShort (goal ends dnc upc cap dnc_lt upc_lt dnc_le upc_le)
open SevenOddMany (Bp Low dg dg_lt dg_le rank_eq)

/-! ## The followers -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a q f g : Fin n} {z : ℝ × ℝ} {v ρ Ξ M : ℝ}

/-- Two followers of each rank before the last, if the leader has the last rank. -/
theorem two_of (C : Fix col x y e l) (rl : rr col l = (palette col).card) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < (palette col).card) :
    ∃ g g', g ≠ g' ∧ (g ≠ l ∧ rr col g = k) ∧ g' ≠ l ∧ rr col g' = k := by
  obtain ⟨c, hcm, hk⟩ := SevenManyLooks.rk_onto (palette col) h1 h2.le
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hcm
  obtain ⟨g', h3, h4⟩ := C.tw g
  have hg' : rr col g' = k := by unfold rr; rw [h4]; exact hk
  have ne : ∀ {f}, rr col f = k → f ≠ l := fun hf h => by rw [h, rl] at hf; omega
  exact ⟨g, g', h3.symm, ⟨ne hk, hk⟩, ne hg', hg'⟩

/-- **Three colours or more**: besides any three robots there is a follower that does not have the last rank. -/
theorem pick (C : Fix col x y e l) (k3 : 3 ≤ (palette col).card) (rl : rr col l = (palette col).card) (a q i : Fin n) :
    ∃ f, f ≠ l ∧ f ≠ a ∧ f ≠ q ∧ f ≠ i ∧ rr col f < (palette col).card := by
  obtain ⟨g, g', n1, ⟨a1, a2⟩, b1, b2⟩ := two_of C rl (k := 1) le_rfl (by omega)
  obtain ⟨h, h', n2, ⟨c1, c2⟩, d1, d2⟩ := two_of C rl (k := 2) (by omega) (by omega)
  have ne : ∀ {p p'}, rr col p = 1 → rr col p' = 2 → p ≠ p' := fun h1 h2 h => by rw [h, h2] at h1; omega
  have hs : ({a, q, i} : Finset (Fin n)).card < ({g, g', h, h'} : Finset (Fin n)).card := by
    rw [Finset.card_eq_four.2 ⟨g, g', h, h', n1, ne a2 c2, ne a2 d2, ne b2 c2, ne b2 d2, n2, rfl⟩]
    exact lt_of_le_of_lt Finset.card_le_three (by norm_num)
  obtain ⟨f, hf, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf hn
  obtain ⟨m1, m2, m3⟩ := hn
  rcases hf with hf | hf | hf | hf
  · exact ⟨f, hf ▸ a1, m1, m2, m3, by rw [hf, a2]; omega⟩
  · exact ⟨f, hf ▸ b1, m1, m2, m3, by rw [hf, b2]; omega⟩
  · exact ⟨f, hf ▸ c1, m1, m2, m3, by rw [hf, c2]; omega⟩
  · exact ⟨f, hf ▸ d1, m1, m2, m3, by rw [hf, d2]; omega⟩

/-- A follower with the colour of the leader. -/
theorem mate (C : Fix col x y e l) (rl : rr col l = (palette col).card) : ∃ g, g ≠ l ∧ rr col g = (palette col).card := by
  obtain ⟨g, h1, h3⟩ := C.tw l
  exact ⟨g, h1, by rw [← rl]; unfold rr; rw [h3]⟩

/-- **The state, the leader of the last rank**, three colours or more.  All followers rest exactly on their rows, but for those of the last rank, which are at most `1/4` below the lowest row, and
for `a` and `q`, which can be anywhere between their right rows and `1/4` below the lowest row.  `hh`, `hs`, `nu`: the ways of the leader; `ld`: it is on the middle column, goes outwards, or goes home. -/
structure Bt (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a q : Fin n) : Prop where
  k3 : 3 ≤ (palette col).card
  rl : rr col l = (palette col).card
  al : a ≠ l
  ra : rr col a < (palette col).card
  ql : q ≠ l
  rq : rr col q < (palette col).card
  ex : ∀ j, j ≠ l → j ≠ a → j ≠ q → rr col j < (palette col).card → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2
  fx : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2
  fy : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2
  xl : v - 3 * (palette col).card - 11 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 3 * (palette col).card - 11 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 → |(y l).1| < 2 / 5 ∨ ((y l).2 = (x l).2 ∧ v - (palette col).card < (x l).2) ∨
    (|(y l).1| = 2 / 5 ∧ (y l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4)
  hs : |(x l).1| < 2 / 5 → (y l).1 = 0 ∨ (y l).2 = (x l).2 ∨ v - 1 / 3 ≤ (y l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4
  nu : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2
  ld : Go x y l ∨ Hm col x y l v

/-- **Every view near the leader has the level `v`**: if all followers but one are good for a level, not below the leader, it is `v`. -/
def Lv (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) : Prop :=
  ∀ i Ξ, (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) → |(x l).1| < 2 / 5 → (x l).2 ≤ Ξ → Ξ = v

/-- **What a leader does without a good view**, with the lowest follower (`SevenOddServed.breaks` has only a lower bound): sideways to `2/5` if all followers are `2 κ + 2` higher;
sideways to `1/2` only if some follower is more than `3/4` lower; else straight down. -/
theorem least (C : Fix col x y e l) (hS : ¬ Snd col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hH : ∀ V, ¬ ∀ j, j ≠ l → (x j).2 = V) (hT : Turn col x l ρ z) :
    ∃ (β : ℝ) (t : ℝ × ℝ), (0 ≤ β ∧ β ≤ 1) ∧ (z.1 = (x l).1 + β * (t.1 - (x l).1) ∧ z.2 = (x l).2 + β * t.2) ∧
      ((|(x l).1| = 2 / 5 ∧ t.2 = 0) ∨ (|(x l).1| ≠ 2 / 5 ∧ ((|t.1| = 2 / 5 ∧ t.2 = 0 ∧ ∀ j, j ≠ l → (x l).2 + 2 * (palette col).card + 2 ≤ (x j).2) ∨
        (|(x l).1| < 2 / 5 ∧ t.2 = 0 ∧ ∃ j, j ≠ l ∧ (x j).2 < (x l).2 - 3 / 4) ∨ t.1 = (x l).1))) := by
  have hl := C.hl
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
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
  obtain ⟨⟨q, hq, -, hqw⟩, hlow⟩ := hBot
  obtain ⟨g, hg, rfl⟩ := (hQ q).1 hq
  have hgw : (x g).2 - (x l).2 = w := hqw
  have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hlow _ (hQ.mem hj) (C.fol hj)
  have hs1 : outward σ 0 (x l).1 = 1 ∨ outward σ 0 (x l).1 = -1 := by
    unfold outward
    rw [ite_eq_left rfl]
    by_cases h0 : (x l).1 = 0
    · rw [ite_eq_left h0]; exact hσ
    · rw [ite_eq_right h0]
      rcases lt_or_gt_of_ne h0 with h | h
      · exact .inr (Real.sign_of_neg h)
      · exact .inl (Real.sign_of_pos h)
  refine ⟨β, t, ⟨b0, b1⟩, ⟨e1, e2⟩, ?_⟩
  unfold BreakAt at hB
  rw [offs_mid] at hB
  rcases hB with ⟨h, ⟨-, l', hl', ⟨b, hb, hne, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | ⟨h, ⟨h1, ht⟩ | ⟨-, ⟨h1, ht⟩ | ⟨-, ht⟩⟩⟩
  · exact absurd ((base_odd C.ho).1 hb) hne
  · exact .inl ⟨h, by rw [ht]⟩
  · exact .inl ⟨h, by rw [ht]⟩
  · refine .inr ⟨h, .inl ⟨?_, by rw [ht], fun j hj => by linarith [hw j hj]⟩⟩
    rw [ht]; simp only [zero_add]
    rcases hs1 with h' | h' <;> rw [h'] <;> norm_num [abs_of_pos, abs_of_neg]
  · exact .inr ⟨h, .inr (.inl ⟨h1.1, by rw [ht], g, hg, by linarith [h1.2]⟩)⟩
  · exact .inr ⟨h, .inr (.inr (by rw [ht]))⟩

namespace Bt

variable (I : Bt col x y l v a q) (C : Fix col x y e l)
include I

theorem kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast I.k3

theorem rl' : ((rr col l : ℕ) : ℝ) = (palette col).card := by exact_mod_cast I.rl

/-- A follower on its row before the last and one of the last rank fix the level. -/
theorem lev_two (rf : rr col f < (palette col).card) (ef : (x f).2 = v - rr col f - 1 / 2) (g1 : g ≠ l) (rg : rr col g = (palette col).card)
    (hf : Gd col x Ξ f) (hg : Gd col x Ξ g) : Ξ = v := by
  have h1 := I.fx g g1
  have rg' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast rg
  have rf' : ((rr col f : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast rf
  have r1 := rr_one col f
  simp only [Gd, row_eq] at hf hg
  rcases hf with hf | hf
  · exfalso; rcases hg with hg | hg <;> linarith [h1.1, h1.2]
  · linarith

/-- A follower that is good for `v` is on its row. -/
theorem exact (hj : j ≠ l) (h : Gd col x v j) : (x j).2 = v - rr col j - 1 / 2 := by
  have := (I.fx j hj).2
  have := rr_one col j
  simp only [Gd, row_eq] at h
  rcases h with h | h <;> linarith

omit I in
theorem ray_hm (C : Fix col x y e l) (h : Hm col x y l v) : (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2) ∧ |(x l).1| ≤ 1 / 3 ∧ |(y l).1| ≤ 1 / 3 := by
  obtain ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ := h
  obtain ⟨-, a1, -, a3⟩ := C.ray hq (t0.trans t1) t2 p1
  obtain ⟨-, b1, -, b3⟩ := C.ray hq t0 (t1.trans t2) p2
  exact ⟨⟨a1, b1⟩, a3, b3⟩

include C

theorem not_flat (V : ℝ) : ¬ ∀ j, j ≠ l → (x j).2 = V := fun h => by
  obtain ⟨f, f1, f2, f3, -, f5⟩ := pick C I.k3 I.rl a q a
  obtain ⟨g, g1, g2⟩ := mate C I.rl
  have h1 := (I.ex f f1 f2 f3 f5).2
  have h3 := (I.fx g g1).2
  have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
  have f5' : ((rr col f : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast f5
  linarith [h f f1, h g g1]

/-- **The level when only `a` is off its place**, for every view of all followers but one. -/
theorem lev (hq : q = a) (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) : Ξ = v := by
  subst hq
  by_cases hi : rr col i = (palette col).card
  · have k3 := I.k3
    obtain ⟨g, g', n1, ⟨a1, a2⟩, b1, b2⟩ := two_of C I.rl (k := 1) le_rfl (by omega)
    obtain ⟨h, h', n2, ⟨c1, c2⟩, d1, d2⟩ := two_of C I.rl (k := 2) (by omega) (by omega)
    obtain ⟨f, f1, f2, f3⟩ : ∃ f, f ≠ l ∧ f ≠ q ∧ rr col f = 1 := by
      by_cases h0 : g = q
      · exact ⟨g', b1, fun h => n1 (h0.trans h.symm), b2⟩
      · exact ⟨g, a1, h0, a2⟩
    obtain ⟨p, p1, p2, p3⟩ : ∃ p, p ≠ l ∧ p ≠ q ∧ rr col p = 2 := by
      by_cases h0 : h = q
      · exact ⟨h', d1, fun h => n2 (h0.trans h.symm), d2⟩
      · exact ⟨h, c1, h0, c2⟩
    have e1 := (I.ex f f1 f2 f2 (by omega)).2
    have e2 := (I.ex p p1 p2 p2 (by omega)).2
    have g1 := hG f f1 fun h => by rw [h] at f3; omega
    have g2 := hG p p1 fun h => by rw [h] at p3; omega
    have f3' : ((rr col f : ℕ) : ℝ) = 1 := by exact_mod_cast f3
    have p3' : ((rr col p : ℕ) : ℝ) = 2 := by exact_mod_cast p3
    simp only [Gd, row_eq] at g1 g2
    rcases g1 with g1 | g1
    · exfalso; rcases g2 with g2 | g2 <;> linarith
    · linarith
  · obtain ⟨f, f1, f2, -, f4, f5⟩ := pick C I.k3 I.rl q q i
    obtain ⟨g, g1, g2⟩ := mate C I.rl
    exact I.lev_two f5 (I.ex f f1 f2 f2 f5).2 g1 g2 (hG f f1 f4) (hG g g1 fun h => hi (h ▸ g2))

theorem lv (h : q = a ∨ (|(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2)) : Lv col x l v := fun i Ξ hG hx hΞ => by
  rcases h with h | h
  · exact I.lev C h hG
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := pick C I.k3 I.rl a q i
  have h1 := (I.ex f f1 f2 f3 f5).2
  have h3 := hG f f1 f4
  have := rr_one col f
  have := h hx
  simp only [Gd, row_eq] at h3
  rcases h3 with h3 | h3 <;> linarith

/-- **A pattern of last signals is that of `v`.** -/
theorem pin (hi : i ≠ l) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := pick C I.k3 I.rl a q i
  have h1 := (h.1 f ⟨f1, f4⟩).2
  have h3 := (I.ex f f1 f2 f3 f5).2
  obtain ⟨g, g1, g2, g3⟩ := h.exact C.ho C.hn C.hc C.hl hi
  have := (I.fx g g1).2
  linarith

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy : 2 / 5 ≤ |(y l).1| := by
    rcases I.ld with (⟨-, o⟩ | ⟨h0, -⟩) | h
    · exact o.far h1.ge
    · rw [h0, abs_zero] at h1; norm_num at h1
    · linarith [(Bt.ray_hm C h).2.1]
  obtain ⟨p1, p2, p3⟩ := ((I.hh (.inl h1.le)).resolve_left (not_lt.2 hy)).resolve_left fun h' => by
    obtain ⟨g, g1, g2⟩ := mate C I.rl
    have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
    linarith [h3 g (C.inn g1), (I.fx g g1).2, h'.2]
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact p1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]

/-- **A good view beside the middle column**: all followers are on their rows for `v`, and the leader is on a ray of the signals of `v`. -/
theorem snd_off (L : Lv col x l v) (h0 : (x l).1 ≠ 0) (h : Snd col x l) : (∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2) ∧
    ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t := by
  obtain ⟨-, Ξ, p, hp, ⟨t, t0, t1, ht⟩, -, hf⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 h
  obtain ⟨-, r1, r2, r3⟩ := C.ray hp t0 t1 ht
  have hx : |(x l).1| < 2 / 5 := by linarith
  have hv : Ξ = v := by
    by_cases hj : ∃ i, i ≠ l ∧ x l = signalFor col x 0 Ξ i
    · obtain ⟨i, i1, i2⟩ := hj
      refine L i Ξ (fun j j1 j2 => ?_) hx r2
      rcases or_assoc.2 (hf j j1) with h | ⟨-, -, h⟩
      · exact h
      · exact absurd (C.dec j1 i1 (rk_pos (mem_palette col j)) (rk_le _ _) (rk_pos (mem_palette col i)) (rk_le _ _) h i2).1 j2
    · refine L l Ξ (fun j j1 _ => ?_) hx r2
      rcases or_assoc.2 (hf j j1) with h | ⟨-, -, h⟩
      · exact h
      · exact absurd ⟨j, j1, h⟩ hj
  subst hv
  refine ⟨fun j hj => ?_, p, hp, t, t0, t1, ht⟩
  rcases or_assoc.2 (hf j hj) with h | ⟨h, -⟩
  · exact I.exact hj h
  · rw [row_eq] at h; exact absurd (I.fx j hj).2 (not_le.2 h)

/-- **A move keeps the state.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Bt col x' y l v a q := by
  obtain ⟨β, b0, b1, hβ⟩ := id h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun hq => by unfold signalFor; rw [C.same C' hq]
  have hm : Hm col x y l v → Hm col x' y l v := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => by
    have e3 : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have s0 : t' ≤ t + β * (t' - t) := by nlinarith
    have s1 : t + β * (t' - t) ≤ t := by nlinarith
    exact ⟨q, hq, _, t', t0, s0, s1.trans t2, by rw [sg hq]; exact e3, by rw [sg hq]; exact p2⟩
  refine ⟨I.k3, I.rl, I.al, I.ra, I.ql, I.rq, fun j j1 j2 j3 j4 => ?_, fun j hj => ⟨h.ge (I.fx j hj).1 (I.fy j hj).1, h.le (I.fx j hj).2 (I.fy j hj).2⟩, I.fy,
    ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, fun hx => ?_, fun hx => ?_, fun h0' => ?_, I.ld.imp (fun G => G.move h) hm⟩
  · have := I.ex j j1 j2 j3 j4
    rw [h.fix this.1]; exact this
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      rcases I.ld with (⟨-, h1⟩ | ⟨h0, -⟩) | H
      · by_contra hno
        push Not at hno
        obtain ⟨n1, n2⟩ := hno
        have hx := hx.resolve_right (not_le.2 n2)
        rw [e1, (mix_abs h1.side b0 b1).1] at hx
        nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
      · left; rw [h0, abs_zero]; norm_num
      · left; linarith [(Bt.ray_hm C H).2.1]
    rcases I.hh hx' with p | ⟨p1, p2⟩ | ⟨p1, p2, p3⟩
    · exact .inl p
    · have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
      exact .inr (.inl ⟨by rw [e4]; exact p1, by rw [e4]; exact p2⟩)
    · have e4 : (x' l).2 = (x l).2 := by rw [e2, p2]; ring
      exact .inr (.inr ⟨p1, by rw [e4]; exact p2, by rw [e4]; exact p3⟩)
  · rcases I.ld with G | H
    swap
    · exact .inr (.inr (.inl (Bt.ray_hm C H).1.2))
    have hx' : |(x l).1| < 2 / 5 := by
      rcases G with ⟨-, h1⟩ | ⟨h0, -⟩
      · by_contra hno
        have := (h1.way b0 b1).2 (not_lt.1 hno)
        rw [← hβ] at this; linarith
      · rw [h0, abs_zero]; norm_num
    rcases I.hs hx' with p | p | p | p
    · exact .inl p
    · exact .inr (.inl (by rw [e2, p]; ring))
    · exact .inr (.inr (.inl p))
    · by_cases hy0 : (y l).1 = 0
      · exact .inl hy0
      have hy : (y l).2 ≤ (x l).2 := by
        rcases G with ⟨-, h1⟩ | ⟨-, h1⟩
        · exact (h1.near hx').2.1
        · exact h1.resolve_left hy0
      exact .inr (.inr (.inr (by rw [e2]; nlinarith)))
  · rcases I.ld with (⟨-, o⟩ | ⟨h0, -⟩) | H
    · exfalso
      have := (o.move b0 b1).side
      rw [← hβ, h0', zero_mul] at this
      exact lt_irrefl _ this
    · rcases I.nu h0 with p | p
      · exact .inl (h.ge p le_rfl)
      · by_cases h' : (y l).2 ≤ (x l).2
        · exact .inl (h.ge h' le_rfl)
        · exact .inr (h.ge p (p.trans (not_le.1 h').le))
    · exact .inr (h.ge (Bt.ray_hm C H).1.1 (Bt.ray_hm C H).1.2)

omit C in
/-- A follower with a new target. -/
theorem put {q' : Fin n} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (hq' : q' ≠ l) (rq' : rr col q' < (palette col).card) (hqq : ∀ j, j ≠ a → j ≠ q' → j ≠ q)
    (h1 : v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2)
    (h3 : i ≠ a → i ≠ q' → rr col i < (palette col).card → y' i = x i) : Bt col x y' l v a q' := by
  have hl := hy l hi.symm
  refine ⟨I.k3, I.rl, I.al, I.ra, hq', rq', fun j j1 j2 j3 j4 => ?_, I.fx, fun j j1 => ?_, I.xl, by rw [hl]; exact I.yl, by rw [hl]; exact I.hh, by rw [hl]; exact I.hs,
    by rw [hl]; exact I.nu, ?_⟩
  · have := I.ex j j1 j2 (hqq j j2 j3) j4
    refine ⟨?_, this.2⟩
    by_cases h : j = i
    · subst h; exact h3 j2 j3 j4
    · rw [hy j h]; exact this.1
  · by_cases h : j = i
    · rw [h]; exact h1
    · rw [hy j h]; exact I.fy j j1
  · have := I.ld
    unfold Go Hm at this ⊢
    rw [hl]; exact this

/-- **The new target of a follower**: none; or a last signal of the pattern of `v`; or a call to a row below its right row, while all others are on their rows. -/
theorem turn (L : Lv col x l v) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hρ : 0 < ρ) (hT : Turn col x i ρ z) :
    z = x i ∨
    ((x l).1 = 0 ∧ z.2 ≠ (x i).2 ∧ ∃ k : ℕ, rr col i ≤ k ∧ k ≤ (palette col).card ∧
      (v - 1 / 2 - k - 1 / 4 ≤ (x i).2 ∧ (x i).2 ≤ v - 1 / 2 - k) ∧ (v - 1 / 2 - k - 1 / 4 ≤ z.2 ∧ z.2 ≤ v - 1 / 2 - k) ∧
      (z.2 = v - 1 / 2 - k ∨ z.2 = v - 1 / 2 - k - 1 / 4 ∨ ρ ≤ |z.2 - (x i).2|) ∧
      ((x i).2 < z.2 → k = rr col l → (x l).2 = v - 1 / 2 - k) ∧ (z.2 < (x i).2 → k = rr col l ∧ (x l).2 ≠ v - 1 / 2 - k)) ∨
    ((x l).1 ≠ 0 ∧ (∀ j, j ≠ l → j ≠ i → (x j).2 = v - rr col j - 1 / 2) ∧ ∃ k : ℕ, rr col i < k ∧ k ≤ (palette col).card ∧
      x l = sig n (palette col).card 0 v (x i).1 k ∧ v - k - 1 / 2 ≤ z.2 ∧ z.2 < (x i).2 ∧ (z.2 = v - k - 1 / 2 ∨ ρ ≤ (x i).2 - z.2)) := by
  by_cases hz : z = x i
  · exact .inl hz
  right
  have hfi := I.fx i hi
  have hL : Look col x i z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  have far : ∀ {p : ℝ}, ρ ^ 2 ≤ p ^ 2 → ρ ≤ |p| := fun h => (sq_le_sq₀ hρ.le (abs_nonneg _)).1 (by rwa [sq_abs])
  rcases goal C hi hW hT hz with ⟨h0, M, k, k1, k2, hP, hown, -, hd⟩ | ⟨h0, Ξ, k, k1, k2, hs, hd⟩
  · left
    obtain rfl := I.pin C hi hP
    obtain ⟨M', k', h⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain rfl := I.pin C hi h.pat
    obtain rfl := rank_eq hown h.own
    have hz2 : z.2 ≠ (x i).2 := fun h' => hz (Prod.ext h.side h')
    obtain ⟨M'', k'', q1, q2, q3, hP'', hup, -⟩ := SevenOddMate.last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
    obtain rfl := I.pin C hi hP''
    obtain rfl := rank_eq hown q3
    refine ⟨h0, hz2, k, ?_, k2, hown, h.new, hd.imp_right fun h => h.imp_right far, fun g => (hup g).2, fun g => ?_⟩
    · have : ((rr col i : ℕ) : ℝ) < k + 1 := by linarith [hown.1]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · obtain ⟨g1, -, -, g4⟩ := h.down g
      refine ⟨g1, fun h' => ?_⟩
      rcases g4 with g4 | ⟨k₀, -, a2, a3⟩
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
        linarith
      · have : ((k₀ : ℕ) : ℝ) = k := by linarith
        exact a2 (by exact_mod_cast this)
  · right
    obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
    obtain ⟨-, d2, -, -, d5⟩ := C.facts hi p1 p2 p3
    obtain rfl : Ξ' = v := L i Ξ' hG (by linarith) d2.le
    obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
    subst ek
    have eΞ : Ξ = Ξ' := by
      have := congrArg Prod.snd (hs.symm.trans p3)
      unfold sig at this; simp only at this; linarith
    subst eΞ
    unfold row at r1 z2 hd
    have hlt : z.2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
    refine ⟨h0, fun j j1 j2 => I.exact j1 (hG j j1 j2), k, ?_, k2, hs, by linarith, hlt, hd.imp (fun h => by linarith) fun h => ?_⟩
    · have : ((rr col i : ℕ) : ℝ) < k := by linarith [hfi.2]
      exact_mod_cast this
    · have := far h
      rwa [abs_of_neg (by linarith), neg_sub] at this

/-- **The leader looks**: the state stays; and without a good view it goes outwards or down, and not down while it is near the level. -/
theorem lead (L : Lv col x l v) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x l ρ (y' l)) : Bt col x y' l v a q ∧ (¬ Snd col x l → (y' l).2 ≤ (x l).2 ∧
      ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧ (|(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 → (y' l).2 = (x l).2)) := by
  have kk := I.kk
  obtain ⟨g, g1, g2⟩ := mate C I.rl
  have g2' : ((rr col g : ℕ) : ℝ) = (palette col).card := by exact_mod_cast g2
  have hg := (I.fx g g1).2
  have hxv := I.xl.2
  have steer : (v - 3 * (palette col).card - 11 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v) → (|(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → |(y' l).1| < 2 / 5 ∨
      ((y' l).2 = (x l).2 ∧ v - (palette col).card < (x l).2) ∨ (|(y' l).1| = 2 / 5 ∧ (y' l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4)) →
      (|(x l).1| < 2 / 5 → (y' l).1 = 0 ∨ (y' l).2 = (x l).2 ∨ v - 1 / 3 ≤ (y' l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4) →
      ((x l).1 = 0 → (y' l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2) → (Go x y' l ∨ Hm col x y' l v) → Bt col x y' l v a q := fun h1 h2 h3 h4 h5 =>
    ⟨I.k3, I.rl, I.al, I.ra, I.ql, I.rq, fun j j1 j2 j3 j4 => by rw [hy j j1]; exact I.ex j j1 j2 j3 j4, I.fx, fun j j1 => by rw [hy j j1]; exact I.fy j j1,
      I.xl, h1, h2, h3, h4, h5⟩
  -- a break
  have brk : SevenOddHeld.Brk col x l (y' l) → (|(x l).1| ≤ 2 / 5 ∨ |(y' l).1| ≤ 2 / 5 → |(y' l).1| < 2 / 5 ∨
      ((y' l).2 = (x l).2 ∧ v - (palette col).card < (x l).2) ∨ (|(y' l).1| = 2 / 5 ∧ (y' l).2 = (x l).2 ∧ (x l).2 ≤ v - (palette col).card - 3 / 4)) →
      Bt col x y' l v a q ∧ ((y' l).2 ≤ (x l).2 ∧ ((x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x) ∧
        (|(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 → (y' l).2 = (x l).2)) := fun K hB => by
    have hO : (x l).1 ≠ 0 → Out (x l) (y' l) (fun _ : Fin n => False) x := fun h0 => (K.out h0).mono fun j hj => hj.elim
    have dn : |(x l).1| < 2 / 5 → (y' l).2 = (x l).2 ∨ (x l).2 ≤ v - (palette col).card + 1 / 4 := fun hx => by
      rcases K.le.eq_or_lt with h | h
      · exact .inl h
      · right; linarith [K.dn hx h g g1]
    refine ⟨steer ⟨?_, K.le.trans hxv⟩ hB (fun hx => (dn hx).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h))) (fun _ => .inl K.le) (.inl ?_),
      K.le, hO, fun hx h => (dn hx).resolve_right fun h' => by linarith⟩
    · have := K.ge (v - (palette col).card - 3 / 4) (fun j hj => (I.fx j hj).1) (by linarith [I.xl.1])
      linarith
    · by_cases h0 : (x l).1 = 0
      · exact .inr ⟨h0, .inr K.le⟩
      · exact .inl ⟨h0, hO h0⟩
  by_cases hS : Snd col x l
  swap
  · rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨h, -⟩
    · exact absurd h1 (I.not_flat C V)
    swap
    · exact absurd h hS
    obtain ⟨r1, r2⟩ := brk K (fun hp => by
      obtain ⟨β, t, ⟨b0, b1⟩, ⟨e1, e2⟩, h⟩ := least C hS hW (I.not_flat C) hT
      rcases h with ⟨h, ht⟩ | ⟨h, ⟨h1, ht, h3⟩ | ⟨h1, ht, j, j1, j2⟩ | ht⟩
      · right; left
        have hz : (y' l).2 = (x l).2 := by rw [e2, ht]; ring
        refine ⟨hz, ?_⟩
        rcases I.hh (.inl h.le) with p | p | ⟨-, -, p⟩
        · rw [hyl, h] at p; exact absurd p (lt_irrefl _)
        · exact p.2
        · refine absurd (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩) hW
          · obtain ⟨rfl, rfl⟩ := C.ld hb
            exact ⟨by rw [offs_mid]; exact h, rfl⟩
          · linarith [(I.fx f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1]
      · have hz : (y' l).2 = (x l).2 := by rw [e2, ht]; ring
        have hlow : (x l).2 ≤ v - (palette col).card - 3 / 4 := by linarith [h3 g g1]
        have hle : |(y' l).1| ≤ 2 / 5 := by
          rcases lt_or_gt_of_ne h with h | h
          · have t1 := abs_le.1 h1.le
            have t2 := abs_lt.1 h
            rw [e1, abs_le]
            constructor <;> nlinarith
          · exact hp.resolve_left (not_le.2 h)
        rcases hle.lt_or_eq with h' | h'
        · exact .inl h'
        · exact .inr (.inr ⟨h', hz, hlow⟩)
      · right; left
        exact ⟨by rw [e2, ht]; ring, by linarith [(I.fx j j1).1]⟩
      · have hz : (y' l).1 = (x l).1 := by rw [e1, ht]; ring
        rw [hz] at hp ⊢
        exact .inl (lt_of_le_of_ne (hp.elim id id) h))
    exact ⟨r1, fun _ => r2⟩
  refine ⟨?_, fun h => absurd hS h⟩
  by_cases h0 : (x l).1 = 0
  · have x0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    have col0 : (y' l).1 = 0 → v - (palette col).card - 1 / 2 ≤ (y' l).2 → (y' l).2 ≤ v → ((y' l).2 ≤ (x l).2 ∨ v - 1 / 3 ≤ (x l).2) → Bt col x y' l v a q :=
      fun h1 h2 h3 h4 => steer ⟨by linarith, h3⟩ (fun _ => .inl (by rw [h1, abs_zero]; norm_num)) (fun _ => .inl h1) (fun _ => h4) (.inl (.inr ⟨h0, .inl h1⟩))
    rcases SevenOddPattern.seen_col C.ho C.hn C.tw C.hc C.hl h0 hS with ⟨M, d, hV⟩ | hG
    · -- the old targets play no part in a *Look*
      set y₁ : Fin n → ℝ × ℝ := fun j => ((x j).1, (x j).2 + 1) with hy₁
      have hne : y₁ ≠ x := fun h => by
        have := congrArg Prod.snd (congrFun h l)
        simp only [hy₁] at this; linarith
      have K : SevenSpanMid.Ctx col x y₁ e l := ⟨C.ho, C.hn, C.h2, C.tw, C.hc, C.hl, hW, fun h => absurd h hne, fun h => absurd h hne⟩
      obtain ⟨p1, p2, p3, -⟩ := ((SevenOddPattern.lead_look K h0 hρ hT).resolve_left fun h => h.1 hS).2 M d hV
      obtain rfl := I.pin C I.al (hV.pat.mono fun j hj => hj.1)
      have : ((rk (palette col) d : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
      exact col0 p1 (by linarith) (p3.trans hxv) (.inl p3)
    · have hv : (x l).2 = v := L l _ (fun j j1 _ => hG j j1) x0 le_rfl
      have hL : Look col x l (y' l) := by
        obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
        exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
      rcases SevenOddPending.mid_look C h0 hL with h | ⟨-, -, h3⟩ | ⟨h1, M, hP, β, T, β0, β1, h3, h4⟩ | ⟨⟨Ξ, h1, j, j1, j2⟩, -⟩
      · exact steer ⟨by rw [h]; exact I.xl.1, by rw [h]; exact hxv⟩ (fun _ => .inr (.inl ⟨h, by linarith⟩)) (fun _ => .inr (.inl h)) (fun _ => .inl h.le)
          (.inl (.inr ⟨h0, .inr h.le⟩))
      · linarith [h3 g g1]
      · obtain rfl := I.pin C I.al (hP.mono fun j hj => hj.1)
        have T1 : v - (palette col).card - 1 / 2 ≤ T ∧ T ≤ v := by
          rcases h4 with h | h | ⟨j, j1, -, h⟩
          · rw [h]; constructor <;> linarith
          · rw [h, hv]; constructor <;> linarith
          · have : ((rr col j : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
            have := rr_one col j
            rw [h]; constructor <;> linarith
        rw [hv] at h3
        exact col0 h1 (by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.1), mul_nonneg (sub_nonneg.2 β1) (by linarith : (0 : ℝ) ≤ (palette col).card + 1 / 2)])
          (by rw [h3]; nlinarith [mul_nonneg β0 (sub_nonneg.2 T1.2)]) (.inr (by linarith))
      · exfalso
        obtain rfl := L l Ξ (fun j j1 _ => h1 j j1) x0 (by
          obtain ⟨f, f1, f2, f3, -, f5⟩ := pick C I.k3 I.rl a q a
          have := I.lev_two f5 (I.ex f f1 f2 f3 f5).2 g1 g2 (h1 f f1) (h1 g g1)
          linarith)
        exact j2 (by rw [row_eq]; exact I.exact j1 (h1 j j1))
  -- a good view beside the column
  obtain ⟨hE, p, hp, t, t0, t1, ht⟩ := I.snd_off C L h0 hS
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hp t0 t1 ht
  have fin : v - 1 / 3 ≤ (y' l).2 → (y' l).2 ≤ v → |(y' l).1| ≤ 1 / 3 → (Go x y' l ∨ Hm col x y' l v) → Bt col x y' l v a q := fun h1 h2 h3 h4 =>
    steer ⟨by linarith, h2⟩ (fun _ => .inl (by linarith)) (fun _ => .inr (.inr (.inl h1))) (fun h => absurd h h0) h4
  have home : ∀ β, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, v) β → Bt col x y' l v a q := fun β b0 b1 h => by
    have e0 : ((0 : ℝ), v) = onWay 0 v (signalFor col x 0 v p) 0 := by unfold onWay; simp
    have h : y' l = onWay 0 v (signalFor col x 0 v p) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
    have s0 : 0 ≤ t + β * (0 - t) := by nlinarith
    have s1 : t + β * (0 - t) ≤ t := by nlinarith
    obtain ⟨-, q1, q2, q3⟩ := C.ray hp s0 (s1.trans t1) h
    exact fin q1 q2 q3 (.inr ⟨p, hp, t, _, s0, s1, t1, ht, h⟩)
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, -⟩ | K | ⟨-, hD⟩
  · exact absurd h1 (I.not_flat C V)
  · have hz : (y' l).2 = (x l).2 := K.le.eq_or_lt.resolve_right fun h => by linarith [K.dn (by linarith) h g g1]
    exact (brk K fun _ => .inr (.inl ⟨hz, by linarith⟩)).1
  rcases hD with h | ⟨-, ⟨M, hP, h⟩ | ⟨Ξ, hG, β, b0, b1, h⟩⟩
  · exact fin (by rw [h]; exact r1) (by rw [h]; exact r2) (by rw [h]; exact r3) (.inl (.inl ⟨h0, by rw [h]; exact Out.self h0⟩))
  · obtain ⟨β, b0, b1, h⟩ := h h0
    obtain rfl := I.pin C I.al (hP.mono fun j hj => hj.1)
    exact home β b0 b1 (by rw [h, sub_add_cancel])
  have hv : Ξ = v := by
    obtain ⟨f, f1, f2, f3, -, f5⟩ := pick C I.k3 I.rl a q a
    exact I.lev_two f5 (hE f f1) g1 g2 (hG f f1) (hG g g1)
  subst hv
  rcases h with ⟨h, -⟩ | ⟨-, g, hg, s, s0, p1, h⟩ | ⟨-, h⟩
  · exact absurd h h0
  swap
  · exact home β b0 b1 h
  obtain ⟨c1, c2, -, -, c5⟩ := C.facts (p := signalFor col x 0 Ξ g) (Ξ := Ξ) hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
  have e1 : (x l).1 = s * (signalFor col x 0 Ξ g).1 := by rw [p1]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ + s * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [p1]; rfl
  have s1 : s ≤ 1 := by
    have : rad Ξ (x l) = s ^ 2 * (1 / 9) := by rw [← c1]; unfold rad; rw [e1, e2]; ring
    rw [r0] at this
    nlinarith
  have h : y' l = onWay 0 Ξ (signalFor col x 0 Ξ g) (s + β * (1 - s)) := by
    rw [h, p1]; unfold partWay onWay; ext <;> simp only <;> ring
  have u0 : s ≤ s + β * (1 - s) := by nlinarith
  have u1 : s + β * (1 - s) ≤ 1 := by nlinarith
  generalize s + β * (1 - s) = u at h u0 u1
  obtain ⟨-, q1, q2, q3⟩ := C.ray hg (s0.le.trans u0) u1 h
  have e4 : (y' l).1 = u * (signalFor col x 0 Ξ g).1 := by rw [h]; unfold onWay; simp only; ring
  have e5 : (y' l).2 = Ξ + u * ((signalFor col x 0 Ξ g).2 - Ξ) := by rw [h]; rfl
  refine fin q1 q2 q3 (.inl (.inl ⟨h0, ?_, fun _ => ⟨?_, by rw [e2, e5]; nlinarith, fun _ _ h => h.elim⟩, fun h' => by linarith⟩))
  · have : 0 < (signalFor col x 0 Ξ g).1 ^ 2 := sq_pos_of_ne_zero fun h' => h0 (by rw [e1, h', mul_zero])
    have := mul_pos (mul_pos s0 (s0.trans_le u0)) this
    rw [e1, e4]; linarith
  · rw [e1, e4, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos (s0.trans_le u0)]
    exact mul_le_mul_of_nonneg_right u0 (abs_nonneg _)

end Bt

/-! ## After a wrong call -/

/-- **After a wrong call of `q`**: the leader goes outwards, at least `1/3` from `(0, v)`; at exactly `1/3` it is on the signal point of this call. -/
structure Wq (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a q : Fin n) : Prop where
  b : Bt col x y l v a q
  o0 : (x l).1 ≠ 0
  ou : Out (x l) (y l) (fun _ : Fin n => False) x
  hi : |(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2
  dx : 1 / 9 ≤ rad v (x l)
  ca : rad v (x l) = 1 / 9 → ∃ k, rr col q < k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 v (x q).1 k

namespace Wq

variable (I : Wq col x y l v a q) (C : Fix col x y e l)
include I C

theorem lv : Lv col x l v := I.b.lv C (.inr fun h => (I.hi h).1)

/-- **The leader has no good view any more.** -/
theorem snd : ¬ Snd col x l := fun h => by
  obtain ⟨-, p, hp, t, t0, t1, ht⟩ := I.b.snd_off C (I.lv C) I.o0 h
  have h1 := I.dx
  have r0 := (C.ray hp t0 t1 ht).1
  rw [r0] at h1
  have e1 : t = 1 := by nlinarith
  obtain ⟨k, k1, k2, hk⟩ := I.ca (by rw [r0, e1]; norm_num)
  have hs : x l = signalFor col x 0 v p := ht.trans (by rw [e1]; unfold onWay; ext <;> simp)
  obtain ⟨h3, h4⟩ := C.dec hp I.b.ql (rk_pos (mem_palette col p)) (rk_le _ _) (by omega) k2 hs hk
  subst h3
  exact absurd h4 (ne_of_lt k1)

theorem move (H : Mv x y x') (C' : Fix col x' y e l) : Wq col x' y l v a q := by
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have hs := out_step (x := x) I.ou b0 b1
  have hm := I.ou.move b0 b1
  rw [← hβ] at hs hm
  have hv := I.b.xl.2
  have hr := rad_ge hs hv
  refine ⟨I.b.move C H C', fun h' => ?_, hm.mono fun j hj => hj.elim, fun hx => ?_, hr.elim I.dx.trans fun h => by linarith, fun h => ?_⟩
  · have := hm.side; rw [h', zero_mul] at this; exact lt_irrefl _ this
  · have := I.hi (not_le.1 fun h' => absurd (hs.far h') (not_le.2 hx))
    exact ⟨H.ge this.1 this.2, this.2⟩
  · have h0 : rad v (x l) = 1 / 9 := le_antisymm (hr.elim (fun g => g.trans h.le) fun g => by linarith) I.dx
    obtain ⟨k, k1, k2, hk⟩ := I.ca h0
    have hl := (C.facts I.b.ql (by omega) k2 hk).2.1
    exact ⟨k, k1, k2, by rw [rad_eq hs hl h0 h.le, C.same C' I.b.ql]; exact hk⟩

theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ) (hT : Turn col x l ρ (y' l)) :
    Wq col x y' l v a q := by
  obtain ⟨h1, h3⟩ := I.b.lead C (I.lv C) hW hyl hy hρ hT
  obtain ⟨-, h4, h5⟩ := h3 (I.snd C)
  exact ⟨h1, I.o0, h4 I.o0, fun h => ⟨(I.hi h).1, by rw [h5 h (I.hi h).1]; exact (I.hi h).1⟩, I.dx, I.ca⟩

/-- **Only `q` can get a new target, and only a lower one.** -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Wq col x y' l v a q ∧ (y' i = y i ∨ (i = q ∧ dg ρ v (palette col).card (y' i).2 < dg ρ v (palette col).card (y i).2)) := by
  have hl := hy l hi.symm
  have fin : ((v - (palette col).card - 3 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - rr col i - 1 / 2) ∧ (i ≠ q → y' i = x i)) → Wq col x y' l v a q := fun h =>
    ⟨I.b.put hi hy I.b.ql I.b.rq (fun _ _ h => h) h.1 fun _ h' _ => h.2 h', I.o0, by rw [hl]; exact I.ou, by rw [hl]; exact I.hi, I.dx, I.ca⟩
  rcases I.b.turn C (I.lv C) hW hi hρ hT with h | ⟨h, -⟩ | ⟨-, -, k, k1, k2, hs, z1, z2, z3⟩
  · exact ⟨fin ⟨by rw [h]; exact I.b.fx i hi, fun _ => h⟩, .inl (h.trans hyi.symm)⟩
  · exact absurd h I.o0
  · obtain ⟨k', k1', k2', hs'⟩ := I.ca (C.facts hi (by omega) k2 hs).1
    obtain ⟨rfl, -⟩ := C.dec hi I.b.ql (by omega) k2 (by omega) k2' hs hs'
    have : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    exact ⟨fin ⟨⟨by linarith, z2.le.trans (I.b.fx i hi).2⟩, fun h => absurd rfl h⟩, .inr ⟨rfl, by rw [hyi]; exact dg_lt hρ k2 z1 z2 z3⟩⟩

end Wq

/-! ## The numbers of new targets -/

/-- The number of new targets that the target height `p` allows on the way up, for the rows of all ranks. -/
def ub (ρ v : ℝ) (κ : ℕ) (p : ℝ) : ℕ := ⌊(v - p) / ρ⌋₊ + ((Finset.range (κ + 1)).filter fun k : ℕ => p < v - k - 1 / 2).card

theorem ub_lt {κ k : ℕ} {p r : ℝ} (hρ : 0 < ρ) (hk : k ≤ κ) (h0 : r ≤ v - k - 1 / 2) (h1 : p < r) (h : r = v - k - 1 / 2 ∨ ρ ≤ r - p) : ub ρ v κ r < ub ρ v κ p := by
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs : ((Finset.range (κ + 1)).filter fun k : ℕ => r < v - k - 1 / 2) ⊆ (Finset.range (κ + 1)).filter fun k : ℕ => p < v - k - 1 / 2 := fun d hd => by
    rw [Finset.mem_filter] at hd ⊢; exact ⟨hd.1, h1.trans hd.2⟩
  have hf : ⌊(v - r) / ρ⌋₊ ≤ ⌊(v - p) / ρ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)
  unfold ub
  rcases h with h | h
  · refine add_lt_add_of_le_of_lt hf (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hs, fun he => ?_⟩))
    have : k ∈ (Finset.range (κ + 1)).filter fun k : ℕ => r < v - k - 1 / 2 := by
      rw [he]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rw [← h]; exact h1⟩
    exact absurd (Finset.mem_filter.1 this).2 (by rw [h]; exact lt_irrefl _)
  · have := SevenOddShort.floor_step hρ (c := v - r) (d := v - p) (by linarith) (by linarith)
    have := Finset.card_le_card hs
    omega

theorem ub_le {N κ : ℕ} {p : ℝ} (hρ : 0 < ρ) (hN : 2 * κ ≤ N) (h1 : 3 ≤ κ) (h : v - κ - 3 / 4 ≤ p) : ub ρ v κ p ≤ N * cap ρ := by
  have h3 : ((Finset.range (κ + 1)).filter fun k : ℕ => p < v - k - 1 / 2).card ≤ κ + 1 := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hκ : (3 : ℝ) ≤ κ := by exact_mod_cast h1
  have h4 : ⌊(v - p) / ρ⌋₊ ≤ κ * (⌊5 / 4 / ρ⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    push_cast
    have a1 : (v - p) / ρ ≤ κ * (5 / 4 / ρ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hρ.le
    have a2 := Nat.lt_floor_add_one (5 / 4 / ρ)
    nlinarith
  unfold ub cap
  nlinarith [Nat.zero_le (⌊5 / 4 / ρ⌋₊), Nat.mul_le_mul_right (⌊5 / 4 / ρ⌋₊ + 4) hN, Nat.zero_le (κ * ⌊5 / 4 / ρ⌋₊)]

/-- The numbers while the leader is not on the lowest row: those of the last rank go down, the others up. -/
def F1 (col : Fin n → Fin m) (ρ v : ℝ) (a i : Fin n) (p : ℝ) : ℕ :=
  if i = a then (if p ≤ v - (palette col).card - 1 / 2 then dnc ρ (v - (palette col).card + 1) p else ub ρ v (palette col).card p)
  else if rr col i = (palette col).card then dnc ρ (v - (palette col).card + 1) p else 0

/-- The numbers while the leader is on the lowest row: all go up. -/
def F2 (col : Fin n → Fin m) (ρ v : ℝ) (a i : Fin n) (p : ℝ) : ℕ :=
  if i = a then ub ρ v (palette col).card p else if rr col i = (palette col).card then upc ρ (v - (palette col).card + 1) p else 0

theorem f_le {N : ℕ} {p : ℝ} (hρ : 0 < ρ) (hN : 2 * (palette col).card ≤ N) (h1 : 3 ≤ (palette col).card)
    (h : v - (palette col).card - 3 / 4 ≤ p ∧ p ≤ v - rr col i - 1 / 2) :
    F1 col ρ v a i p ≤ cap ρ + (if i = a then N * cap ρ else 0) ∧ F2 col ρ v a i p ≤ cap ρ + if i = a then N * cap ρ else 0 := by
  have hu := ub_le hρ hN h1 h.1
  unfold F1 F2
  by_cases hi : i = a
  · simp only [ite_eq_left hi]
    refine ⟨?_, by omega⟩
    by_cases hp : p ≤ v - (palette col).card - 1 / 2
    · rw [ite_eq_left hp]; exact (dnc_le hρ (by linarith)).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right hp]; omega
  · simp only [ite_eq_right hi]
    by_cases hr : rr col i = (palette col).card
    · have hr' : ((rr col i : ℕ) : ℝ) = (palette col).card := by exact_mod_cast hr
      simp only [ite_eq_left hr]
      exact ⟨dnc_le hρ (by linarith [h.2]), upc_le hρ (by linarith [h.1])⟩
    · simp only [ite_eq_right hr]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-! ## One event before a wrong call -/

namespace Bt

variable (I : Bt col x y l v a a) (C : Fix col x y e l)
include I C

/-- **A follower looks, no wrong call before**: the state stays, with a number that gets smaller; or this is a wrong call. -/
theorem foll (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x i ρ (y' i)) : Wq col x y' l v a i ∨ (Bt col x y' l v a a ∧ (y' i = y i ∨ (Bp col x l v ∧ F2 col ρ v a i (y' i).2 < F2 col ρ v a i (y i).2) ∨
      (¬ Bp col x l v ∧ F1 col ρ v a i (y' i).2 < F1 col ρ v a i (y i).2))) := by
  have kk := I.kk
  have rl' := I.rl'
  have hfi := I.fx i hi
  have L := I.lv C (.inl rfl)
  have hl := hy l hi.symm
  rcases I.turn C L hW hi hρ hT with h | ⟨h0, hz2, k, k1, k2, hown, hnew, hd, hup, hdn⟩ | ⟨h0, hE, k, k1, k2, hs, z1, z2, -⟩
  · exact .inr ⟨I.put hi hy I.al I.ra (fun _ h _ => h) (by rw [h]; exact hfi) fun _ _ _ => h, .inl (h.trans hyi.symm)⟩
  · right
    have k2' : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have k1' : ((rr col i : ℕ) : ℝ) ≤ k := by exact_mod_cast k1
    -- only `a` and the followers of the last rank are off their rows
    have key : i = a ∨ (i ≠ a ∧ rr col i = (palette col).card) := by
      by_cases hia : i = a
      · exact .inl hia
      refine .inr ⟨hia, by_contra fun hr => ?_⟩
      have h1 := (I.ex i hi hia hia (lt_of_le_of_ne (rk_le _ _) hr)).2
      obtain rfl : rr col i = k := rank_eq (M := v - 1 / 2) (p := (x i).2) ⟨by linarith, by linarith⟩ hown
      rcases lt_or_gt_of_ne hz2 with g | g
      · exact hr ((hdn g).1.trans I.rl)
      · linarith [hnew.2]
    refine ⟨I.put hi hy I.al I.ra (fun _ h _ => h) ⟨by linarith [hnew.1], by linarith [hnew.2]⟩ fun h1 _ h3 => ?_, .inr ?_⟩
    · rcases key with h | ⟨-, h⟩
      · exact absurd h h1
      · omega
    rw [hyi]
    have mem : ∀ {p : ℝ}, p = v - 1 / 2 - (palette col).card ∨ p = v - 1 / 2 - (palette col).card - 1 / 4 → p ∈ ends (v - (palette col).card + 1) := fun h => by
      unfold ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases h with h | h
      · exact .inl (by linarith)
      · exact .inr (.inl (by linarith))
    rcases lt_or_gt_of_ne hz2 with g | g
    · -- down: the rank read is the last one
      obtain ⟨e1, e2⟩ := hdn g
      have e1' : ((k : ℕ) : ℝ) = (palette col).card := by rw [e1]; exact rl'
      rw [e1'] at hown hnew hd e2
      have hlt : dnc ρ (v - (palette col).card + 1) (y' i).2 < dnc ρ (v - (palette col).card + 1) (x i).2 := by
        refine dnc_lt hρ (by linarith [hnew.1]) g ?_
        rw [← or_assoc] at hd
        exact hd.imp mem fun h => by rwa [abs_of_neg (by linarith), neg_sub] at h
      refine .inr ⟨fun hB => e2 (by rw [hB.2, rl']; ring), ?_⟩
      unfold F1
      rcases key with h | ⟨h, h'⟩
      · simp only [ite_eq_left h]
        rw [ite_eq_left (by linarith [hnew.2]), ite_eq_left (by linarith [hown.2])]; exact hlt
      · simp only [ite_eq_right h, ite_eq_left h']; exact hlt
    · -- up
      have hd' : (y' i).2 = v - k - 1 / 2 ∨ ρ ≤ (y' i).2 - (x i).2 := by
        rcases hd with h | h | h
        · exact .inl (by linarith)
        · linarith [hown.1]
        · right; rwa [abs_of_pos (by linarith)] at h
      have hub := ub_lt hρ k2 (by linarith [hnew.2]) g hd'
      by_cases hB : Bp col x l v
      · refine .inl ⟨hB, ?_⟩
        unfold F2
        rcases key with h | ⟨h, h'⟩
        · simp only [ite_eq_left h]; exact hub
        · simp only [ite_eq_right h, ite_eq_left h']
          have hk : ((k : ℕ) : ℝ) = (palette col).card := by exact_mod_cast le_antisymm k2 (h' ▸ k1)
          rw [hk] at hd' hnew
          exact upc_lt hρ (by linarith [hnew.2]) g (hd'.imp (fun h => mem (.inl (by linarith))) id)
      · refine .inr ⟨hB, ?_⟩
        have hk : k ≠ (palette col).card := fun h => hB ⟨h0, by rw [hup g (h.trans I.rl.symm), rl', h]; ring⟩
        have hk' : ((k : ℕ) : ℝ) + 1 ≤ (palette col).card := by exact_mod_cast lt_of_le_of_ne k2 hk
        unfold F1
        rcases key with h | ⟨-, h'⟩
        · simp only [ite_eq_left h]
          rw [ite_eq_right (by linarith [hnew.1]), ite_eq_right (by linarith [hown.1])]; exact hub
        · exact absurd (le_antisymm k2 (h' ▸ k1)) hk
  · -- a wrong call
    left
    obtain ⟨c1, c2, c3, -, c5⟩ := C.facts hi (by omega) k2 hs
    have k2' : ((k : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have o : Out (x l) (y l) (fun _ : Fin n => False) x := by
      rcases I.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨p, hp, t, t', t0, t1, t2, p1, -⟩
      · exact o
      · exact absurd h h0
      · exfalso
        have hr := (C.ray hp (t0.trans t1) t2 p1).1
        rw [c1] at hr
        have ht : t = 1 := by nlinarith [t0.trans t1]
        have h : x l = signalFor col x 0 v p := p1.trans (by rw [ht]; unfold onWay; ext <;> simp)
        obtain ⟨h1, h3⟩ := C.dec hi hp (by omega) k2 (rk_pos (mem_palette col p)) (rk_le _ _) hs h
        subst h1
        exact absurd h3 (ne_of_gt k1)
    refine ⟨I.put hi hy hi (by omega) (fun _ h _ => h) ⟨by linarith, z2.le.trans hfi.2⟩ fun _ h _ => absurd rfl h, h0, by rw [hl]; exact o, fun hx => ⟨c3.le, ?_⟩, c1.ge,
      fun _ => ⟨k, k1, k2, hs⟩⟩
    rw [hl]
    rcases I.hs hx with h | h | h | h
    · have := o.side; rw [h, mul_zero] at this; exact absurd this (lt_irrefl _)
    · rw [h]; exact c3.le
    · exact h
    · linarith

omit C in
/-- **How the leader leaves the lowest row**, by a move. -/
theorem bp_move (H : Mv x y x') (hB : Bp col x l v) : Bp col x' l v ∨ Low col x' y l v := by
  have rl' := I.rl'
  have kk := I.kk
  by_cases h : Bp col x' l v
  · exact .inl h
  have hy : (y l).2 ≤ v - rr col l - 1 / 2 := by
    rcases I.nu hB.1 with h | h
    · rw [← hB.2]; exact h
    · linarith [hB.2]
  exact .inr ⟨H.le hB.2.le hy, hy, h⟩

theorem low_move (H : Mv x y x') (hL : Low col x y l v) : Low col x' y l v := by
  obtain ⟨h1, h3, h4⟩ := hL
  have rl' := I.rl'
  have kk := I.kk
  refine ⟨H.le h1 h3, h3, fun hB => ?_⟩
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  rcases I.ld with (⟨-, o⟩ | ⟨h0, -⟩) | h
  · have := (o.move b0 b1).side
    rw [← hβ, hB.1, zero_mul] at this
    exact lt_irrefl _ this
  · have h5 : (x l).2 < v - rr col l - 1 / 2 := lt_of_le_of_ne h1 fun h => h4 ⟨h0, h⟩
    have h6 : (y l).2 ≤ (x l).2 := (I.nu h0).resolve_right fun h => by linarith
    linarith [H.le le_rfl h6, hB.2]
  · linarith [(Bt.ray_hm C h).1.1]

/-- On the lowest row or below it the leader does not get a higher target. -/
theorem lead_low (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hyl : y l = x l) (hy : ∀ j, j ≠ l → y' j = y j) (hρ : 0 < ρ)
    (hT : Turn col x l ρ (y' l)) (hL : Low col x y l v) : Low col x y' l v := by
  have L := I.lv C (.inl rfl)
  have rl' := I.rl'
  have kk := I.kk
  obtain ⟨h1, h3⟩ := I.lead C L hW hyl hy hρ hT
  refine ⟨hL.1, le_trans ?_ hL.1, hL.2.2⟩
  by_cases hS : Snd col x l
  swap
  · exact (h3 hS).1
  by_cases h0 : (x l).1 = 0
  · exact (h1.nu h0).resolve_right fun h => by linarith [hL.1]
  · obtain ⟨-, p, hp, t, t0, t1, ht⟩ := I.snd_off C L h0 hS
    linarith [(C.ray hp t0 t1 ht).2.1, hL.1]

end Bt

/-- **From `Served` to the state**, for a pending follower with its target anywhere below its right row and a leader of the last rank. -/
theorem bt_of {θ : ℝ} (C : Fix col x y e l) (I : Pe col x y l v a θ) (hS : Served col x y l v a) (hθ : 0 ≤ θ) (k3 : 3 ≤ (palette col).card)
    (hl : rr col l = (palette col).card) : Bt col x y l v a a := by
  obtain ⟨h0, hD, hle⟩ := hS
  have hwr := I.wr
  rw [row_eq] at hle hwr
  obtain ⟨j, j1, j2, -⟩ := SevenSpanOdd.fourth C.hn l a a
  obtain ⟨d1, d3⟩ := I.dp ⟨j, ⟨j1, j2⟩, .inl (hD j j1 j2)⟩ (by rw [h0, abs_zero]; norm_num)
  have hya := I.ba.fo a I.al
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast k3
  have rk : ∀ j, ((rr col j : ℕ) : ℝ) ≤ (palette col).card := fun j => by exact_mod_cast rk_le _ _
  have lo : ∀ j, j ≠ l → j ≠ a → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2 := fun j j1 j2 => by
    have := hD j j1 j2
    exact ⟨this.1, by rw [this.2, row_eq]⟩
  have hra : rr col a < (palette col).card := by
    have : ((rr col a : ℕ) : ℝ) < (palette col).card := by linarith [hya.1]
    exact_mod_cast this
  have rgx : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    by_cases h : j = a
    · rw [h]; exact ⟨by linarith [hya.1, hya.2.1], hle⟩
    · rw [(lo j hj h).2]; exact ⟨by linarith [rk j], le_rfl⟩
  have rgy : ∀ j, j ≠ l → v - (palette col).card - 3 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - rr col j - 1 / 2 := fun j hj => by
    by_cases h : j = a
    · rw [h]; exact ⟨by linarith [hya.1], by linarith⟩
    · rw [(lo j hj h).1]; exact rgx j hj
  have xl := I.ba.xl
  have yl := I.ba.yl
  have hG : (y l).1 = 0 ∨ (y l).2 ≤ (x l).2 := by
    rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 h
    · right
      have c4 := (C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl).2.2.2.1
      have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [h1]; unfold onWay; simp only; ring
      have ht : t = 0 := by rw [h0] at e1; exact (mul_eq_zero.1 e1.symm).resolve_right c4
      have e2 : (x l).2 = v := by rw [h1, ht]; unfold onWay; simp
      rw [e2]; exact yl.2
    · exact h.imp_right le_of_eq
  refine ⟨k3, hl, I.al, hra, I.al, hra, fun j j1 j2 _ _ => lo j j1 j2, rgx, rgy, ⟨by linarith, xl.2⟩, ⟨by linarith, yl.2⟩, fun hp => ?_,
    fun _ => .inr (.inr (.inl d3)), fun _ => .inr d1, .inl (.inr ⟨h0, hG⟩)⟩
  rcases I.ba.bk hp with h | ⟨h, -⟩ | ⟨-, -, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨h, by linarith⟩)
  · linarith

end states

/-! ## Runs -/

section runs

open SevenOddHeld (look_turn event Going)
open SevenOddEnter (Soon NearRow Held Entry rests_of_units near_of_close)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe)
open SevenOddShort (count)
open SevenOddFresh (Left LooseMany)
open SevenOddMany (Handled LeftMany LooseLast)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l i j a q : Fin w.1.n} {s T t t₁ : ℕ}

/-- The state at time `t` is `Bt`. -/
abbrev BtAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a q : Fin w.1.n) (t : ℕ) : Prop := Bt w.1.col (plc r α c t) (tgt r α c t) l v a q

/-- The state at time `t` is `Wq`. -/
abbrev WqAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a q : Fin w.1.n) (t : ℕ) : Prop := Wq w.1.col (plc r α c t) (tgt r α c t) l v a q

/-- **One event after a wrong call.** -/
theorem wq_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : WqAt r α c v l a q t) : WqAt r α c v l a q (t + 1) ∧ ∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
      (i = q ∧ dg (δ / α) v (palette w.1.col).card (tgt r α c (t + 1) i).2 < dg (δ / α) v (palette w.1.col).card (tgt r α c t i).2) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · unfold WqAt
    rw [h1] at C' ⊢
    exact ⟨I.move C h3 C', fun _ _ => .inl rfl⟩
  · unfold WqAt
    rw [h3]
    by_cases hi : i = l
    · subst hi
      exact ⟨I.lead C hW h1 h4 hρ hT, fun j hj => .inl (h4 j hj)⟩
    · obtain ⟨h, h'⟩ := I.foll C hW hi h1 h4 hρ hT
      refine ⟨h, fun j hj => ?_⟩
      by_cases hji : j = i
      · rw [hji]; exact h'
      · exact .inl (h4 j hji)

/-- **One event before a wrong call.** -/
theorem bt_step (G : Going r α c v e l (fun j => j ≠ l) s T) (ht : s ≤ t) (hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
    (I : BtAt r α c v l a a t) : (∃ q, WqAt r α c v l a q (t + 1)) ∨ (BtAt r α c v l a a (t + 1) ∧
      (∀ i, i ≠ l → tgt r α c (t + 1) i = tgt r α c t i ∨
        (Bp w.1.col (plc r α c t) l v ∧ F2 w.1.col (δ / α) v a i (tgt r α c (t + 1) i).2 < F2 w.1.col (δ / α) v a i (tgt r α c t i).2) ∨
        (¬ Bp w.1.col (plc r α c t) l v ∧ F1 w.1.col (δ / α) v a i (tgt r α c (t + 1) i).2 < F1 w.1.col (δ / α) v a i (tgt r α c t i).2)) ∧
      (Bp w.1.col (plc r α c t) l v → Bp w.1.col (plc r α c (t + 1)) l v ∨ Low w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v) ∧
      (Low w.1.col (plc r α c t) (tgt r α c t) l v → Low w.1.col (plc r α c (t + 1)) (tgt r α c (t + 1)) l v)) := by
  have C := G.fix ht
  have C' := G.fix (t := t + 1) (by omega)
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  rcases event G.pos G.adm G.n5 G.two (G.stay t ht) with ⟨h1, h3⟩ | ⟨i, h1, h3, h4, hT⟩
  · right
    unfold BtAt
    rw [h1] at C' ⊢
    exact ⟨Bt.move I C h3 C', fun _ _ => .inl rfl, I.bp_move h3, I.low_move C h3⟩
  · unfold BtAt WqAt
    rw [h3]
    by_cases hi : i = l
    · subst hi
      exact .inr ⟨(Bt.lead I C (I.lv C (.inl rfl)) hW h1 h4 hρ hT).1, fun j hj => .inl (h4 j hj), .inl, I.lead_low C hW h1 h4 hρ hT⟩
    have hl := h4 l (Ne.symm hi)
    rcases I.foll C hW hi h1 h4 hρ hT with h | ⟨h, h'⟩
    · exact .inl ⟨i, h⟩
    refine .inr ⟨h, fun j hj => ?_, .inl, fun h => ⟨h.1, by rw [hl]; exact h.2.1, h.2.2⟩⟩
    by_cases hji : j = i
    · rw [hji]; exact h'
    · exact .inl (h4 j hji)

section after

variable (G : Going r α c v e l (fun j => j ≠ l) s T)
  (H : ∀ t, s ≤ t → t ≤ T → ∀ q, BtAt r α c v l a q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h)
include G H

/-- **After a wrong call such a run has fewer than `2 (n cap + 1)` epochs.** -/
theorem wq_short (I : WqAt r α c v l a q s) (hE : r.EpochsBetween (2 * (w.1.n * cap (δ / α) + 1)) s T) : False := by
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have at_ : ∀ {t}, s ≤ t → t ≤ T → WqAt r α c v l a q t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih => exact fun h3 => (wq_step G h1 (H t h1 (by omega) q (ih (by omega)).b).2 (ih (by omega))).1
  refine count G (fun p p1 p2 => (H p p1 p2 q (at_ p1 p2).b).1) (fun i => if i = q then dg (δ / α) v (palette w.1.col).card else fun _ => 0)
    (fun p p1 p2 i hi => ?_) (w.1.n * cap (δ / α)) s le_rfl ?_ hE
  · rcases (wq_step G p1 (H p p1 p2.le q (at_ p1 p2.le).b).2 (at_ p1 p2.le)).2 i hi with h | ⟨h, h'⟩
    · exact .inl h
    · right; simpa only [ite_eq_left h] using h'
  · rw [Finset.sum_eq_single q]
    · rw [ite_eq_right I.b.ql, ite_eq_left rfl]
      have h1 := (I.b.fy q I.b.ql).2
      have h3 := rr_one w.1.col q
      exact dg_le hρ (two_colours_le w) (by have := I.b.k3; omega) (by linarith)
    · intro i _ hi
      by_cases hl : i = l
      · rw [ite_eq_left hl]
      · rw [ite_eq_right hl, ite_eq_right hi]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **From the state `Bt` with `a` alone such a run has fewer than `8 (2 n cap + 1)` epochs.** -/
theorem bt_short (I : BtAt r α c v l a a s) (hE : r.EpochsBetween (8 * (2 * (w.1.n * cap (δ / α)) + 1)) s T) : False := by
  set N := w.1.n * cap (δ / α) with hN
  obtain ⟨q₁, e1, hE⟩ := epochs_add (2 * (2 * N + 1)) (b := 6 * (2 * N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₂, e2, hE⟩ := epochs_add (2 * (2 * N + 1)) (b := 4 * (2 * N + 1)) (epochs_fewer hE (by omega))
  obtain ⟨q₃, e3, e4⟩ := epochs_add (2 * (2 * N + 1)) (b := 2 * (2 * N + 1)) (epochs_fewer hE (by omega))
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  have l3 := epochs_le e3
  have l4 := epochs_le e4
  have hρ : 0 < δ / α := div_pos G.pos (G.stay s le_rfl).1
  have cut : ∀ {s₁ T₁ : ℕ}, s ≤ s₁ → T₁ ≤ T → Going r α c v e l (fun j => j ≠ l) s₁ T₁ := fun {s₁ T₁} h1 h3 =>
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun t ht => G.stay t (h1.trans ht), (G.fix h1).hl, G.crew, fun t t1 t2 B => G.goes t (h1.trans t1) (t2.trans h3) B⟩
  by_cases hd : ∃ t, s ≤ t ∧ t ≤ q₃ ∧ ∃ q, WqAt r α c v l a q t
  · obtain ⟨t, t1, t2, q, W⟩ := hd
    exact wq_short (cut (T₁ := T) t1 le_rfl) (fun p p1 p2 => H p (by omega) p2) W (epochs_earlier t2 (epochs_fewer e4 (by omega)))
  push Not at hd
  have at_ : ∀ {t}, s ≤ t → t ≤ q₃ → BtAt r α c v l a a t := fun {t} h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => I
    | succ t h1 ih =>
      intro h3
      have J := ih (by omega)
      exact ((bt_step G h1 (H t h1 (by omega) a J).2 J).resolve_left fun ⟨q, W⟩ => hd (t + 1) (by omega) h3 q W).1
  have rest : ∀ t, s ≤ t → t ≤ q₃ → tgt r α c t ≠ plc r α c t := fun t t1 t2 => (H t t1 (by omega) a (at_ t1 t2)).1
  have st := fun {t : ℕ} (t1 : s ≤ t) (t2 : t < q₃) =>
    ((bt_step G t1 (H t t1 (by omega) a (at_ t1 t2.le)).2 (at_ t1 t2.le)).resolve_left fun ⟨q, W⟩ => hd (t + 1) (by omega) t2 q W).2
  -- the numbers at the beginning of a stretch
  have cp : ∀ (f : Fin w.1.n → ℝ → ℕ), (∀ i p, f i p ≤ F1 w.1.col (δ / α) v a i p ∨ f i p ≤ F2 w.1.col (δ / α) v a i p) → ∀ t, s ≤ t → t ≤ q₃ →
      (∑ i, if i = l then 0 else f i (tgt r α c t i).2) ≤ 2 * N := fun f hf t t1 t2 => by
    calc _ ≤ ∑ i : Fin w.1.n, (cap (δ / α) + if i = a then w.1.n * cap (δ / α) else 0) := Finset.sum_le_sum fun i _ => by
          by_cases hi : i = l
          · rw [ite_eq_left hi]; exact Nat.zero_le _
          rw [ite_eq_right hi]
          have J := at_ t1 t2
          obtain ⟨h1, h3⟩ := f_le (a := a) hρ (two_colours_le w) J.k3 (J.fy i hi)
          exact (hf i _).elim (fun h => h.trans h1) fun h => h.trans h3
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq' Finset.univ a,
            ite_eq_left (Finset.mem_univ a)]
          omega
  -- first stretch: the leader is not on the lowest row
  have hx : ∃ t, s ≤ t ∧ t ≤ q₁ ∧ Bp w.1.col (plc r α c t) l v := by
    by_contra hno
    push Not at hno
    refine count (cut (T₁ := q₁) le_rfl (by omega)) (fun p p1 p2 => rest p p1 (by omega)) (F1 w.1.col (δ / α) v a) (fun p p1 p2 i hi => ?_) (2 * N) s le_rfl
      (cp _ (fun _ _ => .inl le_rfl) s le_rfl (by omega)) e1
    rcases (st p1 (by omega)).1 i hi with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl h
    · exact absurd h (hno p p1 p2.le)
    · exact .inr h
  obtain ⟨t, t1, t2, hB⟩ := hx
  -- second stretch: it is on this row
  have hy : ∃ p, t ≤ p ∧ p ≤ q₂ ∧ Low w.1.col (plc r α c p) (tgt r α c p) l v := by
    by_contra hno
    push Not at hno
    have on : ∀ p, t ≤ p → p ≤ q₂ → Bp w.1.col (plc r α c p) l v := fun p p1 => by
      induction p, p1 using Nat.le_induction with
      | base => exact fun _ => hB
      | succ p p1 ih => exact fun p2 => ((st (t := p) (by omega) (by omega)).2.1 (ih (by omega))).resolve_right (hno (p + 1) (by omega) p2)
    refine count (cut (T₁ := q₂) t1 (by omega)) (fun p p1 p2 => rest p (by omega) (by omega)) (F2 w.1.col (δ / α) v a)
      (fun p p1 p2 i hi => ?_) (2 * N) t le_rfl (cp _ (fun _ _ => .inr le_rfl) t t1 (by omega)) (epochs_earlier t2 e2)
    rcases (st (t := p) (by omega) (by omega)).1 i hi with h | ⟨-, h⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (on p p1 p2.le) h
  -- third stretch: it has left this row
  obtain ⟨p, p1, p2, hL⟩ := hy
  have low : ∀ q, p ≤ q → q ≤ q₃ → Low w.1.col (plc r α c q) (tgt r α c q) l v := fun q h1 => by
    induction q, h1 using Nat.le_induction with
    | base => exact fun _ => hL
    | succ q h1 ih => exact fun h3 => (st (t := q) (by omega) (by omega)).2.2 (ih (by omega))
  refine count (cut (s₁ := p) (T₁ := q₃) (by omega) l4) (fun q h1 h3 => rest q (by omega) h3) (F1 w.1.col (δ / α) v a) (fun q h1 h3 i hi => ?_) (2 * N) p le_rfl
    (cp _ (fun _ _ => .inl le_rfl) p (by omega) (by omega)) (epochs_earlier p2 e3)
  rcases (st (t := q) (by omega) (by omega)).1 i hi with h | ⟨h, -⟩ | ⟨-, h⟩
  · exact .inl h
  · exact absurd h (low q h1 h3.le).2.2
  · exact .inr h

end after

/-- The number of epochs for `n` robots and `ρ = δ / α`; `cap ρ = ⌊5 / (4 ρ)⌋ + 4`. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 6 + 8 * (2 * (n * cap ρ) + 1)

theorem time_mono (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : time n ρ ≤ SevenOddEqual.time n ρ := by
  have h : cap ρ ≤ SevenOddEqual.top ρ := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
  have := Nat.mul_le_mul_left n h
  unfold time SevenOddEqual.time SevenOddEqual.Nn
  omega

/-- A state `Bt` of a start that is not over soon is not at rest and no complete break. -/
theorem goes_of (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hα : 0 < α) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hno : ¬ Soon r α c (ρ * α) s T) (h1 : s ≤ t)
    (h3 : t ≤ T) (S : BtAt r α c v l a q t) : tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN : NearRow r α (ρ * α) t := near_of_close (c := c) hα fun i => by
    change |(plc r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    have key : ∀ {z : ℝ}, v - 3 * (palette w.1.col).card - 11 / 4 ≤ z → z ≤ v → |z - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 :=
      fun h1 h3 => abs_le.2 ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
    · have := rr_one w.1.col i
      have a1 := S.fx i hi
      have a3 := S.fy i hi
      exact ⟨key (by linarith [a1.1]) (by linarith [a1.2]), key (by linarith [a3.1]) (by linarith [a3.2])⟩
  exact ⟨fun h => hno ⟨t, h1, h3, .inr (rests_of_units (c := c) C.ho hα h), hN⟩, fun h => hno ⟨t, h1, h3, .inl (.inr (.inl (S.settled C h))), hN⟩⟩

/-- **From the states of this file** the start is over or all robots rest within `8 (2 n cap + 1)` epochs, near the level. -/
theorem bt_soon (G : Going r α c v e l (fun j => j ≠ l) s T) (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (I : BtAt r α c v l a a s ∨ WqAt r α c v l a q s)
    (hE : r.EpochsBetween (8 * (2 * (w.1.n * cap (δ / α)) + 1)) s T) : Soon r α c (ρ * α) s T := by
  by_contra hno
  have H : ∀ t, s ≤ t → t ≤ T → ∀ q, BtAt r α c v l a q t → tgt r α c t ≠ plc r α c t ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h :=
    fun t h1 h3 q S => goes_of (G.fix h1) (G.stay s le_rfl).1 hρ hno h1 h3 S
  rcases I with I | I
  · exact bt_short G H I hE
  · exact wq_short G H I (epochs_fewer hE (by omega))

/-- **Items (1) and (2): one wrong call is pending and the leader has the last rank**, three colours or more, any odd `n ≥ 5`, any rank of the called follower `a`, its target anywhere below
its right row and not below the lowest row: within `time n (δ / α)` epochs the start is over or all robots rest, near the old row.  For `a` of the last rank
the hypothesis `hw` cannot hold, since its right row is the lowest row. -/
theorem pending_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (k3 : 3 ≤ (palette w.1.col).card)
    (hL : rr w.1.col l = (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (ρ * α) s T := by
  have h2 : ∃ i j, w.1.col i ≠ w.1.col j := by
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.1 (show 1 < (palette w.1.col).card by omega)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hd
    exact ⟨i, j, hcd⟩
  by_contra hno
  obtain ⟨q, e1, e2⟩ := epochs_add 6 (b := 8 * (2 * (w.1.n * cap (δ / α)) + 1)) hE
  have l1 := epochs_le e1
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 0) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ hal hrest le_rfl ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩ hno
  have hS : ∃ t, s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s q :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) hal I e1
  obtain ⟨t, t1, t2, J, hS⟩ := hS
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun p hp => G.stay p (by omega), (G.fix t1).hl, G.crew, fun p p1 p2 B => G.goes p (by omega) p2 B⟩
  obtain ⟨u, u1, u2, h⟩ := bt_soon (q := a) G' hρ (.inl (bt_of (G.fix t1) J hS le_rfl k3 hL)) (epochs_earlier t2 e2)
  exact hno ⟨u, by omega, u2, h⟩

/-! ## What is left of `LooseMany` -/

/-- **A state of this file**, under some level: the leader has the last rank, and at most two followers are off their rows, besides those of the last rank. -/
def HandledLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ v a, BtAt r α c v l a a t ∨ ∃ q, WqAt r α c v l a q t

/-- **The states that are left for three colours or more**: those of `SevenOddFresh.Left`, and neither `SevenOddMany.Handled` nor `HandledLast`.  The second kind of `SevenOddMany.LeftMany`, one
pending follower and a leader of the last rank, is gone. -/
def LeftSome (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  Left r α c l t ∧ ¬ Handled r α c l t ∧ ¬ HandledLast r α c l t

theorem LeftSome.many (h : LeftSome r α c l t) : LeftMany r α c l t := ⟨.inl h.1, h.2.1⟩

/-- **From a state that is not `LeftSome`** the start is over or all robots rest within `SevenOddEqual.time n (δ / α)` epochs, three colours or more. -/
theorem soon_or_left (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (k3 : 3 ≤ (palette w.1.col).card) (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (H : ¬ LeftSome r α c l s)
    (hE : r.EpochsBetween (SevenOddEqual.time w.1.n (δ / α)) s T) : ∃ Y, Soon r α c Y s T := by
  have hv : ∀ v : ℝ, v ≤ v ∧ v ≤ v + 1 / 4 := fun v => ⟨le_rfl, by linarith⟩
  have hE' := epochs_fewer hE (time_mono w.1.n (div_pos hδ hFr.1))
  by_cases hh : HandledLast r α c l s
  · obtain ⟨v, a, I⟩ := hh
    obtain ⟨hα, e, he⟩ := id hFr
    by_contra hno
    push Not at hno
    -- a run that is not over soon satisfies `Going`
    have st : ∀ t ≥ s, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
    have fx : ∀ t ≥ s, Fix w.1.col (plc r α c t) (tgt r α c t) e l := fun t t1 =>
      ⟨ho, hn, h2, w.2.2.2, fun j => ((st t t1).2 j).1, fun j => ((st t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (st t t1) hl⟩
    have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
    have G : Going r α c v e l (fun j => j ≠ l) s T := ⟨hδ, hr, hn, ho, h2, st, hl, SevenOddPending.crew_all hn h2 w.2.2.2 l, fun t t1 t2 B => by
      have hN : NearRow r α (v * α) t := near_of_close (c := c) hα fun i => by
        change |(plc r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c t i).2 - v| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
        rw [abs_le, abs_le]
        by_cases hi : i = l
        · rw [hi]
          obtain ⟨a1, a2⟩ := B.xl
          obtain ⟨b1, b2⟩ := B.yl
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · obtain ⟨a1, a2, a3⟩ := B.fo i hi
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact ⟨fun h => hno _ ⟨t, t1, t2, .inr (rests_of_units (c := c) ho hα h), hN⟩,
        fun h => hno _ ⟨t, t1, t2, .inl (.inr (.inl (B.settled (fx t t1) h))), hN⟩⟩⟩
    have hE'' := epochs_fewer hE' (show 8 * (2 * (w.1.n * cap (δ / α)) + 1) ≤ time w.1.n (δ / α) by unfold time; omega)
    rcases I with I | ⟨q, I⟩
    · exact hno _ (bt_soon (q := a) G (hv v) (.inl I) hE'')
    · exact hno _ (bt_soon G (hv v) (.inr I) hE'')
  · by_cases hc : SevenOddFresh.Called r α c l s ∧ rr w.1.col l = (palette w.1.col).card
    · obtain ⟨⟨v, a, hal, hSr, hrest, hw⟩, hL⟩ := hc
      exact ⟨_, pending_last hδ hr ho hn k3 hL hFr hl hSr (hv v) hal hrest hw hE'⟩
    · exact SevenOddMany.soon_or_left hδ hr ho hn h2 hFr hl (fun h => H ⟨h.1.resolve_right hc, h.2, hh⟩) hE

/-- **`LooseMany` only for runs that stay in the states `LeftSome`** (STATED ONLY). -/
def LooseSome : Prop := ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) → 3 ≤ (palette w.1.col).card →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s →
  (∀ i, r.posAt s i 1 / α = ρ) → s ≤ t₁ → Held r α c ρ s t₁ l →
  (∀ t₀, s ≤ t₀ → t₀ ≤ t₁ → SevenRowRest.Dropped r α c ρ t₀ → ¬ SevenOddHeld.Crowd r α c ρ t₀) → ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T →
  (∀ t, t₁ ≤ t → t ≤ T → LeftSome r α c l t) → ∃ Y, Soon r α c Y s T

/-- **Item (3), the sharper reduction**: `LooseMany` holds if and only if `LooseSome` holds. -/
theorem many_iff_some : LooseMany ↔ LooseSome := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT _ => h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT⟩
  rintro ⟨K, h⟩
  refine ⟨K + 252, fun δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  by_cases hx : ∃ t, t₁ ≤ t ∧ t ≤ u ∧ ¬ LeftSome r α c l t
  · obtain ⟨t, t1, t2, hc⟩ := hx
    have hst : s ≤ t := hs.trans t1
    obtain ⟨e, hce⟩ := SevenRowRest.cells_run hδ hr hn h2 hE.framed
    have hl : Leads (plc r α c t) 0 l := Settle.same_lead hn (hce s le_rfl) (hce t hst) hH.lead
    obtain ⟨Y, q, q1, q2, h⟩ := soon_or_left hδ hr ho hn h2 h3 (p2_frame δ hδ w r hr hn h2 α c s hE.framed t hst) hl hc
      (epochs_earlier t2 (epochs_fewer e2 (SevenOddEqual.time_le hδ hE.framed.1 hn hE.size)))
    exact ⟨Y, q, hst.trans q1, q2, h⟩
  · push Not at hx
    obtain ⟨Y, q, q1, q2, h⟩ := h δ hδ w hn ho h2 h3 r hr α c ρ s t₁ l hE hρ hs hH hC u e1 hx
    exact ⟨Y, q, q1, q2.trans l2, h⟩

/-- `SevenOddMany.LooseLast` and `LooseSome` are the same open statement. -/
theorem last_iff_some : LooseLast ↔ LooseSome := SevenOddMany.many_iff.symm.trans many_iff_some

/-- **Every odd team separates under our program, if `SevenOddFresh.LooseLeft` and `LooseSome` hold.** -/
theorem separates_of_some (h : SevenOddFresh.LooseLeft) (h' : LooseSome) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, Odd w.1.n →
    (modelAt δ).Solves program w ∧ ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (C * epochs δ w.1) :=
  SevenOddFresh.separates_of_left h (many_iff_some.2 h')

end runs

end SevenOddBottom

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
