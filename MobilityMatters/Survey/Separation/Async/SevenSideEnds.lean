module

public import MobilityMatters.Survey.Separation.Async.SevenCalledEnds

@[expose] public section

/-!
# Seventh revision for `separation/async`: `SideEnds`, a leader off the middle column, for odd `n`

Hub task 7192.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenCalledEnds.SideEnds` is neither proved nor refuted here without a hypothesis.**  It is proved from `LevelEnds` (open, task
7191) and one new statement, `ServedEnds` (open).  Both are about a leader **on** the middle column; off the column nothing
is left.  Everything is for odd `n`; `a` is the follower next to the middle on the side of the leader.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188: off the middle column, all followers but `a` within `1/10` below the row: a sound view has them all on one height `Ξ`, and the leader is on the ray to the signal point for `a` | `SevenSideEnds.sound_spot`, `sound_leader` | PROVED |
| ours: in such a state a *Look* of a follower leaves it in place, or it is `a` and the leader is exactly at a signal point for `a` | `SevenSideEnds.spot_follower` | PROVED |
| ours: after a sound view the leader stays on this ray, or goes back to `(0, Ξ)` | `SevenSideEnds.ray_look` | PROVED |
| ours: one event keeps the state (`Side`), or the leader has come to its base (`Came`) | `SevenSideEnds.look_out`, `side_next` | PROVED |
| ours: a good *Look* while the others rest and `a` is `Tame` ends the start: a clean state, or a homecoming that nothing spoils | `SevenSideEnds.good_over`, `done_of_good` | PROVED |
| ours: from `Side`, `4 + M` epochs, `3 N + 2 ≤ M`: the start is over near the row, or the leader has come to its base and `M` epochs are left | `SevenSideEnds.side_over` | PROVED |
| ours: from the base, if the target of `a` is not lower than `1/10` below the row: over near the row, or `Halted` | `SevenSideEnds.came_ends` | PROVED |
| ours: from `Dropped` off the column, `99 epochs + M` epochs: over near the row, or `Halted` or `Served` with `M` epochs left | `SevenSideEnds.dropped_ends` | PROVED |
| ours: from `Served` the start is over | `SevenSideEnds.ServedEnds` | STATED ONLY, **OPEN** |
| ours, task 7182 | `SideEnds` by `SevenSideEnds.sideEnds_of` | PROVED (CONDITIONAL: `LevelEnds`, `ServedEnds`) |
| ours, S5 for all odd `n` | `RowOverFor Odd` by `SevenSideEnds.rowOver_odd_of_served` | PROVED (CONDITIONAL: `LevelEnds`, `ServedEnds`) |

`N` is a number of least moves with `3 κ + 3 ≤ N min (δ/α) (1/10)`, `κ` the number of colours; `epochs` is `epochs δ w`.
`dropped_ends` does not need the hypothesis of `SideEnds` that the leader has a good *Look*.

## Why

Off the middle column the two or more followers on the other side of the middle stay high.  So a view is sound only
under their common height, and the nearest of them is not served; hence only `a` is served, and only `a` is ever called, also by
a leader that passes a signal point, perhaps for a wrong colour.

* After one epoch all followers but `a` rest for ever, so `Ξ` does not change any more.
* After two epochs the leader has no target from an older height.
* After three epochs `a` is `Tame`: it rests, or the leader is exactly at the signal point by which it was called, or the leader
  is below `Ξ` and more than `1/3` from `(0, Ξ)`.  A breaking leader that leaves the signal point only moves away.
* In the fourth epoch the leader looks.  A good view ends the start.  Else it breaks, and then either it has no good view any
  more (`beside_ends`, `far_ends`), or its first good view ends the start.

Before that a sound view or a homecoming can lead the leader to its base.  This is the only way out, and there the two rests begin.

## What is left (a flat list)

1. `ServedEnds`: the leader has come to rest on its base while the target of `a` is more than `1/10` below the row: `a` is
   served, or it was called, perhaps for a wrong colour, and has not gone down yet.  Old targets of the others, at most `1/10` below
   the row, may be pending.  `LevelEnds` does not cover this: there all targets are at most `1/10` below the row.
2. `LevelEnds` (task 7191).
3. Even `n`: nothing is proved here.

`ServedEnds` speaks about all states of its kind, also those that no run may reach, so a refutation of it would not by itself
refute `SideEnds` or `RowOver`.

## Search: evidence, not a proof

Own C++ program with the literal rule (that of task 7172), a beam search, **doubles, tolerance `10⁻⁷`, not exact arithmetic**,
about 9 CPU-minutes, at most 60 events deep, so runs were cut off.

* **States `Dropped` with the leader off the column**, random pending moves, `n = 5, 7` with two colours, `n = 7, 9` with three:
  2968 starts, no loop, lowest target `8.6` below the row for two colours (the statement allows `9`).
* **Planted states `Served`**, the same sizes: 8662 starts, no loop, lowest target `8.6` for two and `11.6` for three colours (the
  statement allows `9` and `12`).
* **Control**: from the start of `SevenPhi.bad_run` the same program finds the rise of `phi` by `2`.
* **Not searched**: `n > 9`, more than three colours.  By hand: a homecoming while `a` has a deep target pending needs a signal
  angle so small that `n κ` is large, so none of these searches can see that case.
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

namespace SevenSideEnds

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd)
open SevenRow (Mode Close offs_mid abs_mix)
open SevenRowRest (Far Beside Dropped)
open Six.Service (InOrder)

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ q : ℝ} {κ : ℕ} {l a i f g : Fin n}
  {col : Fin n → Fin m}

/-! ## Views while the leader is beside the middle column -/

theorem foll_of {u : ℝ} (h : Inner n u) : Foll n u := fun b hb hN => h b hb (wide_of_near hN)

theorem onCol_of (hn : 5 ≤ n) (hc : Cells x e) (h : Inner n (x f).1) : OnCol n (x f).1 := ⟨e f, (e f).isLt, inner_at hn hc h⟩

theorem same_col (hn : 5 ≤ n) (hc : Cells x e) (hf : Inner n (x f).1) (hg : Inner n (x g).1) (h : (x f).1 = (x g).1) : f = g := by
  rw [inner_at hn hc hf, inner_at hn hc hg] at h
  have : ((e f : ℕ) : ℝ) = (e g : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

theorem own_zero (u : ℝ) : Own 0 u := by show 0 ≤ u * 0; rw [mul_zero]

theorem col_far (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) : 1 ≤ |u| := by
  obtain ⟨i, s, hi, -, hs, rfl⟩ := col_offset ((base_odd ho).2 rfl) hu (own_zero _) hf
  have hi : (1 : ℝ) ≤ i := by exact_mod_cast hi
  rcases hs with rfl | rfl
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- A signal point tells its row, its column and its rank. -/
theorem sig_same (ho : Odd n) {u u' Ξ Ξ' : ℝ} (hu : OnCol n u) (hf : Foll n u) (hu' : OnCol n u') (hf' : Foll n u') {k k' : ℕ}
    (h1 : 1 ≤ k) (h2 : k ≤ κ) (h1' : 1 ≤ k') (h2' : k' ≤ κ) (h : sig n κ 0 Ξ u k = sig n κ 0 Ξ' u' k') :
    Ξ = Ξ' ∧ u = u' ∧ k = k' := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨i, s, hi, hin, hs, e1⟩ := col_offset hb hu (own_zero _) hf
  obtain ⟨i', s', hi', hin', hs', e1'⟩ := col_offset hb hu' (own_zero _) hf'
  rw [e1, e1'] at h
  obtain ⟨c1, rfl, rfl, c4⟩ := p4_decode n κ 0 Ξ Ξ' i i' k k' s s' hi hi' hin hin' h1 h2 h1' h2' hs hs' h
  exact ⟨c1, e1.trans e1'.symm, c4⟩

theorem sig_up (κ : ℕ) (Ξ u v : ℝ) (k : ℕ) : sig n κ 0 (Ξ + v) u k = ((sig n κ 0 Ξ u k).1, (sig n κ 0 Ξ u k).2 + v) := by
  unfold sig; exact Prod.ext rfl (by simp only; ring)

/-- A point of the ray to a signal point is within `1/3` of the base, and exactly `1/3` away only at the signal point. -/
theorem ray_sq (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ κ) (Ξ s : ℝ) :
    (onWay 0 Ξ (sig n κ 0 Ξ u k) s).1 ^ 2 + ((onWay 0 Ξ (sig n κ 0 Ξ u k) s).2 - Ξ) ^ 2 = s ^ 2 / 9 := by
  have h := (SevenRow.sig_circle ho hu hf h1 h2 Ξ).1
  unfold onWay
  simp only
  linear_combination s ^ 2 * h

theorem one_of_sq {s : ℝ} (h0 : 0 < s) (h : s ^ 2 / 9 = 1 / 9) : s = 1 := by nlinarith

/-- **The places while the leader is beside the middle column**, for odd `n`: `a` is the follower next to the middle on the
side of the leader; all other followers are at most `1/10` below the row `ρ`, and nobody is above it. -/
structure Spot (x : Fin n → ℝ × ℝ) (ρ : ℝ) (a l : Fin n) : Prop where
  lead : Leads x 0 l
  inn : Inner n (x a).1
  one : |(x a).1| = 1
  side : 0 < (x a).1 * (x l).1
  low : (x l).2 ≤ ρ
  band : ∀ f, Inner n (x f).1 → f ≠ a → ρ - 1 / 10 ≤ (x f).2 ∧ (x f).2 ≤ ρ

theorem Spot.off (h : Spot x ρ a l) : (x l).1 ≠ 0 := right_ne_zero_of_mul h.side.ne'

/-- The follower next to the middle on the other side. -/
theorem mirror (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (ha : Inner n (x a).1) (h1 : |(x a).1| = 1) :
    ∃ b, Inner n (x b).1 ∧ (x b).1 = -(x a).1 := by
  have e1 := inner_at hn hc ha
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hlt := (e a).isLt
  have ck : ((n - 1 - (e a : ℕ) : ℕ) : ℝ) = n - 1 - (e a : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have e2 : ((n - 1 - (e a : ℕ) : ℕ) : ℝ) - half n = -(x a).1 := by rw [ck, e1, hh]; ring
  have hin : Inner n (x (e.symm ⟨n - 1 - (e a : ℕ), by omega⟩)).1 := by
    refine (inner_iff hn hc).2 fun hb => ?_
    rw [Equiv.apply_symm_apply] at hb
    have := (base_odd ho).1 hb
    have : (x a).1 = 0 := by linarith
    rw [this, abs_zero] at h1
    norm_num at h1
  exact ⟨_, hin, by rw [inner_at hn hc hin, Equiv.apply_symm_apply]; exact e2⟩

/-- **A sound view beside the middle column**, whatever the colours of the leaders are: all followers except `a` are on one
height `Ξ`, and the leader is on the ray to the signal point for `a`. -/
theorem sound_spot (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Spot x ρ a l) {K : Finset (Fin m)} {S : GridView m} {v : ℝ}
    (hK : ∀ q ∈ S, q.2 ∈ K) (hS : ∀ q ∈ S, ∃ j, q.1 = ((x j).1, (x j).2 - v))
    (hS' : ∀ j, ∃ c, (((x j).1, (x j).2 - v), c) ∈ S) (hs : Sound n K S) :
    Near (x l).1 0 ∧ ∃ Ξ, (∀ f, Inner n (x f).1 → f ≠ a → (x f).2 = Ξ) ∧ ∃ c, (((x a).1, (x a).2 - v), c) ∈ S ∧
      ∃ s, 0 < s ∧ s ≤ 1 ∧ x l = onWay 0 Ξ (sig n K.card 0 Ξ (x a).1 (rk K c)) s ∧
        ((x a).2 = Ξ ∨ (x a).2 = row Ξ (rk K c) ∨ s = 1 ∧ row Ξ (rk K c) < (x a).2 ∧ (x a).2 < Ξ) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have l0 := h.off
  obtain ⟨hnear, Ξ, hs⟩ := hs
  obtain ⟨cl, hcl⟩ := hS' l
  have near : Near (x l).1 0 := (hnear 0 hb _ hcl h.lead.2).1
  refine ⟨near, Ξ + v, ?_⟩
  -- a follower of the view is a follower
  have back : ∀ q ∈ S, Foll n q.1.1 → ∃ j, Inner n (x j).1 ∧ q.1 = ((x j).1, (x j).2 - v) := fun q hq hf => by
    obtain ⟨j, hj⟩ := hS q hq
    refine ⟨j, (inner_or hn hc j).resolve_right ?_, hj⟩
    rintro ⟨b, hl⟩
    obtain rfl := (base_odd ho).1 hl.1
    refine hf 0 hb ?_
    rw [hj, lead_one hn hc hl h.lead]
    exact near
  have hR : Reach n K S 0 Ξ ((x l).1, (x l).2 - v) := by
    rcases hs with ⟨-, -, hr⟩ | ⟨-, hr⟩
    · exact hr 0 hb _ hcl h.lead.2
    · rcases hr 0 hb _ hcl h.lead.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨-, h | ⟨-, h, -⟩⟩
      · exact absurd h l0
      · exact absurd (congrArg Prod.fst h) l0
      · exact absurd h l0
      · exact h
      · exact absurd h l0
  have hΞ : Ξ + v ≤ ρ + 1 / 3 := by
    have hd : ((x l).1 - 0) ^ 2 + ((x l).2 - v - Ξ) ^ 2 ≤ 1 / 9 := SevenRow.reach_disc hR
    have := h.low
    by_contra hlt
    nlinarith [sq_nonneg ((x l).1 - 0)]
  have rk1 : ∀ q ∈ S, (1 : ℝ) ≤ (rk K q.2 : ℕ) := fun q hq => by exact_mod_cast rk_pos (hK q hq)
  -- no other follower is near its row
  have high : ∀ f, Inner n (x f).1 → f ≠ a → ∀ q ∈ S, q.1 = ((x f).1, (x f).2 - v) → ¬ |off K Ξ q| ≤ 1 / 4 := by
    intro f hf hfa q hq hqf ho'
    have h1 := (abs_le.1 ho').2
    have h2 : off K Ξ q = (x f).2 - v - (Ξ - ((rk K q.2 : ℕ) + 1 / 2)) := by
      show q.1.2 - _ = _; rw [hqf]; rfl
    rw [h2] at h1
    linarith [rk1 q hq, (h.band f hf hfa).1]
  obtain ⟨b, hbi, hb1⟩ := mirror ho hn hc h.inn h.one
  have hba : b ≠ a := fun e' => by
    rw [e'] at hb1
    have : (x a).1 = 0 := by linarith
    have h1 := h.one
    rw [this, abs_zero] at h1; norm_num at h1
  obtain ⟨cb, hcb⟩ := hS' b
  have hS2 : InService n K S Ξ := by
    refine hs.resolve_right fun ⟨hf, _⟩ => ?_
    exact high b hbi hba _ hcb rfl (hf _ hcb (foll_of hbi)).1
  obtain ⟨-, hgood, -⟩ := hS2
  have notRight : ∀ f, Inner n (x f).1 → f ≠ a → ∀ q ∈ S, q.1 = ((x f).1, (x f).2 - v) → ¬ Right K Ξ q := by
    intro f hf hfa q hq hqf hr
    refine high f hf hfa q hq hqf ?_
    have : off K Ξ q = 0 := sub_eq_zero.2 hr
    rw [this, abs_zero]; norm_num
  rcases hR with h0 | ⟨q₀, hq₀, hf₀, -, ⟨s, s0, s1, e1, e2⟩, hclear⟩
  · exact absurd (congrArg Prod.fst h0) l0
  obtain ⟨j, hj, hqj⟩ := back q₀ hq₀ hf₀
  have cj := onCol_of hn hc hj
  have fj := foll_of hj
  have k1 := rk_pos (hK q₀ hq₀)
  have k2 := rk_le K q₀.2
  have hsig : sigOf n K 0 Ξ q₀ = sig n K.card 0 Ξ (x j).1 (rk K q₀.2) := by unfold sigOf; rw [hqj]
  rw [hsig] at e1 e2
  have spos : 0 < s := lt_of_le_of_ne s0 fun h0 => l0 (by
    have e1 : (x l).1 - 0 = _ := e1
    rw [← h0, zero_mul, sub_zero] at e1; exact e1)
  have hray : x l = onWay 0 (Ξ + v) (sig n K.card 0 (Ξ + v) (x j).1 (rk K q₀.2)) s := by
    have e1 : (x l).1 - 0 = _ := e1
    have e2 : (x l).2 - v - Ξ = _ := e2
    rw [sig_up]
    unfold onWay
    exact Prod.ext (by simp only; linarith) (by simp only; linear_combination e2)
  -- the follower of the ray is `a`
  have hja : j = a := by
    have h1 : 0 < (x j).1 * (x l).1 := by
      have h3 := SevenRowRest.sig_side ho cj fj k1 k2 Ξ
      have e1 : (x l).1 - 0 = _ := e1
      have : (x j).1 * (x l).1 = s * ((x j).1 * (sig n K.card 0 Ξ (x j).1 (rk K q₀.2)).1) := by linear_combination (x j).1 * e1
      rw [this]; exact mul_pos spos h3
    have h3 : |(x j).1| ≤ 1 := by
      by_contra hlt
      refine notRight b hbi hba _ hcb rfl (hclear _ hcb (foll_of hbi) (own_zero _) ?_)
      show |(x b).1 - 0| < |q₀.1.1 - 0|
      rw [hqj, sub_zero, sub_zero, hb1, abs_neg, h.one]
      exact not_le.1 hlt
    have h4 : |(x j).1| = 1 := le_antisymm h3 (col_far ho cj fj)
    refine same_col hn hc hj h.inn ?_
    have h5 := h.side
    have h6 := h.one
    rcases abs_choice (x j).1 with c | c <;> rcases abs_choice (x a).1 with d | d <;> rw [c] at h4 <;> rw [d] at h6 <;>
      nlinarith
  subst hja
  -- a robot on its way down has the leader at its signal
  have desc : ∀ q ∈ S, Foll n q.1.1 → Descends n K S Ξ q → s = 1 ∧ q.1.1 = (x j).1 ∧ row Ξ (rk K q.2) < q.1.2 ∧ q.1.2 < Ξ ∧
      rk K q.2 = rk K q₀.2 := by
    rintro q hq hf ⟨b', hb', -, ⟨d1, d2⟩, l', hl', hw', hl2⟩
    obtain rfl := (base_odd ho).1 hb'
    obtain ⟨g, hg, hqg⟩ := back q hq hf
    obtain ⟨j', hj'⟩ := hS l' hl'
    rw [hj'] at hw' hl2
    rw [lead_one hn hc (show Leads x 0 j' from ⟨hb, hw'⟩) h.lead] at hl2
    have cg := onCol_of hn hc hg
    have fg := foll_of hg
    have hl3 : ((x l).1, (x l).2 - v) = sig n K.card 0 Ξ (x g).1 (rk K q.2) := by rw [hl2]; unfold sigOf; rw [hqg]
    have hl4 : x l = sig n K.card 0 (Ξ + v) (x g).1 (rk K q.2) := by
      rw [sig_up, ← hl3]; exact Prod.ext rfl (by simp)
    have c1 := (SevenRow.sig_circle ho cg fg (rk_pos (hK q hq)) (rk_le K q.2) (Ξ + v)).1
    have c2 := ray_sq ho cj fj k1 k2 (Ξ + v) s
    rw [← hray, hl4, c1] at c2
    have hs1 := one_of_sq spos c2.symm
    rw [hs1, onWay_one, hl4] at hray
    obtain ⟨-, c3, c4⟩ := sig_same ho cg fg cj fj (rk_pos (hK q hq)) (rk_le K q.2) k1 k2 hray
    exact ⟨hs1, by rw [hqg]; exact c3, d1, d2, c4⟩
  refine ⟨fun f hf hfa => ?_, q₀.2, by rw [← hqj]; exact hq₀, s, spos, s1, hray, ?_⟩
  · obtain ⟨cf, hcf⟩ := hS' f
    rcases hgood _ hcf (foll_of hf) with (h1 | h1) | h1
    · have h1 : (x f).2 - v = Ξ := h1
      linarith
    · exact absurd h1 (notRight f hf hfa _ hcf rfl)
    · exact absurd (same_col hn hc hf hj (desc _ hcf (foll_of hf) h1).2.1) hfa
  · rcases hgood _ hq₀ hf₀ with (h1 | h1) | h1
    · left
      have h1 : q₀.1.2 = Ξ := h1
      rw [hqj] at h1
      have h1 : (x j).2 - v = Ξ := h1
      linarith
    · right; left
      have h1 : q₀.1.2 = Ξ - ((rk K q₀.2 : ℕ) + 1 / 2) := h1
      rw [hqj] at h1
      have h1 : (x j).2 - v = Ξ - ((rk K q₀.2 : ℕ) + 1 / 2) := h1
      show _ = Ξ + v - ((rk K q₀.2 : ℕ) + 1 / 2)
      linarith
    · right; right
      obtain ⟨c1, -, c3, c4, -⟩ := desc _ hq₀ hf₀ h1
      have c3 : Ξ - ((rk K q₀.2 : ℕ) + 1 / 2) < q₀.1.2 := c3
      rw [hqj] at c3 c4
      have c3 : Ξ - ((rk K q₀.2 : ℕ) + 1 / 2) < (x j).2 - v := c3
      have c4 : (x j).2 - v < Ξ := c4
      refine ⟨c1, ?_, by linarith⟩
      show Ξ + v - ((rk K q₀.2 : ℕ) + 1 / 2) < _
      linarith

/-- **A *Look* of a follower while the leader is beside the middle column**: it stays, or it is `a`, the leader is exactly at
a signal point for `a`, all other followers are on the row `Ξ` of this signal, and `a` goes down. -/
theorem spot_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Spot x ρ a l) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {Q : GridView m}
    {s : ℝ × ℝ} (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) ∨ i = a ∧ ∃ (Ξ : ℝ) (k : ℕ), (∀ f, Inner n (x f).1 → f ≠ a → (x f).2 = Ξ) ∧ 1 ≤ k ∧
      k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x a).1 k ∧ row Ξ k ≤ (x a).2 ∧ (x a).2 ≤ Ξ ∧
      s = ((x a).1, row Ξ k - (x a).2) := by
  have h0 : ∀ l', Leads x 0 l' → (x l').1 ≠ 0 := fun l' hl' => by rw [lead_one hn hc hl' h.lead]; exact h.off
  rcases SevenRowRest.off_follower ho hn hc h0 hW hQ hs hi with hst | ⟨Ξ', k, k1, k2, hs2, hrow, hl, hoth⟩
  · exact .inl hst
  by_cases hst : s = ((x i).1, 0)
  · exact .inl hst
  right
  have hv := view_pts hQ
  have gate : Gate n (palette col) Q (x i).1 := by
    rcases hs with ⟨-, H, -, ⟨-, hs⟩ | ⟨hi', -⟩⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
    · exact absurd hs hst
    · exact absurd hi hi'
    · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
    · rcases hs with ⟨hg, -⟩ | ⟨-, hs⟩
      · exact hg
      · exact absurd hs hst
    · exact absurd hi hi'
  obtain ⟨c, hcK, f, hf, hS⟩ := gate
  have hK : ∀ q ∈ Paint n f (insert ((((x i).1, 0) : ℝ × ℝ), c) Q), q.2 ∈ palette col := fun q hq => by
    obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
    show (if Inner n q.1.1 then q.2 else f q.1) ∈ _
    split_ifs
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hcK
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · exact hf _
  obtain ⟨-, Ξ, hlev, c', hmem, t, t0, t1, hray, hgood⟩ := sound_spot ho hn hc h (v := (x i).2) hK (fun q hq => by
      obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨i, by rw [sub_self]⟩
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
        exact ⟨j, rfl⟩) (fun j => by
      by_cases hj : j = i
      · subst hj
        rw [sub_self]
        exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩⟩
      · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩⟩) hS
  have hl := hl l h.lead
  have ci := onCol_of hn hc hi
  have fi := foll_of hi
  have ca := onCol_of hn hc h.inn
  have fa := foll_of h.inn
  have r1 := rk_pos (hK _ hmem)
  have r2 := rk_le (palette col) c'
  have c1 := (SevenRow.sig_circle ho ci fi k1 k2 Ξ').1
  rw [← hl] at c1
  -- the two readings of the row are the same
  have hΞ : Ξ' = Ξ := by
    obtain ⟨g, hgi, hg, hga⟩ : ∃ g, g ≠ i ∧ Inner n (x g).1 ∧ g ≠ a := by
      obtain ⟨g, g', hgg, ⟨a1, a2⟩, b1, b2⟩ := SevenRowRest.two_side ho hn hc h.off
      have ne : ∀ {g}, (x g).1 * (x l).1 < 0 → g ≠ a := fun hlt e' => by
        rw [e'] at hlt; exact absurd h.side (not_lt.2 hlt.le)
      by_cases hgi : g = i
      · exact ⟨g', fun h => hgg (hgi.trans h.symm), b1, ne b2⟩
      · exact ⟨g, hgi, a1, ne a2⟩
    rcases hoth g hgi hg with h1 | h1
    · rw [← h1]; exact hlev g hg hga
    · exfalso
      have h1 : (x g).2 = Ξ' - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h1
      have h3 : (1 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := by exact_mod_cast rk_pos (mem_palette col g)
      have := (h.band g hg hga).1
      have := h.low
      nlinarith [sq_nonneg (x l).1]
  subst hΞ
  have c2 := ray_sq ho ca fa r1 r2 Ξ' t
  rw [← hray, c1] at c2
  have ht := one_of_sq t0 c2.symm
  rw [ht, onWay_one, hl] at hray
  obtain ⟨-, c3, c4⟩ := sig_same ho ci fi ca fa k1 k2 r1 r2 hray
  obtain rfl := same_col hn hc hi h.inn c3
  rw [← c4] at hgood
  refine ⟨rfl, Ξ', k, hlev, k1, k2, hl, hrow, ?_, hs2⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast k1
  rcases hgood with h1 | h1 | ⟨-, -, h1⟩
  · exact h1.le
  · rw [h1]; unfold row; linarith
  · exact h1.le

/-- All followers except `a` are on the height `Ξ`. -/
def Level (x : Fin n → ℝ × ℝ) (a : Fin n) (Ξ : ℝ) : Prop := ∀ f, Inner n (x f).1 → f ≠ a → (x f).2 = Ξ

/-- **The leader serves `a`**: place and target are on the ray from `(0, Ξ)` to the signal point for `a`; on the way back `a`
is not above its row. -/
def Ray (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (a l : Fin n) : Prop :=
  ∃ s s' : ℝ, (0 < s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ a) s ∧
    y l = onWay 0 Ξ (signalFor col x 0 Ξ a) s' ∧ (s' < s → (x a).2 ≤ rowOf col Ξ a)

/-- **The leader is on its home line** to `(0, Ξ)`. -/
def Line (x y : Fin n → ℝ × ℝ) (Ξ : ℝ) (l : Fin n) : Prop :=
  (|(x l).1| < 2 / 5 ∧ |(y l).1| ≤ |(x l).1| ∧ 0 ≤ (x l).1 * (y l).1) ∧ (x l).2 = Ξ + |(x l).1| / 4 ∧
    (y l).2 = Ξ + |(y l).1| / 4

theorem Spot.ne (h : Spot x ρ a l) : a ≠ l := fun e' => h.inn 0 h.lead.1 (e' ▸ h.lead.2)

/-- `sound_spot` for the view of the leader, which knows the colours of the followers. -/
theorem sound_leader (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Spot x ρ a l) {c : Fin m} (hcK : c ∈ palette col)
    (hs : Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then c else col j))) :
    Near (x l).1 0 ∧ ∃ Ξ, Level x a Ξ ∧ ∃ s, (0 < s ∧ s ≤ 1) ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ a) s ∧
      ((x a).2 = Ξ ∨ (x a).2 = rowOf col Ξ a ∨ s = 1 ∧ rowOf col Ξ a < (x a).2 ∧ (x a).2 < Ξ) := by
  obtain ⟨hN, Ξ, hlev, c', hmem, s, s0, s1, hray, hgood⟩ := sound_spot ho hn hc h (v := 0) (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      show (if j = l then c else col j) ∈ _
      split_ifs
      · exact hcK
      · exact mem_palette col j) (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, by rw [sub_zero]⟩) (fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [sub_zero]⟩⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hmem
  have hj1 : (x j).1 = (x a).1 := congrArg (fun q : (ℝ × ℝ) × Fin m => q.1.1) hj
  have hj2 : (if j = l then c else col j) = c' := congrArg Prod.snd hj
  obtain rfl := same_col hn hc (by rw [hj1]; exact h.inn) h.inn hj1
  rw [ite_eq_right h.ne] at hj2
  subst hj2
  exact ⟨hN, Ξ, hlev, s, ⟨s0, s1⟩, hray, hgood⟩

theorem team_near (hn : 5 ≤ n) (ho : Odd n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hl : Leads x 0 l) (hN : Near (x l).1 0) : Team x col e := by
  refine ⟨hn, fun j => ?_, h2, htw⟩
  rcases hc j with ⟨hb, hw⟩ | h
  · have hb0 := (base_odd ho).1 hb
    have hj : Leads x 0 j := ⟨hl.1, by rw [hb0] at hw; exact hw⟩
    refine .inl ⟨hb, ?_⟩
    rw [hb0, lead_one hn hc hj hl]; exact hN
  · exact .inr h

/-- **A service without wrong targets is in order.** -/
theorem order_of (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (h : Spot x ρ a l) (hN : Near (x l).1 0) {Ξ s : ℝ} (hlev : Level x a Ξ) (hs : 0 < s ∧ s ≤ 1)
    (hray : x l = onWay 0 Ξ (signalFor col x 0 Ξ a) s)
    (hgood : (x a).2 = Ξ ∨ (x a).2 = rowOf col Ξ a ∨ s = 1 ∧ rowOf col Ξ a < (x a).2 ∧ (x a).2 < Ξ)
    (hyl : y l = x l) (hyf : ∀ f, Inner n (x f).1 → f ≠ a → y f = x f) (hy1 : (y a).1 = (x a).1)
    (hya : (y a).2 = (x a).2 ∨ s = 1 ∧ rowOf col Ξ a ≤ (y a).2 ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ Ξ) : InOrder col x y Ξ := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hT := team_near hn ho hc h2 htw h.lead hN
  have inn : ∀ f, Foll n (x f).1 → Inner n (x f).1 := fun f hf => (inner_or hn hc f).resolve_right (by
    rintro ⟨b, hl⟩
    obtain rfl := (base_odd ho).1 hl.1
    exact hf 0 hb (by rw [lead_one hn hc hl h.lead]; exact hN))
  have one : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one hn hc hl' h.lead⟩
  refine ⟨.inl ⟨⟨?_, fun f hf => ?_, fun b l' hl' => ?_⟩, fun b l' hl' => ?_⟩, fun b l' hl' _ h0 => ?_⟩
  · obtain ⟨f, f', hf, hf', hcc⟩ := SevenCalledEnds.two_foll h2 htw l
    exact ⟨f, f', foll_of ((SevenCalledEnds.inner_ne ho hn hc h.lead).2 hf), foll_of ((SevenCalledEnds.inner_ne ho hn hc h.lead).2 hf'), hcc⟩
  · have hfi := inn f hf
    by_cases hfa : f = a
    swap
    · rw [hyf f hfi hfa]
      exact ⟨rfl, .inl ⟨rfl, .inl (hlev f hfi hfa)⟩⟩
    subst hfa
    refine ⟨hy1, ?_⟩
    have down : s = 1 → rowOf col Ξ f ≤ (y f).2 → (y f).2 ≤ (x f).2 → (x f).2 ≤ Ξ → rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧
        (x f).2 ≤ Ξ ∧ ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f ∧ y l = x l := fun e1 a1 a2 a3 =>
      ⟨a1, a2, a3, 0, l, h.lead, own_zero _, by rw [e1, onWay_one] at hray; exact hray, hyl⟩
    rcases hya with e1 | ⟨e1, a1, a2, a3⟩
    · rcases hgood with h1 | h1 | ⟨h1, h3, h4⟩
      · exact .inl ⟨Prod.ext hy1 e1, .inl h1⟩
      · exact .inl ⟨Prod.ext hy1 e1, .inr h1⟩
      · exact .inr (down h1 (by rw [e1]; exact h3.le) e1.le h4.le)
    · exact .inr (down e1 a1 a2 a3)
  · obtain ⟨rfl, rfl⟩ := one hl'
    exact ⟨a, foll_of h.inn, own_zero _, s, s, hs.1.le, hs.2, hs.1.le, hs.2, hray, by rw [hyl]; exact hray,
      fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have key : OrdAt col x 0 Ξ (x l') := by
      rw [hray]
      refine ordAt_ray hT hb (foll_of h.inn) (own_zero _) hs.1.le hs.2 fun _ f hf _ hlt => ?_
      rw [sub_zero, sub_zero, h.one] at hlt
      exact absurd (col_far ho (onCol_of hn hc (inn f hf)) hf) (not_le.2 hlt)
    exact ⟨key, by rw [hyl]; exact key⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    exact absurd h0 h.off

/-- **The new target of the leader after a sound view** is on the ray to the signal point for `a`. -/
theorem ray_look (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (h : Spot x ρ a l) {c : Fin m} (hcK : c ∈ palette col)
    (hS : Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then c else col j)))
    {σ : ℝ} {Q : GridView m} {t : ℝ × ℝ} (hQ : Sight (lower (x l).2 x) col l Q)
    (hs : GridStep σ n (palette col) Q (x l).1 t) (hT : SevenOver.Toward q (x l) (y' l) t) :
    ∃ Ξ, Level x a Ξ ∧ Ray col x y' Ξ a l := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨hN, Ξ, hlev, s, hs1, hray, hgood⟩ := sound_leader ho hn hc h hcK hS
  have hI := order_of (y := x) ho hn hc h2 htw h hN hlev hs1 hray hgood rfl (fun _ _ _ => rfl) rfl (.inl rfl)
  have hTm := team_near hn ho hc h2 htw h.lead hN
  obtain ⟨β, b0, b1, hz, -⟩ := hT
  have hI' := Six.Service.inOrder_shift (x l).2 hI
  have hTm' := Six.Service.team_shift hTm (x l).2
  have h0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hs' := (look_six (σ := σ) hTm' hI' hQ h0).1 hs
  have hO := Six.Service.inOrder_look (y' := Function.update (lower (x l).2 x) l (partWay (lower (x l).2 x l) t β)) hTm' hI' hQ h0 hs' rfl
    b0 b1 (Function.update_self ..) (fun j hj => Function.update_of_ne hj ..)
  refine ⟨Ξ, hlev, ?_⟩
  rcases hO.1 with ⟨hSv, -⟩ | hF
  · obtain ⟨f, hf, -, u, u', u0, u1, u0', u1', ex, ey, -, hin⟩ := hSv.lead 0 l h.lead
    rw [Six.Service.way_lower] at ex ey
    have ex := Six.Service.lower_inj (v := (x l).2) (z := x l) ex
    obtain ⟨rfl, rfl⟩ := ray_one hTm hb (foll_of h.inn) (own_zero _) hf (own_zero _) hs1.1 hs1.2 u0 u1 (hray.symm.trans ex)
    refine ⟨s, u', hs1, ⟨u0', u1'⟩, ex, ?_, fun hlt => ?_⟩
    · refine Six.Service.lower_inj (v := (x l).2) ?_
      rw [← ey, Function.update_self, hz]
      unfold partWay lower
      exact Prod.ext rfl (by simp only; ring)
    · have h1 := hin hlt
      rw [rowOf_shift] at h1
      have h1 : (x a).2 - (x l).2 = _ := h1
      linarith
  · exfalso
    obtain ⟨b, hbi, hb1⟩ := mirror ho hn hc h.inn h.one
    have hba : b ≠ a := fun e' => by
      rw [e'] at hb1
      have h1 : (x a).1 = 0 := by linarith
      have h3 := h.one
      rw [h1, abs_zero] at h3; norm_num at h3
    have h1 := (abs_le.1 (hF.foll b (foll_of hbi)).2.1).2
    have h3 : gap col (lower (x l).2 x) (Ξ - (x l).2) b = (x b).2 - (x l).2 - rowOf col (Ξ - (x l).2) b := rfl
    rw [h3, rowOf_shift, hlev b hbi hba] at h1
    linarith [rowOf_le col Ξ b]

/-! ## The state, and what one event does to it -/

/-- The view of the leader is good: a homecoming, or sound for some own colour. -/
def Views (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  (∃ H, HomeAt n (Finset.univ.image x) H) ∨
    ∃ c ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then c else col j))

/-- The target of the leader: a break, or a service of `a` or a way home under a height `Ξ` with the property `P`. -/
def Aim (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (a l : Fin n) (P : ℝ → Prop) : Prop :=
  Mode (palette col).card x ρ (x l) (y l) ∨ ∃ Ξ, P Ξ ∧ (Ray col x y Ξ a l ∨ Line x y Ξ l)

/-- **The state beside the middle column**: all followers only fall; `a` not below `ρ - κ - 3/5`, the others at most `1/10`. -/
structure Side (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (a l : Fin n) : Prop where
  spot : Spot x ρ a l
  foll : ∀ f, Inner n (x f).1 → f ≠ a → ρ - 1 / 10 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2
  near : ρ - (palette col).card - 3 / 5 ≤ (y a).2 ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ ρ
  deep : ρ - 3 * (palette col).card - 13 / 5 ≤ (x l).2 ∧ ρ - 3 * (palette col).card - 13 / 5 ≤ (y l).2
  aim : Aim col x y ρ a l fun Ξ => ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ

/-- **The leader has come to the middle column**: it rests on its base, at most `1/10` below the row `ρ`; places and targets
of all followers but `a` are at most `1/10` below the row; `a` is next to the middle and not below `ρ - κ - 3/5`. -/
structure Came (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) (a l : Fin n) : Prop where
  lead : Leads x 0 l
  mid : (x l).1 = 0
  rest : y l = x l
  low : ρ - 1 / 10 ≤ (x l).2 ∧ (x l).2 ≤ ρ
  inn : Inner n (x a).1
  one : |(x a).1| = 1
  foll : ∀ f, Inner n (x f).1 → f ≠ a → ρ - 1 / 10 ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ ρ
  near : ρ - (palette col).card - 3 / 5 ≤ (y a).2 ∧ (y a).2 ≤ (x a).2 ∧ (x a).2 ≤ ρ

/-- `a` is called by the leader, which is at the signal point of rank `k` under `Ξ`. -/
def CalledTo (κ : ℕ) (x y : Fin n → ℝ × ℝ) (a l : Fin n) (Ξ : ℝ) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ κ ∧ x l = sig n κ 0 Ξ (x a).1 k ∧ row Ξ k ≤ (y a).2 ∧ (x a).2 ≤ Ξ

/-- What a *Look* of robot `i` gives. -/
def Out (col : Fin n → Fin m) (ρ : ℝ) (a l : Fin n) (x y' : Fin n → ℝ × ℝ) (i : Fin n) : Prop :=
  (Inner n (x i).1 ∧ (y' i).2 = (x i).2) ∨
  (i = a ∧ (y' a).2 ≤ (x a).2 ∧ ∃ Ξ, Level x a Ξ ∧ CalledTo (palette col).card x y' a l Ξ) ∨
  (i = l ∧ ((¬ Views col x l ∧ Mode (palette col).card x ρ (x l) (y' l) ∧ ρ - 3 * (palette col).card - 13 / 5 ≤ (y' l).2) ∨
    (Views col x l ∧ ∃ Ξ, Level x a Ξ ∧ (Ray col x y' Ξ a l ∨ Line x y' Ξ l))))

/-- One event: a move, or a *Look*. -/
def Next (col : Fin n → Fin m) (ρ : ℝ) (a l : Fin n) (x y x' y' : Fin n → ℝ × ℝ) : Prop :=
  (y' = y ∧ ∃ i β, 0 ≤ β ∧ β ≤ 1 ∧ x' i = partWay (x i) (y i) β ∧ ∀ j, j ≠ i → x' j = x j) ∨
  (x' = x ∧ ∃ i, y i = x i ∧ (∀ j, j ≠ i → y' j = y j) ∧ Out col ρ a l x y' i)

theorem mirror_ne (h1 : |(x a).1| = 1) {b : Fin n} (hb : (x b).1 = -(x a).1) : b ≠ a := fun e' => by
  rw [e'] at hb
  have : (x a).1 = 0 := by linarith
  rw [this, abs_zero] at h1; norm_num at h1

theorem Spot.band_of (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Spot x ρ a l) {Ξ : ℝ} (hl : Level x a Ξ) :
    ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ := by
  obtain ⟨b, hb, hb1⟩ := mirror ho hn hc h.inn h.one
  rw [← hl b hb (mirror_ne h.one hb1)]
  exact h.band b hb (mirror_ne h.one hb1)

theorem Spot.level_one (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Spot x ρ a l) {Ξ Ξ' : ℝ} (hl : Level x a Ξ)
    (hl' : Level x a Ξ') : Ξ = Ξ' := by
  obtain ⟨b, hb, hb1⟩ := mirror ho hn hc h.inn h.one
  rw [← hl b hb (mirror_ne h.one hb1), hl' b hb (mirror_ne h.one hb1)]

theorem signal_facts (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (ha : Inner n (x a).1) (col : Fin n → Fin m) (Ξ : ℝ) :
    (signalFor col x 0 Ξ a).1 ^ 2 + ((signalFor col x 0 Ξ a).2 - Ξ) ^ 2 = 1 / 9 ∧ (signalFor col x 0 Ξ a).2 < Ξ ∧
      (signalFor col x 0 Ξ a).1 ≠ 0 :=
  SevenRow.sig_circle ho (onCol_of hn hc ha) (foll_of ha) (rk_pos (mem_palette col a)) (rk_le _ _) Ξ

/-- A point of the ray: its height, and its distance from the middle column. -/
theorem ray_point (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (ha : Inner n (x a).1) (col : Fin n → Fin m) (Ξ : ℝ) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : (Ξ - 1 / 3 ≤ (onWay 0 Ξ (signalFor col x 0 Ξ a) s).2 ∧
      (onWay 0 Ξ (signalFor col x 0 Ξ a) s).2 ≤ Ξ) ∧ |(onWay 0 Ξ (signalFor col x 0 Ξ a) s).1| ≤ 1 / 3 := by
  obtain ⟨c1, c2, -⟩ := signal_facts ho hn hc ha col Ξ
  set S := signalFor col x 0 Ξ a
  have c3 : Ξ - 1 / 3 ≤ S.2 := by nlinarith [sq_nonneg S.1]
  have c4 : |S.1| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (S.2 - Ξ)]) (by norm_num)
  have e1 : (onWay 0 Ξ S s).1 = s * S.1 := by unfold onWay; simp
  have e2 : (onWay 0 Ξ S s).2 = Ξ + s * (S.2 - Ξ) := rfl
  rw [e1, e2, abs_mul, abs_of_nonneg h0]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 c3)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 c2.le)]
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 c4), abs_nonneg S.1]

theorem Ray.small (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (ha : Inner n (x a).1) {Ξ : ℝ} (h : Ray col x y Ξ a l) :
    |(x l).1| ≤ 1 / 3 ∧ ((x l).2 ≤ Ξ) ∧ Ξ - 1 / 3 ≤ (y l).2 ∧ (y l).2 ≤ Ξ := by
  obtain ⟨s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ex, ey, -⟩ := h
  obtain ⟨⟨-, a1⟩, a2⟩ := ray_point ho hn hc ha col Ξ s0.le s1
  obtain ⟨⟨b0, b1⟩, -⟩ := ray_point ho hn hc ha col Ξ s0' s1'
  rw [ex, ey]
  exact ⟨a2, a1, b0, b1⟩

theorem Side.mode_rest (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) (hy : y l = x l) :
    Mode (palette col).card x ρ (x l) (y l) := by
  rcases h.aim with hM | ⟨Ξ, -, hR | hL⟩
  · exact hM
  · have := (hR.small ho hn hc h.spot.inn).1
    rw [hy]
    exact .inl ⟨rfl, by linarith, le_rfl⟩
  · rw [hy]; exact .inl ⟨rfl, hL.1.1.ne, le_rfl⟩

theorem Side.beside (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l)
    (hM : Mode (palette col).card x ρ (x l) (y l)) : Beside (palette col).card x y ρ := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  refine ⟨fun l' hl' => ?_, fun f hf => ?_⟩
  · rw [lead_one hn hc hl' h.spot.lead]
    exact ⟨⟨h.spot.off, h.spot.low⟩, h.deep, hM⟩
  · by_cases hfa : f = a
    · subst hfa
      refine ⟨h.near, fun l' hl' hlt => ?_⟩
      rw [lead_one hn hc hl' h.spot.lead] at hlt
      exact absurd h.spot.side (not_lt.2 hlt.le)
    · obtain ⟨a1, a2⟩ := h.foll f hf hfa
      exact ⟨⟨by linarith, a2, (h.spot.band f hf hfa).2⟩, fun _ _ _ => a1⟩

theorem Side.aim_le (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) : (y l).2 ≤ ρ := by
  rcases h.aim with hM | ⟨Ξ, ⟨-, hΞ⟩, hR | hL⟩
  · exact (SevenRow.mode_le hM).trans h.spot.low
  · exact ((hR.small ho hn hc h.spot.inn).2.2.2).trans hΞ
  · have := h.spot.low
    obtain ⟨⟨-, a1, -⟩, a2, a3⟩ := hL
    linarith

theorem Side.close (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) : Close (palette col).card x y ρ := fun i => by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have key : (ρ - 3 * (palette col).card - 3 ≤ (y i).2 ∧ (y i).2 ≤ ρ) ∧ ρ - 3 * (palette col).card - 3 ≤ (x i).2 ∧ (x i).2 ≤ ρ := by
    rcases inner_or hn hc i with hf | ⟨b, hl⟩
    · by_cases hia : i = a
      · subst hia
        obtain ⟨a1, a2, a3⟩ := h.near
        exact ⟨⟨by linarith, by linarith⟩, by linarith, a3⟩
      · obtain ⟨a1, a2⟩ := h.foll i hf hia
        obtain ⟨a3, a4⟩ := h.spot.band i hf hia
        exact ⟨⟨by linarith, by linarith⟩, by linarith, a4⟩
    · obtain rfl := (base_odd ho).1 hl.1
      obtain rfl := lead_one hn hc hl h.spot.lead
      obtain ⟨a1, a2⟩ := h.deep
      exact ⟨⟨by linarith, h.aim_le ho hn hc⟩, by linarith, h.spot.low⟩
  obtain ⟨⟨a, b⟩, d, d'⟩ := key
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- A complete break is settled. -/
theorem Side.settled (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) (hW : ∃ h, WaitX x h) : Settled x y := by
  rcases h.aim with hM | ⟨Ξ, -, hRL⟩
  · exact (h.beside hn hc hM).settled ho hW
  · exfalso
    obtain ⟨w, hw, -⟩ := hW
    have h1 := (hw 0 l h.spot.lead).1
    rw [offs_mid] at h1
    rcases hRL with hR | hL
    · have := (hR.small ho hn hc h.spot.inn).1
      linarith
    · exact absurd h1 hL.1.1.ne

/-- **What a *Look* does** beside the middle column. -/
theorem look_out (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : Side col x y ρ a l) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {Q : GridView m}
    {s : ℝ × ℝ} (hy : y i = x i) (hne : ∀ j, j ≠ i → y' j = y j) (hQ : Sight (lower (x i).2 x) col i Q)
    (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : SevenOver.Toward q (x i) (y' i) s) : Out col ρ a l x y' i := by
  rcases inner_or hn hc i with hi | ⟨b, hl⟩
  · rcases spot_follower ho hn hc h.spot hW hQ hs hi with rfl | ⟨rfl, Ξ, k, hlev, k1, k2, hl, hr, hx, rfl⟩
    · obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
      exact .inl ⟨hi, le_antisymm c3 c2⟩
    · obtain ⟨-, c2, c3, -⟩ := hT.vert hq hr
      exact .inr (.inl ⟨rfl, c3, Ξ, hlev, k, k1, k2, hl, c2, hx⟩)
  · obtain rfl := (base_odd ho).1 hl.1
    obtain rfl := lead_one hn hc hl h.spot.lead
    refine .inr (.inr ⟨rfl, ?_⟩)
    by_cases hV : Views col x i
    swap
    · left
      have hB := (SevenRowRest.beside_look hq ho hn hc (h.beside hn hc (h.mode_rest ho hn hc hy)) hW hQ hs hT hne fun _ => hV).1
      obtain ⟨-, ⟨-, a1⟩, a2⟩ := hB.lead i hl
      exact ⟨hV, a2, a1⟩
    refine .inr ⟨hV, ?_⟩
    rcases hV with ⟨H, hH⟩ | ⟨c, hcK, hS⟩
    · have hH := (homeAt_iff (SevenRowRest.image_places x)).1 hH
      rw [add_zero] at hH
      have hlev : Level x a H := fun f hf _ => hH.1 f hf
      have hd := (SevenOver.coming_dest hn hc hH hQ hs).1 0 hl
      rw [hd] at hT
      obtain ⟨⟨a1, a2⟩, a3⟩ := hH.2.1 0 i hl
      obtain ⟨⟨c1, c2⟩, c3, c4, -⟩ := hT.home hq a1 a3
      rw [offs_mid] at a1 a2 a3
      rw [offs_mid, offs_mid] at c2
      rw [offs_mid] at c3
      refine ⟨H, hlev, .inr ⟨⟨lt_of_le_of_ne a2 fun hx => ?_, c2, c4 rfl⟩, a3, c3⟩⟩
      rw [hx] at a3
      rcases h.mode_rest ho hn hc hy with ⟨-, d, -⟩ | ⟨-, -, -, f, hf, d⟩ | ⟨-, d, -⟩
      · exact d hx
      · rw [hH.1 f hf] at d; linarith
      · have := (h.spot.band_of ho hn hc hlev).1
        have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
        linarith
    · obtain ⟨Ξ, h1, h3⟩ := ray_look ho hn hc h2 htw h.spot hcK hS hQ hs hT
      exact ⟨Ξ, h1, .inl h3⟩

/-! ### Moves of the leader -/

theorem same_x (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hf : Inner n (x f).1) : (x' f).1 = (x f).1 := by
  rw [inner_at hn hc hf, inner_at hn hc' (same_inner hn hc hc' hf)]

/-- A move of the leader on the ray: it stays on the ray, or it comes to `(0, Ξ)`. -/
theorem ray_move {Ξ β : ℝ} (hx : (x l).1 ≠ 0) (h : Ray col x y Ξ a l) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : x' l = partWay (x l) (y l) β) (ha : x' a = x a) :
    (0 < (x l).1 * (x' l).1 ∧ Ray col x' y Ξ a l) ∨ (x' l = (0, Ξ) ∧ y l = (0, Ξ)) := by
  obtain ⟨s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ex, ey, hin⟩ := h
  have hS : signalFor col x' 0 Ξ a = signalFor col x 0 Ξ a := by unfold signalFor; rw [ha]
  set S := signalFor col x 0 Ξ a with hSd
  have e1 : x' l = onWay 0 Ξ S (s + β * (s' - s)) := by rw [hi, ex, ey, mix_onWay]
  have hS0 : S.1 ≠ 0 := fun h0 => hx (by rw [ex]; unfold onWay; simp [h0])
  have p1 := mul_nonneg b0 s0'
  have p2 := mul_nonneg (sub_nonneg.2 b1) s0.le
  have hw : 0 ≤ s + β * (s' - s) := by nlinarith
  rcases hw.eq_or_lt with h0 | h0
  · right
    have hβ : β = 1 := by
      have : (1 - β) * s = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have hs' : s' = 0 := by rw [hβ] at h0; linarith
    have hz : onWay 0 Ξ S 0 = (0, Ξ) := by unfold onWay; simp
    exact ⟨by rw [e1, ← h0, hz], by rw [ey, hs', hz]⟩
  · left
    have hle : s + β * (s' - s) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 s1'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 s1)]
    refine ⟨?_, s + β * (s' - s), s', ⟨h0, hle⟩, ⟨s0', s1'⟩, by rw [hS]; exact e1, by rw [hS]; exact ey, fun hlt => ?_⟩
    · have f1 : (x l).1 = s * S.1 := by rw [ex]; unfold onWay; simp
      have f2 : (x' l).1 = (s + β * (s' - s)) * S.1 := by rw [e1]; unfold onWay; simp
      rw [f1, f2, show s * S.1 * ((s + β * (s' - s)) * S.1) = s * (s + β * (s' - s)) * (S.1 * S.1) by ring]
      exact mul_pos (mul_pos s0 h0) (mul_self_pos.2 hS0)
    · rw [ha]
      refine hin (lt_of_not_ge fun hge => ?_)
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hge)]

/-- A move of the leader on its home line: it stays on the line, or it comes to `(0, Ξ)`. -/
theorem line_move {Ξ β : ℝ} (hx : (x l).1 ≠ 0) (h : Line x y Ξ l) (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hi : x' l = partWay (x l) (y l) β) :
    (0 < (x l).1 * (x' l).1 ∧ Line x' y Ξ l) ∨ (x' l = (0, Ξ) ∧ y l = (0, Ξ)) := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hi]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hi]; rfl
  have ab : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact abs_mix h3 b0 b1
  have e3 : (x' l).2 = Ξ + |(x' l).1| / 4 := by rw [e2, ab, h4, h5]; ring
  have hpos : 0 < |(x l).1| := abs_pos.2 hx
  by_cases h0 : (x' l).1 = 0
  · right
    rw [h0, abs_zero] at ab
    have p1 := mul_nonneg b0 (abs_nonneg (y l).1)
    have p2 := mul_nonneg (sub_nonneg.2 b1) hpos.le
    have hβ : β = 1 := by
      have : (1 - β) * |(x l).1| = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    have hy : |(y l).1| = 0 := by rw [hβ] at ab; linarith
    refine ⟨Prod.ext h0 (by rw [e3, h0, abs_zero]; simp), Prod.ext (abs_eq_zero.1 hy) (by rw [h5, hy]; simp)⟩
  · left
    have p0 : 0 ≤ (x l).1 * (x' l).1 := by
      rw [e1]
      nlinarith [mul_nonneg b0 h3, mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (x l).1)]
    refine ⟨lt_of_le_of_ne p0 (mul_ne_zero hx h0).symm, ⟨?_, ?_, ?_⟩, e3, h5⟩
    · rw [ab]; nlinarith [mul_nonneg b0 (sub_nonneg.2 h2)]
    · rw [ab]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h2)]
    · rw [e1]
      nlinarith [mul_nonneg b0 (mul_self_nonneg (y l).1), mul_nonneg (sub_nonneg.2 b1) h3]

/-! ### One event -/

/-- The followers only fall, and not too deep. -/
theorem next_foll (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) (hx : Next col ρ a l x y x' y')
    (hf : Inner n (x f).1) : (x' f).2 ≤ (x f).2 ∧ (y' f).2 ≤ (x' f).2 ∧ (f ≠ a → ρ - 1 / 10 ≤ (y' f).2) ∧
      ρ - (palette col).card - 3 / 5 ≤ (y' f).2 := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  have old : ((y f).2 ≤ (x f).2 ∧ (f ≠ a → ρ - 1 / 10 ≤ (y f).2)) ∧ ρ - (palette col).card - 3 / 5 ≤ (y f).2 ∧
      (f ≠ a → ρ - 1 / 10 ≤ (x f).2) := by
    by_cases hfa : f = a
    · subst hfa
      exact ⟨⟨h.near.2.1, fun h => absurd rfl h⟩, h.near.1, fun h => absurd rfl h⟩
    · obtain ⟨a1, a2⟩ := h.foll f hf hfa
      exact ⟨⟨a2, fun _ => a1⟩, by linarith, fun _ => (h.spot.band f hf hfa).1⟩
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := old
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, hk⟩
  · have : (x' f).2 ≤ (x f).2 ∧ (y' f).2 ≤ (x' f).2 := by
      by_cases hj : f = i
      · subst hj
        rw [hi, part_snd]
        constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 o1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 o1)]
      · rw [hne f hj]; exact ⟨le_rfl, o1⟩
    exact ⟨this.1, this.2, o2, o3⟩
  · refine ⟨le_rfl, ?_⟩
    by_cases hj : f = i
    swap
    · rw [hne f hj]; exact ⟨o1, o2, o3⟩
    subst hj
    rw [hy] at o3
    rcases hk with ⟨-, e1⟩ | ⟨rfl, e1, Ξ, hlev, k, -, k2, -, e2, -⟩ | ⟨rfl, -⟩
    · rw [e1]; exact ⟨le_rfl, o4, o3⟩
    · refine ⟨e1, fun h => absurd rfl h, ?_⟩
      have h1 := (h.spot.band_of ho hn hc hlev).1
      have h3 : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
      have e2 : Ξ - ((k : ℝ) + 1 / 2) ≤ (y' f).2 := e2
      linarith
    · exact absurd h.spot.lead.2 (hf 0 h.spot.lead.1)

/-- **The leader after one event**: its target is of the same kind, or it has come to the middle column. -/
theorem aim_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) {P P' : ℝ → Prop} (hP : ∀ Ξ, P Ξ → P' Ξ)
    (hL : ∀ Ξ, Level x a Ξ → P' Ξ) (h : Side col x y ρ a l) (hA : Aim col x y ρ a l P) (hx : Next col ρ a l x y x' y') :
    (0 < (x l).1 * (x' l).1 ∧ Aim col x' y' ρ a l P') ∨ ∃ Ξ, P Ξ ∧ x' l = (0, Ξ) ∧ y' l = (0, Ξ) := by
  have fol := fun f (hf : Inner n (x f).1) => next_foll ho hn hc h hx hf
  have mono : ∀ {p z : ℝ × ℝ}, Mode (palette col).card x ρ p z → Mode (palette col).card x' ρ p z := fun hM =>
    SevenRowRest.mode_mono hM fun f hf _ => ⟨same_inner hn hc hc' hf, (fol f hf).1⟩
  have l0 := h.spot.off
  have sig' : ∀ Ξ, signalFor col x' 0 Ξ a = signalFor col x 0 Ξ a := fun Ξ => by
    unfold signalFor; rw [same_x hn hc hc' h.spot.inn]
  have keep : x' l = x l → y' l = y l → 0 < (x l).1 * (x' l).1 ∧ Aim col x' y' ρ a l P' := fun e1 e2 => by
    refine ⟨by rw [e1]; exact mul_self_pos.2 l0, ?_⟩
    unfold Aim
    rw [e1, e2]
    refine hA.imp mono ?_
    rintro ⟨Ξ, hΞ, ⟨s, s', h1, h3, ex, ey, hin⟩ | ⟨h1, h3, h4⟩⟩
    · exact ⟨Ξ, hP Ξ hΞ, .inl ⟨s, s', h1, h3, by rw [e1, sig']; exact ex, by rw [e2, sig']; exact ey,
        fun hlt => (fol a h.spot.inn).1.trans (hin hlt)⟩⟩
    · exact ⟨Ξ, hP Ξ hΞ, .inr ⟨by rw [e1, e2]; exact h1, by rw [e1]; exact h3, by rw [e2]; exact h4⟩⟩
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, hk⟩
  · by_cases hj : l = i
    swap
    · exact .inl (keep (hne l hj) rfl)
    subst hj
    have ha := hne a h.spot.ne
    rcases hA with hM | ⟨Ξ, hΞ, hR | hL'⟩
    · obtain ⟨m1, m2, -⟩ := SevenRowRest.mode_step b0 b1 hi l0 hM
      exact .inl ⟨m2, .inl (mono m1)⟩
    · rcases ray_move l0 hR b0 b1 hi ha with ⟨m1, m2⟩ | ⟨m1, m2⟩
      · exact .inl ⟨m1, .inr ⟨Ξ, hP Ξ hΞ, .inl m2⟩⟩
      · exact .inr ⟨Ξ, hΞ, m1, m2⟩
    · rcases line_move l0 hL' b0 b1 hi with ⟨m1, m2⟩ | ⟨m1, m2⟩
      · exact .inl ⟨m1, .inr ⟨Ξ, hP Ξ hΞ, .inr m2⟩⟩
      · exact .inr ⟨Ξ, hΞ, m1, m2⟩
  · left
    by_cases hj : l = i
    swap
    · exact keep rfl (hne l hj)
    subst hj
    refine ⟨mul_self_pos.2 l0, ?_⟩
    rcases hk with ⟨hin, -⟩ | ⟨e1, -⟩ | ⟨-, ⟨-, hM, -⟩ | ⟨-, Ξ, hlev, hRL⟩⟩
    · exact absurd h.spot.lead.2 (hin 0 h.spot.lead.1)
    · exact absurd e1.symm h.spot.ne
    · exact .inl hM
    · exact .inr ⟨Ξ, hL Ξ hlev, hRL⟩

/-- The heights of the leader after one event. -/
theorem deep_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) (hx : Next col ρ a l x y x' y') :
    (ρ - 3 * (palette col).card - 13 / 5 ≤ (x' l).2 ∧ ρ - 3 * (palette col).card - 13 / 5 ≤ (y' l).2) ∧ (x' l).2 ≤ ρ := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨d1, d2⟩ := h.deep
  have d3 := h.aim_le ho hn hc
  have d4 := h.spot.low
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, hk⟩
  · by_cases hj : l = i
    · subst hj
      rw [hi, part_snd]
      refine ⟨⟨?_, d2⟩, ?_⟩
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 d2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 d1)]
      · nlinarith [mul_nonneg b0 (sub_nonneg.2 d3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 d4)]
    · rw [hne l hj]; exact ⟨⟨d1, d2⟩, d4⟩
  · refine ⟨⟨d1, ?_⟩, d4⟩
    by_cases hj : l = i
    swap
    · rw [hne l hj]; exact d2
    subst hj
    rcases hk with ⟨hin, -⟩ | ⟨e1, -⟩ | ⟨-, ⟨-, -, e1⟩ | ⟨-, Ξ, hlev, hR | hL⟩⟩
    · exact absurd h.spot.lead.2 (hin 0 h.spot.lead.1)
    · exact absurd e1.symm h.spot.ne
    · exact e1
    · have := (h.spot.band_of ho hn hc hlev).1
      have := (hR.small ho hn hc h.spot.inn).2.2.1
      linarith
    · have := (h.spot.band_of ho hn hc hlev).1
      have := hL.2.2
      linarith [abs_nonneg (y' l).1]

/-- **One event keeps the state beside the middle column, or the leader has come to the middle column.** -/
theorem side_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Side col x y ρ a l)
    (hx : Next col ρ a l x y x' y') : Side col x' y' ρ a l ∨ Came col x' y' ρ a l := by
  have fol := fun f (hf : Inner n (x f).1) => next_foll ho hn hc h hx hf
  have ea := same_x hn hc hc' h.spot.inn
  have ia := same_inner hn hc hc' h.spot.inn
  have hl := same_lead hn hc hc' h.spot.lead
  obtain ⟨d1, d2⟩ := deep_next ho hn hc h hx
  have band : ∀ f, Inner n (x' f).1 → f ≠ a → ρ - 1 / 10 ≤ (y' f).2 ∧ (y' f).2 ≤ (x' f).2 ∧ (x' f).2 ≤ ρ := fun f hf hfa => by
    have hf := same_inner hn hc' hc hf
    obtain ⟨a1, a2, a3, -⟩ := fol f hf
    exact ⟨a3 hfa, a2, a1.trans (h.spot.band f hf hfa).2⟩
  have near : ρ - (palette col).card - 3 / 5 ≤ (y' a).2 ∧ (y' a).2 ≤ (x' a).2 ∧ (x' a).2 ≤ ρ := by
    obtain ⟨a1, a2, -, a3⟩ := fol a h.spot.inn
    exact ⟨a3, a2, a1.trans h.near.2.2⟩
  rcases aim_next ho hn hc hc' (fun _ => id) (fun Ξ hlev => h.spot.band_of ho hn hc hlev) h h.aim hx with ⟨m1, m2⟩ | ⟨Ξ, hΞ, m1, m2⟩
  · refine .inl ⟨⟨hl, ia, by rw [ea]; exact h.spot.one, ?_, d2, fun f hf hfa => ?_⟩, fun f hf hfa => ?_, near, d1, m2⟩
    · rw [ea]
      have p := mul_pos h.spot.side m1
      have : (x a).1 * (x l).1 * ((x l).1 * (x' l).1) = (x a).1 * (x' l).1 * ((x l).1 * (x l).1) := by ring
      rw [this] at p
      exact (mul_pos_iff_of_pos_right (mul_self_pos.2 h.spot.off)).1 p
    · obtain ⟨a1, a2, a3⟩ := band f hf hfa; exact ⟨a1.trans a2, a3⟩
    · obtain ⟨a1, a2, a3⟩ := band f hf hfa; exact ⟨a1, a2⟩
  · exact .inr ⟨hl, by rw [m1], by rw [m1, m2], by rw [m1]; exact hΞ, ia, by rw [ea]; exact h.spot.one, band, near⟩

/-! ### After the old moves -/

/-- The followers other than `a` rest. -/
def Still (x y : Fin n → ℝ × ℝ) (a : Fin n) : Prop := ∀ f, Inner n (x f).1 → f ≠ a → (y f).2 = (x f).2

/-- A follower other than `a` that rests stays for ever. -/
theorem rest_next (hx : Next col ρ a l x y x' y') (hl : Leads x 0 l) (hf : Inner n (x f).1) (hfa : f ≠ a) (h : (y f).2 = (x f).2) :
    (x' f).2 = (x f).2 ∧ (y' f).2 = (x' f).2 := by
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, hk⟩
  · have : (x' f).2 = (x f).2 := by
      by_cases hj : f = i
      · subst hj; rw [hi, part_snd, h]; ring
      · rw [hne f hj]
    exact ⟨this, by rw [this]; exact h⟩
  · refine ⟨rfl, ?_⟩
    by_cases hj : f = i
    swap
    · rw [hne f hj]; exact h
    subst hj
    rcases hk with ⟨-, e1⟩ | ⟨e1, -⟩ | ⟨rfl, -⟩
    · exact e1
    · exact absurd e1 hfa
    · exact absurd hl.2 (hf 0 hl.1)

theorem still_level (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (hx : Next col ρ a l x y x' y') (hl : Leads x 0 l)
    (h : Still x y a) {Ξ : ℝ} (hlev : Level x a Ξ) : Level x' a Ξ := fun f hf hfa => by
  have hf := same_inner hn hc' hc hf
  rw [(rest_next hx hl hf hfa (h f hf hfa)).1]; exact hlev f hf hfa

/-- **`a` has no wrong target that matters**: it rests; or the leader is below `Ξ` and more than `1/3` from `(0, Ξ)`, or
exactly at the signal point by which `a` was called. -/
def Tame (κ : ℕ) (x y : Fin n → ℝ × ℝ) (a l : Fin n) : Prop :=
  (y a).2 = (x a).2 ∨ ∃ Ξ, Level x a Ξ ∧ (x l).2 < Ξ ∧
    (1 / 9 < (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 ∨ CalledTo κ x y a l Ξ)

theorem CalledTo.sq (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (ha : Inner n (x a).1) {Ξ : ℝ} (h : CalledTo κ x y a l Ξ) :
    (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 = 1 / 9 ∧ (x l).2 < Ξ := by
  obtain ⟨k, k1, k2, e1, -⟩ := h
  have := SevenRow.sig_circle ho (onCol_of hn hc ha) (foll_of ha) k1 k2 Ξ
  rw [e1]; exact ⟨this.1, this.2.1⟩

/-- After its own *Look* `a` is tame. -/
theorem tame_look (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Side col x y ρ a l) (hx : Next col ρ a l x y x' y')
    (hy : x' = x) (hch : (y' a).2 = (x a).2 ∨ y' a ≠ y a) : Tame (palette col).card x' y' a l := by
  subst hy
  rcases hx with ⟨rfl, -⟩ | ⟨-, i, hy, hne, hk⟩
  · exact .inl (hch.resolve_right fun h => h rfl)
  · by_cases hj : a = i
    swap
    · exact .inl (hch.resolve_right fun h => h (hne a hj))
    subst hj
    rcases hk with ⟨-, e1⟩ | ⟨-, -, Ξ, hlev, hC⟩ | ⟨e1, -⟩
    · exact .inl e1
    · exact .inr ⟨Ξ, hlev, (hC.sq ho hn hc h.spot.inn).2, .inr hC⟩
    · exact absurd e1 h.spot.ne

/-- **One event keeps `a` tame** while all others rest and the leader has no old service target. -/
theorem tame_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Side col x y ρ a l) (hS : Still x y a)
    (hA : Aim col x y ρ a l (Level x a)) (hT : Tame (palette col).card x y a l) (hx : Next col ρ a l x y x' y') :
    Tame (palette col).card x' y' a l := by
  have hlev' : ∀ {Ξ}, Level x a Ξ → Level x' a Ξ := fun hl => still_level hn hc hc' hx h.spot.lead hS hl
  have ea := same_x hn hc hc' h.spot.inn
  have hx₀ := hx
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, hk⟩
  swap
  · by_cases hj : a = i
    · subst hj
      refine tame_look ho hn hc h hx₀ rfl ?_
      by_cases h' : y' a = y a
      · left; rw [h', hy]
      · exact .inr h'
    · unfold Tame CalledTo
      rw [hne a hj]; exact hT
  rcases hT with hT | ⟨Ξ, hlev, hlt, hT⟩
  · left
    by_cases hj : a = i
    · subst hj; rw [hi, part_snd, hT]; ring
    · rw [hne a hj]; exact hT
  by_cases hj : l = i
  swap
  · right
    refine ⟨Ξ, hlev' hlev, by rw [hne l hj]; exact hlt, ?_⟩
    rw [hne l hj]
    refine hT.imp id fun ⟨k, k1, k2, e1, e2, e3⟩ => ⟨k, k1, k2, by rw [hne l hj, ea]; exact e1, e2, ?_⟩
    exact (next_foll ho hn hc h hx₀ h.spot.inn).1.trans e3
  subst hj
  have ha := hne a h.spot.ne
  -- a leader that does not move keeps everything
  have stay : x' l = x l → Tame (palette col).card x' y' a l := fun e1 => by
    right
    refine ⟨Ξ, hlev' hlev, by rw [e1]; exact hlt, ?_⟩
    rw [e1]
    exact hT.imp id fun ⟨k, k1, k2, c1, c2, c3⟩ => ⟨k, k1, k2, by rw [e1, ha]; exact c1, c2, by rw [ha]; exact c3⟩
  have d9 : 1 / 9 ≤ (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 := by
    rcases hT with h1 | h1
    · exact h1.le
    · exact (h1.sq ho hn hc h.spot.inn).1.ge
  rcases hA with hM | ⟨Ξ', hlev1, hR | hL⟩
  · by_cases hst : x' l = x l
    · exact stay hst
    obtain ⟨-, m2, ⟨m3, -⟩, m4⟩ := SevenRowRest.mode_step b0 b1 hi h.spot.off hM
    refine .inr ⟨Ξ, hlev' hlev, by linarith, .inl ?_⟩
    rcases m4 with m4 | ⟨m4, m5⟩
    · have s1 : (x l).1 ^ 2 ≤ (x' l).1 ^ 2 := sq_le_sq.2 m4
      rcases m3.lt_or_eq with m3 | m3
      · nlinarith
      · rcases m4.lt_or_eq with m4 | m4
        · have := sq_lt_sq.2 m4
          rw [m3]; linarith
        · exfalso
          refine hst (Prod.ext ?_ m3)
          rcases abs_eq_abs.1 m4 with h1 | h1
          · exact h1.symm
          · rw [h1] at m2; nlinarith [mul_self_nonneg (x' l).1]
    · have := (h.spot.band_of ho hn hc hlev).1
      have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
      nlinarith [sq_nonneg (x' l).1]
  · obtain rfl := h.spot.level_one ho hn hc hlev hlev1
    obtain ⟨s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, ex, ey, hin⟩ := hR
    have ca := onCol_of hn hc h.spot.inn
    have fa := foll_of h.spot.inn
    have r1 := rk_pos (mem_palette col a)
    have r2 := rk_le (palette col) (col a)
    have c2 : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 = s ^ 2 / 9 := by rw [ex]; exact ray_sq ho ca fa r1 r2 Ξ s
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ s0.le s1
    rcases hT with h1 | hC
    · exfalso; linarith
    have hs : s = 1 := one_of_sq s0 (by rw [← c2]; exact (hC.sq ho hn hc h.spot.inn).1)
    by_cases hs' : s' < s
    · obtain ⟨k, k1, k2, c1, c3, c4⟩ := hC
      have hk : k = rk (palette col) (col a) := by
        rw [hs, onWay_one, c1] at ex
        exact (sig_same ho ca fa ca fa k1 k2 r1 r2 ex).2.2
      have h3 := hin hs'
      have h4 := h.near.2.1
      rw [hk] at c3
      left
      rw [ha]
      exact le_antisymm h4 (h3.trans c3)
    · refine stay ?_
      have : s' = s := le_antisymm (by rw [hs]; exact s1') (not_lt.1 hs')
      rw [hi, ex, ey, this, mix_self]
  · exfalso
    obtain rfl := h.spot.level_one ho hn hc hlev hlev1
    have := hL.2.1
    linarith [abs_nonneg (x l).1]

/-- **A good *Look* without a wrong target ends the start**: a service in order, or a homecoming that nothing spoils. -/
theorem good_over (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hcy : Cells y e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : Side col x y ρ a l) (hS : Still x y a) (hT : Tame (palette col).card x y a l)
    (hy : y l = x l) (hV : Views col x l) : (Near (x l).1 0 ∧ ∃ Ξ, InOrder col x y Ξ) ∨ Homing x y := by
  have y1 : ∀ f, Inner n (x f).1 → (y f).1 = (x f).1 := fun f hf => same_x hn hc hcy hf
  rcases hV with ⟨H, hH⟩ | ⟨c, hcK, hSd⟩
  · right
    have hH' := (homeAt_iff (SevenRowRest.image_places x)).1 hH
    rw [add_zero] at hH'
    refine ⟨H, hH, fun f hf => ?_, fun b l' hl' => ?_⟩
    · by_cases hfa : f = a
      · subst hfa
        rcases hT with hT | ⟨Ξ, hlev, hlt, -⟩
        · rw [hT]; exact hH'.1 f hf
        · exfalso
          have e1 := h.spot.level_one ho hn hc hlev fun g hg _ => hH'.1 g hg
          obtain ⟨⟨a1, -⟩, a3⟩ := hH'.2.1 0 l h.spot.lead
          linarith
      · rw [hS f hf hfa]; exact hH'.1 f hf
    · obtain rfl := (base_odd ho).1 hl'.1
      obtain rfl := lead_one hn hc hl' h.spot.lead
      obtain ⟨⟨a1, -⟩, a3⟩ := hH'.2.1 0 l' hl'
      rw [hy]; exact ⟨⟨a1, le_rfl⟩, a3⟩
  · left
    obtain ⟨hN, Ξ, hlev, s, hs1, hray, hgood⟩ := sound_leader ho hn hc h.spot hcK hSd
    refine ⟨hN, Ξ, order_of ho hn hc h2 htw h.spot hN hlev hs1 hray hgood hy (fun f hf hfa => Prod.ext (y1 f hf) (hS f hf hfa))
      (y1 a h.spot.inn) ?_⟩
    rcases hT with hT | ⟨Ξ', hlev', hlt, hT⟩
    · exact .inl hT
    right
    obtain rfl := h.spot.level_one ho hn hc hlev hlev'
    have ca := onCol_of hn hc h.spot.inn
    have fa := foll_of h.spot.inn
    have r1 := rk_pos (mem_palette col a)
    have r2 := rk_le (palette col) (col a)
    have c2 : (x l).1 ^ 2 + ((x l).2 - Ξ) ^ 2 = s ^ 2 / 9 := by rw [hray]; exact ray_sq ho ca fa r1 r2 Ξ s
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs1.1.le hs1.2
    rcases hT with h1 | hC
    · exfalso; linarith
    have hs : s = 1 := one_of_sq hs1.1 (by rw [← c2]; exact (hC.sq ho hn hc h.spot.inn).1)
    obtain ⟨k, k1, k2, c1, c3, c4⟩ := hC
    have hk : k = rk (palette col) (col a) := by
      rw [hs, onWay_one, c1] at hray
      exact (sig_same ho ca fa ca fa k1 k2 r1 r2 hray).2.2
    rw [hk] at c3
    exact ⟨hs, c3, h.near.2.1, c4⟩

/-- A break goes on as long as the leader has no good *Look* that changes its target. -/
theorem mode_next (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Side col x y ρ a l)
    (hM : Mode (palette col).card x ρ (x l) (y l)) (hx : Next col ρ a l x y x' y') (hno : y' l ≠ y l → ¬ Views col x l) :
    Mode (palette col).card x' ρ (x' l) (y' l) := by
  have mono : ∀ {p z : ℝ × ℝ}, Mode (palette col).card x ρ p z → Mode (palette col).card x' ρ p z := fun hM =>
    SevenRowRest.mode_mono hM fun f hf _ => ⟨same_inner hn hc hc' hf, (next_foll ho hn hc h hx hf).1⟩
  rcases hx with ⟨rfl, i, β, b0, b1, hi, hne⟩ | ⟨rfl, i, hy, hne, hk⟩
  · by_cases hj : l = i
    · subst hj; exact mono (SevenRowRest.mode_step b0 b1 hi h.spot.off hM).1
    · rw [hne l hj]; exact mono hM
  · by_cases hch : y' l = y l
    · rw [hch]; exact hM
    have hj : l = i := by_contra fun hj => hch (hne l hj)
    subst hj
    rcases hk with ⟨hin, -⟩ | ⟨e1, -⟩ | ⟨-, ⟨-, hM', -⟩ | ⟨hV, -⟩⟩
    · exact absurd h.spot.lead.2 (hin 0 h.spot.lead.1)
    · exact absurd e1.symm h.spot.ne
    · exact hM'
    · exact absurd hV (hno hch)

/-- A follower next to the middle on a given side. -/
theorem beside_ex (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {u : ℝ} (hu : u ≠ 0) :
    ∃ a, Inner n (x a).1 ∧ |(x a).1| = 1 ∧ 0 < (x a).1 * u := by
  obtain ⟨p, rfl⟩ := ho
  have hh : half (2 * p + 1) = p := by unfold half; push_cast; ring
  have key : ∀ k : Fin (2 * p + 1), ((k : ℕ) : ℝ) - p ≠ 0 → Inner (2 * p + 1) (x (e.symm k)).1 ∧ (x (e.symm k)).1 = (k : ℕ) - p :=
    fun k hk => by
      have hin : Inner (2 * p + 1) (x (e.symm k)).1 := by
        refine (inner_iff hn hc).2 fun hb => hk ?_
        rw [Equiv.apply_symm_apply, hh] at hb
        exact (base_odd ⟨p, rfl⟩).1 hb
      exact ⟨hin, by rw [inner_at hn hc hin, Equiv.apply_symm_apply, hh]⟩
  rcases lt_or_gt_of_ne hu with h | h
  · have ck : ((p - 1 : ℕ) : ℝ) - p = -1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    obtain ⟨a1, a2⟩ := key ⟨p - 1, by omega⟩ (by show ((p - 1 : ℕ) : ℝ) - p ≠ 0; rw [ck]; norm_num)
    have a2 : _ = ((p - 1 : ℕ) : ℝ) - p := a2
    rw [ck] at a2
    exact ⟨_, a1, by rw [a2]; norm_num, by rw [a2]; linarith⟩
  · have ck : ((p + 1 : ℕ) : ℝ) - p = 1 := by push_cast; ring
    obtain ⟨a1, a2⟩ := key ⟨p + 1, by omega⟩ (by show ((p + 1 : ℕ) : ℝ) - p ≠ 0; rw [ck]; norm_num)
    have a2 : _ = ((p + 1 : ℕ) : ℝ) - p := a2
    rw [ck] at a2
    exact ⟨_, a1, by rw [a2]; norm_num, by rw [a2]; linarith⟩

/-! ## Runs -/

section runs

open SevenOver (Looking unit_event)
open SevenCalledEnds (carry eye_of Halted Column column_ends)
open Six.Service (run_event)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- One event of a run beside the middle column, if the break is not complete. -/
theorem run_next (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {a l : Fin w.1.n}
    (h : Side w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    Next w.1.col ρ a l (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ∧
      ∀ i, r.Looks t i → aimsAt r α c t i = placesAt r α c t i ∧ placesAt r α c (t + 1) = placesAt r α c t ∧
        Out w.1.col ρ a l (placesAt r α c t) (aimsAt r α c (t + 1)) i := by
  obtain ⟨⟨e, hc, -⟩, hev, hlk⟩ := unit_event hδ hr hn h2 hFr
  have look : ∀ i, Looking r α c t i → Out w.1.col ρ a l (placesAt r α c t) (aimsAt r α c (t + 1)) i := by
    rintro i ⟨-, h3, hne, Q, σ, s, hQ, hs, hT⟩
    exact look_out (div_pos hδ hFr.1).le ho hn hc h2 w.2.2.2 h hW h3 hne hQ hs hT
  refine ⟨?_, fun i hi => ⟨(hlk i hi).2.1, (hlk i hi).1, look i (hlk i hi)⟩⟩
  rcases hev with ⟨h1, h3⟩ | ⟨i, β, b0, b1, hi, hne, h3⟩ | ⟨i, hk⟩
  · exact .inl ⟨h3, l, 0, le_rfl, zero_le_one, by rw [h1]; unfold partWay; simp, fun j _ => by rw [h1]⟩
  · exact .inl ⟨h3, i, β, b0, b1, hi, hne⟩
  · exact .inr ⟨hk.1, i, hk.2.1, hk.2.2.1, look i hk⟩

/-- The start is over near the row at time `t`. -/
def Done (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (t : ℕ) : Prop :=
  Over r α c t ∧ Close (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ

theorem Side.no_wait (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (hc : Cells (placesAt r α c t) e)
    {a l : Fin w.1.n} (h : Side w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l) (hno : ¬ Done r α c ρ t) :
    ¬ ∃ h, WaitX (placesAt r α c t) h := fun hW =>
  hno ⟨.inr (.inl (h.settled ho hn hc hW)), h.close ho hn hc⟩

/-- A good *Look* without a wrong target: the start is over. -/
theorem done_of_good (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {a l : Fin w.1.n}
    (h : Side w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l) (hS : Still (placesAt r α c t) (aimsAt r α c t) a)
    (hT : Tame (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) a l)
    (hG : SevenRowRest.Good r α c t l) : Done r α c ρ t := by
  have hy : aimsAt r α c t l = placesAt r α c t l := by
    rcases hG.1 with hk | hk
    · exact ((unit_event hδ hr hn h2 hFr).2.2 l hk).2.1
    · rcases (run_event hr (fun a b e => hFr.inj hn (congrArg (fun q : P => q 0) e))).1 with
        ⟨-, hg⟩ | ⟨i, z, -, -, hg⟩ | ⟨i, hk'⟩
      · exact absurd (by rw [hg]) hk
      · exact absurd (by rw [hg]) hk
      · by_cases hi : l = i
        · subst hi; exact (eye_of hδ hn h2 hFr hk').2.1
        · obtain ⟨z, σ, D, β, O, -, -, hg, -⟩ := hk'
          exact absurd (by rw [hg, Function.update_of_ne hi]) hk
  obtain ⟨hα, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have hcy : Cells (aimsAt r α c t) e := fun j => (he j).2
  refine ⟨?_, h.close ho hn hc⟩
  rcases good_over ho hn hc hcy h2 w.2.2.2 h hS hT hy hG.2 with ⟨hN, Ξ, hI⟩ | hH
  · refine .inl ((Six.Service.clean_iff hn h2 w.2.2.2).2 ⟨hFr, fun b l' hl' => ?_, Ξ, hI⟩)
    have hl' : Leads (placesAt r α c t) b l' := hl'
    obtain rfl := (base_odd ho).1 hl'.1
    obtain rfl := lead_one hn hc hl' h.spot.lead
    exact hN
  · exact .inr (.inr hH)

/-- **From beside the middle column**, for odd `n`: the start is over near the row, or the leader comes to the middle column
within four epochs. -/
theorem side_over (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N M : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {a l : Fin w.1.n}
    (h : Side w.1.col (placesAt r α c s) (aimsAt r α c s) ρ a l)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hM : 1 + N + (1 + N + N) ≤ M)
    (hT : r.EpochsBetween (4 + M) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ Done r α c ρ u) ∨
    ∃ t, s ≤ t ∧ r.EpochsBetween M t T ∧ Came w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l := by
  obtain ⟨A, hA, hAT⟩ := epochs_add 4 hT
  have AT := epochs_le hAT
  have sA := epochs_le hA
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  by_cases hE : ∃ t, s ≤ t ∧ t ≤ A ∧ (Done r α c ρ t ∨ Came w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l)
  · obtain ⟨t, st, tA, h3 | h3⟩ := hE
    · exact .inl ⟨t, st, by omega, h3⟩
    · exact .inr ⟨t, st, epochs_earlier tA hAT, h3⟩
  push Not at hE
  left
  have side : ∀ t, s ≤ t → t ≤ A → Side w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h
    | succ t ht ih =>
      intro htA
      have h3 := ih (by omega)
      have hx := (run_next hδ hr ho hn h2 (fr t ht) h3 (h3.no_wait ho hn (hc t ht) (hE t ht (by omega)).1)).1
      exact (side_next ho hn (hc t ht) (hc (t + 1) (by omega)) h3 hx).resolve_right (hE (t + 1) (by omega) htA).2
  have nx := fun t (ht : s ≤ t) (htA : t ≤ A) =>
    run_next hδ hr ho hn h2 (fr t ht) (side t ht htA) ((side t ht htA).no_wait ho hn (hc t ht) (hE t ht htA).1)
  obtain ⟨A1, h1, A2, h3, A3, h4, A4, h5, h6⟩ := hA
  have h6 : A4 ≤ A := h6
  have q1 := h1.1
  have q2 := h3.1
  have q3 := h4.1
  have q4 := h5.1
  -- after the first epoch the followers other than `a` rest
  have still : ∀ t, A1 ≤ t → t ≤ A → Still (placesAt r α c t) (aimsAt r α c t) a := by
    intro t ht htA f hf hfa
    obtain ⟨u, v, su, uv, vA, hk, -⟩ := h1.2 f
    refine carry (S := fun t => (aimsAt r α c t f).2 = (placesAt r α c t f).2) (a := u) (by omega)
      (by rw [((nx u su (by omega)).2 f hk).1]) fun z hz hzt hS => ?_
    exact (rest_next (nx z (by omega) (by omega)).1 (side z (by omega) (by omega)).spot.lead
      (same_inner hn (hc t (by omega)) (hc z (by omega)) hf) hfa hS).2
  -- after the second epoch the leader has no old service target
  have aim : ∀ t, A2 ≤ t → t ≤ A → Aim w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l (Level (placesAt r α c t) a) := by
    intro t ht htA
    obtain ⟨u, v, su, uv, vA, hk, -⟩ := h3.2 l
    refine carry (S := fun t => Aim w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l (Level (placesAt r α c t) a)) (a := u + 1)
      (by omega) ?_ fun z hz hzt hS => ?_
    · obtain ⟨-, e1, hO⟩ := (nx u (by omega) (by omega)).2 l hk
      have hs := (side u (by omega) (by omega)).spot
      rw [e1]
      rcases hO with ⟨hin, -⟩ | ⟨e3, -⟩ | ⟨-, ⟨-, hm, -⟩ | ⟨-, hm⟩⟩
      · exact absurd hs.lead.2 (hin 0 hs.lead.1)
      · exact absurd e3.symm hs.ne
      · exact .inl hm
      · exact .inr hm
    · have hz1 := side z (by omega) (by omega)
      have hlev : ∀ Ξ, Level (placesAt r α c z) a Ξ → Level (placesAt r α c (z + 1)) a Ξ := fun Ξ hl =>
        still_level hn (hc z (by omega)) (hc (z + 1) (by omega)) (nx z (by omega) (by omega)).1 hz1.spot.lead
          (still z (by omega) (by omega)) hl
      rcases aim_next ho hn (hc z (by omega)) (hc (z + 1) (by omega)) hlev hlev hz1 hS (nx z (by omega) (by omega)).1 with
        ⟨-, m⟩ | ⟨Ξ, -, m, -⟩
      · exact m
      · exact absurd (by rw [m]) (side (z + 1) (by omega) (by omega)).spot.off
  -- after the third epoch `a` is tame
  have tame : ∀ t, A3 ≤ t → t ≤ A → Tame (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) a l := by
    intro t ht htA
    obtain ⟨u, v, su, uv, vA, hk, -⟩ := h4.2 a
    refine carry (S := fun t => Tame (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) a l) (a := u) (by omega)
      (.inl (by rw [((nx u (by omega) (by omega)).2 a hk).1])) fun z hz hzt hS => ?_
    exact tame_next ho hn (hc z (by omega)) (hc (z + 1) (by omega)) (side z (by omega) (by omega)) (still z (by omega) (by omega))
      (aim z (by omega) (by omega)) hS (nx z (by omega) (by omega)).1
  -- in the fourth epoch the leader looks without a good view, and breaks
  obtain ⟨u, v, su, uv, vA, hk, -⟩ := h5.2 l
  obtain ⟨-, e1, hO⟩ := (nx u (by omega) (by omega)).2 l hk
  have hsu := side u (by omega) (by omega)
  have mode : Mode (palette w.1.col).card (placesAt r α c (u + 1)) ρ (placesAt r α c (u + 1) l) (aimsAt r α c (u + 1) l) := by
    rcases hO with ⟨hin, -⟩ | ⟨e3, -⟩ | ⟨-, ⟨-, hm, -⟩ | ⟨hV, -⟩⟩
    · exact absurd hsu.spot.lead.2 (hin 0 hsu.spot.lead.1)
    · exact absurd e3.symm hsu.spot.ne
    · rw [e1]; exact hm
    · exact absurd (done_of_good hδ hr ho hn h2 (fr u (by omega)) hsu (still u (by omega) (by omega)) (tame u (by omega) (by omega))
        ⟨.inl hk, hV⟩) (hE u (by omega) (by omega)).1
  set B := u + 1 with hB
  have sB : s ≤ B := by omega
  have BA : B ≤ A := by omega
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) h.spot.lead
  by_cases hG : ∃ t, B ≤ t ∧ t < T ∧ SevenRowRest.Good r α c t l
  swap
  · -- no good *Look* any more
    push Not at hG
    obtain ⟨D, hD, hDT⟩ := epochs_add (1 + N) (epochs_fewer (epochs_earlier BA hAT) hM)
    have DT := epochs_le hDT
    have hBs := (side B sB BA).beside hn (hc B sB) mode
    obtain ⟨t, st, tD, k1, k3 | k3⟩ := SevenRowRest.beside_ends hδ hr ho hn h2 (fr B sB) hBs
      (fun t a' b l' hl' => by rw [lead_one hn (hc t (by omega)) hl' (hl₀ t (by omega))]; exact hG t a' (by omega)) hN hD
    · exact ⟨t, by omega, by omega, .inr (.inl k3), k1.close ho hn (hc t (by omega))⟩
    · obtain ⟨u', tu, uT, h7, h8⟩ := SevenRowRest.far_ends hδ hr ho hn h2 (N := N) (fr t (by omega)) (by linarith) k3 hN
        (epochs_earlier tD hDT)
      exact ⟨u', by omega, uT, .inr (.inl h7), h8.close ho hn (hc u' (by omega))⟩
  -- the first good *Look*
  obtain ⟨Bt, tT, hgood⟩ := Nat.find_spec hG
  have hmin := fun z => Nat.find_min hG (m := z)
  set t₀ := Nat.find hG with ht₀
  by_cases hD : ∃ t, B ≤ t ∧ t ≤ t₀ ∧ Done r α c ρ t
  · obtain ⟨t, k1, k3, k4⟩ := hD
    exact ⟨t, by omega, by omega, k4⟩
  push Not at hD
  have key : ∀ t, B ≤ t → t ≤ t₀ → Side w.1.col (placesAt r α c t) (aimsAt r α c t) ρ a l ∧
      Still (placesAt r α c t) (aimsAt r α c t) a ∧ Tame (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) a l ∧
      Mode (palette w.1.col).card (placesAt r α c t) ρ (placesAt r α c t l) (aimsAt r α c t l) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨side B sB BA, still B (by omega) BA, tame B (by omega) BA, mode⟩
    | succ t ht ih =>
      intro htt
      obtain ⟨i1, i2, i3, i4⟩ := ih (by omega)
      have ct := hc t (by omega)
      have ct' := hc (t + 1) (by omega)
      have hx := (run_next hδ hr ho hn h2 (fr t (by omega)) i1 (i1.no_wait ho hn ct (hD t ht (by omega)))).1
      have m := mode_next ho hn ct ct' i1 i4 hx fun hch hV => hmin t (by omega) ⟨ht, by omega, .inr fun h' => hch (by
        unfold aimsAt shape; rw [h']), hV⟩
      refine ⟨(side_next ho hn ct ct' i1 hx).resolve_right fun hC => ?_, fun f hf hfa => ?_,
        tame_next ho hn ct ct' i1 i2 (.inl i4) i3 hx, m⟩
      · rcases aim_next (P := fun _ => False) (P' := fun _ => True) ho hn ct ct' (fun _ => False.elim) (fun _ _ => trivial) i1 (.inl i4) hx
          with ⟨m1, -⟩ | ⟨Ξ, hΞ, -⟩
        · rw [hC.mid, mul_zero] at m1; exact lt_irrefl _ m1
        · exact hΞ
      · have hf := same_inner hn ct' ct hf
        exact (rest_next hx i1.spot.lead hf hfa (i2 f hf hfa)).2
  obtain ⟨i1, i2, i3, -⟩ := key t₀ Bt le_rfl
  exact ⟨t₀, by omega, by omega, done_of_good hδ hr ho hn h2 (fr t₀ (by omega)) i1 i2 i3 hgood⟩

/-- **The leader is on the middle column and `a` is not low**: the start is over near the row, or all robots are on one height
while an old target of a follower is pending (`SevenCalledEnds.Halted`). -/
theorem came_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {a l : Fin w.1.n}
    (h : Came w.1.col (placesAt r α c s) (aimsAt r α c s) ρ a l) (ha : ρ - 1 / 10 ≤ (aimsAt r α c s a).2)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10))
    (hT : r.EpochsBetween (2 + (N + 2) + (1 + N + N)) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ Done r α c ρ u) ∨ ∃ t, s ≤ t ∧ r.EpochsBetween (1 + N + N) t T ∧ Halted r α c ρ t := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨A, hA, hAT⟩ := epochs_add (2 + (N + 2)) hT
  have AT := epochs_le hAT
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  have hC : Column w.1.col (placesAt r α c s) (aimsAt r α c s) ρ l := by
    have fol : ∀ f, f ≠ l → ρ - 1 / 10 ≤ (aimsAt r α c s f).2 ∧ (aimsAt r α c s f).2 ≤ (placesAt r α c s f).2 ∧
        (placesAt r α c s f).2 ≤ ρ := fun f hf => by
      have hf := (SevenCalledEnds.inner_ne ho hn (hc s le_rfl) h.lead).2 hf
      by_cases hfa : f = a
      · subst hfa; exact ⟨ha, h.near.2⟩
      · exact h.foll f hf hfa
    refine ⟨h.mid, ⟨by linarith [h.low.1], h.low.2⟩, fun f hf => ?_, fun f hf => .inr (fol f hf).2.1, .inl ?_⟩
    · obtain ⟨a1, a2, a3⟩ := fol f hf
      exact ⟨⟨a1.trans a2, a3⟩, a1, a2.trans a3⟩
    · rw [h.rest]
      exact ⟨h.mid, by linarith [h.low.1], le_rfl⟩
  rcases column_ends hδ hr ho hn h2 hFr h.lead hC hN hA with ⟨t, st, tA, hF⟩ | ⟨t, st, tA, hO, hCl⟩ | ⟨t, st, tA, -, hH⟩
  · left
    obtain ⟨u, tu, uT, h4, h5⟩ := SevenRowRest.far_ends hδ hr ho hn h2 (N := N) (p2_frame δ hδ w r hr hn h2 α c s hFr t st)
      (by linarith) hF hN (epochs_earlier tA hAT)
    exact ⟨u, by omega, uT, .inr (.inl h4), h5.close ho hn (hc u (by omega))⟩
  · exact .inl ⟨t, st, by omega, hO, hCl⟩
  · exact .inr ⟨t, st, epochs_earlier tA hAT, hH⟩

/-- **The leader is on the middle column and `a` is served or called**: the target of `a` is more than `1/10` below the
row. -/
def Served (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (s : ℕ) : Prop :=
  ∃ a l, Came w.1.col (placesAt r α c s) (aimsAt r α c s) ρ a l ∧ (aimsAt r α c s a).2 < ρ - 1 / 10

end runs

/-! ## What is left of `SideEnds` -/

section final

open SevenCalledEnds (Halted LevelEnds SideEnds)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The rest**, STATED ONLY: for odd `n`, from a state in which the leader rests on its base and the follower next to the
middle has a target more than `1/10` below the row (`Served`; how the state arose is not asked), the start is over in time,
near the row `ρ`. -/
def ServedEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → Served r α c ρ s → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ

/-- A dropped row with the leader beside the middle column. -/
theorem side_of_dropped (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {s : ℕ} {l : Fin w.1.n}
    (hc : Cells (placesAt r α c s) e) (hl : Leads (placesAt r α c s) 0 l) (h0 : (placesAt r α c s l).1 ≠ 0)
    (h : Dropped r α c ρ s) : ∃ a, Side w.1.col (placesAt r α c s) (aimsAt r α c s) ρ a l := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨a, a1, a2, a3⟩ := beside_ex ho hn hc h0
  obtain ⟨e1, e2⟩ := h.2 l hl
  have e3 := (h.1.lead l hl).1
  refine ⟨a, ⟨hl, a1, a2, a3, e3.le, fun f hf _ => ?_⟩, fun f hf _ => ?_, ?_, ?_, .inl (.inl ⟨by rw [e1], e2.ne, by rw [e1]⟩)⟩
  · obtain ⟨b1, b2, b3⟩ := h.1.foll f hf; exact ⟨b1.trans b2, b3⟩
  · obtain ⟨b1, b2, -⟩ := h.1.foll f hf; exact ⟨b1, b2⟩
  · obtain ⟨b1, b2, b3⟩ := h.1.foll a a1; exact ⟨by linarith, b2, b3⟩
  · rw [e1, e3]; constructor <;> linarith

/-- **From a dropped row with the leader off the middle column**, for odd `n`, whether its *Looks* are good or not: the start
is over near the row, or a level row with old targets (`Halted`) or a state `Served` is reached, with `M` epochs left. -/
theorem dropped_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T M : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {l : Fin w.1.n}
    (hl : Leads (placesAt r α c s) 0 l) (h0 : (placesAt r α c s l).1 ≠ 0) (h : Dropped r α c ρ s)
    (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (hT : r.EpochsBetween (99 * epochs δ w.1 + M) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ Done r α c ρ u) ∨
      ∃ t, s ≤ t ∧ r.EpochsBetween M t T ∧ (Halted r α c ρ t ∨ Served r α c ρ t) := by
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 hn hsp
  set N := 30 * epochs δ w.1 with hNd
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  obtain ⟨a, hS⟩ := side_of_dropped ho hn (hc s le_rfl) hl h0 h
  rcases side_over hδ hr ho hn h2 (N := N) (M := 2 + (N + 2) + (1 + N + N) + M) hFr hS hN (by omega) (epochs_fewer hT (by omega)) with
    h3 | ⟨t, st, htT, hC⟩
  · exact .inl h3
  by_cases ha : ρ - 1 / 10 ≤ (aimsAt r α c t a).2
  swap
  · exact .inr ⟨t, st, epochs_fewer htT (by omega), .inr ⟨a, l, hC, not_le.1 ha⟩⟩
  obtain ⟨D, hD, hDT⟩ := epochs_add (2 + (N + 2) + (1 + N + N)) htT
  have DT := epochs_le hDT
  rcases came_ends hδ hr ho hn h2 (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hC ha hN hD with ⟨u, tu, uD, h4⟩ | ⟨u, tu, huD, h4⟩
  · exact .inl ⟨u, by omega, by omega, h4⟩
  · exact .inr ⟨u, by omega, epochs_earlier (epochs_le huD) hDT, .inl h4⟩

/-- **`SideEnds` from the two rests on the middle column.** -/
theorem sideEnds_of (h : LevelEnds) (h' : ServedEnds) : SideEnds := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  refine ⟨99 + (C + C'), fun δ hδ w hn ho h2 r hr α c ρ s hFr hD hsp T hT ⟨l, hl, h0, _⟩ => ?_⟩
  rw [Nat.add_mul] at hT
  rcases dropped_ends hδ hr ho hn h2 hFr hl h0 hD hsp hT with ⟨u, su, uT, hO, hC⟩ | ⟨t, st, htT, hH | hS⟩
  · exact ⟨u, su, uT, hO, hC⟩
  · obtain ⟨u, tu, uT, hO, hC⟩ := h δ hδ w hn ho h2 r hr α c ρ t (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hH hsp T
      (epochs_fewer htT (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    exact ⟨u, by omega, uT, hO, hC⟩
  · obtain ⟨u, tu, uT, hO, hC⟩ := h' δ hδ w hn ho h2 r hr α c ρ t (p2_frame δ hδ w r hr hn h2 α c s hFr t st) hS hsp T
      (epochs_fewer htT (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    exact ⟨u, by omega, uT, hO, hC⟩

/-- **`RowOver` for all odd `n` from the two rests on the middle column.** -/
theorem rowOver_odd_of_served (h : LevelEnds) (h' : ServedEnds) : SevenRowRest.RowOverFor Odd :=
  SevenCalledEnds.rowOver_odd_of h (sideEnds_of h h')

end final

end SevenSideEnds

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
