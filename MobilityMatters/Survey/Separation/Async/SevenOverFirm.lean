module

public import MobilityMatters.Survey.Separation.Async.SevenTrueBreaks

@[expose] public section

/-!
# Seventh revision for `separation/async`: `OverFirm`, reduced to followers that climb

Hub task 7171.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenOver.OverFirm` is neither proved nor refuted here.**  Its half (b) and the leaders' part of its half (a) are proved
for all runs.  The followers' part of (a) is left; for starts that are a frame it follows from `NoClimb` (task 7169).

| source | Lean | status |
|---|---|---|
| ours, on p. 187: what the leaders keep at every framed time of every run | `SevenOverFirm.Kept`, `SevenOverFirm.kept_run` | DEFINED; PROVED, no hypothesis |
| ours, half (b): no pending move of the middle leader crosses the middle, in any framed state | `SevenOverFirm.side_run` | PROVED, no hypothesis |
| ours, half (a), leaders: in a settled break their targets are on their columns, not above them, not below the lowest leader | `SevenOverFirm.lead_run` | PROVED, no hypothesis |
| ours, half (a), followers: none that is exactly `1/10` below the lowest leader has a higher target | `SevenOverFirm.LastHeight` | PROVED: `lastHeight` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours: that is all that is left | `SevenOverFirm.overFirm_iff : OverFirm ↔ LastHeight` | PROVED |
| ours: the followers' part, for a run whose start is a frame | `SevenOverFirm.last_of_noClimb` | PROVED (CONDITIONAL: `SevenTrueBreaks.NoClimb`) |
| ours: the followers' part, for a run whose start is no frame | `SevenOverFirm.RowLast` | PROVED for all `n`: `rowLast` (`Async/SevenEvenClimb.lean`, task 7189) |
| ours: both halves for all runs | `OverFirm` by `SevenOverFirm.overFirm_of` | PROVED (CONDITIONAL: `NoClimb`, `RowLast`) |
| ours, S7: from the end of the start to a clean state | `OverClean` by `SevenOverFirm.overClean_of_parts` | PROVED (CONDITIONAL: `NoClimb`, `RowLast`) |
| ours, S7 only for runs whose start is a frame | `SevenOverFirm.overClean_frame` | PROVED (CONDITIONAL: `NoClimb`) |

`NoClimb` is stated in `Async/SevenTrueBreaks.lean` and proved in `Async/SevenEvenClimb.lean`, task 7189.

## Why

* **(b).**  On the first level row an old target of rule C is between the place of the middle leader and the middle
  (`kept_of_row`), and every *Look* of the middle leader gives a target on its own side (`look_side`).
* **(a), leaders.**  A leader gets a higher target only from a sound view (`look_up`).  Then all leaders are near their
  bases, so no leader rises while one is at `2/5`.  A leader at `2/5` gets a lower target at `2/5` only towards another
  leader at `2/5` that is lower (`look_down`), and that one does not rise.
* **(a), followers.**  A higher target comes from a *Look* at which all leaders are on their base columns
  (`SevenTrueBreaks.foll_look`).  For the claim to fail, the lowest leader must reach `2/5` while such a target is pending
  and all followers are at least at `1/10` below it.  This is the climb that `NoClimb` excludes for starts on a frame.

## What is left (a flat list)

1. `NoClimb` (task 7169).
2. `RowLast`.  The run enters the frame by a level row, and a leader can have an old target of rule C.  It can pass `2/5`
   on the row; then the places are a complete break for a moment, and followers that look get targets `1/10` lower.  So
   `SevenTrueBreaks.fine_run`, which stops at the first complete break, does not apply.  By hand, not proved: followers stay
   within `1/10` of the row, with no higher target, until all leaders are near their bases; from then on only a climb as
   in `NoClimb` could spoil the claim.

`OverFirm` implies `RowLast`, so a refutation of `RowLast` refutes `OverFirm`; it would not by itself refute `OverClean`.
A refutation of `NoClimb` would not by itself refute `OverFirm`.

## Search: evidence, not a proof

Own C++ program with the literal rule, about 16 CPU-minutes, sampled, not exhaustive.  **Doubles with tolerance `10⁻⁷`, not
exact arithmetic**, but every comparison was recorded: values taken as equal differed by at most `9·10⁻¹⁵`, values taken as
different by at least `4.9·10⁻⁷`.  Test: every settled state is `Firm`, and no target is across the middle.

* **Starts**: idle frames; for `n = 6` with two colours also `SevenPhi.bad_run` and its neighbours; level rows whose leaders
  have old targets of rule C, also starting at `2/5`, passing it, or ending there.
* `n = 5, 6, 7` with two colours, `n = 6` with three: `8.3·10⁸` steps, `1.1·10⁷` settled states, `9.9·10⁶` of them with a
  pending move.  All were firm, and no target was across the middle.
* **Planted** old targets of followers, `n = 5, 6`: `1.9·10⁸` steps, `2.5·10⁶` settled states, all firm.
* **Control**: with `1/10` instead of `3/4` in the clause "out to `1/2`" the same program finds 10 settled states that are
  not firm (`n = 5`), by a follower on the last height with a higher target.  It also meets transient homecomings as in
  task 7160.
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

namespace SevenOverFirm

open Settle (Cells facts_of outward_side mix_lt mix_le)
open SevenSpan (Calm plc tgt)
open SevenOver (Firm OverFirm)
open SevenTrueBreaks (Under Below Fine Goes Move NoClimb offs_le)

/-! ## One *Look* of a leader, every rule -/

section looks

variable {n m : ℕ} {x x' y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b β : ℝ} {i l : Fin n} {z : ℝ × ℝ}

theorem far_of_offs {u : ℝ} (h : offs b u = 2 / 5) : ¬ |u - b| ≤ 1 / 3 := fun h' => by
  have := offs_le b u
  linarith

/-- **A new target of the middle leader is not on the other side of the middle**, whatever rule acts. -/
theorem look_side (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : SevenTrueBreaks.Sees col x i z) (h0 : b = 0) :
    0 ≤ (x i).1 * z.1 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, rfl⟩ := hL
  have hc' : Cells (lower (x i).2 x) e := hc
  have hF : Facts n (palette col) Q (x i).1 := facts_of (x := lower (x i).2 x) hn hc' hQ
  refine SevenTrueBreaks.side_right (b := b) (v := t.1) (fun h0 => ?_) b0 b1 h0
  rcases hs with ⟨-, H, -, ⟨-, rfl⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨-, ⟨-, h, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, hs⟩⟩
  · exact mul_self_nonneg _
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    show 0 ≤ (x i).1 * b'
    rw [h0, mul_zero]
  · exact mul_self_nonneg _
  · exact mul_self_nonneg _
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl (SevenTrueBreaks.inner_not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases hs with ⟨-, ht⟩ | ⟨-, w, -, hB⟩
  · exact (Settle.tame_three hF hb' hw' ht).1 h0
  rcases hB with ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · exact mul_self_nonneg _
  · exact mul_self_nonneg _
  · rw [div_eq_mul_inv]; exact outward_side (by norm_num) h0
  · exact outward_side (by norm_num) h0
  · rw [div_eq_mul_inv]; exact outward_side (by norm_num) h0
  · exact mul_self_nonneg _

/-- **One *Look* of a leader, also when the break is complete**: a homecoming, no move, a sound view, or the break. -/
theorem look_any (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : SevenTrueBreaks.Sees col x i z) :
    (∃ H s, (0 ≤ offs b (x i).1 ∧ (x i).2 = H + offs b (x i).1 / 4) ∧ 0 ≤ s ∧ s ≤ 1 ∧ z.1 = b + s * ((x i).1 - b) ∧
      z.2 = H + s * offs b (x i).1 / 4) ∨ z = x i ∨
    ((∀ b' l, Leads x b' l → Near (x l).1 b') ∧ |z.1 - b| ≤ 1 / 3) ∨
    ∃ w t β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) t β ∧ Goes (palette col).card x b i w t := by
  by_cases hW : ∃ h, WaitAt n (Finset.univ.image x) h
  swap
  · rcases SevenTrueBreaks.lead_look hn hc hl hL hW with ⟨H, -, h2, s, s0, s1, h3, h4⟩ | h | ⟨w, -, -, t, β, b0, b1, hz, -, hG⟩
    · exact .inl ⟨H, s, ⟨(h2 b i hl).1.1, (h2 b i hl).2⟩, s0, s1, h3, h4⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨w, t, β, b0, b1, hz, hG⟩))
  obtain ⟨h, hW⟩ := hW
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => SevenTrueBreaks.inner_not_lead hu hl
  rcases hs with ⟨-, H, hH, ⟨hu', -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨-, ⟨-, h', -, ⟨hu', -⟩ | ⟨-, rfl⟩⟩ | ⟨hno, -⟩⟩
  · exact absurd hu' hu
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    obtain ⟨-, h2, -⟩ := (SevenSpan.home_iff hA).1 hH
    have := (h2 b' i hl).2
    refine .inl ⟨H + (x i).2, 1 - β, ⟨(h2 b' i hl).1.1, by linarith⟩, by linarith, by linarith,
      by unfold partWay; simp only; ring, ?_⟩
    unfold partWay; simp only
    linear_combination (1 - β) * this
  · exact absurd hu' hu
  · exact .inr (.inl (SevenSpan.way_self (x i) β))
  · refine absurd ⟨h - (x i).2, (SevenSpan.wait_iff hA).2 ?_⟩ hno
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff (SevenSpan.image_iff x)).1 hW
    exact ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h2 j hj]⟩

/-- **A leader gets a higher target only from a sound view.** -/
theorem look_up (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : SevenTrueBreaks.Sees col x i z) (hz : (x i).2 < z.2) :
    (∀ b' l, Leads x b' l → Near (x l).1 b') ∧ |z.1 - b| ≤ 1 / 3 := by
  rcases look_any hn hc hl hL with ⟨H, s, ⟨h1, h2⟩, s0, s1, -, h3⟩ | rfl | h | ⟨w, t, β, b0, b1, rfl, hG⟩
  · nlinarith
  · exact absurd hz (lt_irrefl _)
  · exact h
  · have ht : t.2 ≤ (x i).2 := by
      rcases hG with ⟨-, ⟨_, l, -, -, -, h, -, rfl⟩ | rfl | ⟨-, -, h⟩⟩ | ⟨-, ⟨-, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, h⟩⟩
      · exact h.le
      · exact le_rfl
      · exact h.le
      · exact h.le
      · exact h.le
      · exact h
    have : (partWay (x i) t β).2 ≤ (x i).2 := mix_le b0 b1 le_rfl ht
    exact absurd hz (not_lt.2 this)

/-- **A leader at `2/5` with a new target at `2/5`** stays, or it goes down, not below another leader that is at `2/5`. -/
theorem look_down (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : SevenTrueBreaks.Sees col x i z) (ho : offs b (x i).1 = 2 / 5)
    (hz : offs b z.1 = 2 / 5) : z.2 = (x i).2 ∨
      ∃ b' l, Leads x b' l ∧ offs b' (x l).1 = 2 / 5 ∧ (x l).2 < (x i).2 ∧ (x l).2 ≤ z.2 := by
  rcases look_any hn hc hl hL with ⟨H, s, ⟨h1, h2⟩, s0, s1, h4, h3⟩ | rfl | ⟨h, -⟩ | ⟨w, t, β, b0, b1, rfl, hG⟩
  · left
    rw [h4, SevenSpan.offs_scale s0, ho] at hz
    have : s = 1 := by linarith
    rw [h3, h2, this]; ring
  · exact .inl rfl
  · exact absurd (h b i hl) (SevenOver.not_near_of_offs ho)
  · have e2 : (partWay (x i) t β).2 = (x i).2 + β * (t.2 - (x i).2) := rfl
    rcases hG with ⟨-, ⟨b', l, -, hl', ho', h, -, rfl⟩ | rfl | ⟨-, -, h⟩⟩ | ⟨h, -⟩
    · right
      refine ⟨b', l, hl', ho', h, ?_⟩
      rw [e2]
      exact Settle.le_mix b0 b1 h.le le_rfl
    · left; rw [e2]; ring
    · left; rw [e2, h]; ring
    · exact absurd ho h

/-! ## What holds for the leaders at every framed time -/

/-- **What the leaders keep.**  `side`: no pending move of the middle leader crosses the middle.  `up`: a target is higher
only while place and target are within `1/3` of the base.  `down`: a leader at `2/5` whose target is at `2/5` too rests, or
some leader has its place and its target not above that target. -/
structure Kept (x y : Fin n → ℝ × ℝ) : Prop where
  side : ∀ l, Leads x 0 l → 0 ≤ (x l).1 * (y l).1
  up : ∀ b l, Leads x b l → (x l).2 < (y l).2 → |(x l).1 - b| ≤ 1 / 3 ∧ |(y l).1 - b| ≤ 1 / 3
  down : ∀ b l, Leads x b l → offs b (x l).1 = 2 / 5 → offs b (y l).1 = 2 / 5 → (y l).2 = (x l).2 ∨ Under (y l).2 x y

theorem Kept.not_up (K : Kept x y) (hl : Leads x b l) (ho : offs b (x l).1 = 2 / 5) : (y l).2 ≤ (x l).2 :=
  not_lt.1 fun h => far_of_offs ho (K.up b l hl h).1

theorem Kept.rest (x : Fin n → ℝ × ℝ) : Kept x x :=
  ⟨fun _ _ => mul_self_nonneg _, fun _ _ _ h => absurd h (lt_irrefl _), fun _ _ _ _ _ => .inl rfl⟩

/-- **A pending move keeps it.** -/
theorem Kept.move (K : Kept x y) (M : Move x y x' e i β) : Kept x' y := by
  have h0 := M.b0
  have h1 := M.b1
  refine ⟨fun l hl => ?_, fun b l hl h => ?_, fun b l hl ho hy => ?_⟩ <;> have hl' := M.lead hl <;> by_cases hli : l = i
  · subst hli
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [M.own]; rfl
    rw [e1]
    exact SevenTrueBreaks.side_left (b := 0) (fun _ => K.side l hl') h0 h1 rfl
  · rw [M.rest l hli]; exact K.side l hl'
  · subst hli
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [M.own]; rfl
    have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [M.own]; rfl
    have hlt : (x l).2 < (y l).2 := by
      by_contra hno
      have := Settle.le_mix h0 h1 (not_lt.1 hno) le_rfl
      rw [← e2] at this
      linarith
    obtain ⟨a, a'⟩ := K.up b l hl' hlt
    exact ⟨by rw [e1]; exact Settle.mid_le h0 h1 a a', a'⟩
  · rw [M.rest l hli] at h ⊢; exact K.up b l hl' h
  · subst hli
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [M.own]; rfl
    have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [M.own]; rfl
    by_cases hx : offs b (x l).1 = 2 / 5
    · rcases K.down b l hl' hx hy with h | h
      · left; rw [e2, h]; ring
      · exact .inr (M.under h)
    · left
      rw [e1, SevenOver.offs_mix (fun hb => by subst hb; exact K.side l hl') h0 h1, hy] at ho
      have : (1 - β) * (2 / 5 - offs b (x l).1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · rw [e2, show β = 1 by linarith]; ring
      · exact absurd (by linarith) hx
  · rw [M.rest l hli] at ho ⊢
    exact (K.down b l hl' ho hy).imp id M.under

/-- **A *Look* keeps it**, whatever rule acts. -/
theorem Kept.look (K : Kept x y) (hn : 5 ≤ n) (hc : Cells x e) (hi : y i = x i) (hne : ∀ j, j ≠ i → y' j = y j)
    (hL : SevenTrueBreaks.Sees col x i (y' i)) : Kept x y' := by
  have under : ∀ {c}, (∀ b, Leads x b i → (y' i).2 ≤ (x i).2) → Under c x y → Under c x y' := by
    rintro c hno ⟨b, l, hl, a, a'⟩
    refine ⟨b, l, hl, a, ?_⟩
    by_cases hli : l = i
    · subst hli; exact (hno b hl).trans a
    · rw [hne l hli]; exact a'
  have noup : ∀ {b l}, Leads x b l → offs b (x l).1 = 2 / 5 → ∀ b, Leads x b i → (y' i).2 ≤ (x i).2 :=
    fun hl ho b' hb' => not_lt.1 fun h => SevenOver.not_near_of_offs ho ((look_up hn hc hb' hL h).1 _ _ hl)
  refine ⟨fun l hl => ?_, fun b l hl h => ?_, fun b l hl ho hy => ?_⟩ <;> by_cases hli : l = i
  · subst hli; exact look_side hn hc hl hL rfl
  · rw [hne l hli]; exact K.side l hl
  · subst hli
    obtain ⟨a, a'⟩ := look_up hn hc hl hL h
    exact ⟨le_of_lt (a b l hl), a'⟩
  · rw [hne l hli] at h ⊢; exact K.up b l hl h
  · subst hli
    rcases look_down hn hc hl hL ho hy with h | ⟨b', l', hl', ho', h, h'⟩
    · exact .inl h
    · refine .inr ⟨b', l', hl', h', ?_⟩
      rw [hne l' fun hh => by subst hh; exact lt_irrefl _ h]
      exact (K.not_up hl' ho').trans h'
  · rw [hne l hli] at hy ⊢
    exact (K.down b l hl ho hy).imp id (under (noup hl ho))

/-- **On a level row in the frame it holds**: an old target of rule C is between the place and the equidistant place. -/
theorem kept_of_row {p g : Fin n → P} {α c : ℝ} (hn : 5 ≤ n) (hF : Framed α c p g) (hR : RowPhase p g) :
    Kept (shape n α c p) (shape n α c g) := by
  obtain ⟨hα, e, he⟩ := hF
  obtain ⟨L, R, k, h⟩ := hR
  have flat : ∀ l, (shape n α c g l).2 = (shape n α c p l).2 := fun l => by
    show (g l 1 - 0) / α = (p l 1 - 0) / α
    rw [h.flat l]
  refine ⟨fun l hl => ?_, fun b l _ hlt => absurd hlt (by rw [flat l]; exact lt_irrefl _), fun b l _ _ _ => .inl (flat l)⟩
  have hc : Cells (shape n α c p) e := fun j => (he j).1
  have ho : Odd n := by
    by_contra ho
    have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    rcases (base_even ho).1 hl.1 with h | h <;> linarith
  obtain ⟨-, hb⟩ := (Settle.lead_iff hn hc).1 hl
  have hm := Settle.row_middle hn hα ho (fun j => (he j).1) h (i := l) (by rw [← hb]; exact hl.1)
  have hm : Two.place n L R (k l) = c := by
    rcases div_eq_zero_iff.1 hm with h | h
    · linarith
    · exact absurd h hα.ne'
  show 0 ≤ fold n ((p l 0 - c) / α) * fold n ((g l 0 - c) / α)
  rw [fold_odd ho, fold_odd ho, div_mul_div_comm]
  refine div_nonneg ?_ (mul_self_nonneg α)
  rcases h.way l with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [hm] at *
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

/-! ## Settled states -/

/-- There is a lowest leader. -/
theorem lowest (hn : 5 ≤ n) (hc : Cells x e) : ∃ b l, Leads x b l ∧ ∀ b' l', Leads x b' l' → (x l).2 ≤ (x l').2 := by
  obtain ⟨b₀, l₀, h₀⟩ := Settle.lead_ex hn hc
  obtain ⟨l, hl, hm⟩ := (Finset.univ.filter fun l => ∃ b, Leads x b l).exists_min_image (fun l => (x l).2)
    ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, b₀, h₀⟩⟩
  obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hl).2
  exact ⟨b, l, hb, fun b' l' h => hm l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, b', h⟩)⟩

/-- **The leaders of a settled break are as `Firm` asks**: their targets are on their own columns, not higher than their
places, and not below the lowest leader. -/
theorem Kept.lead (K : Kept x y) (hS : Settled x y) {μ : ℝ} (hμ : ∀ b l, Leads x b l → μ ≤ (x l).2) (hl : Leads x b l) :
    offs b (x l).1 = 2 / 5 ∧ (y l).1 = (x l).1 ∧ μ ≤ (y l).2 ∧ (y l).2 ≤ (x l).2 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := hS b l hl
  refine ⟨h1, ?_, ?_, K.not_up hl h1⟩
  · have h3 := h2.trans h1.symm
    unfold offs at h3
    split_ifs at h3 with hb
    · subst hb
      have h4 := K.side l hl
      rcases abs_eq_abs.1 h3 with h | h
      · exact h
      · rw [h] at h4 ⊢
        have : (x l).1 = 0 := by nlinarith [mul_self_nonneg (x l).1]
        rw [this, neg_zero]
    · rcases sign_cases hb with h | h <;> rw [h] at h3 <;> linarith
  · rcases K.down b l hl h1 h2 with h | ⟨b', l', hl', h, -⟩
    · rw [h]; exact hμ b l hl
    · exact (hμ b' l' hl').trans h

/-- **A settled break is firm as soon as no follower on the last height has a higher target.** -/
theorem Kept.firm (K : Kept x y) (hn : 5 ≤ n) (hc : Cells x e) (hS : Settled x y)
    (hF : ∀ μ, (∃ b l, Leads x b l ∧ (x l).2 = μ) → (∀ b l, Leads x b l → μ ≤ (x l).2) →
      ∀ f, Inner n (x f).1 → (x f).2 = μ - 1 / 10 → (y f).2 ≤ μ - 1 / 10) : ∃ μ, Firm x y μ := by
  obtain ⟨b, l, hl, hm⟩ := lowest hn hc
  refine ⟨(x l).2, fun b' l' hl' => K.lead hS hm hl', ⟨b, l, hl, rfl⟩, fun f hf => ?_⟩
  have a := (hS b l hl).2 f hf
  exact ⟨a, fun h => le_antisymm (hF _ ⟨b, l, hl, rfl⟩ hm f hf h) a.2⟩

/-- In a settled state that keeps the invariant of #7169 no follower on the last height has a higher target. -/
theorem fine_last {κ : ℕ} (hf : ∀ b l, Leads x b l → ∃ S, Fine κ S x y b l) (hS : Settled x y) {μ : ℝ}
    (h0 : ∃ b l, Leads x b l ∧ (x l).2 = μ) (hμ : ∀ b l, Leads x b l → μ ≤ (x l).2) {f : Fin n} (hi : Inner n (x f).1)
    (h : (x f).2 = μ - 1 / 10) : (y f).2 ≤ μ - 1 / 10 := by
  obtain ⟨b, l, hl, e0⟩ := h0
  obtain ⟨⟨-, o2⟩, hfo⟩ := hS b l hl
  have nb : ∀ {c}, c ≤ μ → ¬ Below c x y := by
    rintro c hc ⟨b', l', hl', a, -⟩
    linarith [hμ b' l' hl']
  obtain ⟨S, hF⟩ := hf b l hl
  cases hF with
  | wait _ a1 a2 a3 a4 =>
    have e1 : (y l).2 = μ := by
      rcases a4 with a4 | ⟨b', l', hl', a, -⟩
      · rw [a4, e0]
      · linarith [hμ b' l' hl']
    rcases a3 with a3 | a3
    · rw [a3.1 f hi]; exact h.le
    · linarith [(a3 f hi).1]
  | down _ a1 a2 a3 => exact absurd a3 (nb (by linarith))
  | out _ _ _ _ a3 =>
    obtain ⟨g, hg, a, -⟩ := a3
    linarith [(hfo g hg).1]
  | home _ _ a1 => linarith
  | above _ _ _ _ a3 => exact absurd a3 (nb e0.le)
  | near a a1 => linarith
  | far a _ a1 => linarith
  | way a => linarith [(hS b l hl).1.1]
  | deep a => exact absurd (hS b l hl).1.1 a

/-- In a calm state too. -/
theorem calm_last {V : ℝ} (hC : Calm V x y) {μ : ℝ} (h0 : ∃ b l, Leads x b l ∧ (x l).2 = μ)
    (hμ : ∀ b l, Leads x b l → μ ≤ (x l).2) {f : Fin n} (hi : Inner n (x f).1) (h : (x f).2 = μ - 1 / 10) :
    (y f).2 ≤ μ - 1 / 10 := by
  rcases hC with hC | hC
  · obtain ⟨b, l, hl, e0⟩ := h0
    obtain ⟨b', l', hl', e1⟩ := hC.low
    obtain ⟨-, -, a, a'⟩ := hC.lead b l hl
    have := hμ b' l' hl'
    have e2 : (x f).2 = V := by linarith
    rw [(hC.foll f hi).2.2 e2, ← e2, h]
  · rw [(hC.foll f hi).2, ← (hC.foll f hi).1, h]

end looks

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

theorem kept_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (K : Kept (plc r α c t) (tgt r α c t)) :
    Kept (plc r α c (t + 1)) (tgt r α c (t + 1)) := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (plc r α c t) e := fun j => (he j).1
  rcases SevenTrueBreaks.run_sees hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, b0, b1, hx, hj, hy⟩ | ⟨i, hi, hx, hy, hL⟩
  · rw [hx, hy]; exact K
  · rw [hy]; exact K.move ⟨hn, hc, SevenSpan.cells_succ hr hn hFr he, b0, b1, hx, hj⟩
  · rw [hx]; exact K.look hn hc hi hy hL

/-- **The leaders keep it at every framed time of every run**, also if the run enters the frame by a level row with old
targets of rule C. -/
theorem kept_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) : Kept (plc r α c t) (tgt r α c t) := by
  obtain ⟨s, hst, ⟨α₀, c₀, h1⟩, h0⟩ := first_frame ⟨α, c, hFr.isFrame⟩
  have F0 := p2_enter δ hδ w r hr hn h2 α₀ c₀ s h1
  obtain ⟨rfl, rfl⟩ := frame_same hn hFr.isFrame (p2_frame δ hδ w r hr hn h2 α₀ c₀ s F0 t hst).isFrame
  have base : Kept (plc r α₀ c₀ s) (tgt r α₀ c₀ s) := by
    cases s with
    | zero =>
      have hg : aimAt r 0 = r.posAt 0 := rfl
      unfold tgt plc
      rw [hg]
      exact .rest _
    | succ s =>
      exact kept_of_row hn F0 (enterRow δ hδ w r hr hn h2 α₀ c₀ s (fun u hu => h0 u (by omega)) h1)
  clear hFr
  induction t, hst using Nat.le_induction with
  | base => exact base
  | succ t ht ih => exact kept_succ hr hn h2 (p2_frame δ hδ w r hr hn h2 α₀ c₀ s F0 t ht) ih

/-- **Half (b) of `OverFirm`, and more: at no framed time of a run does a pending move of the middle leader cross the
middle.**  No hypothesis; the state need not be a homecoming. -/
theorem side_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {l : Fin w.1.n} (hl : Leads (plc r α c t) 0 l) :
    0 ≤ (plc r α c t l).1 * (tgt r α c t l).1 := (kept_run hδ hr hn h2 hFr).side l hl

/-- **The leaders' part of half (a)**, no hypothesis: in a settled break of a run the target of every leader is on its own
column, not above its place and not below the lowest leader. -/
theorem lead_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (hS : Settled (plc r α c t) (tgt r α c t)) {μ : ℝ}
    (hμ : ∀ b l, Leads (plc r α c t) b l → μ ≤ (plc r α c t l).2) {b : ℝ} {l : Fin w.1.n} (hl : Leads (plc r α c t) b l) :
    offs b (plc r α c t l).1 = 2 / 5 ∧ (tgt r α c t l).1 = (plc r α c t l).1 ∧ μ ≤ (tgt r α c t l).2 ∧
      (tgt r α c t l).2 ≤ (plc r α c t l).2 := (kept_run hδ hr hn h2 hFr).lead hS hμ hl

/-- Before a settled state no state of the run was clean: a clean state stays clean, and is not settled. -/
theorem settled_not_clean (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t))
    (hS : Settled (plc r α c t) (tgt r α c t)) : ∀ s ≤ t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col := by
  intro s hst hC
  have : Clean α c (r.posAt t) (aimAt r t) w.1.col := by
    induction t, hst using Nat.le_induction with
    | base => exact hC
    | succ t _ ih =>
      clear hFr hS
      have all : ∀ u ≥ s, Clean α c (r.posAt u) (aimAt r u) w.1.col := fun u hu => by
        induction u, hu using Nat.le_induction with
        | base => exact hC
        | succ u _ ih => exact clean_keeps δ hδ w r hr hn h2 α c u ih
      exact all _ (by omega)
  obtain ⟨-, e, he⟩ := id hFr
  obtain ⟨b, l, hl⟩ := Settle.lead_ex hn (x := plc r α c t) (e := e) fun j => (he j).1
  exact SevenOver.not_near_of_offs (hS b l hl).1.1 (this.1.2.1 b l hl)

/-- **The followers' part of half (a) for a run whose start is a frame**, from `NoClimb` (task 7169) alone. -/
theorem last_of_noClimb (hN : NoClimb) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t : ℕ}
    (hS : Settled (plc r α c t) (tgt r α c t)) {μ : ℝ} (h0 : ∃ b l, Leads (plc r α c t) b l ∧ (plc r α c t l).2 = μ)
    (hμ : ∀ b l, Leads (plc r α c t) b l → μ ≤ (plc r α c t l).2) {f : Fin w.1.n} (hi : Inner w.1.n (plc r α c t f).1)
    (h : (plc r α c t f).2 = μ - 1 / 10) : (tgt r α c t f).2 ≤ μ - 1 / 10 := by
  have hFr : ∀ t, Framed α c (r.posAt t) (aimAt r t) := fun t =>
    p2_frame δ hδ w r hr hn h2 α c 0 (p2_enter δ hδ w r hr hn h2 α c 0 (by rw [start_at hr]; exact hF)) t (Nat.zero_le t)
  have hC := settled_not_clean hδ hr hn h2 (hFr t) hS
  by_cases hW : ∃ s < t, SevenSpan.Complete r α c s
  · have hW' : ∃ s, s < t ∧ SevenSpan.Complete r α c s := hW
    obtain ⟨h3, h4⟩ := Nat.find_spec hW'
    obtain ⟨V, hV⟩ := SevenTrueBreaks.trueBreaks_of hN δ hδ w hn h2 r hr α c hF (Nat.find hW')
      (fun s hs => hC s (by omega)) (fun s hs hs' => Nat.find_min hW' hs ⟨by omega, hs'⟩) h4
    have calm : ∀ u ≥ Nat.find hW', u ≤ t → Calm V (plc r α c u) (tgt r α c u) := fun u hu => by
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => .inl hV
      | succ u _ ih =>
        intro hut
        exact (SevenSpan.calm_succ hr hn h2 (hFr u) (ih (by omega)) (hC u (by omega))).1
    exact calm_last (calm t h3.le le_rfl) h0 hμ hi h
  · push Not at hW
    exact fine_last (fun b l hl => ⟨_, (SevenTrueBreaks.fine_run hN hδ hn h2 hr hF t hC hW).1 b l hl⟩) hS h0 hμ hi h

end runs

/-! ## What is left of `OverFirm` -/

/-- **The followers' part of half (a)**, at time `t` of a run: in a settled break no follower that is exactly `1/10` below
the lowest leader has a higher target. -/
def LastAt {δ : ℝ} {w : SepWorld} (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  Settled (plc r α c t) (tgt r α c t) → ∀ μ, (∃ b l, Leads (plc r α c t) b l ∧ (plc r α c t l).2 = μ) →
    (∀ b l, Leads (plc r α c t) b l → μ ≤ (plc r α c t l).2) →
      ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = μ - 1 / 10 → (tgt r α c t f).2 ≤ μ - 1 / 10

/-- The followers' part of half (a) for all runs, PROVED (`SevenEvenClimb.lastHeight`).  It is all that is left of `OverFirm`
(`overFirm_iff`). -/
def LastHeight : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c t,
  Framed α c (r.posAt t) (aimAt r t) → LastAt r α c t

/-- **The last part**, PROVED (`SevenEvenClimb.rowLast`): the same only for runs whose start is no frame.  They enter the
frame by a level row, where
leaders can have old targets of rule C (`enterRow`). -/
def RowLast : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  (∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image w.1.start)) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c t,
  Framed α c (r.posAt t) (aimAt r t) → LastAt r α c t

/-- A settled state of a run is firm if `LastAt` holds there. -/
theorem firm_of_last {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ} {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (hL : LastAt r α c t) (hS : Settled (plc r α c t) (tgt r α c t)) :
    ∃ μ, Firm (plc r α c t) (tgt r α c t) μ := by
  obtain ⟨-, e, he⟩ := id hFr
  exact (kept_run hδ hr hn h2 hFr).firm hn (e := e) (fun j => (he j).1) hS (hL hS)

/-- **`OverFirm` is exactly its followers' part.** -/
theorem overFirm_iff : OverFirm ↔ LastHeight := by
  constructor
  · intro hO δ hδ w hn h2 r hr α c t hFr hS μ ⟨b, l, hl, e0⟩ hμ f hf h
    obtain ⟨ν, hF⟩ := (hO δ hδ w hn h2 r hr α c t hFr).1 hS
    obtain ⟨b', l', hl', e1⟩ := hF.low
    obtain ⟨-, -, a, a'⟩ := hF.lead b l hl
    have e2 : ν = μ := le_antisymm (by linarith) (by have := hμ b' l' hl'; linarith)
    rw [e2] at hF
    exact ((hF.foll f hf).2 h).le
  · intro hL δ hδ w hn h2 r hr α c t hFr
    exact ⟨firm_of_last hδ hn h2 hr hFr (hL δ hδ w hn h2 r hr α c t hFr), fun _ l hl => side_run hδ hr hn h2 hFr hl⟩

/-- **`OverFirm` from `NoClimb` and the runs that enter the frame by a level row.** -/
theorem overFirm_of (hN : NoClimb) (hR : RowLast) : OverFirm := by
  refine overFirm_iff.2 fun δ hδ w hn h2 r hr α c t hFr => ?_
  by_cases hs : ∃ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start)
  · obtain ⟨α₀, c₀, h1⟩ := hs
    have F0 := p2_enter δ hδ w r hr hn h2 α₀ c₀ 0 (by rw [start_at hr]; exact h1)
    obtain ⟨rfl, rfl⟩ := frame_same hn hFr.isFrame (p2_frame δ hδ w r hr hn h2 α₀ c₀ 0 F0 t (Nat.zero_le t)).isFrame
    exact fun hS μ h0 hμ f hf h => last_of_noClimb hN hδ hr hn h2 h1 hS h0 hμ hf h
  · push Not at hs
    exact hR δ hδ w hn h2 hs r hr α c t hFr

/-- **`OverClean` from the two open statements.** -/
theorem overClean_of_parts (hN : NoClimb) (hR : RowLast) : OverClean := SevenOver.overClean_of (overFirm_of hN hR)

/-- **S7 for runs whose start is a frame**, with `C = 3`.  CONDITIONAL on `NoClimb` alone. -/
theorem overClean_frame (hN : NoClimb) {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s : ℕ} (hO : Over r α c s) {E : ℕ}
    (hE : ∀ i j, (|aimAt r s i 1 - aimAt r s j 1| + |r.posAt s i 1 - r.posAt s j 1| + α) / δ ≤ E) {T : ℕ}
    (hT : r.EpochsBetween (3 * (E + 1)) s T) : ∃ u, s ≤ u ∧ u ≤ T ∧ Clean α c (r.posAt u) (aimAt r u) w.1.col := by
  have hFr := p2_frame δ hδ w r hr hn h2 α c 0 (p2_enter δ hδ w r hr hn h2 α c 0 (by rw [start_at hr]; exact hF)) s
    (Nat.zero_le s)
  rcases hO with h | h | h
  · exact ⟨s, le_rfl, epochs_le hT, h⟩
  · obtain ⟨μ, hμ⟩ := firm_of_last hδ hn h2 hr hFr
      (fun hS μ h0 hμ f hf h => last_of_noClimb hN hδ hr hn h2 hF hS h0 hμ hf h) h
    exact SevenOver.firm_clean hδ hr hn h2 hFr hμ hE (epochs_fewer hT (by omega))
  · obtain ⟨H, hC⟩ := SevenOver.coming_of_homing h fun l hl => side_run hδ hr hn h2 hFr hl
    have sp := SevenOver.spread_units (c := c) hδ hFr.1 hE
    exact SevenOver.coming_ends hδ hr hn h2 (N := E) hFr hC
      (by have := (sp ⟨0, by omega⟩ ⟨0, by omega⟩).1; linarith) (epochs_fewer hT (by omega))

end SevenOverFirm

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
