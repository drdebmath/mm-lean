module

public import MobilityMatters.Survey.Separation.Async.SevenRestsOver

@[expose] public section

/-!
# `Rests` ends in `Over` for every colouring (our revised program, seventh revision)

Hub task 7371, after task 7350.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  No survey row is booked.
`SevenRestsOver.over_of_rests` proves that `Rests` ends if every colour is on a follower (`Shown`).  Here the other colourings are treated: both
leaders share a colour that no follower has.  So `Shown` is not needed any more.

## Results (even `n`, `Full` teams, admitted runs from a frame, `OnRows` starts)

A view of a leader is good if the places are sound for some own colour (`SevenMixed.Snd`), else bad.  `Alone`: no follower has the colour of
a leader.

* `good_go`, `bad_go`: one *Look* of a leader, for any colouring.  Off its base column a good view sends it towards `(b, Ξ)`, a bad one
  outwards by a step `δ / α` or more.  On it, a good view keeps it at a height from `low` to `Ξ`, a bad one sends it down.
* `foll_back`: with `Alone`, the new target of a follower is between its place and its own row.
* `Steady.all_good` (item 1): in a block in which the potential `phi` grows by less than `1`, every view of a leader between the first and the last
  good views of the two leaders is good.  `phi_range`: in a tame stretch `phi` grows by less than `N + n + 3`.
* `over_of_alone` (item 1): with `Alone` the start is over at most `sharedEpochs n N size` epochs after a time with `Rests`.
* `over_of_rests` (item 2): the same **without `Shown`**, within `allEpochs n N size` epochs.
* `over_from_frame` (item 2): the same from the frame, within `frameEpochs n N size` epochs.

## Why

With a colour that no follower has, a good view can send a leader back up its base column, so the depth on this column is no potential.  It is
not needed.  The potential `phi` counts how far out the leaders are, how many are home (on their base columns), and how many followers are on
their rows.  A leader that is not outside never goes inwards and stays home once it is home; nobody gives a last signal, so a follower on its
row stays there.  So one of `N + n + 3` blocks changes none of the three.  In it a leader off its base column has only good views.  For a
leader at home there are two cases.

* All followers are on their rows.  Then a view is good unless a leader is below `low`; such a leader goes only down and has no good view any more,
  but each leader has a good view in every `viewEpochs N` epochs until the start is over.
* A follower `f` is off its row, all the time.  In a final view both leaders are home and `f` calls the one that looks; it can call only
  one of them.  So the leaders are not both home, and every good view is a service.  In a service a leader at home is at `(b, Ξ)`; after a bad
  view it is lower, and it would never have a good view again.

So the middle of the block has only good views, services come first in it (`SevenSeenService.ServiceFirst`), and it ends the start.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | PROVED here, for our revised program |
| Even `n` and an admitted run (`Even`), `IsFrame`, `Full` teams, an `OnRows` start | hypotheses of the three `over` theorems, by name |
| `hH`: at time `0` the heights differ by at most `H`; `hN`: `N` steps of `δ / α` cover the height stated there; `hE`: the epochs | hypotheses, by name |
| `Rests` at the time `s` | hypothesis of `over_of_alone` and `over_of_rests`; not needed in `over_from_frame` |
| `Alone` | hypothesis of `over_of_alone` only; `alone_of_not_shown` derives it from the failure of `Shown` |
| `Held`, `Tame`, `Steady`: the parts of a run in the lemmas | hypotheses of these lemmas; derived in `over_of_alone` |
| Teams that are not `Full` (item 3) | NOT STATED |
| The bounds are sharp | not claimed |
| Theorem 2 of the paper | NOT STATED here |

An exact search came first, for `n = 8, 10` with three colours and `n = 8` with four, both leaders of a colour that no follower has; these teams
are too small to be `Full`.  454636 idle starts in `Rests` were over within 8 epochs, and 238912 starts with old targets planted by hand, not shown
to be reached, within 7.  No leader had a good, a bad and a good view in this order.  The theorems do not use the search.

## What is left (a flat list)

1. Teams that are not `Full`: `SevenRowsReach.view_or_over_low` (a good view of each leader) and `SevenPendingClose.over_or_rests` need `Full`.
2. Starts that are not `OnRows` for any `Ξ`.
3. Odd `n`.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenRestsShared

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX part_fst part_snd)
open SevenMixed (Turn Snd Duo out_not_snd)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Ex Rich Varied Close colOf fol_iff at_col offs_base sg sg_point)
open SevenCalledBack (duo_of lead_offs rule_break)
open SevenRowsNear (OnRows row_low)
open SevenSeenInside (seenBy mem_seenBy)
open SevenSeenOver (Btw)
open SevenSeenService (SeesFinal ServiceFirst)
open SevenRestsOver (Shown base_spot team_of_snd row_ge row_le)

/-! ## One *Look* when no follower has the colour of a leader -/

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b β Ξ ρ : ℝ} {i f p : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **No follower has the colour of a leader.** -/
def Alone (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop := ∀ p, ¬ Fol e p → ∀ f, Fol e f → col f ≠ col p

theorem not_fol (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b p) : ¬ Fol e p := fun h => (fol_iff hn hc).1 h b hl.1 hl.2

/-- The lowest height at which a leader on its base column can have a good view. -/
def low (col : Fin n → Fin m) (Ξ : ℝ) : ℝ := row Ξ (palette col).card

theorem low_le : low col Ξ ≤ Ξ - 1 / 2 := by
  have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  unfold low row; linarith

theorem home_of (hb : b ≠ 0) (h1 : offs b z.1 ≤ 0) (h2 : ¬ offs b z.1 < 0) : z.1 = b := by
  have h0 : offs b z.1 = 0 := le_antisymm h1 (not_lt.1 h2)
  rw [offs_end hb] at h0
  have := (mul_eq_zero.1 h0).resolve_left (fun h => hb (Real.sign_eq_zero_iff.1 h))
  linarith

/-- **On a ray**: `p` is between `(b, Ξ)` and the signal point of a follower of the half of `b`. -/
def Ray (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (f : Fin n) (p : ℝ × ℝ) : Prop :=
  (Fol e f ∧ Own b (colOf e f)) ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = partWay (b, Ξ) (sg e col b Ξ f) t

theorem Ray.home (h : Ray e col b Ξ f z) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) : Ray e col b Ξ f (partWay z (b, Ξ) γ) := by
  obtain ⟨hf, t, t0, t1, rfl⟩ := h
  refine ⟨hf, t * (1 - γ), by nlinarith, by nlinarith, Prod.ext ?_ ?_⟩
  · simp only [part_fst]; ring
  · simp only [part_snd]; ring

theorem Ray.mix {p : ℝ × ℝ} (h : Ray e col b Ξ f p) (h' : Ray e col b Ξ f z) {γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) :
    Ray e col b Ξ f (partWay p z γ) := by
  obtain ⟨hf, t, t0, t1, rfl⟩ := h
  obtain ⟨-, t', t0', t1', rfl⟩ := h'
  refine ⟨hf, t + γ * (t' - t), Settle.le_mix g0 g1 t0 t0', Settle.mix_le g0 g1 t1 t1', Prod.ext ?_ ?_⟩
  · simp only [part_fst]; ring
  · simp only [part_snd]; ring

/-- **What a good view asks of a leader, and where it goes**, whatever colours the followers have. -/
structure Go (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop where
  ready : SevenRestsOver.Ready b Ξ (x i)
  range : low col Ξ ≤ (x i).2
  inner : offs b (x i).1 < 0 → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β
  base : (x i).1 = b → z.1 = b ∧ low col Ξ ≤ z.2 ∧ z.2 ≤ Ξ
  ray : offs b (x i).1 < 0 → ∃ f, Ray e col b Ξ f (x i)

/-- **A good view.**  Off its base column the leader stays or goes towards `(b, Ξ)`; on it, it stays there, not below `low`. -/
theorem good_go (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hK : Close e col Ξ x) (hR : Varied e col) (hl : Leads x b i) (hW : ¬ ∃ H, WaitX x H)
    (hT : Turn col x i ρ z) (hS : Snd col x i) : Go e col x b Ξ i z := by
  have hb0 := SevenRowGroups.ne_zero hn hodd hl.1
  obtain ⟨h, hin⟩ := team_of_snd hn hc h2 h3 hS
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => SevenRowGroups.no_homing hn hc hK hR H hH
  obtain ⟨a, ha, hS⟩ := hS
  obtain ⟨-, X, hX⟩ := id hS
  have hV := SevenGoodForever.shows_seen (x := x) (col := col) (p := i) (a := a)
  have eX : X = Ξ := by rw [SevenRowGroups.varied_xi hn hodd hc hK hR hV hX, sub_zero]
  rw [eX] at hX
  obtain ⟨o1, spot⟩ := SevenRowGroups.lead_spot hn hodd hc hK hR hl hV hS
  have lowf : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ - 5 / 4 := fun f hf => by
    have hin' : Inner n (x f).1 := fun β hβ hw => h.not_foll ⟨hβ, hw⟩ hf
    have h4 := (abs_le.1 (hK.near f ((fol_iff hn hc).2 hin'))).2
    have := row_low (col := col) (Ξ := Ξ) f
    linarith
  have ll := low_le (col := col) (Ξ := Ξ)
  have lr : ∀ k, k ≤ (palette col).card → low col Ξ ≤ row Ξ k := fun k hk => by
    have := row_ge (col := col) (Ξ := Ξ) hk
    unfold low; unfold row at this ⊢; linarith
  have ray : offs b (x i).1 < 0 → ∃ f, Ray e col b Ξ f (x i) := fun ho => by
    rcases spot with h4 | ⟨t, f, ⟨t0, t1⟩, hf, h4⟩
    · rw [h4, offs_base hb0] at ho; exact absurd ho (lt_irrefl _)
    · exact ⟨f, hf, t, t0, t1, h4⟩
  have band : offs b (x i).1 < 0 → Ξ - 1 / 3 ≤ (x i).2 ∧ (x i).2 ≤ Ξ := fun ho => by
    obtain ⟨f, ⟨f1, f2⟩, t, t0, t1, h4⟩ := ray ho
    obtain ⟨-, a1, a2, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2
    rw [h4, part_snd]
    show Ξ - 1 / 3 ≤ Ξ + t * ((sg e col b Ξ f).2 - Ξ) ∧ Ξ + t * ((sg e col b Ξ f).2 - Ξ) ≤ Ξ
    constructor <;> nlinarith
  have fin : ((x i).1 = b → low col Ξ ≤ (x i).2 ∧ (x i).2 ≤ Ξ) →
      (offs b (x i).1 < 0 → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β) →
      ((x i).1 = b → z.1 = b ∧ low col Ξ ≤ z.2 ∧ z.2 ≤ Ξ) → Go e col x b Ξ i z := fun g1 g2 g3 => by
    by_cases ho : offs b (x i).1 < 0
    · exact ⟨⟨o1, (band ho).2, fun ho => (band ho).1⟩, by linarith [(band ho).1], g2, g3, ray⟩
    · exact ⟨⟨o1, (g1 (home_of hb0 o1 ho)).2, fun ho => (band ho).1⟩, (g1 (home_of hb0 o1 ho)).1, g2, g3, ray⟩
  by_cases hF : ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (seenBy col x i a) Ξ
  · obtain ⟨c, hcp, Y, hI⟩ := hF
    have eY : Y = Ξ := by
      rw [SevenRowGroups.varied_xi hn hodd hc hK hR (SevenGoodForever.shows_seen (x := x) (col := col) (p := i) (a := c)) (.inr hI), sub_zero]
    rw [eY] at hI
    obtain ⟨β₀, hβ₀⟩ := exists_base n
    obtain ⟨g, -, -, -, hg, -⟩ := hR.two hβ₀ i
    have hgf : Foll n (x g).1 := ((fol_iff hn hc).1 hg.1.1).foll
    obtain ⟨zt, γ, b0, b1, hz, -, hgo⟩ := SevenSeenOver.lead_go h hodd hl hT hH hW hin hcp hI ⟨g, hgf, sub_eq_zero.2 (hK.far g hg.1)⟩
    have place : (x i).1 = b → low col Ξ ≤ (x i).2 ∧ (x i).2 ≤ Ξ := fun hx => by
      rcases base_spot h hl hx hI with ⟨-, h4⟩ | h4 | ⟨h4, h5, -⟩ | ⟨-, -, h4, h5⟩
      · rw [h4]; exact ⟨lr _ (rk_le _ _), row_le _⟩
      · rw [h4]; exact ⟨by linarith, le_rfl⟩
      · exact ⟨(lr _ (rk_le _ _)).trans h4, h5⟩
      · exact ⟨h4, h5⟩
    refine fin place (fun ho => ?_) fun hx => ?_
    · rcases hgo with ⟨-, rfl⟩ | ⟨hx, -⟩
      · exact ⟨γ, b0, b1, hz⟩
      · rw [hx, offs_base hb0] at ho; exact absurd ho (lt_irrefl _)
    · obtain ⟨p1, p2⟩ := place hx
      have goal : zt.1 = b ∧ low col Ξ ≤ zt.2 ∧ zt.2 ≤ Ξ := by
        rcases hgo with ⟨-, rfl⟩ | ⟨-, h4, ⟨f, -, -, h5⟩ | ⟨-, ⟨h5, -⟩ | ⟨h5, -⟩⟩⟩
        · exact ⟨rfl, by show _ ≤ Ξ; linarith, le_rfl⟩
        · exact ⟨h4, by rw [h5]; exact lr _ (rk_le _ _), by rw [h5]; exact row_le _⟩
        · exact ⟨h4, by rw [h5]; exact p1, by rw [h5]; exact p2⟩
        · exact ⟨h4, by rw [h5]; linarith, h5.le⟩
      obtain ⟨q1, q2, q3⟩ := goal
      rw [hz, part_fst, part_snd, q1, hx]
      exact ⟨by ring, Settle.le_mix b0 b1 p1 q2, Settle.mix_le b0 b1 p2 q3⟩
  · have hI : InService n (palette col) (seenBy col x i a) Ξ := hX.resolve_right fun hI => hF ⟨a, ha, Ξ, hI⟩
    obtain ⟨hSv, -⟩ := SevenSeenService.lead_look h hl hT hI hF
    obtain ⟨f, hf, ho, s, s', s0, s1, t0, t1, ex, ez, hlt, -⟩ := hSv.lead b i hl
    rw [Function.update_self] at ez
    have hsig : (signalFor col x b Ξ f).1 ≠ b :=
      SevenMixed.sig_off hl.1 (h.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
    have right : (x i).1 = b → s = 0 := fun h5 => by
      rw [ex] at h5
      have h6 : b + s * ((signalFor col x b Ξ f).1 - b) = b := h5
      exact (mul_eq_zero.1 (by linarith : s * ((signalFor col x b Ξ f).1 - b) = 0)).resolve_right (sub_ne_zero.2 hsig)
    have hle : s' ≤ s := by
      -- a leader goes out only for a follower that is off its row, and then it was not sent out: nobody is on `Ξ`
      by_contra hgt
      have h4 := hlt (not_le.1 hgt)
      rcases (hSv.foll f hf).2 with ⟨-, h5 | h5⟩ | ⟨-, -, -, b₁, l₁, hl₁, ho₁, h5, h6⟩
      · have := lowf f hf; linarith
      · exact h4 h5
      · obtain rfl := own_unique hl₁.1 hl.1 (h.onCol hf) ho₁ ho
        obtain rfl := h.lead_one hl₁ hl
        rw [Function.update_self, ez, ex] at h6
        have h7 : b₁ + s' * ((signalFor col x b₁ Ξ f).1 - b₁) = b₁ + s * ((signalFor col x b₁ Ξ f).1 - b₁) := congrArg Prod.fst h6
        have h8 := mul_right_cancel₀ (sub_ne_zero.2 hsig) (add_left_cancel h7)
        exact hgt h8.le
    refine fin (fun hx => ?_) (fun hoff => ?_) fun hx => ?_
    · have hs := right hx
      rw [hs] at ex
      have : (x i).2 = Ξ := by rw [ex]; unfold onWay; simp
      rw [this]
      exact ⟨by linarith, le_rfl⟩
    · have hs : 0 < s := lt_of_le_of_ne s0 fun hs => by
        rw [ex, ← hs] at hoff
        have : (onWay b Ξ (signalFor col x b Ξ f) 0).1 = b := by unfold onWay; simp
        rw [this, offs_base hb0] at hoff
        exact lt_irrefl _ hoff
      refine ⟨1 - s' / s, sub_nonneg.2 ((div_le_one hs).2 hle), by linarith [div_nonneg t0 hs.le], ?_⟩
      have e1 : s' / s * s = s' := div_mul_cancel₀ _ hs.ne'
      rw [ez, ex]
      unfold onWay partWay
      refine Prod.ext ?_ ?_
      · simp only
        linear_combination (-((signalFor col x b Ξ f).1 - b)) * e1
      · simp only
        linear_combination (-((signalFor col x b Ξ f).2 - Ξ)) * e1
    · have hs := right hx
      have hs' : s' = 0 := le_antisymm (hs ▸ hle) t0
      rw [ez, hs']
      unfold onWay
      simp only [zero_mul, add_zero, true_and]
      exact ⟨by linarith, le_rfl⟩

/-- **A bad view** of a leader that does not get outside: off its base column it goes outwards by `ρ` or more at one height; on it, down. -/
theorem bad_go (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hl : Leads x b i)
    (hW : ¬ ∃ H, WaitX x H) (hρ : 0 < ρ) (hT : Turn col x i ρ z) (hP : SevenRestsOver.Ready b Ξ (x i)) (hz : offs b z.1 ≤ 0) (hS : ¬ Snd col x i) :
    (offs b (x i).1 < 0 → z.2 = (x i).2 ∧ offs b (x i).1 + ρ ≤ offs b z.1) ∧ ((x i).1 = b → z.1 = b ∧ z.2 < (x i).2) := by
  have hb0 := SevenRowGroups.ne_zero hn hodd hl.1
  obtain ⟨o1, y1, y2⟩ := hP
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => SevenRowGroups.no_homing hn hc hK hR H hH
  obtain ⟨β₀, hβ₀⟩ := exists_base n
  obtain ⟨g, -, -, -, hg, -⟩ := hR.two hβ₀ i
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (x f).2)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.1.1⟩⟩
  have hf₀ := (Finset.mem_filter.1 hg₀).2
  have w1 : (x g₀).2 ≤ Ξ - 3 / 2 := by
    have h4 := hmin g (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.1.1⟩)
    rw [hK.far g hg.1] at h4
    exact h4.trans (row_low g)
  have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨o₁, h₁, γ, b0, b1, hA, k1, k2, k3⟩ := rule_break hn hl hb0 hT hH hW hS ⟨g₀, (fol_iff hn hc).1 hf₀, rfl⟩
    fun f hf => hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, (fol_iff hn hc).2 hf⟩)
  refine ⟨fun ho => ?_, fun hx => ?_⟩
  · have y2 := y2 ho
    have flat : z.2 = (x i).2 := by
      obtain ⟨Q, σ, β', s, -, hQ, hs, -, -, hz', -⟩ := id hT
      have hG : ¬ ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q) := by
        rintro ⟨a, ha, hG⟩
        refine hS ⟨a, ha, ?_⟩
        rw [Length.sight_insert _ hQ rfl] at hG
        have h4 := Length.sound_down (-(x i).2) hG
        unfold Length.down at h4
        rw [Finset.image_image, Finset.image_image] at h4
        refine (congrArg (Sound n (palette col)) (Finset.image_congr fun j _ => ?_)).mp h4
        refine Prod.ext (Prod.ext rfl ?_) rfl
        show (x j).2 - (x i).2 - -(x i).2 = (x j).2
        ring
      have h4 := SevenRowGroups.break_flat hn hl hQ hs (fun H hH' => hH ⟨H, hH'⟩) hG ho ((fol_iff hn hc).1 hf₀) (by linarith)
      rw [hz', part_snd, h4]
      ring
    refine ⟨flat, ?_⟩
    rw [flat, sub_self] at k3
    rw [flat] at k2
    have grow : ∀ c, o₁ = c → 0 < c → offs b (x i).1 + ρ ≤ offs b z.1 := fun c h4 h5 => by
      rw [h4] at k1
      rcases k3 with rfl | k3
      · linarith
      · have h6 : 0 ≤ γ * (c - offs b (x i).1) := mul_nonneg b0 (by linarith)
        have h7 : offs b z.1 - offs b (x i).1 = γ * (c - offs b (x i).1) := by linarith
        have h8 : ρ ^ 2 ≤ (offs b z.1 - offs b (x i).1) ^ 2 := by linarith
        have := abs_le_of_sq_le_sq' h8 (by rw [h7]; exact h6)
        linarith [this.2]
    rcases hA with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, h4, -⟩ | ⟨-, h4, h5, h6⟩
    · linarith
    · exact grow _ h4 (by norm_num)
    · exact grow _ h4 (by norm_num)
    · exfalso
      have h7 : γ * (h₁ - (x i).2) = 0 := by linarith
      have h8 : γ = 0 := (mul_eq_zero.1 h7).resolve_right (by rw [h6]; linarith)
      rw [k1, h8] at k3
      rcases k3 with k3 | k3
      · linarith
      · nlinarith
  · have h0 : offs b (x i).1 = 0 := by rw [hx, offs_base hb0]
    -- a way out has a positive share, so it ends outside
    have out : ∀ {c : ℝ}, o₁ = c → 0 < c → h₁ = (x i).2 → False := fun {c} h4 h5 h6 => by
      rw [h6, sub_self, mul_zero, add_zero] at k2
      rw [k2, sub_self] at k3
      rw [h0, h4] at k1
      rw [h0] at k3
      have k1 : offs b z.1 = γ * c := by linarith
      rcases k3 with rfl | k3
      · linarith
      · have : 0 ≤ γ * c := mul_nonneg b0 h5.le
        have h8 : offs b z.1 = 0 := le_antisymm hz (k1 ▸ this)
        rw [h8] at k3
        nlinarith
    rcases hA with ⟨h4, -⟩ | ⟨-, -, h4, h5⟩ | ⟨-, h4, h5⟩ | ⟨-, h4, h5, h6⟩
    · linarith
    · exact (out h4 (by norm_num) h5).elim
    · exact (out h4 (by norm_num) h5).elim
    · have hz0 : offs b z.1 = 0 := by rw [k1, h5, h0]; ring
      refine ⟨home_of hb0 hz (by rw [hz0]; exact lt_irrefl _), ?_⟩
      rw [hz0, h0] at k3
      have h7 : z.2 ≤ (x i).2 := by rw [k2]; nlinarith
      refine lt_of_le_of_ne h7 fun h8 => ?_
      rcases k3 with rfl | k3
      · rw [h8] at k2; linarith
      · rw [h8] at k3; nlinarith

/-- **One *Look* of a follower**: its new target is between its place and its own row.  Nobody has the colour of a leader, so nobody gives a
last signal, and from quiet points every signal is right. -/
theorem foll_back (h : Team x col e) (hodd : ¬ Odd n) (hc : Cells x e) (hK : Close e col Ξ x) (hR : Varied e col) (hM : Alone e col)
    (hq : ∀ b l, Leads x b l → SevenRowGroups.Quiet e col b Ξ (x l)) (hW : ¬ ∃ H, WaitX x H) (hf : Fol e f) (hT : Turn col x f ρ z) :
    Btw (z.2 - rowOf col Ξ f) (gap col x Ξ f) := by
  have hn := h.n5
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => SevenRowGroups.no_homing hn hc hK hR H hH
  have hff : Foll n (x f).1 := ((fol_iff hn hc).1 hf).foll
  have stay : z = x f → Btw (z.2 - rowOf col Ξ f) (gap col x Ξ f) := fun h => by rw [h]; exact Btw.self _
  rcases SevenSeenService.foll_look h hW hH hff hT with h1 | home | ⟨b, l, hl, ho, X, k, k1, k2, hs, hg, -, z1, z2⟩
  · exact stay h1
  · obtain ⟨β₀, hβ₀⟩ := exists_base n
    obtain ⟨g, -, ⟨gf, -⟩, -, hg, -⟩ := hR.two hβ₀ f
    rcases SevenSeenOver.foll_go h hodd hff hT home (hK.near f hf) ⟨g, gf, ((fol_iff hn hc).1 hg.1.1).foll,
        sub_eq_zero.2 (hK.far g hg.1), fun β p hp hC => hM p (not_fol hn hc hp) g hg.1.1 hC.2.1⟩ with h1 | ⟨γ, d, b0, b1, ez, hd⟩
    · exact stay h1
    · have no : ∀ β p, ¬ SevenSeenOver.Wants col x Ξ β p f := fun β p hw => hM p (not_fol hn hc hw.1) f hf hw.2.1.2.1
      rcases hd with ⟨-, ⟨β, p, hw, -⟩, -⟩ | ⟨-, ⟨β, p, hw⟩, -⟩ | ⟨rfl, -⟩
      · exact absurd hw (no β p)
      · exact absurd hw (no β p)
      · rw [show z.2 - rowOf col Ξ f = gap col x Ξ f + γ * (0 - gap col x Ξ f) by rw [ez]; unfold gap; ring]
        exact Btw.back b0 b1
  · have eX : X = Ξ := by
      have := SevenRowGroups.own_xi (i := f) (v := 0) (X := X) hn hc hK hR hl.1 fun g hgi _ h4 h5 => by
        rcases hg g h4 h5 hgi with h6 | h6
        · exact .inl (by show (x g).2 - 0 = X; rw [sub_zero]; exact h6)
        · exact .inr (by show (x g).2 - 0 = _; rw [sub_zero]; exact h6)
      rwa [sub_zero] at this
    subst eX
    rw [at_col hn hc hf] at hs ho
    have h1 := hq b l hl
    rw [hs] at h1
    rw [h1.right hn hodd hl.1 hf ho k1 k2] at z1
    have z1 : rowOf col X f ≤ z.2 := z1
    exact .inl ⟨by linarith, by unfold gap; linarith⟩

/-- **A final view while the follower `f` is off its row**: all leaders are on their base columns, and `f` calls the one that looks. -/
theorem final_calls (h : Team x col e) (hc : Cells x e) (hM : Alone e col) (hl : Leads x b i)
    (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hf : Fol e f) (h0 : gap col x Ξ f ≠ 0) :
    (∀ β p, Leads x β p → (x p).1 = β) ∧
      ((gap col x Ξ f < 0 ∧ Own b (x f).1) ∨ (0 < gap col x Ξ f ∧ ¬ Own b (x f).1)) := by
  have hin := (fol_iff h.n5 hc).1 hf
  have hfi : f ≠ i := fun h' => h.not_foll hl (h' ▸ hin.foll)
  have e1 : SevenSeenInside.lev col x f - Ξ = gap col x Ξ f := SevenSeenInside.off_lev.symm
  refine ⟨fun β p hp => ?_, ?_⟩
  · rcases hI.2 β hp.1 _ (Finset.mem_image_of_mem (fun j => (x j, if j = i then a else col j)) (Finset.mem_univ p)) hp.2 with
      ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact congrArg Prod.fst h1
    · exact h1
    · exact absurd (sub_eq_zero.2 (h1 _ (mem_seenBy hfi) hin.foll)) h0
  · obtain ⟨β, q, hq, hcq, -, hs⟩ := SevenSeenInside.final_off hI hin hfi fun h1 => h0 (by rw [← e1, h1, sub_self])
    have hqi : q = i := by
      by_contra hne
      rw [ite_eq_right hne] at hcq
      exact hM q (not_fol h.n5 hc hq) f hf hcq.symm
    subst hqi
    obtain rfl := h.lead_base hq hl
    rw [← e1]
    exact hs.imp (fun h => ⟨by linarith [h.1], h.2⟩) fun h => ⟨by linarith [h.1], h.2⟩

/-- **A service while a follower is off its row and below `Ξ`**: some leader is off its base column. -/
theorem service_off (h : Team x col e) (hc : Cells x e) (hK : Close e col Ξ x) (hl : Leads x b i)
    (hI : InService n (palette col) (seenBy col x i a) Ξ) (hf : Fol e f) (h0 : gap col x Ξ f ≠ 0) :
    ∃ β p, Leads x β p ∧ (x p).1 ≠ β := by
  have hff : Foll n (x f).1 := ((fol_iff h.n5 hc).1 hf).foll
  obtain ⟨S, -⟩ := SevenSeenService.serve_of h hl hI
  rcases (S.foll f hff).2 with ⟨-, h1 | h1⟩ | ⟨-, -, -, β, p, hp, ho, h1, -⟩
  · have h2 := (abs_le.1 (hK.near f hf)).2
    have := row_low (col := col) (Ξ := Ξ) f
    linarith
  · exact absurd (sub_eq_zero.2 h1) h0
  · refine ⟨β, p, hp, ?_⟩
    rw [h1]
    exact SevenMixed.sig_off hp.1 (h.onCol hff) ho hff (rk_pos (mem_palette col f)) (rk_le _ _)

/-- In a service a leader on its base column is at `(b, Ξ)`. -/
theorem service_top (h : Team x col e) (hl : Leads x b i) (hI : InService n (palette col) (seenBy col x i a) Ξ) (hx : (x i).1 = b) :
    (x i).2 = Ξ := by
  obtain ⟨S, -⟩ := SevenSeenService.serve_of h hl hI
  obtain ⟨f, hf, ho, s, -, -, -, -, -, ex, -⟩ := S.lead b i hl
  have hsig : (signalFor col x b Ξ f).1 ≠ b :=
    SevenMixed.sig_off hl.1 (h.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
  rw [ex] at hx
  have h6 : b + s * ((signalFor col x b Ξ f).1 - b) = b := hx
  have hs : s = 0 := (mul_eq_zero.1 (by linarith : s * ((signalFor col x b Ξ f).1 - b) = 0)).resolve_right (sub_ne_zero.2 hsig)
  rw [ex, hs]; unfold onWay; simp

/-- **All followers on their rows**: the view of a leader is good, if every leader is on a ray or on its base column between `low` and `Ξ`. -/
theorem rows_good (h : Team x col e) (hc : Cells x e) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1) (hM : Alone e col)
    (hr : ∀ f, Fol e f → gap col x Ξ f = 0)
    (hA : ∀ β p, Leads x β p → ((x p).1 = β ∧ low col Ξ ≤ (x p).2 ∧ (x p).2 ≤ Ξ) ∨ ∃ f, Ray e col β Ξ f (x p)) (i : Fin n) :
    Snd col x i := by
  have hn := h.n5
  have fol : ∀ {f}, Foll n (x f).1 → Fol e f := fun {f} hf => by
    rcases Settle.inner_or hn hc f with h1 | ⟨b, h1⟩
    · exact (fol_iff hn hc).2 h1
    · exact absurd hf (h.not_foll h1)
  have hcol : ∀ j, (if j = i then col i else col j) = col j := fun j => by split_ifs with h1 <;> simp [h1]
  have hS : (Finset.univ.image fun j => (x j, if j = i then col i else col j)) = Finset.univ.image fun j => (x j, col j) :=
    Finset.image_congr fun j _ => by simp only [hcol]
  refine ⟨col i, mem_palette col i, ?_⟩
  rw [hS]
  have rows : ∀ q ∈ Finset.univ.image (fun j => (x j, col j)), Foll n q.1.1 → Right (palette col) Ξ q := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact sub_eq_zero.1 (hr j (fol hf))
  refine ⟨fun b hb q hq hw => ?_, Ξ, .inr ⟨fun q hq hf => ?_, fun b hb q hq hw => .inr (.inr (.inr ⟨rows, ?_⟩))⟩⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b j ⟨hb, hw⟩⟩
  · have : off (palette col) Ξ q = 0 := sub_eq_zero.2 (rows q hq hf)
    rw [this]
    exact ⟨by norm_num, fun h => absurd rfl h⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    have hj : Leads x b j := ⟨hb, hw⟩
    rcases hA b j hj with h1 | ⟨f, ⟨f1, f2⟩, t, t0, t1, ex⟩
    · refine .inr ⟨fun q hq hf => ?_, h1⟩
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hq
      exact hM j (not_fol hn hc hj) g (fol hf)
    · refine .inl (.inr ⟨(x f, col f), Finset.mem_image_of_mem _ (Finset.mem_univ f), ((fol_iff hn hc).1 f1).foll, ?_,
        ⟨t, t0, t1, ?_, ?_⟩, fun q hq hf _ _ => rows q hq hf⟩)
      · show Own b (x f).1
        rw [at_col hn hc f1]; exact f2
      · show (x j).1 - b = t * ((sig n (palette col).card b Ξ (x f).1 _).1 - b)
        rw [at_col hn hc f1, ex, part_fst]
        show b + t * ((sg e col b Ξ f).1 - b) - b = t * ((sg e col b Ξ f).1 - b)
        ring
      · show (x j).2 - Ξ = t * ((sig n (palette col).card b Ξ (x f).1 _).2 - Ξ)
        rw [at_col hn hc f1, ex, part_snd]
        show Ξ + t * ((sg e col b Ξ f).2 - Ξ) - Ξ = t * ((sg e col b Ξ f).2 - Ξ)
        ring

end looks

/-! ## The run -/

/-- The target `q` of a leader at `p` is not outside, not behind it, and below `Ξ` in the right band. -/
def Kept (b Ξ : ℝ) (p q : ℝ × ℝ) : Prop := SevenRestsOver.Ready b Ξ q ∧ offs b p.1 ≤ offs b q.1 ∧ p.2 ≤ Ξ

/-- One *Look* of a leader that does not get outside. -/
theorem look_kept {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b Ξ ρ : ℝ} {i : Fin n} {z : ℝ × ℝ}
    (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hK : Close e col Ξ x) (hR : Varied e col) (hl : Leads x b i) (hW : ¬ ∃ H, WaitX x H) (hρ : 0 < ρ) (hT : Turn col x i ρ z)
    (hP : SevenRestsOver.Ready b Ξ (x i)) (hz : offs b z.1 ≤ 0) : Kept b Ξ (x i) z := by
  have hb0 := SevenRowGroups.ne_zero hn hodd hl.1
  obtain ⟨o1, y1, y2⟩ := id hP
  have home : z.1 = b → ¬ offs b z.1 < 0 := fun h => by rw [h, offs_base hb0]; exact lt_irrefl _
  by_cases ho : offs b (x i).1 < 0
  · have y2 := y2 ho
    by_cases hS : Snd col x i
    · obtain ⟨γ, b0, b1, rfl⟩ := (good_go hn hodd hc h2 h3 hK hR hl hW hT hS).inner ho
      have e1 : offs b (partWay (x i) (b, Ξ) γ).1 = offs b (x i).1 + γ * (0 - offs b (x i).1) := by
        rw [part_fst, offs_mix hb0, offs_base hb0]
      have e2 : (partWay (x i) (b, Ξ) γ).2 = (x i).2 + γ * (Ξ - (x i).2) := part_snd _ _ _
      exact ⟨⟨hz, by rw [e2]; nlinarith, fun _ => by rw [e2]; nlinarith⟩, by rw [e1]; nlinarith, y1⟩
    · obtain ⟨h4, h5⟩ := (bad_go hn hodd hc hK hR hl hW hρ hT hP hz hS).1 ho
      exact ⟨⟨hz, by rw [h4]; exact y1, fun _ => by rw [h4]; exact y2⟩, by linarith, y1⟩
  · have hx := home_of hb0 o1 ho
    have key : z.1 = b ∧ z.2 ≤ Ξ := by
      by_cases hS : Snd col x i
      · obtain ⟨h4, -, h5⟩ := (good_go hn hodd hc h2 h3 hK hR hl hW hT hS).base hx
        exact ⟨h4, h5⟩
      · obtain ⟨h4, h5⟩ := (bad_go hn hodd hc hK hR hl hW hρ hT hP hz hS).2 hx
        exact ⟨h4, h5.le.trans y1⟩
    exact ⟨⟨hz, key.2, fun h => absurd h (home key.1)⟩, by rw [hx, key.1], y1⟩

theorem btw_trans {u v w : ℝ} (h : Btw u v) (h' : Btw v w) : Btw u w := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h' with ⟨c, d⟩ | ⟨c, d⟩
  · exact .inl ⟨a, b.trans d⟩
  · exact .inr ⟨by linarith, by linarith⟩
  · exact .inl ⟨by linarith, by linarith⟩
  · exact .inr ⟨c.trans a, b⟩

theorem btw_move {u v γ : ℝ} (h : Btw v u) (b0 : 0 ≤ γ) (b1 : γ ≤ 1) : Btw (u + γ * (v - u)) u := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨by nlinarith, by nlinarith⟩
  · exact .inr ⟨by nlinarith, by nlinarith⟩

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b b' : ℝ}
  {l l' f : Fin w.1.n} {s t u T N : ℕ}

/-- **An open stretch in `Rests`** from `s` to `T`, for a team in which no follower has the colour of a leader. -/
structure Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b b' : ℝ) (l l' : Fin w.1.n)
    (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  rich : Varied e w.1.col
  alone : Alone e w.1.col
  rest : ∀ t, s ≤ t → t ≤ T → SevenRowGroups.Rests r α c e Ξ t
  noWait : ∀ t ≤ T, ¬ ∃ H, WaitX (plc r α c t) H

namespace Held

variable (O : Held r α c e Ξ b b' l l' s T)

include O

theorem symm : Held r α c e Ξ b' b l' l s T := ⟨O.duo.symm, O.rich, O.alone, O.rest, O.noWait⟩

theorem close (h1 : s ≤ t) (h2 : t ≤ T) : Close e w.1.col Ξ (plc r α c t) := (O.rest t h1 h2).place

theorem noHome (h1 : s ≤ t) (h2 : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ =>
  SevenRowGroups.no_homing O.duo.n5 (O.duo.cells t) (O.close h1 h2) O.rich H hH

theorem go (h1 : s ≤ t) (h2 : t ≤ T) (hk : r.Looks t l) (hS : Snd w.1.col (plc r α c t) l) :
    Go e w.1.col (plc r α c t) b Ξ l (tgt r α c (t + 1) l) :=
  good_go O.duo.n5 O.duo.even (O.duo.cells t) O.duo.two w.2.2.2 (O.close h1 h2) O.rich (O.duo.lead t) (O.noWait t h2)
    (O.duo.look hk).2.2 hS

/-- A leader whose target is outside keeps targets outside: it has no good view any more. -/
theorem out_stays (h1 : s ≤ t) (ho : 0 < offs b (tgt r α c t l).1) : ∀ u, t ≤ u → u ≤ T → 0 < offs b (tgt r α c u l).1 := by
  intro u hu
  have D := O.duo
  induction u, hu using Nat.le_induction with
  | base => exact fun _ => ho
  | succ u hu ih =>
    intro h2
    have p := ih (by omega)
    rcases D.one u l with ⟨-, -, -, -, e2⟩ | ⟨-, e1, -, hT⟩
    · rw [e2]; exact p
    · rw [e1] at p
      obtain ⟨β₀, hβ₀⟩ := exists_base w.1.n
      obtain ⟨g, -, -, -, hg, -⟩ := O.rich.two hβ₀ l
      obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (plc r α c u f).2)
        ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.1.1⟩⟩
      obtain ⟨o₁, h₁, β, b0, b1, hA, k1, -, -⟩ := rule_break D.n5 (D.lead u) D.b0 hT (O.noHome (h1.trans hu) (by omega))
        (O.noWait u (by omega)) (out_not_snd (D.lead u) p D.b0 l) ⟨g₀, (fol_iff D.n5 (D.cells u)).1 (Finset.mem_filter.1 hg₀).2, rfl⟩
        fun f hf => hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, (fol_iff D.n5 (D.cells u)).2 hf⟩)
      have h4 : 0 < o₁ := by
        rcases hA with ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩ <;> rw [h]
        · exact p
        · norm_num
        · norm_num
        · exact p
      rw [k1]
      exact (lt_min p h4).trans_le (Settle.le_mix b0 b1 (min_le_left _ _) (min_le_right _ _))

/-- **Between two good views** of a leader its places and targets are kept. -/
theorem lead_kept {t₀ : ℕ} (h0 : s ≤ t₀) (g0 : SevenGoodViews.GoodLook r α c t₀ l) (hu : u ≤ T) (gu : SevenGoodViews.GoodLook r α c u l) :
    ∀ t, t₀ ≤ t → t ≤ u → Kept b Ξ (plc r α c t l) (tgt r α c t l) := by
  have D := O.duo
  have inn : ∀ t, t₀ ≤ t → t ≤ u → offs b (tgt r α c t l).1 ≤ 0 := fun t a1 a2 => not_lt.1 fun ho => by
    have h1 := O.out_stays (h0.trans a1) ho u a2 hu
    rw [(D.look gu.1).1] at h1
    exact out_not_snd (D.lead u) h1 D.b0 l gu.2
  intro t a1
  induction t, a1 using Nat.le_induction with
  | base =>
    intro a2
    have := (O.go h0 (a2.trans hu) g0.1 g0.2).ready
    rw [(D.look g0.1).1]
    exact ⟨this, le_rfl, this.2.1⟩
  | succ t a1 ih =>
    intro a2
    obtain ⟨k1, k2, k3⟩ := ih (by omega)
    rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2, hT⟩
    · rw [e1, e2]
      refine ⟨k1, ?_, ?_⟩
      · rw [part_fst, offs_mix D.b0]; exact Settle.mix_le b0 b1 k2 le_rfl
      · rw [part_snd]; exact Settle.mix_le b0 b1 k3 k1.2.1
    · rw [e2]
      rw [e1] at k1
      exact look_kept D.n5 D.even (D.cells t) D.two w.2.2.2 (O.close (h0.trans a1) (by omega)) O.rich (D.lead t)
        (O.noWait t (by omega)) D.step_pos hT k1 (inn (t + 1) (by omega) a2)

end Held

theorem not_outside (hb : b ≠ 0) {v : ℝ} (h : offs b v ≤ 0) : ¬ Outside b v := fun ho => by
  rcases SevenSeen.out_offs.1 ho with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact hb h1
  · linarith

theorem Kept.place {p q : ℝ × ℝ} (h : Kept b Ξ p q) : offs b p.1 ≤ 0 := h.2.1.trans h.1.1

/-- If both leaders are kept, no leader is outside. -/
theorem kept_inside (D : Duo r α c e b b' l l') (h : Kept b Ξ (plc r α c t l) (tgt r α c t l))
    (h' : Kept b' Ξ (plc r α c t l') (tgt r α c t l')) : ∀ β p, Leads (plc r α c t) β p → SevenSeen.Inside r α c β p t := by
  intro β p hp
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨not_outside D.b0 h.place, not_outside D.b0 h.1.1⟩
  · exact ⟨not_outside D.b0' h'.place, not_outside D.b0' h'.1.1⟩

/-- **A tame stretch**: both leaders are kept, and the target of every follower is between its place and its own row. -/
structure Tame (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b b' : ℝ) (l l' : Fin w.1.n)
    (s T : ℕ) : Prop extends Held r α c e Ξ b b' l l' s T where
  lead : ∀ t, s ≤ t → t ≤ T → Kept b Ξ (plc r α c t l) (tgt r α c t l)
  lead' : ∀ t, s ≤ t → t ≤ T → Kept b' Ξ (plc r α c t l') (tgt r α c t l')
  foll : ∀ t, s ≤ t → t ≤ T → ∀ f, Fol e f → Btw ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (gap w.1.col (plc r α c t) Ξ f)

/-- One event keeps the target of a follower between its place and its row, and a *Look* brings it there. -/
theorem foll_next (O : Held r α c e Ξ b b' l l' s T) (h1 : s ≤ t) (h2 : t < T) (hI : ∀ β p, Leads (plc r α c t) β p → SevenSeen.Inside r α c β p t)
    (hf : Fol e f) (hP : Btw ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (gap w.1.col (plc r α c t) Ξ f) ∨ r.Looks t f) :
    Btw ((tgt r α c (t + 1) f).2 - rowOf w.1.col Ξ f) (gap w.1.col (plc r α c (t + 1)) Ξ f) := by
  have D := O.duo
  by_cases hk : r.Looks t f
  · obtain ⟨-, e2, hT⟩ := D.look hk
    rw [e2]
    exact foll_back (SevenRestsOver.team_at D hI) D.even (D.cells t) (O.close h1 h2.le) O.rich O.alone
      (fun β p hp => ((O.rest t h1 h2.le).lead β p hp).start) (O.noWait t h2.le) hf hT
  · have hP := hP.resolve_right hk
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
    · rw [e2, show gap w.1.col (plc r α c (t + 1)) Ξ f = gap w.1.col (plc r α c t) Ξ f +
        β * ((tgt r α c t f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c t) Ξ f) by unfold gap; rw [e1, part_snd]; ring]
      exact hP.mix b0 b1
    · exact absurd h hk

namespace Tame

variable (O : Tame r α c e Ξ b b' l l' s T)

include O

theorem symm : Tame r α c e Ξ b' b l' l s T := ⟨O.toHeld.symm, O.lead', O.lead, O.foll⟩

theorem mono {s' T' : ℕ} (h1 : s ≤ s') (h2 : T' ≤ T) : Tame r α c e Ξ b b' l l' s' T' :=
  ⟨⟨O.duo, O.rich, O.alone, fun t a1 a2 => O.rest t (h1.trans a1) (a2.trans h2), fun t a => O.noWait t (a.trans h2)⟩,
    fun t a1 a2 => O.lead t (h1.trans a1) (a2.trans h2), fun t a1 a2 => O.lead' t (h1.trans a1) (a2.trans h2),
    fun t a1 a2 => O.foll t (h1.trans a1) (a2.trans h2)⟩

theorem inside (h1 : s ≤ t) (h2 : t ≤ T) : ∀ β p, Leads (plc r α c t) β p → SevenSeen.Inside r α c β p t :=
  kept_inside O.duo (O.lead t h1 h2) (O.lead' t h1 h2)

theorem team (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := SevenRestsOver.team_at O.duo (O.inside h1 h2)

/-- Places and targets of a leader never go inwards. -/
theorem outwards (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ T) : offs b (plc r α c t l).1 ≤ offs b (plc r α c u l).1 ∧
    offs b (tgt r α c t l).1 ≤ offs b (tgt r α c u l).1 := by
  have D := O.duo
  induction u, h2 using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl⟩
  | succ u h2 ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    have k := O.lead u (h1.trans h2) (by omega)
    have k' := O.lead (u + 1) (by omega) h3
    rcases D.one u l with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2, -⟩
    · refine ⟨i1.trans ?_, by rw [e2]; exact i2⟩
      rw [e1, part_fst, offs_mix D.b0]
      exact Settle.le_mix b0 b1 le_rfl k.2.1
    · refine ⟨by rw [e2]; exact i1, i2.trans ?_⟩
      have := k'.2.1
      rw [e2] at this
      rw [e1]; exact this

/-- **A bad view off the base column costs `δ / α`.** -/
theorem bad_costs (h1 : s ≤ t) (h2 : t < T) (hB : SevenGoodViews.BadLook r α c t l) (ho : offs b (plc r α c t l).1 < 0) :
    offs b (tgt r α c t l).1 + δ / α ≤ offs b (tgt r α c (t + 1) l).1 := by
  have D := O.duo
  obtain ⟨e1, -, hT⟩ := D.look hB.1
  have k := (O.lead t h1 h2.le).1
  rw [e1] at k ⊢
  exact ((bad_go D.n5 D.even (D.cells t) (O.close h1 h2.le) O.rich (D.lead t) (O.noWait t h2.le) D.step_pos hT k
    (O.lead (t + 1) (by omega) h2).1.1 hB.2).1 ho).2

/-- A follower only comes closer to its row. -/
theorem closer (hf : Fol e f) (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ T) :
    Btw (gap w.1.col (plc r α c u) Ξ f) (gap w.1.col (plc r α c t) Ξ f) := by
  induction u, h2 using Nat.le_induction with
  | base => exact Btw.self _
  | succ u h2 ih =>
    refine btw_trans ?_ (ih (by omega))
    rcases O.duo.one u f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
    · rw [show gap w.1.col (plc r α c (u + 1)) Ξ f = gap w.1.col (plc r α c u) Ξ f +
        β * ((tgt r α c u f).2 - rowOf w.1.col Ξ f - gap w.1.col (plc r α c u) Ξ f) by unfold gap; rw [e1, part_snd]; ring]
      exact btw_move (O.foll u (h1.trans h2) (by omega) f hf) b0 b1
    · rw [e2]; exact Btw.self _

theorem home_iff (h1 : s ≤ t) (h2 : t ≤ T) : (plc r α c t l).1 = b ↔ ¬ offs b (plc r α c t l).1 < 0 :=
  ⟨fun h => by rw [h, offs_base O.duo.b0]; exact lt_irrefl _, home_of O.duo.b0 (O.lead t h1 h2).place⟩

/-- A leader that is home stays home. -/
theorem home_on (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ T) (h : (plc r α c t l).1 = b) : (plc r α c u l).1 = b := by
  rw [O.home_iff (h1.trans h2) h3]
  have := (O.outwards h1 h2 h3).1
  rw [h, offs_base O.duo.b0] at this
  exact not_lt.2 this

/-- **Between two good views a leader at home is not below `low`**: below it, it has only bad views and goes down. -/
theorem floor {t₀ : ℕ} (h0 : s ≤ t₀) (g0 : SevenGoodViews.GoodLook r α c t₀ l) (hx : (plc r α c t₀ l).1 = b) (h1 : t₀ ≤ t) (h2 : t ≤ u)
    (h3 : u ≤ T) (gu : SevenGoodViews.GoodLook r α c u l) : low w.1.col Ξ ≤ (plc r α c t l).2 := by
  have D := O.duo
  have look : ∀ t, t₀ ≤ t → t < T → r.Looks t l → (plc r α c t l).2 < low w.1.col Ξ → (tgt r α c (t + 1) l).2 ≤ (plc r α c t l).2 :=
    fun t a1 a2 hk hlow => by
      obtain ⟨e1, -, hT⟩ := D.look hk
      have k := (O.lead t (h0.trans a1) a2.le).1
      rw [e1] at k
      have hS : ¬ Snd w.1.col (plc r α c t) l := fun hS => by
        have := (O.go (h0.trans a1) a2.le hk hS).range
        linarith
      exact ((bad_go D.n5 D.even (D.cells t) (O.close (h0.trans a1) a2.le) O.rich (D.lead t) (O.noWait t a2.le) D.step_pos hT k
        (O.lead (t + 1) (by omega) a2).1.1 hS).2 (O.home_on h0 a1 a2.le hx)).2.le
  have inv : ∀ t, t₀ ≤ t → t ≤ T → (plc r α c t l).2 < low w.1.col Ξ → (tgt r α c t l).2 ≤ (plc r α c t l).2 := fun t a1 => by
    induction t, a1 using Nat.le_induction with
    | base => intro _ _; rw [(D.look g0.1).1]
    | succ t a1 ih =>
      intro a2 hlow
      have ih := ih (by omega)
      by_cases hk : r.Looks t l
      · rw [(D.look hk).2.1] at hlow ⊢
        exact look t a1 a2 hk hlow
      · rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
        · rw [e1, part_snd] at hlow ⊢
          rw [e2]
          have : (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
            by_contra hlt
            have h4 := ih (by nlinarith)
            linarith
          nlinarith
        · exact absurd h hk
  by_contra hcon
  have down : ∀ t', t ≤ t' → t' ≤ T → (plc r α c t' l).2 < low w.1.col Ξ := fun t' a1 => by
    induction t', a1 using Nat.le_induction with
    | base => exact fun _ => not_le.1 hcon
    | succ t' a1 ih =>
      intro a2
      have ih := ih (by omega)
      rcases D.one t' l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · have := inv t' (h1.trans a1) (by omega) ih
        rw [e1, part_snd]; nlinarith
      · rw [e2]; exact ih
  have h4 := (O.go (h0.trans (h1.trans h2)) h3 gu.1 gu.2).range
  have := down u h2 h3
  linarith

/-- **With good views only, a leader off its base column stays on a ray.** -/
theorem on_ray {t₀ : ℕ} (h0 : s ≤ t₀) (g0 : SevenGoodViews.GoodLook r α c t₀ l) (hu : u ≤ T) (hx : offs b (plc r α c u l).1 < 0)
    (hG : ∀ t, t₀ ≤ t → t < u → r.Looks t l → Snd w.1.col (plc r α c t) l) :
    ∀ t, t₀ ≤ t → t ≤ u → ∃ f, Ray e w.1.col b Ξ f (plc r α c t l) ∧ Ray e w.1.col b Ξ f (tgt r α c t l) := by
  have D := O.duo
  have off : ∀ t, t₀ ≤ t → t ≤ u → offs b (plc r α c t l).1 < 0 := fun t a1 a2 => (O.outwards (h0.trans a1) a2 hu).1.trans_lt hx
  intro t a1
  induction t, a1 using Nat.le_induction with
  | base =>
    intro a2
    obtain ⟨f, hf⟩ := (O.go h0 (a2.trans hu) g0.1 g0.2).ray (off _ le_rfl a2)
    exact ⟨f, hf, by rw [(D.look g0.1).1]; exact hf⟩
  | succ t a1 ih =>
    intro a2
    by_cases hk : r.Looks t l
    · have G := O.go (h0.trans a1) (by omega) hk (hG t a1 a2 hk)
      obtain ⟨f, hf⟩ := G.ray (off t a1 (by omega))
      obtain ⟨β, b0, b1, ez⟩ := G.inner (off t a1 (by omega))
      exact ⟨f, by rw [(D.look hk).2.1]; exact hf, by rw [ez]; exact hf.home b0 b1⟩
    · obtain ⟨f, h4, h5⟩ := ih (by omega)
      rcases D.one t l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
      · exact ⟨f, by rw [e1]; exact h4.mix h5 b0 b1, by rw [e2]; exact h5⟩
      · exact absurd h hk

end Tame

/-- **A steady block**: no leader comes home, no leader off its base column moves outwards by `δ / α`, and no follower gets to its row. -/
structure Steady (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b b' : ℝ) (l l' : Fin w.1.n)
    (s T : ℕ) : Prop extends Tame r α c e Ξ b b' l l' s T where
  le : s ≤ T
  home : (plc r α c T l).1 = b → (plc r α c s l).1 = b
  home' : (plc r α c T l').1 = b' → (plc r α c s l').1 = b'
  still : offs b (tgt r α c T l).1 < offs b (tgt r α c s l).1 + δ / α
  still' : offs b' (tgt r α c T l').1 < offs b' (tgt r α c s l').1 + δ / α
  rows : ∀ f, Fol e f → gap w.1.col (plc r α c T) Ξ f = 0 → gap w.1.col (plc r α c s) Ξ f = 0

namespace Steady

variable (O : Steady r α c e Ξ b b' l l' s T)

include O

theorem symm : Steady r α c e Ξ b' b l' l s T := ⟨O.toTame.symm, O.le, O.home', O.home, O.still', O.still, O.rows⟩

theorem home_all (h : (plc r α c T l).1 = b) (h1 : s ≤ t) (h2 : t ≤ T) : (plc r α c t l).1 = b :=
  O.toTame.home_on le_rfl h1 h2 (O.home h)

/-- Off its base column a leader has only good views. -/
theorem off_good (h : (plc r α c T l).1 ≠ b) (h1 : s ≤ t) (h2 : t < T) (hk : r.Looks t l) : Snd w.1.col (plc r α c t) l := by
  by_contra hS
  have ho : offs b (plc r α c t l).1 < 0 := by
    by_contra h4
    exact h (O.toTame.home_on h1 h2.le le_rfl ((O.toTame.home_iff h1 h2.le).2 h4))
  have h4 := O.toTame.bad_costs h1 h2 ⟨hk, hS⟩ ho
  have h5 := (O.toTame.outwards le_rfl h1 h2.le).2
  have h6 := (O.toTame.outwards (by omega : s ≤ t + 1) h2 le_rfl).2
  have := O.still
  linarith

/-- A follower that is on its row at the end is there all the time. -/
theorem on_all (hf : Fol e f) (h : gap w.1.col (plc r α c T) Ξ f = 0) (h1 : s ≤ t) (h2 : t ≤ T) : gap w.1.col (plc r α c t) Ξ f = 0 :=
  (O.toTame.closer hf le_rfl h1 h2).zero (O.rows f hf h)

/-- A follower off its row at the end is off it on the same side all the time. -/
theorem off_all (hf : Fol e f) (h : gap w.1.col (plc r α c T) Ξ f ≠ 0) (h1 : s ≤ t) (h2 : t ≤ T) :
    gap w.1.col (plc r α c t) Ξ f ≠ 0 ∧ (0 < gap w.1.col (plc r α c t) Ξ f → 0 < gap w.1.col (plc r α c T) Ξ f) ∧
      (gap w.1.col (plc r α c t) Ξ f < 0 → gap w.1.col (plc r α c T) Ξ f < 0) := by
  have h3 : 0 < gap w.1.col (plc r α c T) Ξ f ∨ gap w.1.col (plc r α c T) Ξ f < 0 := (lt_or_gt_of_ne h).symm
  rcases O.toTame.closer hf h1 h2 le_rfl with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h3 with h3 | h3
  · exact ⟨by linarith, fun _ => h3, fun h4 => by linarith⟩
  · linarith
  · linarith
  · exact ⟨by linarith, fun h4 => by linarith, fun _ => h3⟩

/-- What a good view shows, under `Ξ`. -/
theorem shows (h1 : s ≤ t) (h2 : t ≤ T) {p : Fin w.1.n} (hS : Snd w.1.col (plc r α c t) p) : ∃ a ∈ palette w.1.col,
    InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ ∨ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ := by
  obtain ⟨a, ha, -, X, hX⟩ := hS
  have eX : X = Ξ := by
    rw [SevenRowGroups.varied_xi O.duo.n5 O.duo.even (O.duo.cells t) (O.close h1 h2) O.rich SevenGoodForever.shows_seen hX, sub_zero]
  rw [eX] at hX
  exact ⟨a, ha, hX⟩

/-- **With a follower off its row the leaders are not both home**: it calls only one of them, so the other has no good view. -/
theorem not_both (hf : Fol e f) (h : gap w.1.col (plc r α c T) Ξ f ≠ 0) {k k' : ℕ} (k1 : s ≤ k) (k2 : k ≤ T)
    (g : SevenGoodViews.GoodLook r α c k l) (k1' : s ≤ k') (k2' : k' ≤ T) (g' : SevenGoodViews.GoodLook r α c k' l')
    (hx : (plc r α c T l).1 = b) (hx' : (plc r α c T l').1 = b') : False := by
  have D := O.duo
  have home : ∀ {t}, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun a1 a2 β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact O.home_all hx a1 a2
    · exact O.symm.home_all hx' a1 a2
  have call : ∀ {t β p}, s ≤ t → t ≤ T → Leads (plc r α c t) β p → Snd w.1.col (plc r α c t) p →
      (gap w.1.col (plc r α c T) Ξ f < 0 ∧ Own β (colOf e f)) ∨ (0 < gap w.1.col (plc r α c T) Ξ f ∧ ¬ Own β (colOf e f)) :=
    fun {t β p} a1 a2 hp hS => by
      obtain ⟨h0, up, down⟩ := O.off_all hf h a1 a2
      obtain ⟨a, -, hI | hI⟩ := O.shows a1 a2 hS
      · obtain ⟨β', q, hq, hne⟩ := service_off (O.toTame.team a1 a2) (D.cells t) (O.close a1 a2) hp hI hf h0
        exact absurd (home a1 a2 β' q hq) hne
      · have := (final_calls (O.toTame.team a1 a2) (D.cells t) O.alone hp hI hf h0).2
        rw [at_col D.n5 (D.cells t) hf] at this
        exact this.imp (fun h => ⟨down h.1, h.2⟩) fun h => ⟨up h.1, h.2⟩
  have hb := (D.lead s).1
  have hb' := (D.lead' s).1
  rcases call k1 k2 (D.lead k) g.2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases call k1' k2' (D.lead' k') g'.2 with ⟨a3, a4⟩ | ⟨a3, a4⟩
  · exact D.ne (own_unique hb hb' (SevenRowGroups.on_col f) a2 a4)
  · linarith
  · linarith
  · exact D.ne (not_own_one hb hb' a2 a4)

/-- **In a steady block every view of a leader is good** between the first and the last good views of the two leaders. -/
theorem all_good {m₁ m₂ g₀ g₀' k k' : ℕ} (a1 : s ≤ g₀) (a2 : g₀ ≤ m₁) (G : SevenGoodViews.GoodLook r α c g₀ l) (a1' : s ≤ g₀') (a2' : g₀' ≤ m₁)
    (G' : SevenGoodViews.GoodLook r α c g₀' l') (c1 : m₂ ≤ k) (c2 : k < T) (K : SevenGoodViews.GoodLook r α c k l) (c1' : m₂ ≤ k')
    (c2' : k' < T) (K' : SevenGoodViews.GoodLook r α c k' l') (h1 : m₁ ≤ t) (h2 : t < m₂) (hk : r.Looks t l) :
    Snd w.1.col (plc r α c t) l := by
  have D := O.duo
  have st : s ≤ t := by omega
  have tT : t ≤ T := by omega
  by_cases hx : (plc r α c T l).1 = b
  swap
  · exact O.off_good hx st (by omega) hk
  by_cases hrow : ∀ f, Fol e f → gap w.1.col (plc r α c T) Ξ f = 0
  · -- all followers on their rows
    refine rows_good (O.toTame.team st tT) (D.cells t) (fun β p hp => (O.toTame.inside st tT β p hp).1) O.alone
      (fun f hf => O.on_all hf (hrow f hf) st tT) (fun β p hp => ?_) l
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨O.home_all hx st tT, O.toTame.floor a1 G (O.home_all hx a1 (by omega)) (by omega) (by omega) c2.le K,
        (O.lead t st tT).2.2⟩
    · by_cases hx' : (plc r α c T p).1 = β
      · exact .inl ⟨O.symm.home_all hx' st tT, O.symm.toTame.floor a1' G' (O.symm.home_all hx' a1' (by omega)) (by omega) (by omega) c2'.le K',
          (O.lead' t st tT).2.2⟩
      · have ho : offs β (plc r α c T p).1 < 0 := by
          by_contra h4
          exact hx' ((O.symm.toTame.home_iff O.le le_rfl).2 h4)
        obtain ⟨f, hf, -⟩ := O.symm.toTame.on_ray a1' G' le_rfl ho (fun u b1 b2 hu => O.symm.off_good hx' (by omega) b2 hu) t (by omega) tT
        exact .inr ⟨f, hf⟩
  · -- some follower is off its row all the time
    push Not at hrow
    obtain ⟨f, hf, h0⟩ := hrow
    have hx' : (plc r α c T l').1 ≠ b' := fun hx' =>
      O.not_both hf h0 (by omega) c2.le K (by omega) c2'.le K' hx hx'
    by_contra hS
    have top : ∀ u, s ≤ u → u ≤ T → Snd w.1.col (plc r α c u) l → (plc r α c u l).2 = Ξ := fun u b1 b2 hS => by
      obtain ⟨a, -, hI | hI⟩ := O.shows b1 b2 hS
      · exact service_top (O.toTame.team b1 b2) (D.lead u) hI (O.home_all hx b1 b2)
      · have h4 := (final_calls (O.toTame.team b1 b2) (D.cells u) O.alone (D.lead u) hI hf (O.off_all hf h0 b1 b2).1).1 b' l' (D.lead' u)
        exact absurd (O.symm.toTame.home_on b1 b2 le_rfl h4) hx'
    have down : ∀ u, s ≤ u → u < T → r.Looks u l → ¬ Snd w.1.col (plc r α c u) l → (tgt r α c (u + 1) l).2 < Ξ := fun u b1 b2 hu hS => by
      obtain ⟨e1, -, hT⟩ := D.look hu
      have q := (O.lead u b1 b2.le).1
      rw [e1] at q
      exact ((bad_go D.n5 D.even (D.cells u) (O.close b1 b2.le) O.rich (D.lead u) (O.noWait u b2.le) D.step_pos hT q
        (O.lead (u + 1) (by omega) b2).1.1 hS).2 (O.home_all hx b1 b2.le)).2.trans_le q.2.1
    have low : ∀ u, t + 1 ≤ u → u ≤ T → (tgt r α c u l).2 < Ξ := fun u b1 => by
      induction u, b1 using Nat.le_induction with
      | base => exact fun _ => down t st (by omega) hk hS
      | succ u b1 ih =>
        intro b2
        have ih := ih (by omega)
        by_cases hu : r.Looks u l
        · refine down u (by omega) b2 hu fun hS' => ?_
          rw [(D.look hu).1, top u (by omega) (by omega) hS'] at ih
          exact lt_irrefl _ ih
        · rcases D.one u l with ⟨-, -, -, -, e2⟩ | ⟨h, -⟩
          · rw [e2]; exact ih
          · exact absurd h hu
    have h4 := low k (by omega) c2.le
    rw [(D.look K.1).1, top k (by omega) c2.le K.2] at h4
    exact lt_irrefl _ h4

/-- **A steady block is not open to the end**: with good views of both leaders before and after `25 + 43 · size` epochs the start is over. -/
theorem ends (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h8 : 8 ≤ w.1.n) {m₁ m₂ g₀ g₀' k k' : ℕ} (a1 : s ≤ g₀) (a2 : g₀ ≤ m₁)
    (G : SevenGoodViews.GoodLook r α c g₀ l) (a1' : s ≤ g₀') (a2' : g₀' ≤ m₁) (G' : SevenGoodViews.GoodLook r α c g₀' l') (c1 : m₂ ≤ k)
    (c2 : k < T) (K : SevenGoodViews.GoodLook r α c k l) (c1' : m₂ ≤ k') (c2' : k' < T) (K' : SevenGoodViews.GoodLook r α c k' l')
    (hE : r.EpochsBetween (25 + 43 * SevenStartEnds.size δ w.1) m₁ m₂) : ∃ t ≤ m₂, Over r α c t := by
  have D := O.duo
  have hG : ∀ t, m₁ ≤ t → t < m₂ → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p := fun t h1 h2 β p hp hk => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact O.all_good a1 a2 G a1' a2' G' c1 c2 K c1' c2' K' h1 h2 hk
    · exact O.symm.all_good a1' a2' G' a1 a2 G c1' c2' K' c1 c2 K h1 h2 hk
  have hS : ∀ p, SevenStartEnds.Seen r α c m₁ m₂ p := fun p t h1 h2 ⟨hk, ⟨β, hp⟩, _⟩ => SevenMixed.Duo.sees_iff.2 (.inr (hG t h1 h2 β p hp hk))
  have hI : ∀ t, m₁ ≤ t → t ≤ m₂ → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t := fun t h1 h2 =>
    O.toTame.inside (by omega) (by omega)
  have first : ServiceFirst r α c m₁ m₂ := by
    intro t t' h1 h2 h3 hev β p hp hk
    have st' : s ≤ t' := by omega
    have tT' : t' ≤ T := by omega
    obtain ⟨a, ha, hX | hX⟩ := O.shows st' tT' (hG t' (by omega) h3 β p hp hk)
    swap
    · exact ⟨a, ha, Ξ, hX⟩
    by_cases hrow : ∀ f, Fol e f → gap w.1.col (plc r α c T) Ξ f = 0
    · refine ⟨a, ha, Ξ, SevenServiceFirst.final_of_rows (O.toTame.team st' tT') hp hX fun f hf => sub_eq_zero.1 (O.on_all ?_ (hrow f ?_) st' tT')⟩ <;>
      · rcases Settle.inner_or D.n5 (D.cells t') f with h4 | ⟨b₁, h4⟩
        · exact (fol_iff D.n5 (D.cells t')).2 h4
        · exact absurd hf ((O.toTame.team st' tT').not_foll h4)
    · exfalso
      push Not at hrow
      obtain ⟨f, hf, h0⟩ := hrow
      -- at `t` both leaders are home, and so they are at `t'`
      have st : s ≤ t := by omega
      have tT : t ≤ T := by omega
      have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
        rcases hev with ⟨γ, q, hq, -, a', -, Y, hY⟩ | ⟨-, -, -, home⟩
        · have eY : Y = Ξ := by
            rw [SevenRowGroups.varied_xi D.n5 D.even (D.cells t) (O.close st tT) O.rich SevenGoodForever.shows_seen (.inr hY), sub_zero]
          rw [eY] at hY
          exact (final_calls (O.toTame.team st tT) (D.cells t) O.alone hq hY hf (O.off_all hf h0 st tT).1).1
        · exact home
      obtain ⟨β', q, hq, hne⟩ := service_off (O.toTame.team st' tT') (D.cells t') (O.close st' tT') hp hX hf (O.off_all hf h0 st' tT').1
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (O.toTame.home_on st h2 tT' (home _ _ (D.lead t)))
      · exact hne (O.symm.toTame.home_on st h2 tT' (home _ _ (D.lead' t)))
  obtain ⟨m, H₁, H₂⟩ := epochs_add 25 hE
  have q1 := epochs_le H₁
  have q2 := epochs_le H₂
  rcases SevenSeenService.over_or_final D.pos D.adm (by omega) D.even D.two hFr hS hI first H₁ q2 with h | h
  · exact h
  · exact SevenSeenService.over_of_final D.pos h8 D.even D.two D.adm hFr H₂ (fun p t h1 h2 => hS p t (by omega) h2)
      (fun t h1 h2 => hI t (by omega) h2) h

end Steady

/-- **The potential**: how far out the targets of the leaders are, how many leaders are home, how many followers are on their rows. -/
def phi (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : ℝ :=
  offs b (tgt r α c t l).1 / (δ / α) + offs b' (tgt r α c t l').1 / (δ / α) + (if (plc r α c t l).1 = b then 1 else 0) +
    (if (plc r α c t l').1 = b' then 1 else 0) +
      ((Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c t) Ξ f = 0).card : ℝ)

/-- **A part of a tame stretch in which the potential grows by less than `1` is steady.** -/
theorem steady_of (O : Tame r α c e Ξ b b' l l' s T) {a d : ℕ} (h1 : s ≤ a) (h2 : a ≤ d) (h3 : d ≤ T)
    (h : phi r α c e Ξ b b' l l' d < phi r α c e Ξ b b' l l' a + 1) : Steady r α c e Ξ b b' l l' a d := by
  have hρ := O.duo.step_pos
  have p1 : offs b (tgt r α c a l).1 / (δ / α) ≤ offs b (tgt r α c d l).1 / (δ / α) :=
    div_le_div_of_nonneg_right (O.outwards h1 h2 h3).2 hρ.le
  have p2 : offs b' (tgt r α c a l').1 / (δ / α) ≤ offs b' (tgt r α c d l').1 / (δ / α) :=
    div_le_div_of_nonneg_right (O.symm.outwards h1 h2 h3).2 hρ.le
  have p3 : (if (plc r α c a l).1 = b then (1 : ℝ) else 0) ≤ if (plc r α c d l).1 = b then 1 else 0 := by
    by_cases hx : (plc r α c a l).1 = b
    · rw [ite_eq_left hx, ite_eq_left (O.home_on h1 h2 h3 hx)]
    · rw [ite_eq_right hx]; split_ifs <;> norm_num
  have p4 : (if (plc r α c a l').1 = b' then (1 : ℝ) else 0) ≤ if (plc r α c d l').1 = b' then 1 else 0 := by
    by_cases hx : (plc r α c a l').1 = b'
    · rw [ite_eq_left hx, ite_eq_left (O.symm.home_on h1 h2 h3 hx)]
    · rw [ite_eq_right hx]; split_ifs <;> norm_num
  have hsub : (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c a) Ξ f = 0) ⊆
      Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c d) Ξ f = 0 := fun f hf => by
    obtain ⟨-, hf, h0⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, (O.closer hf h1 h2 h3).zero h0⟩
  have p5 : ((Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c a) Ξ f = 0).card : ℝ) ≤
      (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c d) Ξ f = 0).card := by exact_mod_cast Finset.card_le_card hsub
  unfold phi at h
  refine ⟨O.mono h1 h3, h2, fun hx => ?_, fun hx => ?_, ?_, ?_, fun f hf h0 => ?_⟩
  · by_contra hne
    rw [ite_eq_right hne, ite_eq_left hx] at h
    linarith
  · by_contra hne
    rw [ite_eq_right hne, ite_eq_left hx] at h
    linarith
  · have h4 : offs b (tgt r α c d l).1 / (δ / α) < offs b (tgt r α c a l).1 / (δ / α) + 1 := by linarith
    rw [div_lt_iff₀ hρ, add_mul, div_mul_cancel₀ _ hρ.ne', one_mul] at h4
    exact h4
  · have h4 : offs b' (tgt r α c d l').1 / (δ / α) < offs b' (tgt r α c a l').1 / (δ / α) + 1 := by linarith
    rw [div_lt_iff₀ hρ, add_mul, div_mul_cancel₀ _ hρ.ne', one_mul] at h4
    exact h4
  · have h4 : ((Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c d) Ξ f = 0).card : ℝ) <
        (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c a) Ξ f = 0).card + 1 := by linarith
    have h5 : (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c d) Ξ f = 0).card ≤
        (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c a) Ξ f = 0).card := Nat.lt_succ_iff.1 (by exact_mod_cast h4)
    have h6 := Finset.eq_of_subset_of_card_le hsub h5
    have h7 : f ∈ Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c d) Ξ f = 0 :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, h0⟩
    rw [← h6] at h7
    exact (Finset.mem_filter.1 h7).2.2

/-- The potential grows by less than `N + n + 3` in a tame stretch. -/
theorem phi_range (O : Tame r α c e Ξ b b' l l' s T) (hst : s ≤ T) (hN : 1 ≤ N * (δ / α)) :
    phi r α c e Ξ b b' l l' T < phi r α c e Ξ b b' l l' s + (N + w.1.n + 3 : ℕ) := by
  have D := O.duo
  have hρ := D.step_pos
  have lo : ∀ {β p}, (∀ t, Leads (plc r α c t) β p) → β ≠ 0 → -(N / 3 : ℝ) ≤ offs β (tgt r α c s p).1 / (δ / α) := fun {β p} hp hβ => by
    have h1 := (lead_offs (Settle.same_lead D.n5 (D.cells s) (fun j => ((D.stay s).2 j).2) (hp s)) hβ).1
    rw [le_div_iff₀ hρ]
    linarith
  have q1 := lo D.lead D.b0
  have q2 := lo D.lead' D.b0'
  have q3 : offs b (tgt r α c T l).1 / (δ / α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (O.lead T hst le_rfl).1.1 hρ.le
  have q4 : offs b' (tgt r α c T l').1 / (δ / α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (O.lead' T hst le_rfl).1.1 hρ.le
  have q5 : ((Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c T) Ξ f = 0).card : ℝ) ≤ w.1.n := by
    have := Finset.card_le_univ (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c T) Ξ f = 0)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have q6 : (0 : ℝ) ≤ (Finset.univ.filter fun f => Fol e f ∧ gap w.1.col (plc r α c s) Ξ f = 0).card := Nat.cast_nonneg _
  have q7 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have i1 : ∀ (P : Prop), (if P then (1 : ℝ) else 0) ≤ 1 := fun P => by split_ifs <;> norm_num
  have i0 : ∀ (P : Prop), 0 ≤ if P then (1 : ℝ) else 0 := fun P => by split_ifs <;> norm_num
  have j1 := i1 ((plc r α c T l).1 = b)
  have j2 := i1 ((plc r α c T l').1 = b')
  have j3 := i0 ((plc r α c s l).1 = b)
  have j4 := i0 ((plc r α c s l').1 = b')
  unfold phi
  push_cast
  linarith

/-- One of `M` steps adds less than `1`, if all of them add less than `M`. -/
theorem small_step {F : ℕ → ℝ} : ∀ {M : ℕ}, F M < F 0 + M → ∃ j < M, F (j + 1) < F j + 1
  | 0, h => by simp at h
  | M + 1, h => by
    by_cases h1 : F (M + 1) < F M + 1
    · exact ⟨M, by omega, h1⟩
    · obtain ⟨j, hj, h2⟩ := small_step (F := F) (M := M) (by push_cast at h; linarith)
      exact ⟨j, by omega, h2⟩

/-- The epochs of a view of each leader. -/
def viewEpochs (N : ℕ) : ℕ := N + (N + 2) + 1

/-- The epochs after which `Rests` is over when both leaders share a colour that no follower has. -/
def sharedEpochs (n N S : ℕ) : ℕ :=
  viewEpochs N + (1 + ((N + n + 3) * (viewEpochs N + ((25 + 43 * S) + viewEpochs N)) + viewEpochs N))

/-- **Item (1): `Rests` ends for the teams in which no follower has the colour of a leader.**  Even `n`, a `Full` team, an admitted run from
a frame, an `OnRows` start: at most `sharedEpochs n N size` epochs after a time with `Rests` the start is over. -/
theorem over_of_alone (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hM : Alone e w.1.col) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hS : SevenRowGroups.Rests r α c e Ξ s) (hE : r.EpochsBetween (sharedEpochs w.1.n N (SevenStartEnds.size δ w.1)) s T) :
    ∃ t ≤ T, Over r α c t := by
  by_contra hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  have hR := hF.rich.varied
  have hrest := SevenRowGroups.rests_on D hFr hR hOv hS
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have O : Held r α c e Ξ b' b l' l s T := ⟨DD, hR, hM, hrest,
    fun t h => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv h⟩
  have view : ∀ {a d : ℕ} {β p}, s ≤ a → d ≤ T → r.EpochsBetween (viewEpochs N) a d → (∀ t, Leads (plc r α c t) β p) →
      ∃ t, a ≤ t ∧ t < d ∧ SevenGoodViews.GoodLook r α c t p := fun {a d β p} h1 h2 h3 hp => by
    obtain ⟨g, -, -, -, hg, -⟩ := hR.two hl.1 l
    have hlow : ∃ f, Fol e f ∧ (placesAt r α c a f).2 ≤ Ξ - 5 / 4 := by
      refine ⟨g, hg.1.1, ?_⟩
      rw [(hrest a h1 ((epochs_le h3).trans h2)).place.far g hg.1]
      have := row_low (col := w.1.col) (Ξ := Ξ) g
      linarith
    rcases SevenRowsReach.view_or_over_low D hFr hF h0 hH hN hlow h3 (hp a) with ⟨t, h4, h5⟩ | ⟨t, h4, h5, h6, h7, -⟩
    · exact absurd h5 (hOv t (h4.trans h2))
    · exact ⟨t, h4, h5, h6, h7⟩
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨m₂, E₂, E₃⟩ := epochs_add _ E₂
  obtain ⟨m₃, E₃, E₄⟩ := epochs_add _ E₃
  have s1 := epochs_le E₁
  have s2 := epochs_le E₂
  have s3 := epochs_le E₃
  have s4 := epochs_le E₄
  obtain ⟨m, E₂, hm⟩ := E₂
  have hm : m ≤ m₂ := hm
  obtain ⟨t₀, a1, a2, a3⟩ := view le_rfl (by omega) E₁ DD.lead
  obtain ⟨t₀', a1', a2', a3'⟩ := view le_rfl (by omega) E₁ DD.lead'
  obtain ⟨u, c1, c2, c3⟩ := view (by omega) le_rfl E₄ DD.lead
  obtain ⟨u', c1', c2', c3'⟩ := view (by omega) le_rfl E₄ DD.lead'
  have k := O.lead_kept a1 a3 c2.le c3
  have k' := O.symm.lead_kept a1' a3' c2'.le c3'
  have Q : Tame r α c e Ξ b' b l' l m₂ m₃ := by
    refine ⟨⟨DD, hR, hM, fun t h1 h2 => hrest t (by omega) (by omega), fun t h => O.noWait t (by omega)⟩,
      fun t h1 h2 => k t (by omega) (by omega), fun t h1 h2 => k' t (by omega) (by omega), fun t h1 h2 f hf => ?_⟩
    exact SevenSeenOver.settle (P := fun t => Btw ((tgt r α c t f).2 - rowOf w.1.col Ξ f) (gap w.1.col (plc r α c t) Ξ f)) E₂ f
      (by omega : m ≤ m₃) (fun v b1 b2 hP => foll_next O (by omega) (by omega)
        (kept_inside DD (k v (by omega) (by omega)) (k' v (by omega) (by omega))) hf hP) t (by omega) h2
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH l l)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : 1 ≤ (N : ℝ) * (δ / α) := by
    have := DD.step_pos
    linarith
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks (N + w.1.n + 3) E₃
  have up : ∀ i j, i ≤ j → j ≤ N + w.1.n + 3 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (epochs_le (t1 j (by omega)))
  have hrange := phi_range (Q.mono (T' := τ (N + w.1.n + 3)) le_rfl t2) (by have := up 0 _ (Nat.zero_le _) le_rfl; omega) hN'
  rw [← t0] at hrange
  obtain ⟨j, hj, hst⟩ := small_step (F := fun j => phi r α c e Ξ b' b l' l (τ j)) hrange
  have b1 : m₂ ≤ τ j := by have := up 0 j (Nat.zero_le _) hj.le; omega
  have b2 : τ (j + 1) ≤ m₃ := (up (j + 1) _ hj le_rfl).trans t2
  have P := steady_of Q b1 (up j (j + 1) (by omega) hj) b2 hst
  obtain ⟨n₁, F₁, F₂⟩ := epochs_add _ (t1 j hj)
  obtain ⟨n₂, F₂, F₃⟩ := epochs_add _ F₂
  have r1 := epochs_le F₁
  have r2 := epochs_le F₂
  have r3 := epochs_le F₃
  obtain ⟨g, d1, d2, d3⟩ := view (by omega) (by omega) F₁ DD.lead
  obtain ⟨g', d1', d2', d3'⟩ := view (by omega) (by omega) F₁ DD.lead'
  obtain ⟨v, e1, e2, e3⟩ := view (by omega) (by omega) F₃ DD.lead
  obtain ⟨v', e1', e2', e3'⟩ := view (by omega) (by omega) F₃ DD.lead'
  obtain ⟨t, h1, h2⟩ := P.ends hFr (by have := SevenRestsOver.full_size hF; omega) d1 d2.le d3 d1' d2'.le d3' e1 e2 e3 e1' e2' e3' F₂
  exact hOv t (by omega) h2

/-- **If `Shown` fails, no follower has the colour of a leader**: for even `n` there are only two leaders, and they share the colour. -/
theorem alone_of_not_shown (D : Even r α c e) (h : ¬ Shown e w.1.col) : Alone e w.1.col := by
  obtain ⟨i, j, hij, hi, hj, hc, hno⟩ := SevenRestsOver.not_shown w.2.2.2 h
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells 0)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have two : ∀ p, ¬ Fol e p → p = l' ∨ p = l := fun p hp => by
    rcases Settle.inner_or D.n5 (D.cells 0) p with h1 | ⟨β, h1⟩
    · exact absurd ((fol_iff D.n5 (D.cells 0)).2 h1) hp
    · exact (DD.third h1).imp And.right And.right
  intro p hp f hf
  have : p = i ∨ p = j := by
    rcases two p hp with rfl | rfl <;> rcases two i hi with h1 | h1 <;> rcases two j hj with h2 | h2 <;>
      first | exact .inl h1.symm | exact .inr h2.symm | exact absurd (h1.trans h2.symm) hij
  rcases this with rfl | rfl
  · exact hno f hf
  · rw [hc]; exact hno f hf

/-- The epochs after which `Rests` is over, for every colouring. -/
def allEpochs (n N S : ℕ) : ℕ := max (SevenRestsOver.restEpochs N S) (sharedEpochs n N S)

/-- **Item (2): `Rests` ends, without `Shown`.**  Even `n`, a `Full` team, an admitted run from a frame, an `OnRows` start: at most
`allEpochs n N size` epochs after a time with `Rests` the start is over. -/
theorem over_of_rests (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hS : SevenRowGroups.Rests r α c e Ξ s) (hE : r.EpochsBetween (allEpochs w.1.n N (SevenStartEnds.size δ w.1)) s T) :
    ∃ t ≤ T, Over r α c t := by
  by_cases hM : Shown e w.1.col
  · exact SevenRestsOver.over_of_rests D hFr hF hM h0 hH hN hS (epochs_fewer hE (le_max_left _ _))
  · exact over_of_alone D hFr hF (alone_of_not_shown D hM) h0 hH hN hS (epochs_fewer hE (le_max_right _ _))

/-- The epochs from the frame: those of `SevenPendingClose.over_or_rests`, then those of `Rests`. -/
def frameEpochs (n N S : ℕ) : ℕ :=
  ((((N + (N + 2) + 1) + 1) + (2 * n - 3) * (N + (N + 2) + 1)) + ((2 * N + 3) + ((2 * N + 3) + 1))) + allEpochs n N S

/-- **Item (2), counted from the frame, without `Shown`.**  For even `n`, a `Full` team and an `OnRows` start, the start of our revised
program is over within `frameEpochs n N size` epochs. -/
theorem over_from_frame (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (h0 : OnRows e w.1.col Ξ (placesAt r α c 0)) (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (frameEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases SevenPendingClose.over_or_rests D hFr hF h0 hH hN E₁ hm with h | h
  · exact h
  · exact over_of_rests D hFr hF h0 hH (by linarith) (h m le_rfl hm) E₂

end runs

end SevenRestsShared

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
