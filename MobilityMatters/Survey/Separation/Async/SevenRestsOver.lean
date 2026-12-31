module

public import MobilityMatters.Survey.Separation.Async.SevenPendingClose
public import MobilityMatters.Survey.Separation.Async.SevenServiceFirst

@[expose] public section

/-!
# `Rests` ends in `Over` when every colour is on a follower (our revised program, seventh revision)

Hub task 7350, after task 7343.  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189), never about the printed program.  No survey row is booked.
`SevenPendingClose.over_or_rests` left two cases for an `OnRows` start of an even `Full` team: over, or `Rests` (all followers near their rows)
for as long as the start is open.  Here `Rests` ends too, **if every colour is on a follower** (`Shown`).  The other teams, in which both leaders
share a colour that no follower has (`not_shown`), are **not treated**.

## Results (even `n`, `Full` and `Shown` teams, admitted runs from a frame, `OnRows` starts)

A view of a leader is good if the places are sound for some own colour (`SevenMixed.Snd`), else bad.

* `good_look` (item 1): in a good view the leader is not outside.  Off its base column it stays or goes towards `(b, Ξ)`; on it, it stays or goes
  **down**, never up.
* `lead_pot` (item 1): with a bad view a leader that is not outside goes out, or its potential `pot` rises by one step `δ / α`, or it is then too
  low for a good view.
* `Still.bad_blocks` (item 1): so of any blocks of time between two good views of a leader at most `N` have a bad view of it.  Bad views are what
  keeps the start open, and there are only finitely many of them.
* `over_of_clean` (item 2): `5 + 68 · size` epochs without a bad view end the start.
* `over_of_rests` (item 2): the start is over at most `restEpochs N size` epochs after a time with `Rests`.
* `over_from_frame` (item 2): the same from the frame, within `startEpochs n N size` epochs.

## Why

The potential is the signed distance from the base column, and on the base column the depth below `Ξ`.  It never falls while the leader is not
outside, and at a good view it is at most the number of colours plus `1/2`.  A leader that is outside has no good view any more, and without a good
view for `2 N + 3` epochs the start is over (`SevenRowsReach.view_or_over_low`).  So among `2 N + 1` blocks one has no bad view of either leader.
There the leaders only go inwards.  If a leader still sees a service that is not final, some follower is above its row and its leader is off the
base column, and it was so all the time.  Then no follower went up, so nobody saw a final phase before: `SevenSeenService.ServiceFirst` holds, and
the block ends the start.

`Shown` is needed for "never up": if both leaders share a colour that no follower has, a good view sends a leader back up to `(b, Ξ)`.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| All statements named above | proved here |
| Even `n` and an admitted run (`Even`), `IsFrame`, `Full` teams, an `OnRows` start | hypotheses, by name |
| `Shown`: every colour is on a follower | hypothesis, by name; it is about the colours only, not about the run |
| `hH`: at time `0` the heights differ by at most `H`; `hN`: `N` steps of `δ / α` cover the height stated there; `hE`: the epochs | hypotheses, by name |
| `Rests` at the time `s` | hypothesis of `over_of_rests`; not needed in `over_from_frame` |
| `Still`: the followers are `Close` and no break is complete, from `s` to `T` | hypothesis of `over_of_clean` and of the lemmas in `Still`; derived in `over_of_rests` |
| Both leaders share a colour that no follower has | **not treated** |
| The bound is sharp | not claimed |

An exact search came first, for `n = 6, 8, 10` with two or three colours; these teams are too small to be `Full`, so it is evidence for the rules
of one *Look* only.  Idle starts in `Rests`, without an old target: all over within 8 epochs.  Starts with old targets planted by hand, not shown
to be reached: all over within 7.  No good view on the base column went up when the colour was on a follower; without such a follower it happened.
No run had a bad view between two good ones of one leader, so the search does not test the count.  The control, the false homecomings of #7160, was
found.  The theorems do not use the search.

## What is left (a flat list)

1. `Rests` for `Full` teams in which both leaders share a colour that no follower has.
2. Starts that are not `OnRows` for any `Ξ`.
3. Teams that are not `Full`.
4. Odd `n`.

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

namespace SevenRestsOver

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX part_fst part_snd)
open SevenMixed (Turn Snd Duo out_not_snd)
open SevenCalls (Even)
open SevenRowGroups (Fol Far Ex Rich Varied Close fol_iff offs_base sg sg_point)
open SevenCalledBack (duo_of lead_offs rule_break)
open SevenRowsNear (OnRows row_low)
open SevenSeenInside (seenBy mem_seenBy)
open SevenSeenService (SeesFinal ServiceFirst)

/-! ## One *Look* of a leader while the followers are near their rows -/

section looks

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b Ξ ρ : ℝ} {i f : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- **Every colour is on a follower.** -/
def Shown (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop := ∀ i, ∃ f, Fol e f ∧ col f = col i

/-- `Shown` fails only if two leaders share a colour that no follower has. -/
theorem not_shown (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (h : ¬ Shown e col) :
    ∃ i j, i ≠ j ∧ ¬ Fol e i ∧ ¬ Fol e j ∧ col j = col i ∧ ∀ f, Fol e f → col f ≠ col i := by
  unfold Shown at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj, hc⟩ := h3 i
  exact ⟨i, j, hj.symm, fun h => hi i h rfl, fun h => hi j h hc, hc, hi⟩

/-- **The potential of a leader**: how far it is from its base column, with sign; on the base column, how far it is below `Ξ`. -/
def pot (b Ξ : ℝ) (p : ℝ × ℝ) : ℝ := if offs b p.1 < 0 then offs b p.1 else Ξ - p.2

/-- Not outside, and not below `Ξ - 1/3` as long as it is off the base column. -/
def Ready (b Ξ : ℝ) (p : ℝ × ℝ) : Prop := offs b p.1 ≤ 0 ∧ p.2 ≤ Ξ ∧ (offs b p.1 < 0 → Ξ - 1 / 3 ≤ p.2)

theorem Ready.pot_ge (h : Ready b Ξ z) (h1 : -(1 / 3) < offs b z.1) : -(1 / 3) ≤ pot b Ξ z := by
  unfold pot
  split_ifs
  · exact h1.le
  · linarith [h.2.1]

/-- A view that is sound for a leader makes the places those of a `Team`. -/
theorem team_of_snd (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hS : Snd col x i) : Team x col e ∧ ∀ b l, Leads x b l → ¬ Outside b (x l).1 := by
  obtain ⟨a, -, hS, -⟩ := hS
  have key : ∀ b l, Leads x b l → Near (x l).1 b ∧ ¬ Outside b (x l).1 := fun b l hl =>
    hS b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2
  refine ⟨⟨hn, fun j => ?_, h2, h3⟩, fun b l hl => (key b l hl).2⟩
  rcases hc j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (key _ j ⟨hb, hw⟩).1⟩
  · exact .inr h

/-- **Where a leader on its base column is in a final view**, for the colour `a` that it takes. -/
theorem base_spot (h : Team x col e) (hl : Leads x b i) (hx : (x i).1 = b) (hI : InFinal n (palette col) (seenBy col x i a) Ξ) :
    ((∃ f, Foll n (x f).1 ∧ col f = a) ∧ (x i).2 = row Ξ (rk (palette col) a)) ∨ (x i).2 = Ξ ∨
      (row Ξ (rk (palette col) a) ≤ (x i).2 ∧ (x i).2 ≤ Ξ ∧ ∃ f, Foll n (x f).1 ∧ col f = a ∧ SevenSeenOver.Full col x b Ξ f) ∨
      ((∀ f, Foll n (x f).1 → gap col x Ξ f = 0) ∧ (∀ f, Foll n (x f).1 → col f ≠ a) ∧
        row Ξ (palette col).card ≤ (x i).2 ∧ (x i).2 ≤ Ξ) := by
  have mem : (x i, a) ∈ seenBy col x i a := by
    have := Finset.mem_image_of_mem (fun j => (x j, if j = i then a else col j)) (Finset.mem_univ i)
    simpa using this
  have ne : ∀ {j}, Foll n (x j).1 → j ≠ i := fun hj e' => h.not_foll hl (e' ▸ hj)
  have fmem : ∀ {j}, Foll n (x j).1 → (x j, col j) ∈ seenBy col x i a := fun hj => mem_seenBy (ne hj)
  have get : ∀ q ∈ seenBy col x i a, Foll n q.1.1 → ∃ j, q = (x j, col j) ∧ Foll n (x j).1 := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, by rw [ite_eq_right (ne hf)], hf⟩
  rcases hI.2 b hl.1 _ mem hl.2 with ⟨⟨q, hq, hf, hqc⟩, -, hr⟩ | h1 | ⟨-, h1, h2, q, hq, hf, hqc, hC, ho⟩ | ⟨hr, h1 | ⟨h1, -, h2, h3⟩⟩
  · obtain ⟨j, rfl, hj⟩ := get q hq hf
    exact .inl ⟨⟨j, hj, hqc⟩, hr⟩
  · exact .inr (.inl (congrArg Prod.snd h1))
  · obtain ⟨j, rfl, hj⟩ := get q hq hf
    refine .inr (.inr (.inl ⟨h1, h2, j, hj, hqc, ?_⟩))
    have e1 : off (palette col) Ξ (x j, col j) = gap col x Ξ j := rfl
    obtain ⟨-, -, hC⟩ := hC
    rw [e1] at ho hC
    rcases hC with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [abs_of_neg h3] at ho
      exact .inl ⟨h4, by linarith⟩
    · rw [abs_of_pos h3] at ho
      exact .inr ⟨h4, ho⟩
  · rcases h1 with h1 | ⟨q, hq, hf, ho, ⟨s, -, -, e1, e2⟩, -⟩
    · exact .inr (.inl (congrArg Prod.snd h1))
    · obtain ⟨j, rfl, hj⟩ := get q hq hf
      have hs : (sigOf n (palette col) b Ξ (x j, col j)).1 ≠ b :=
        SevenMixed.sig_off hl.1 (h.onCol hj) ho hj (rk_pos (mem_palette col j)) (rk_le _ _)
      have e1 : (x i).1 - b = s * ((sigOf n (palette col) b Ξ (x j, col j)).1 - b) := e1
      have e2 : (x i).2 - Ξ = s * ((sigOf n (palette col) b Ξ (x j, col j)).2 - Ξ) := e2
      rw [hx, sub_self] at e1
      have : s = 0 := (mul_eq_zero.1 e1.symm).resolve_right (sub_ne_zero.2 hs)
      rw [this, zero_mul] at e2
      exact .inr (.inl (by linarith))
  · exact .inr (.inr (.inr ⟨fun f hf => sub_eq_zero.2 (hr _ (fmem hf) hf), fun f hf => h1 _ (fmem hf) hf, h2, h3⟩))

/-- A complete caller of the base `b` in a final view has the colour that the leader of `b` takes. -/
theorem full_colour (h : Team x col e) (hl : Leads x b i) (hI : InFinal n (palette col) (seenBy col x i a) Ξ)
    (hf : Foll n (x f).1) (hF : SevenSeenOver.Full col x b Ξ f) : col f = a := by
  have ne : f ≠ i := fun e' => h.not_foll hl (e' ▸ hf)
  have hin : Inner n (x f).1 := by
    intro β hβ hw
    exact h.not_foll ⟨hβ, hw⟩ hf
  have e1 : SevenSeenInside.lev col x f - Ξ = gap col x Ξ f := SevenSeenInside.off_lev.symm
  obtain ⟨β, q, hq, hc, -, hs⟩ := SevenSeenInside.final_off hI hin ne (by
    intro h0
    rw [h0, sub_self] at e1
    rcases hF with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [← e1] at h1 <;> norm_num at h1)
  have hb : β = b := by
    rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact own_unique hq.1 hl.1 (h.onCol hf) h4 h1
    · linarith
    · linarith
    · exact not_own_one hq.1 hl.1 h4 h1
  subst hb
  obtain rfl := h.lead_one hq hl
  rw [ite_eq_left rfl] at hc
  exact hc.symm

/-- **What a good view asks of a leader.** -/
structure Good (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (i : Fin n) (z : ℝ × ℝ) : Prop where
  ready : Ready b Ξ (x i)
  low : pot b Ξ (x i) ≤ (palette col).card + 1 / 2
  inner : offs b (x i).1 < 0 → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β
  base : (x i).1 = b → z.1 = b ∧ z.2 ≤ (x i).2

theorem row_ge {k : ℕ} (hk : k ≤ (palette col).card) : Ξ - ((palette col).card + 1 / 2) ≤ row Ξ k := by
  have : (k : ℝ) ≤ (palette col).card := by exact_mod_cast hk
  unfold row
  linarith

theorem row_le (k : ℕ) : row Ξ k ≤ Ξ := by
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold row
  linarith

/-- **Item (1), a good view.**  Off its base column the leader stays or goes towards `(b, Ξ)`; on it, it stays or goes down. -/
theorem good_look (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hK : Close e col Ξ x) (hR : Varied e col) (hM : Shown e col) (hl : Leads x b i) (hW : ¬ ∃ H, WaitX x H)
    (hT : Turn col x i ρ z) (hS : Snd col x i) : Good col x b Ξ i z := by
  have hb0 := SevenRowGroups.ne_zero hn hodd hl.1
  obtain ⟨h, hin⟩ := team_of_snd hn hc h2 h3 hS
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => SevenRowGroups.no_homing hn hc hK hR H hH
  obtain ⟨a, ha, hS⟩ := hS
  obtain ⟨-, X, hX⟩ := id hS
  have hV := SevenGoodForever.shows_seen (x := x) (col := col) (p := i) (a := a)
  have eX : X = Ξ := by rw [SevenRowGroups.varied_xi hn hodd hc hK hR hV hX, sub_zero]
  rw [eX] at hX
  obtain ⟨o1, spot⟩ := SevenRowGroups.lead_spot hn hodd hc hK hR hl hV hS
  have low : ∀ f, Foll n (x f).1 → (x f).2 ≤ Ξ - 5 / 4 := fun f hf => by
    have hin' : Inner n (x f).1 := fun β hβ hw => h.not_foll ⟨hβ, hw⟩ hf
    have h4 := (abs_le.1 (hK.near f ((fol_iff hn hc).2 hin'))).2
    have := row_low (col := col) (Ξ := Ξ) f
    linarith
  have band : offs b (x i).1 < 0 → Ξ - 1 / 3 ≤ (x i).2 ∧ (x i).2 ≤ Ξ := fun ho => by
    rcases spot with h4 | ⟨t, f, ⟨t0, t1⟩, ⟨f1, f2⟩, h4⟩
    · rw [h4, offs_base hb0] at ho; exact absurd ho (lt_irrefl _)
    · obtain ⟨-, a1, a2, -⟩ := sg_point (col := col) (Ξ := Ξ) hn hodd hl.1 f1 f2
      rw [h4, part_snd]
      show Ξ - 1 / 3 ≤ Ξ + t * ((sg e col b Ξ f).2 - Ξ) ∧ Ξ + t * ((sg e col b Ξ f).2 - Ξ) ≤ Ξ
      constructor <;> nlinarith
  -- it is enough to know the height on the base column, and the way
  have fin : ((x i).1 = b → Ξ - ((palette col).card + 1 / 2) ≤ (x i).2 ∧ (x i).2 ≤ Ξ) →
      (offs b (x i).1 < 0 → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β) → ((x i).1 = b → z.1 = b ∧ z.2 ≤ (x i).2) →
      Good col x b Ξ i z := fun g1 g2 g3 => by
    have base : ¬ offs b (x i).1 < 0 → (x i).1 = b := fun ho => by
      have h0 : offs b (x i).1 = 0 := le_antisymm o1 (not_lt.1 ho)
      rw [offs_end hb0] at h0
      have := (mul_eq_zero.1 h0).resolve_left (fun h => hb0 (Real.sign_eq_zero_iff.1 h))
      linarith
    refine ⟨⟨o1, ?_, fun ho => (band ho).1⟩, ?_, g2, g3⟩
    · by_cases ho : offs b (x i).1 < 0
      · exact (band ho).2
      · exact (g1 (base ho)).2
    · unfold pot
      have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
      split_ifs with ho
      · linarith
      · have := (g1 (base ho)).1
        linarith
  by_cases hF : ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (seenBy col x i a) Ξ
  · obtain ⟨c, hcp, Y, hI⟩ := hF
    have eY : Y = Ξ := by
      rw [SevenRowGroups.varied_xi hn hodd hc hK hR (SevenGoodForever.shows_seen (x := x) (col := col) (p := i) (a := c)) (.inr hI), sub_zero]
    rw [eY] at hI
    obtain ⟨β₀, hβ₀⟩ := exists_base n
    obtain ⟨g, -, -, -, hg, -⟩ := hR.two hβ₀ i
    have hgf : Foll n (x g).1 := ((fol_iff hn hc).1 hg.1.1).foll
    have nobody : ∀ c ∈ palette col, ∃ f, Foll n (x f).1 ∧ col f = c := fun c hc' => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
      obtain ⟨f, hf, e1⟩ := hM j
      exact ⟨f, ((fol_iff hn hc).1 hf).foll, e1⟩
    obtain ⟨zt, β, b0, b1, hz, -, hgo⟩ := SevenSeenOver.lead_go h hodd hl hT hH hW hin hcp hI ⟨g, hgf, sub_eq_zero.2 (hK.far g hg.1)⟩
    refine fin (fun hx => ?_) (fun ho => ?_) fun hx => ?_
    · rcases base_spot h hl hx hI with ⟨-, h4⟩ | h4 | ⟨h4, h5, -⟩ | ⟨-, -, h4, h5⟩
      · rw [h4]; exact ⟨row_ge (rk_le _ _), row_le _⟩
      · rw [h4]
        have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
        exact ⟨by linarith, le_rfl⟩
      · exact ⟨(row_ge (rk_le _ _)).trans h4, h5⟩
      · exact ⟨(row_ge le_rfl).trans h4, h5⟩
    · rcases hgo with ⟨-, rfl⟩ | ⟨hx, -⟩
      · exact ⟨β, b0, b1, hz⟩
      · rw [hx, offs_base hb0] at ho; exact absurd ho (lt_irrefl _)
    · have down : zt.1 = b → zt.2 ≤ (x i).2 → z.1 = b ∧ z.2 ≤ (x i).2 := fun h4 h5 => by
        rw [hz, part_fst, part_snd, h4, hx]
        exact ⟨by ring, by nlinarith⟩
      rcases hgo with ⟨h4 | ⟨b', l', hl', -, h4⟩, -⟩ | ⟨-, h4, ⟨f, hf, hFf, h5⟩ | ⟨hno, ⟨h5, -⟩ | ⟨h5, h6⟩⟩⟩
      · exact absurd hx h4
      · obtain ⟨f, hf, e1⟩ := nobody (col l') (mem_palette col l')
        exact absurd e1 (h4 f hf)
      · refine down h4 (h5.trans_le ?_)
        have e1 := full_colour h hl hI hf hFf
        have e2 : rowOf col Ξ f = row Ξ (rk (palette col) c) := by unfold rowOf; rw [e1]
        rw [e2]
        rcases base_spot h hl hx hI with ⟨-, h6⟩ | h6 | ⟨h6, -⟩ | ⟨h6, -⟩
        · exact h6.ge
        · rw [h6]; exact row_le _
        · exact h6
        · have := h6 f hf
          rcases hFf with ⟨-, h7⟩ | ⟨-, h7⟩ <;> rw [this] at h7 <;> norm_num at h7
      · exact down h4 (by rw [h5])
      · refine down h4 (h5.trans_le ?_)
        rcases base_spot h hl hx hI with ⟨-, h7⟩ | h7 | ⟨-, -, f, hf, -, h7⟩ | ⟨-, h7, -⟩
        · exact absurd h7 (h6 _ (rk_pos hcp) (rk_le _ _))
        · exact h7.ge
        · exact absurd ⟨f, hf, h7⟩ hno
        · obtain ⟨f, hf, e1⟩ := nobody c hcp
          exact absurd e1 (h7 f hf)
  · have hI : InService n (palette col) (seenBy col x i a) Ξ := hX.resolve_right fun hI => hF ⟨a, ha, Ξ, hI⟩
    obtain ⟨hSv, -⟩ := SevenSeenService.lead_look h hl hT hI hF
    obtain ⟨f, hf, ho, s, s', s0, s1, t0, t1, ex, ez, hlt, -⟩ := hSv.lead b i hl
    rw [Function.update_self] at ez
    have hfi : f ≠ i := fun e' => h.not_foll hl (e' ▸ hf)
    have hsig : (signalFor col x b Ξ f).1 ≠ b :=
      SevenMixed.sig_off hl.1 (h.onCol hf) ho hf (rk_pos (mem_palette col f)) (rk_le _ _)
    have right : ¬ (x i).1 < b ∧ ¬ b < (x i).1 → s = 0 := fun h4 => by
      have h5 : (x i).1 = b := le_antisymm (not_lt.1 h4.2) (not_lt.1 h4.1)
      rw [ex] at h5
      have h6 : b + s * ((signalFor col x b Ξ f).1 - b) = b := h5
      exact (mul_eq_zero.1 (by linarith : s * ((signalFor col x b Ξ f).1 - b) = 0)).resolve_right (sub_ne_zero.2 hsig)
    have hle : s' ≤ s := by
      -- a leader goes out only for a follower that is off its row, and then it was not sent out: nobody is on `Ξ`
      by_contra hgt
      have h4 := hlt (not_le.1 hgt)
      rcases (hSv.foll f hf).2 with ⟨-, h5 | h5⟩ | ⟨-, -, -, b₁, l₁, hl₁, ho₁, h5, h6⟩
      · have := low f hf; linarith
      · exact h4 h5
      · obtain rfl := own_unique hl₁.1 hl.1 (h.onCol hf) ho₁ ho
        obtain rfl := h.lead_one hl₁ hl
        rw [Function.update_self, ez, ex] at h6
        have h7 : b₁ + s' * ((signalFor col x b₁ Ξ f).1 - b₁) = b₁ + s * ((signalFor col x b₁ Ξ f).1 - b₁) := congrArg Prod.fst h6
        have h8 := mul_right_cancel₀ (sub_ne_zero.2 hsig) (add_left_cancel h7)
        exact hgt h8.le
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    refine fin (fun hx => ?_) (fun hoff => ?_) fun hx => ?_
    · have hs := right (by rw [hx]; exact ⟨lt_irrefl _, lt_irrefl _⟩)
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
    · have hs := right (by rw [hx]; exact ⟨lt_irrefl _, lt_irrefl _⟩)
      have hs' : s' = 0 := le_antisymm (hs ▸ hle) t0
      rw [ez, ex, hs, hs']
      unfold onWay
      simp

/-- **One *Look* of a leader does not lower its potential**, as long as it does not get outside; with a bad view the potential rises by
`ρ`, or the leader is too low for a good view. -/
theorem lead_pot (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j) (h3 : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hK : Close e col Ξ x) (hR : Varied e col) (hM : Shown e col) (hl : Leads x b i) (hW : ¬ ∃ H, WaitX x H) (hρ : 0 < ρ)
    (hT : Turn col x i ρ z) (hP : Ready b Ξ (x i)) (hz : offs b z.1 ≤ 0) :
    Ready b Ξ z ∧ pot b Ξ (x i) ≤ pot b Ξ z ∧
      (¬ Snd col x i → pot b Ξ (x i) + ρ ≤ pot b Ξ z ∨ (palette col).card + 1 / 2 < pot b Ξ z) := by
  have hb0 := SevenRowGroups.ne_zero hn hodd hl.1
  obtain ⟨o1, y1, y2⟩ := hP
  by_cases hS : Snd col x i
  · obtain ⟨-, -, g1, g2⟩ := good_look hn hodd hc h2 h3 hK hR hM hl hW hT hS
    by_cases ho : offs b (x i).1 < 0
    · obtain ⟨β, b0, b1, rfl⟩ := g1 ho
      have e1 : offs b (partWay (x i) (b, Ξ) β).1 = offs b (x i).1 + β * (0 - offs b (x i).1) := by
        rw [part_fst, offs_mix hb0, offs_base hb0]
      have e2 : (partWay (x i) (b, Ξ) β).2 = (x i).2 + β * (Ξ - (x i).2) := part_snd _ _ _
      have y2 := y2 ho
      have y3 : (partWay (x i) (b, Ξ) β).2 ≤ Ξ := by rw [e2]; nlinarith
      refine ⟨⟨hz, y3, fun _ => by rw [e2]; nlinarith⟩, ?_, fun h => absurd hS h⟩
      unfold pot
      rw [ite_eq_left ho]
      split_ifs
      · rw [e1]; nlinarith
      · linarith
    · have hx : (x i).1 = b := by
        have h0 : offs b (x i).1 = 0 := le_antisymm o1 (not_lt.1 ho)
        rw [offs_end hb0] at h0
        have := (mul_eq_zero.1 h0).resolve_left (fun h => hb0 (Real.sign_eq_zero_iff.1 h))
        linarith
      obtain ⟨g3, g4⟩ := g2 hx
      have hz0 : offs b z.1 = 0 := by rw [g3, offs_base hb0]
      refine ⟨⟨hz, g4.trans y1, fun h => by rw [hz0] at h; exact absurd h (lt_irrefl _)⟩, ?_, fun h => absurd hS h⟩
      unfold pot
      rw [ite_eq_right ho, hz0, ite_eq_right (lt_irrefl _)]
      linarith
  · have hH : ¬ ∃ H, HomeX x H := fun ⟨H, hH⟩ => SevenRowGroups.no_homing hn hc hK hR H hH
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
    obtain ⟨o₁, h₁, β, b0, b1, hA, k1, k2, k3⟩ := rule_break hn hl hb0 hT hH hW hS ⟨g₀, (fol_iff hn hc).1 hf₀, rfl⟩
      fun f hf => hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, (fol_iff hn hc).2 hf⟩)
    -- a way out has a positive share, so it ends outside
    have out : ∀ {c : ℝ}, o₁ = c → 0 < c → h₁ = (x i).2 → 0 ≤ offs b (x i).1 → False := fun {c} h4 h5 h6 h7 => by
      have h0 : offs b (x i).1 = 0 := le_antisymm o1 h7
      rw [h6, sub_self, mul_zero, add_zero] at k2
      rw [k2, sub_self] at k3
      rw [h0, h4] at k1
      rw [h0] at k3
      have k1 : offs b z.1 = β * c := by linarith
      rcases k3 with rfl | k3
      · linarith
      · have : 0 ≤ β * c := mul_nonneg b0 h5.le
        have h8 : offs b z.1 = 0 := le_antisymm hz (k1 ▸ this)
        rw [h8] at k3
        nlinarith
    by_cases ho : offs b (x i).1 < 0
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
      have hoff : offs b (x i).1 + ρ ≤ offs b z.1 := by
        rw [flat, sub_self] at k3
        rw [flat] at k2
        have grow : ∀ c, o₁ = c → 0 < c → offs b (x i).1 + ρ ≤ offs b z.1 := fun c h4 h5 => by
          rw [h4] at k1
          rcases k3 with rfl | k3
          · linarith
          · have h6 : 0 ≤ β * (c - offs b (x i).1) := mul_nonneg b0 (by linarith)
            have h7 : offs b z.1 - offs b (x i).1 = β * (c - offs b (x i).1) := by linarith
            have h8 : ρ ^ 2 ≤ (offs b z.1 - offs b (x i).1) ^ 2 := by linarith
            have := abs_le_of_sq_le_sq' h8 (by rw [h7]; exact h6)
            linarith [this.2]
        rcases hA with ⟨h4, -⟩ | ⟨-, -, h4, -⟩ | ⟨-, h4, -⟩ | ⟨-, h4, h5, h6⟩
        · linarith
        · exact grow _ h4 (by norm_num)
        · exact grow _ h4 (by norm_num)
        · exfalso
          have h7 : β * (h₁ - (x i).2) = 0 := by linarith
          have h8 : β = 0 := (mul_eq_zero.1 h7).resolve_right (by rw [h6]; linarith)
          rw [k1, h8] at k3
          rcases k3 with k3 | k3
          · linarith
          · nlinarith
      refine ⟨⟨hz, by rw [flat]; exact y1, fun _ => by rw [flat]; exact y2⟩, ?_⟩
      have key : pot b Ξ (x i) + ρ ≤ pot b Ξ z := by
        unfold pot
        rw [ite_eq_left ho]
        split_ifs
        · exact hoff
        · rw [flat]; linarith
      exact ⟨by linarith, fun _ => .inl key⟩
    · have h0 : offs b (x i).1 = 0 := le_antisymm o1 (not_lt.1 ho)
      rcases hA with ⟨h4, -⟩ | ⟨-, -, h4, h5⟩ | ⟨-, h4, h5⟩ | ⟨-, h4, h5, h6⟩
      · linarith
      · exact (out h4 (by norm_num) h5 (not_lt.1 ho)).elim
      · exact (out h4 (by norm_num) h5 (not_lt.1 ho)).elim
      · have hz0 : offs b z.1 = 0 := by rw [k1, h5, h0]; ring
        rw [hz0, h0] at k3
        have h7 : z.2 ≤ (x i).2 := by rw [k2]; nlinarith
        have e1 : pot b Ξ (x i) = Ξ - (x i).2 := by unfold pot; rw [ite_eq_right ho]
        have e2 : pot b Ξ z = Ξ - z.2 := by unfold pot; rw [hz0, ite_eq_right (lt_irrefl _)]
        refine ⟨⟨hz, h7.trans y1, fun h => by rw [hz0] at h; exact absurd h (lt_irrefl _)⟩, by rw [e1, e2]; linarith, fun _ => ?_⟩
        rw [e1, e2]
        rcases k3 with rfl | k3
        · right; rw [k2, h6]; linarith
        · left
          have h8 : ρ ^ 2 ≤ ((x i).2 - z.2) ^ 2 := by linarith
          have := abs_le_of_sq_le_sq' h8 (by linarith)
          linarith [this.2]

end looks

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {Ξ H b b' : ℝ}
  {l l' : Fin w.1.n} {s t u T N : ℕ}

/-- **An open stretch in `Rests`** from `s` to `T`: what is used of the run, with the two leaders named. -/
structure Still (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (Ξ b b' : ℝ) (l l' : Fin w.1.n)
    (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  rich : Varied e w.1.col
  shown : Shown e w.1.col
  close : ∀ t, s ≤ t → t ≤ T → Close e w.1.col Ξ (plc r α c t)
  noWait : ∀ t ≤ T, ¬ ∃ H, WaitX (plc r α c t) H

namespace Still

variable (O : Still r α c e Ξ b b' l l' s T)

include O

theorem symm : Still r α c e Ξ b' b l' l s T := ⟨O.duo.symm, O.rich, O.shown, O.close, O.noWait⟩

theorem mono {s' T' : ℕ} (h1 : s ≤ s') (h2 : T' ≤ T) : Still r α c e Ξ b b' l l' s' T' :=
  ⟨O.duo, O.rich, O.shown, fun t a1 a2 => O.close t (h1.trans a1) (a2.trans h2), fun t a => O.noWait t (a.trans h2)⟩

theorem noHome (h1 : s ≤ t) (h2 : t ≤ T) : ¬ ∃ H, HomeX (plc r α c t) H := fun ⟨H, hH⟩ =>
  SevenRowGroups.no_homing O.duo.n5 (O.duo.cells t) (O.close t h1 h2) O.rich H hH

theorem good (h1 : s ≤ t) (h2 : t ≤ T) (hk : r.Looks t l) (hS : Snd w.1.col (plc r α c t) l) :
    Good w.1.col (plc r α c t) b Ξ l (tgt r α c (t + 1) l) :=
  good_look O.duo.n5 O.duo.even (O.duo.cells t) O.duo.two w.2.2.2 (O.close t h1 h2) O.rich O.shown (O.duo.lead t) (O.noWait t h2)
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
    by_cases hk : r.Looks u l
    · obtain ⟨e1, -, hT⟩ := D.look hk
      rw [e1] at p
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
    · have e1 : tgt r α c (u + 1) l = tgt r α c u l := by
        rcases D.one u l with ⟨-, -, -, -, e2⟩ | ⟨h, -⟩
        · exact e2
        · exact absurd h hk
      rw [e1]; exact p

/-- **Between two good views** the targets are ready, their potential does not fall, and it is at most the number of colours plus `1/2`. -/
theorem between {t₀ : ℕ} (h0 : s ≤ t₀) (g0 : SevenGoodViews.GoodLook r α c t₀ l) (hu : u ≤ T) (gu : SevenGoodViews.GoodLook r α c u l) :
    (∀ t, t₀ ≤ t → t ≤ u → Ready b Ξ (tgt r α c t l)) ∧
      (∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ u → pot b Ξ (tgt r α c t l) ≤ pot b Ξ (tgt r α c t' l)) ∧
      ∀ t, t₀ ≤ t → t < u → SevenGoodViews.BadLook r α c t l → pot b Ξ (tgt r α c t l) + δ / α ≤ pot b Ξ (tgt r α c (t + 1) l) := by
  have D := O.duo
  have inn : ∀ t, t₀ ≤ t → t ≤ u → offs b (tgt r α c t l).1 ≤ 0 := fun t a1 a2 => not_lt.1 fun ho => by
    have h1 := O.out_stays (h0.trans a1) ho u a2 hu
    rw [(D.look gu.1).1] at h1
    exact out_not_snd (D.lead u) h1 D.b0 l gu.2
  have one : ∀ t, t₀ ≤ t → t < u → Ready b Ξ (tgt r α c t l) → Ready b Ξ (tgt r α c (t + 1) l) ∧
      pot b Ξ (tgt r α c t l) ≤ pot b Ξ (tgt r α c (t + 1) l) ∧ (SevenGoodViews.BadLook r α c t l →
        pot b Ξ (tgt r α c t l) + δ / α ≤ pot b Ξ (tgt r α c (t + 1) l) ∨
          (palette w.1.col).card + 1 / 2 < pot b Ξ (tgt r α c (t + 1) l)) := fun t a1 a2 hP => by
    by_cases hk : r.Looks t l
    · obtain ⟨e1, -, hT⟩ := D.look hk
      rw [e1] at hP ⊢
      obtain ⟨p1, p2, p3⟩ := lead_pot D.n5 D.even (D.cells t) D.two w.2.2.2 (O.close t (h0.trans a1) (by omega)) O.rich O.shown (D.lead t)
        (O.noWait t (by omega)) D.step_pos hT hP (inn (t + 1) (by omega) a2)
      exact ⟨p1, p2, fun h => p3 h.2⟩
    · have e1 : tgt r α c (t + 1) l = tgt r α c t l := by
        rcases D.one t l with ⟨-, -, -, -, e2⟩ | ⟨h, -⟩
        · exact e2
        · exact absurd h hk
      rw [e1]
      exact ⟨hP, le_rfl, fun h => absurd h.1 hk⟩
  have hready : ∀ t, t₀ ≤ t → t ≤ u → Ready b Ξ (tgt r α c t l) := fun t a1 => by
    induction t, a1 using Nat.le_induction with
    | base =>
      intro a2
      rw [(D.look g0.1).1]
      exact (O.good h0 (a2.trans hu) g0.1 g0.2).ready
    | succ t a1 ih => exact fun a2 => (one t a1 a2 (ih (by omega))).1
  have hmono : ∀ t t', t₀ ≤ t → t ≤ t' → t' ≤ u → pot b Ξ (tgt r α c t l) ≤ pot b Ξ (tgt r α c t' l) := fun t t' a1 a2 => by
    induction t', a2 using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t' a2 ih => exact fun a3 => (ih (by omega)).trans (one t' (a1.trans a2) a3 (hready t' (a1.trans a2) (by omega))).2.1
  refine ⟨hready, hmono, fun t a1 a2 hB => ((one t a1 a2 (hready t a1 a2.le)).2.2 hB).resolve_right fun h4 => ?_⟩
  have h5 := hmono (t + 1) u (by omega) a2 le_rfl
  rw [(D.look gu.1).1] at h5
  by_cases hsu : t₀ ≤ u
  · have := (O.good (h0.trans hsu) hu gu.1 gu.2).low
    linarith
  · omega

/-- **Item (1), the count.**  Cut the time between two good views of a leader into blocks: at most `N` of them have a bad view of
this leader. -/
theorem bad_blocks {t₀ M : ℕ} {τ : ℕ → ℕ} (h0 : s ≤ t₀) (g0 : SevenGoodViews.GoodLook r α c t₀ l) (hu : u ≤ T)
    (gu : SevenGoodViews.GoodLook r α c u l) (hτ : t₀ ≤ τ 0) (step : ∀ j < M, τ j ≤ τ (j + 1)) (hM : τ M ≤ u)
    (hN : (palette w.1.col).card + 1 ≤ N * (δ / α)) :
    ((Finset.range M).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l).card ≤ N := by
  have D := O.duo
  obtain ⟨p1, p2, p3⟩ := O.between h0 g0 hu gu
  have up : ∀ i j, i ≤ j → j ≤ M → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  have key : ∀ j ≤ M, pot b Ξ (tgt r α c (τ 0) l) +
      ((Finset.range j).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l).card * (δ / α) ≤
        pot b Ξ (tgt r α c (τ j) l) := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : t₀ ≤ τ j := hτ.trans (up 0 j (Nat.zero_le _) (by omega))
      have h3 : τ (j + 1) ≤ u := (up (j + 1) M hj le_rfl).trans hM
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hB
      · obtain ⟨t, a1, a2, a3⟩ := hB
        rw [Finset.card_insert_of_notMem (by simp)]
        have h4 := p2 (τ j) t h2 a1 (by omega)
        have h5 := p3 t (h2.trans a1) (by omega) a3
        have h6 := p2 (t + 1) (τ (j + 1)) (by omega) a2 h3
        push_cast
        linarith
      · exact h1.trans (p2 _ _ h2 (step j (by omega)) h3)
  have h1 := key M le_rfl
  have h0M := up 0 M (Nat.zero_le _) le_rfl
  have h2 := p2 (τ M) u (hτ.trans h0M) hM le_rfl
  have h3 : pot b Ξ (tgt r α c u l) ≤ (palette w.1.col).card + 1 / 2 := by
    rw [(D.look gu.1).1]
    exact (O.good (h0.trans (hτ.trans (h0M.trans hM))) hu gu.1 gu.2).low
  have h4 := (p1 (τ 0) hτ (h0M.trans hM)).pot_ge
    (lead_offs (Settle.same_lead D.n5 (D.cells (τ 0)) (fun j => ((D.stay (τ 0)).2 j).2) (D.lead (τ 0))) D.b0).1
  have h5 := D.step_pos
  by_contra hcon
  have h6 : (N : ℝ) + 1 ≤ ((Finset.range M).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l).card := by
    exact_mod_cast not_le.1 hcon
  nlinarith

/-- One *Look* with a good view does not send a leader outwards. -/
theorem inwards (h1 : s ≤ t) (h2 : t ≤ T) (hk : r.Looks t l) (hS : Snd w.1.col (plc r α c t) l) :
    offs b (plc r α c t l).1 ≤ offs b (tgt r α c (t + 1) l).1 := by
  have hb := O.duo.b0
  obtain ⟨⟨o1, -, -⟩, -, g1, g2⟩ := O.good h1 h2 hk hS
  rcases lt_or_eq_of_le o1 with ho | ho
  · obtain ⟨β, b0, b1, ez⟩ := g1 ho
    rw [ez, part_fst, offs_mix hb, offs_base hb]
    nlinarith
  · have hx : (plc r α c t l).1 = b := by
      rw [offs_end hb] at ho
      have := (mul_eq_zero.1 ho).resolve_left (fun h => hb (Real.sign_eq_zero_iff.1 h))
      linarith
    rw [ho, (g2 hx).1, offs_base hb]

/-- **Without a bad view the leaders only go inwards**: after one epoch the place of a leader never gets farther from its base column. -/
theorem inward_run {m : ℕ} (hG : ∀ t, s ≤ t → t < T → r.Looks t l → Snd w.1.col (plc r α c t) l) (hE : r.Epoch s m) :
    ∀ t t', m ≤ t → t ≤ t' → t' ≤ T → offs b (plc r α c t l).1 ≤ offs b (plc r α c t' l).1 := by
  have D := O.duo
  intro t t' h1 h2
  have hb := D.b0
  have sm := hE.1
  induction t', h2 using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ t' h2 ih =>
    intro h3
    have P := SevenSeenOver.settle (P := fun t => offs b (plc r α c t l).1 ≤ offs b (tgt r α c t l).1) hE l (by omega : m ≤ T)
      (fun u a1 a2 hP => by
        by_cases hk : r.Looks u l
        · rw [(D.look hk).2.1]
          exact O.inwards a1 a2.le hk (hG u a1 a2 hk)
        · have hP := hP.resolve_right hk
          rcases D.one u l with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
          · rw [e1, e2, part_fst, offs_mix hb]
            nlinarith
          · exact absurd h hk) t' (h1.trans h2) (by omega)
    refine (ih (by omega)).trans ?_
    rcases D.one t' l with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
    · rw [e1, part_fst, offs_mix hb]
      nlinarith
    · rw [e1]

end Still

/-- A `Team` at a time at which no leader is outside. -/
theorem team_at (D : Duo r α c e b b' l l') (hI : ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) :
    Team (plc r α c t) w.1.col e := by
  refine ⟨D.n5, fun j => ?_, D.two, w.2.2.2⟩
  rcases D.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, SevenSeenOver.inside_abs (SevenSeen.base_ne D.n5 D.even hb) hw (hI _ j ⟨hb, hw⟩).1⟩
  · exact .inr h

/-- **A stretch in `Rests` without a bad view ends**: `5 + 68 · size` epochs, even `n ≥ 8`. -/
theorem over_of_clean (O : Still r α c e Ξ b b' l l' s T) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h8 : 8 ≤ w.1.n)
    (hE : r.EpochsBetween (3 + (2 + (25 + 43 * SevenStartEnds.size δ w.1))) s T)
    (hG : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → Snd w.1.col (plc r α c t) p) :
    ∃ t ≤ T, Over r α c t := by
  have D := O.duo
  have hSeen : ∀ p, SevenStartEnds.Seen r α c s T p := fun p t h1 h2 ⟨hk, ⟨β, hp⟩, _⟩ => SevenMixed.Duo.sees_iff.2 (.inr (hG t h1 h2 β p hp hk))
  obtain ⟨m₃, E₁, E₂⟩ := epochs_add 3 hE
  obtain ⟨m₅, E₂, E₃⟩ := epochs_add 2 E₂
  obtain ⟨a₁, F₁, F⟩ := E₁
  obtain ⟨a₂, F₂, F⟩ := F
  obtain ⟨a₃, F₃, F⟩ := F
  have F : a₃ ≤ m₃ := F
  obtain ⟨v₁, G₁, G⟩ := E₂
  obtain ⟨v₂, G₂, G⟩ := G
  have G : v₂ ≤ m₅ := G
  have k1 := F₁.1
  have k2 := F₂.1
  have k3 := F₃.1
  have k4 := G₁.1
  have k5 := G₂.1
  have k6 := epochs_le E₃
  have TT : SevenSeen.Team r α c e := ⟨D.adm, D.n5, D.two, D.stay⟩
  rcases TT.over_or_inside hSeen F₁ F₂ F₃ (by omega) with ⟨u, h1, h2⟩ | hI₀
  · exact ⟨u, by omega, h2⟩
  have hI : ∀ t, a₃ ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p → SevenSeen.Inside r α c β p t := fun t h1 => by
    induction t, h1 using Nat.le_induction with
    | base => exact fun _ => hI₀
    | succ t h1 ih =>
      intro h2 β p hp
      have hp' : Leads (plc r α c t) β p := Settle.same_lead D.n5 (D.cells (t + 1)) (D.cells t) hp
      exact TT.inside_next hSeen (by omega) h2 hp' (ih (by omega) β p hp')
  -- the leaders go inwards
  have ways : ∀ β p, Leads (plc r α c 0) β p → ∀ t t', v₁ ≤ t → t ≤ t' → t' ≤ T → offs β (plc r α c t p).1 ≤ offs β (plc r α c t' p).1 := by
    intro β p hp
    have O' := O.mono (by omega : s ≤ m₃) le_rfl
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact O'.inward_run (fun t h1 h2 hk => hG t (by omega) h2 _ _ (D.lead t) hk) G₁
    · exact O'.symm.inward_run (fun t h1 h2 hk => hG t (by omega) h2 _ _ (D.lead' t) hk) G₁
  have first : ServiceFirst r α c m₅ T := by
    intro t t' h1 h2 h3 hev β p hp hk
    by_contra hno
    have ht' : s ≤ t' := by omega
    have hTm := team_at D (hI t' (by omega) h3.le)
    obtain ⟨a, ha, -, X, hX⟩ := hG t' ht' h3 β p hp hk
    have hX : InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t') p a) X :=
      hX.resolve_right fun h => hno ⟨a, ha, X, h⟩
    have eX : X = Ξ := by
      rw [SevenRowGroups.varied_xi D.n5 D.even (D.cells t') (O.close t' ht' h3.le) O.rich SevenGoodForever.shows_seen (.inl hX), sub_zero]
    rw [eX] at hX
    obtain ⟨S, -⟩ := SevenSeenService.serve_of hTm hp hX
    -- some follower is off its row, so its leader calls it
    have : ∃ f, Foll w.1.n (plc r α c t' f).1 ∧ (plc r α c t' f).2 ≠ rowOf w.1.col Ξ f := by
      by_contra hall
      push Not at hall
      exact hno ⟨a, ha, Ξ, SevenServiceFirst.final_of_rows hTm hp hX hall⟩
    obtain ⟨f, hf, hr⟩ := this
    have inn : ∀ {t}, a₃ ≤ t → t ≤ T → ∀ {g}, Foll w.1.n (plc r α c t g).1 → Inner w.1.n (plc r α c t g).1 := fun a1 a2 g hg β hβ hw =>
      (team_at D (hI _ a1 a2)).not_foll ⟨hβ, hw⟩ hg
    have hfin := inn (by omega) h3.le hf
    have hlow : (plc r α c t' f).2 ≠ Ξ := fun h => by
      have h4 := (abs_le.1 ((O.close t' ht' h3.le).near f ((fol_iff D.n5 (D.cells t')).2 hfin))).2
      have := row_low (col := w.1.col) (Ξ := Ξ) f
      linarith
    obtain ⟨hge, b₁, l₁, hl₁, ho₁, hsig⟩ : rowOf w.1.col Ξ f ≤ (plc r α c t' f).2 ∧ ∃ b l, Leads (plc r α c t') b l ∧
        Own b (plc r α c t' f).1 ∧ plc r α c t' l = signalFor w.1.col (plc r α c t') b Ξ f := by
      rcases (S.foll f hf).2 with ⟨-, h | h⟩ | ⟨h, -, -, b, l, h4, h5, h6, -⟩
      · exact absurd h hlow
      · exact absurd h hr
      · exact ⟨h, b, l, h4, h5, h6⟩
    have hb₁ := SevenSeen.base_ne D.n5 D.even hl₁.1
    have hoff : offs b₁ (plc r α c t' l₁).1 < 0 := by
      refine lt_of_le_of_ne ?_ fun h => ?_
      · have h4 := (hI t' (by omega) h3.le b₁ l₁ hl₁).1
        unfold Outside at h4
        rw [ite_eq_right hb₁] at h4
        rw [offs_end hb₁]
        exact not_lt.1 h4
      · rw [offs_end hb₁] at h
        have h4 := (mul_eq_zero.1 h).resolve_left (fun h => hb₁ (Real.sign_eq_zero_iff.1 h))
        have h5 : (signalFor w.1.col (plc r α c t') b₁ Ξ f).1 ≠ b₁ :=
          SevenMixed.sig_off hl₁.1 (hTm.onCol hf) ho₁ hf (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
        rw [← hsig] at h5
        exact h5 (by linarith)
    have hl₀ : Leads (plc r α c 0) b₁ l₁ := Settle.same_lead D.n5 (D.cells t') (D.cells 0) hl₁
    -- so this leader was off its base column all the time
    have away : ∀ t, v₁ ≤ t → t ≤ t' → (plc r α c t l₁).1 ≠ b₁ := fun t a1 a2 h => by
      have h4 := ways b₁ l₁ hl₀ t t' a1 a2 h3.le
      rw [h, offs_base hb₁] at h4
      linarith
    have hl_at : ∀ t, Leads (plc r α c t) b₁ l₁ := fun t => Settle.same_lead D.n5 (D.cells 0) (D.cells t) hl₀
    -- and the followers only went down
    have down := SevenSeenOver.settle (P := fun t => (tgt r α c t f).2 ≤ (plc r α c t f).2) G₂ f (by omega : v₂ ≤ t')
      fun u a1 a2 hP => by
        by_cases hk : r.Looks u f
        · obtain ⟨-, e1, hT⟩ := D.look hk
          rw [e1]
          have hfu : Foll w.1.n (plc r α c u f).1 := (D.inner u hfin).foll
          rcases SevenSeenService.foll_look (team_at D (hI u (by omega) (by omega))) (O.noWait u (by omega))
            (O.noHome (by omega) (by omega)) hfu hT with h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, h⟩
          · rw [h]
          · exact absurd (h b₁ l₁ (hl_at u)) (away u a1 a2.le)
          · exact h
        · have hP := hP.resolve_right hk
          rcases D.one u f with ⟨β, b0, b1, e1, e2⟩ | ⟨h, -⟩
          · rw [e1, e2, part_snd]
            nlinarith
          · exact absurd h hk
    have falls : ∀ u, t ≤ u → u ≤ t' → (plc r α c u f).2 ≤ (plc r α c t f).2 := fun u a1 => by
      induction u, a1 using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ u a1 ih =>
        intro a2
        refine le_trans ?_ (ih (by omega))
        rcases D.one u f with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e1, -⟩
        · have := down u (by omega) (by omega)
          rw [e1, part_snd]
          nlinarith
        · rw [e1]
    rcases hev with ⟨γ, q, hq, -, a', -, Y, hY⟩ | ⟨g, -, -, home⟩
    · have eY : Y = Ξ := by
        rw [SevenRowGroups.varied_xi D.n5 D.even (D.cells t) (O.close t (by omega) (by omega)) O.rich SevenGoodForever.shows_seen (.inr hY), sub_zero]
      rw [eY] at hY
      have hft : Foll w.1.n (plc r α c t f).1 := (D.inner t hfin).foll
      have hfm : (plc r α c t f, if f = q then a' else w.1.col f) ∈ seenBy w.1.col (plc r α c t) q a' :=
        Finset.mem_image_of_mem (fun j => (plc r α c t j, if j = q then a' else w.1.col j)) (Finset.mem_univ f)
      have hlm : (plc r α c t l₁, if l₁ = q then a' else w.1.col l₁) ∈ seenBy w.1.col (plc r α c t) q a' :=
        Finset.mem_image_of_mem (fun j => (plc r α c t j, if j = q then a' else w.1.col j)) (Finset.mem_univ l₁)
      have hne := away t (by omega) h2
      have hright : Right (palette w.1.col) Ξ (plc r α c t f, if f = q then a' else w.1.col f) := by
        rcases hY.2 b₁ hl₁.1 _ hlm (hl_at t).2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hne
        · exact absurd (congrArg Prod.fst h) hne
        · exact absurd h hne
        · exact h _ hfm hft
      have hfq : f ≠ q := fun h => (team_at D (hI t (by omega) (by omega))).not_foll hq (h ▸ hft)
      rw [ite_eq_right hfq] at hright
      have hright : (plc r α c t f).2 = rowOf w.1.col Ξ f := hright
      exact hr (le_antisymm ((falls t' h2 le_rfl).trans hright.le) hge)
    · exact away t (by omega) h2 (home b₁ l₁ (hl_at t))
  -- services come first, so the stretch ends
  have hS' : ∀ p, SevenStartEnds.Seen r α c m₅ T p := fun p t h1 h2 => hSeen p t (by omega) h2
  have hI' : ∀ t, m₅ ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t := fun t h1 h2 => hI t (by omega) h2
  obtain ⟨m, H₁, H₂⟩ := epochs_add 25 E₃
  have q1 := epochs_le H₁
  have q2 := epochs_le H₂
  rcases SevenSeenService.over_or_final D.pos D.adm (by omega) D.even D.two hFr hS' hI' first H₁ q2 with h | h
  · exact h
  · exact SevenSeenService.over_of_final D.pos h8 D.even D.two D.adm hFr H₂ (fun p t h1 h2 => hS' p t (by omega) h2)
      (fun t h1 h2 => hI' t (by omega) h2) h

/-- A `Full` team has at least `12` robots. -/
theorem full_size (hF : SevenRowCalm.Full e w.1.col) : 12 ≤ w.1.n := by
  obtain ⟨b, hb⟩ := exists_base w.1.n
  obtain ⟨a, a', hne, h1, h2⟩ := hF b hb
  have h3 : Disjoint (Finset.univ.filter fun f => Ex e w.1.col b f ∧ w.1.col f = a)
      (Finset.univ.filter fun f => Ex e w.1.col b f ∧ w.1.col f = a') := by
    rw [Finset.disjoint_left]
    intro f h4 h5
    exact hne ((Finset.mem_filter.1 h4).2.2.symm.trans (Finset.mem_filter.1 h5).2.2)
  have h4 := Finset.card_le_univ ((Finset.univ.filter fun f => Ex e w.1.col b f ∧ w.1.col f = a) ∪
    (Finset.univ.filter fun f => Ex e w.1.col b f ∧ w.1.col f = a'))
  rw [Finset.card_union_of_disjoint h3, Fintype.card_fin] at h4
  omega

/-- The epochs after which `Rests` is over: a good view of each leader, `2 N + 1` blocks, and a good view again. -/
def restEpochs (N S : ℕ) : ℕ := (N + (N + 2) + 1) + ((2 * N + 1) * (3 + (2 + (25 + 43 * S))) + (N + (N + 2) + 1))

/-- **Item (2): `Rests` ends.**  Even `n`, a `Full` team with every colour on a follower, an admitted run from a frame, an `OnRows`
start: at most `restEpochs N size` epochs after a time with `Rests` the start is over. -/
theorem over_of_rests (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hM : Shown e w.1.col) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hS : SevenRowGroups.Rests r α c e Ξ s) (hE : r.EpochsBetween (restEpochs N (SevenStartEnds.size δ w.1)) s T) : ∃ t ≤ T, Over r α c t := by
  by_contra hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno ⟨t, h, h'⟩
  have hR := hF.rich.varied
  have hrest := SevenRowGroups.rests_on D hFr hR hOv hS
  obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells s)
  obtain ⟨b', l', DD⟩ := duo_of D hl
  have O : Still r α c e Ξ b' b l' l s T := ⟨DD, hR, hM, fun t h1 h2 => (hrest t h1 h2).place,
    fun t h => SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv h⟩
  have view : ∀ {a d : ℕ} {β p}, s ≤ a → d ≤ T → r.EpochsBetween (N + (N + 2) + 1) a d → Leads (plc r α c a) β p →
      ∃ t, a ≤ t ∧ t < d ∧ SevenGoodViews.GoodLook r α c t p := fun {a d β p} h1 h2 h3 hp => by
    obtain ⟨g, -, -, -, hg, -⟩ := hR.two hl.1 l
    have hlow : ∃ f, Fol e f ∧ (placesAt r α c a f).2 ≤ Ξ - 5 / 4 := by
      refine ⟨g, hg.1.1, ?_⟩
      rw [(hrest a h1 ((epochs_le h3).trans h2)).place.far g hg.1]
      have := row_low (col := w.1.col) (Ξ := Ξ) g
      linarith
    rcases SevenRowsReach.view_or_over_low D hFr hF h0 hH hN hlow h3 hp with ⟨t, h4, h5⟩ | ⟨t, h4, h5, h6, h7, -⟩
    · exact absurd h5 (hOv t (h4.trans h2))
    · exact ⟨t, h4, h5, h6, h7⟩
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add _ hE
  obtain ⟨m₂, E₂, E₃⟩ := epochs_add _ E₂
  have s1 := epochs_le E₁
  have s2 := epochs_le E₂
  have s3 := epochs_le E₃
  obtain ⟨τ, t0, t1, t2⟩ := SevenGoodViews.blocks (2 * N + 1) E₂
  have step : ∀ j < 2 * N + 1, τ j ≤ τ (j + 1) := fun j hj => epochs_le (t1 j hj)
  have up : ∀ i j, i ≤ j → j ≤ 2 * N + 1 → τ i ≤ τ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j (by omega))
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH l l)
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hN' : ((palette w.1.col).card : ℝ) + 1 ≤ N * (δ / α) := by
    have := DD.step_pos
    linarith
  have count : ∀ {β β' p p'}, Still r α c e Ξ β β' p p' s T →
      ((Finset.range (2 * N + 1)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t p).card ≤ N := fun O' => by
    obtain ⟨t₀, a1, a2, a3⟩ := view le_rfl (by omega) E₁ (O'.duo.lead s)
    obtain ⟨u, a4, a5, a6⟩ := view (by omega) le_rfl E₃ (O'.duo.lead m₂)
    exact O'.bad_blocks a1 a3 a5.le a6 (by omega) step (t2.trans a4) hN'
  have c1 := count O
  have c2 := count O.symm
  have hsub : Finset.range (2 * N + 1) ⊆
      ((Finset.range (2 * N + 1)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l') ∪
      ((Finset.range (2 * N + 1)).filter fun j => ∃ t, τ j ≤ t ∧ t < τ (j + 1) ∧ SevenGoodViews.BadLook r α c t l) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    by_contra hcon
    rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hcon
    have b1 : s ≤ τ j := by have := up 0 j (Nat.zero_le _) hj'.le; omega
    have b2 : τ (j + 1) ≤ T := by have := up (j + 1) _ hj' le_rfl; omega
    obtain ⟨t, h1, h2⟩ := over_of_clean (O.mono b1 b2) hFr (by have := full_size hF; omega) (t1 j hj') fun t a1 a2 β p hp hk => by
      by_contra hB
      rcases DD.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hcon.1 ⟨hj, t, a1, a2, hk, hB⟩
      · exact hcon.2 ⟨hj, t, a1, a2, hk, hB⟩
    exact hOv t (h1.trans b2) h2
  have h4 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at h4
  omega

/-- The epochs from the frame: those of `SevenPendingClose.over_or_rests`, then those of `Rests`. -/
def startEpochs (n N S : ℕ) : ℕ :=
  ((((N + (N + 2) + 1) + 1) + (2 * n - 3) * (N + (N + 2) + 1)) + ((2 * N + 3) + ((2 * N + 3) + 1))) + restEpochs N S

/-- **Item (2), counted from the frame.**  For even `n`, a `Full` team with every colour on a follower, and an `OnRows` start, the start of
our revised program is over within `startEpochs n N size` epochs. -/
theorem over_from_frame (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    (hM : Shown e w.1.col) (h0 : OnRows e w.1.col Ξ (placesAt r α c 0))
    (hH : ∀ i j, |(placesAt r α c 0 i).2 - (placesAt r α c 0 j).2| ≤ H)
    (hN : 2 * (H + 4 * (palette w.1.col).card + 4) + 8 * (palette w.1.col).card + 10 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (startEpochs w.1.n N (SevenStartEnds.size δ w.1)) 0 T) : ∃ t ≤ T, Over r α c t := by
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨m, E₁, E₂⟩ := epochs_add _ hE
  have hm := epochs_le E₂
  rcases SevenPendingClose.over_or_rests D hFr hF h0 hH hN E₁ hm with h | h
  · exact h
  · exact over_of_rests D hFr hF hM h0 hH (by linarith) (h m le_rfl hm) E₂

end runs

end SevenRestsOver

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
