module

public import MobilityMatters.Survey.Separation.Async.SevenRowCalm

@[expose] public section

/-!
# Seventh revision for `separation/async`: every leader has a good view in time, or the start is over

Hub task 7268, item (1), after task 7238 (`Async/SevenRowCalm.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is the seventh
revision of OUR program** (`Async/RevisedSeven.lean`, task 7113), **never the printed one**; nothing here is a statement about
the printed algorithm.  No row of the survey is booked.

## Result

`good_or_over`: `n` even, the followers near the rows of one `Ξ` at time `s` (`Close` for places and targets), `Full` teams.
Let `ρ = δ / α` be the least move in units of the frame, `κ` the number of colours, `R` a bound for the distance of all robots
from the height `Ξ` from `s` to `T`, and `N ρ ≥ 2 R + 2 κ + 4 + 2 ρ`.  If `T` comes `2 N + 3` epochs after `s`, then every
leader has looked with a good view between `s` and `T`, or the start is over (`Over`) at a time up to `T`.

## Proof

Let the leader `l'` have only bad views, and the start stay open.
1. (`Duo.bad_out`) Its *Looks* send it out or down only.  After `N + 1` epochs it is outside its base or `κ + 1` below a
   follower that stands on its row (`old_calls`), and stays so.  Then no view of any robot is good.
2. (`Duo.foll_stop`) From then on no follower gets a new target: after one more epoch all followers rest.
3. (`Duo.leader_waits`) Both leaders now only break against a fixed lowest follower.  `rule_break` is the rule with all its
   conditions, `Pot` a potential that falls by `ρ` or to `0` at each *Look* (`aim_pot`).  After `N + 1` more epochs both
   leaders wait `2/5` outside, so the start is over.

## Status

| statement | hypotheses that are not proved here |
| --- | --- |
| `rule_break`, `aim_pot`, `pot_way` | none |
| `Duo.bad_out`, `Duo.foll_stop`, `Duo.leader_waits` | none beyond the run situation they state |
| `good_or_over` | `hR`: `R` bounds the heights in the stretch.  `Full`, `Close` (places and targets at `s`) as in `old_calls`; `IsFrame` for the start; `N` from `R` as above |

No open `Prop` of the family is used.  It is not shown that a run fulfils all hypotheses of `good_or_over` together, and since `T` depends
on `R` and `hR` reaches up to `T`, the number `2 N + 3` is not a bound from the state at `s` alone: item (1) is proved in part only.

## What is left of task 7268

* A bound `R` that serves the whole start (`Span` is false as stated), so that `2 N + 3` depends on the start only.
* Item (2): each called follower is back within `1/4` of its row after a stated number of epochs, or the start is over.
* Item (3): with (1), (2) and `rests_again`, `Rests` from a stated time on.

## Search, before the proof (posted on the hub)

Exact arithmetic, about 4 CPU-minutes, `(n, K) = (6,2), (6,3), (8,2), (8,3), (12,2)`, 40765 runs from PLANTED states (not
reached by a run from a frame, so no evidence about late times): no leader stayed without a good view for 40 epochs with the
start open; the longest decision took 10 epochs.  5925 runs were dropped for leaving the exact field.  Control: the transient
homecoming of task 7160 was met 98 times in 1991 control runs.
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

namespace SevenCalledBack

open Settle (Cells facts_of le_mix mix_le)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX Sinks Falls epochs_falls completes_aims)
open SevenReturns (Stay offs_mix offs_end sign_sq offs_half offs_out)
open SevenMixed (Turn Snd Duo rule_lead rule_foll goes_far goes_mono out_not_snd snd_low)
open SevenCalls (Even)
open SevenRowGroups (colOf Fol Far Ex Close fol_iff)
open SevenRowCalm (Full anchored anch_home old_calls)

/-! ## The two potentials, in numbers: `o` is the offset outside the base, `h` the height -/

section numbers

variable {ρ L W G o h o' h' o₁ h₁ β : ℝ}

/-- How far a leader is from the places where no view is good: outside, or not above `G`. -/
def Gap (G o h : ℝ) : ℝ := if 0 < o ∨ h ≤ G then 0 else h - G + -o

theorem gap_nonneg : 0 ≤ Gap G o h := by
  unfold Gap
  split_ifs with h1
  · exact le_rfl
  · have := not_or.1 h1
    linarith [not_lt.1 this.1, not_le.1 this.2]

theorem gap_zero (h1 : Gap G o h ≤ 0) : 0 < o ∨ h ≤ G := by
  by_contra h2
  have h3 := not_or.1 h2
  unfold Gap at h1
  rw [ite_eq_right h2] at h1
  linarith [not_lt.1 h3.1, not_le.1 h3.2]

theorem gap_of (h1 : 0 < o ∨ h ≤ G) : Gap G o h = 0 := by unfold Gap; exact ite_eq_left h1

theorem gap_mono (h1 : min (2 / 5) o ≤ o') (h2 : h' ≤ h) : Gap G o' h' ≤ Gap G o h := by
  by_cases h3 : 0 < o' ∨ h' ≤ G
  · rw [gap_of h3]; exact gap_nonneg
  · have h4 := not_or.1 h3
    have h5 := not_lt.1 h4.1
    have h6 := not_le.1 h4.2
    have h7 : o ≤ o' := by
      rcases min_le_iff.1 h1 with h | h
      · linarith
      · exact h
    have h8 : ¬ (0 < o ∨ h ≤ G) := not_or.2 ⟨not_lt.2 (h7.trans h5), not_le.2 (h6.trans_le h2)⟩
    unfold Gap
    rw [ite_eq_right h3, ite_eq_right h8]
    linarith

/-- The way still to go of a leader that breaks against followers of least height `W`; `L` is the height to go down to. -/
def Pot (ρ L W o h : ℝ) : ℝ :=
  if h ≤ L then |o - 2 / 5| else if o = 2 / 5 ∧ h ≤ W + 1 / 10 then 0
  else 1 + ρ + (h - L) + (1 / 2 - o) + if o ≤ 2 / 5 then ρ else 0

theorem pot_low (h1 : h ≤ L) : Pot ρ L W o h = |o - 2 / 5| := by unfold Pot; exact ite_eq_left h1

theorem pot_end (h1 : o = 2 / 5) (h2 : h ≤ W + 1 / 10) : Pot ρ L W o h = 0 := by
  unfold Pot
  by_cases h3 : h ≤ L
  · rw [ite_eq_left h3, h1, sub_self, abs_zero]
  · rw [ite_eq_right h3, ite_eq_left ⟨h1, h2⟩]

theorem pot_high (h1 : L < h) (h2 : ¬ (o = 2 / 5 ∧ h ≤ W + 1 / 10)) :
    Pot ρ L W o h = 1 + ρ + (h - L) + (1 / 2 - o) + if o ≤ 2 / 5 then ρ else 0 := by
  unfold Pot
  rw [ite_eq_right (not_le.2 h1), ite_eq_right h2]

theorem extra_nonneg (hρ : 0 < ρ) : 0 ≤ (if o ≤ 2 / 5 then ρ else 0) ∧ (if o ≤ 2 / 5 then ρ else 0) ≤ ρ := by
  split_ifs
  · exact ⟨hρ.le, le_rfl⟩
  · exact ⟨le_rfl, hρ.le⟩

theorem near_one (ho : -(1 / 3) < o ∧ o ≤ 1 / 2) : |o - 2 / 5| ≤ 1 := abs_le.2 ⟨by linarith [ho.1], by linarith [ho.2]⟩

theorem pot_nonneg (hρ : 0 < ρ) (ho : -(1 / 3) < o ∧ o ≤ 1 / 2) : 0 ≤ Pot ρ L W o h := by
  by_cases h1 : h ≤ L
  · rw [pot_low h1]; exact abs_nonneg _
  by_cases h2 : o = 2 / 5 ∧ h ≤ W + 1 / 10
  · rw [pot_end h2.1 h2.2]
  · rw [pot_high (not_le.1 h1) h2]
    linarith [(extra_nonneg (o := o) hρ).1, not_le.1 h1, ho.2]

theorem pot_zero (hρ : 0 < ρ) (hLW : L ≤ W) (ho : -(1 / 3) < o ∧ o ≤ 1 / 2) (h0 : Pot ρ L W o h ≤ 0) :
    o = 2 / 5 ∧ h ≤ W + 1 / 10 := by
  by_cases h1 : h ≤ L
  · rw [pot_low h1] at h0
    exact ⟨sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))), by linarith⟩
  by_contra h2
  rw [pot_high (not_le.1 h1) h2] at h0
  linarith [(extra_nonneg (o := o) hρ).1, not_le.1 h1, ho.2]

theorem pot_bound (hρ : 0 < ρ) (ho : -(1 / 3) < o ∧ o ≤ 1 / 2) {M : ℝ} (hM : 0 ≤ M) (h1 : h - L ≤ M) :
    Pot ρ L W o h ≤ M + 2 + 2 * ρ := by
  by_cases h2 : h ≤ L
  · rw [pot_low h2]; linarith [near_one ho]
  by_cases h3 : o = 2 / 5 ∧ h ≤ W + 1 / 10
  · rw [pot_end h3.1 h3.2]; linarith
  · rw [pot_high (not_le.1 h2) h3]
    linarith [(extra_nonneg (o := o) hρ).2, ho.1]

/-- **The ways of a breaking leader**: down; or level towards `2/5` when it is not above `L`; or level outwards when it is more
than `1/10` above the lowest follower. -/
def Way (L W o h o' h' : ℝ) : Prop :=
  (o' = o ∧ h' ≤ h) ∨ (h' = h ∧ h ≤ L ∧ ((o ≤ o' ∧ o' ≤ 2 / 5) ∨ (2 / 5 ≤ o' ∧ o' ≤ o))) ∨
    (h' = h ∧ W + 1 / 10 < h ∧ o ≤ o')

theorem Way.refl : Way L W o h o h := .inl ⟨rfl, le_rfl⟩

/-- A point of a way: the way to it, and the way from it. -/
theorem Way.mix (hw : Way L W o h o' h') (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Way L W o h (o + β * (o' - o)) (h + β * (h' - h)) ∧ Way L W (o + β * (o' - o)) (h + β * (h' - h)) o' h' := by
  rcases hw with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have e1 : o' + β * (o' - o') = o' := by ring
    rw [e1]
    exact ⟨.inl ⟨rfl, mix_le b0 b1 le_rfl h1⟩, .inl ⟨rfl, le_mix b0 b1 h1 le_rfl⟩⟩
  · have e1 : h' + β * (h' - h') = h' := by ring
    rw [e1]
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨.inr (.inl ⟨rfl, h1, .inl ⟨le_mix b0 b1 le_rfl h2, mix_le b0 b1 (h2.trans h3) h3⟩⟩),
        .inr (.inl ⟨rfl, h1, .inl ⟨mix_le b0 b1 h2 le_rfl, h3⟩⟩)⟩
    · exact ⟨.inr (.inl ⟨rfl, h1, .inr ⟨le_mix b0 b1 (h2.trans h3) h2, mix_le b0 b1 le_rfl h3⟩⟩),
        .inr (.inl ⟨rfl, h1, .inr ⟨h2, le_mix b0 b1 h3 le_rfl⟩⟩)⟩
  · have e1 : h' + β * (h' - h') = h' := by ring
    rw [e1]
    exact ⟨.inr (.inr ⟨rfl, h1, le_mix b0 b1 le_rfl h2⟩), .inr (.inr ⟨rfl, h1, mix_le b0 b1 h2 le_rfl⟩)⟩

/-- **The potential does not grow on a way.** -/
theorem pot_way (hρ : 0 < ρ) (hLW : L ≤ W) (ho : -(1 / 3) < o ∧ o ≤ 1 / 2) (hw : Way L W o h o' h') :
    Pot ρ L W o' h' ≤ Pot ρ L W o h := by
  rcases hw with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · by_cases k1 : h ≤ L
    · rw [pot_low k1, pot_low (h1.trans k1)]
    by_cases k2 : o' = 2 / 5 ∧ h ≤ W + 1 / 10
    · rw [pot_end k2.1 k2.2, pot_end k2.1 (h1.trans k2.2)]
    rw [pot_high (not_le.1 k1) k2]
    have k3 := (extra_nonneg (o := o') hρ).1
    have k4 := not_le.1 k1
    by_cases k5 : h' ≤ L
    · rw [pot_low k5]; linarith [near_one ho, ho.2]
    by_cases k6 : o' = 2 / 5 ∧ h' ≤ W + 1 / 10
    · rw [pot_end k6.1 k6.2]; linarith [ho.2]
    · rw [pot_high (not_le.1 k5) k6]; linarith
  · rw [pot_low h1, pot_low h1]
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have k1 : ∀ u : ℝ, ¬ (u = 2 / 5 ∧ h' ≤ W + 1 / 10) := fun u k => absurd k.2 (not_le.2 h1)
    rw [pot_high (by linarith) (k1 _), pot_high (by linarith) (k1 _)]
    split_ifs <;> linarith

/-- **The destinations of the break** with all their conditions. -/
def Aim (L W o h o₁ h₁ : ℝ) : Prop :=
  (o = 2 / 5 ∧ o₁ = o ∧ h₁ ≤ h ∧ h₁ ≤ W + 1 / 10) ∨ (o ≤ 2 / 5 ∧ W + 1 / 10 < h ∧ o₁ = 1 / 2 ∧ h₁ = h) ∨
    (h ≤ L ∧ o₁ = 2 / 5 ∧ h₁ = h) ∨ (o ≠ 2 / 5 ∧ L < h ∧ o₁ = o ∧ h₁ = L)

theorem Aim.way (ha : Aim L W o h o₁ h₁) : Way L W o h o₁ h₁ := by
  rcases ha with ⟨-, h1, h2, -⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr (.inr ⟨h4, h2, by linarith⟩)
  · refine .inr (.inl ⟨h3, h1, ?_⟩)
    rcases le_total o (2 / 5) with h | h
    · exact .inl ⟨by linarith, h2.le⟩
    · exact .inr ⟨h2.ge, by linarith⟩
  · exact .inl ⟨h2, by linarith⟩

theorem root {d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (h1 : ρ ^ 2 ≤ d ^ 2) : ρ ≤ d := by
  by_contra h2
  nlinarith [not_le.1 h2]

/-- **One *Look* of a breaking leader**: the potential of the target is `0`, or `ρ` less than that of the place. -/
theorem aim_pot (hρ : 0 < ρ) (hLW : L ≤ W) (ho : -(1 / 3) < o ∧ o ≤ 1 / 2) (ha : Aim L W o h o₁ h₁) (b0 : 0 ≤ β)
    (b1 : β ≤ 1) (e1 : o' = o + β * (o₁ - o)) (e2 : h' = h + β * (h₁ - h))
    (hd : β = 1 ∨ ρ ^ 2 ≤ (o' - o) ^ 2 + (h' - h) ^ 2) :
    Way L W o h o' h' ∧ Pot ρ L W o' h' ≤ max 0 (Pot ρ L W o h - ρ) := by
  have hw : Way L W o h o' h' := by rw [e1, e2]; exact (ha.way.mix b0 b1).1
  refine ⟨hw, ?_⟩
  rcases ha with ⟨h1, rfl, h2, h3⟩ | ⟨h1, h2, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ | ⟨h1, h2, rfl, rfl⟩
  · have e3 : o' = o₁ := by rw [e1]; ring
    subst e3
    by_cases k : h' ≤ W + 1 / 10
    · rw [pot_end h1 k]; exact le_max_left _ _
    · have k1 := not_le.1 k
      have k2 : h' ≤ h := by rw [e2]; exact mix_le b0 b1 le_rfl h2
      rcases hd with rfl | hd
      · exact absurd (by rw [e2]; linarith) k
      · have k3 := root (d := h - h') hρ (by linarith) (by nlinarith)
        refine le_max_of_le_right ?_
        rw [pot_high (by linarith) fun q => k q.2, pot_high (by linarith) fun q => by linarith [q.2]]
        linarith
  · have e3 : h' = h₁ := by rw [e2]; ring
    subst e3
    have k1 : ∀ u : ℝ, ¬ (u = 2 / 5 ∧ h' ≤ W + 1 / 10) := fun u k => absurd k.2 (not_le.2 h2)
    refine le_max_of_le_right ?_
    rw [pot_high (by linarith) (k1 _), pot_high (by linarith) (k1 _), ite_eq_left h1]
    rcases hd with rfl | hd
    · have e4 : o' = 1 / 2 := by rw [e1]; ring
      rw [e4, ite_eq_right (by norm_num)]
      linarith
    · have k2 : o ≤ o' := by rw [e1]; exact le_mix b0 b1 le_rfl (by linarith)
      have k3 := root (d := o' - o) hρ (by linarith) (by nlinarith)
      linarith [(extra_nonneg (o := o') hρ).2]
  · have e3 : h' = h₁ := by rw [e2]; ring
    subst e3
    rw [pot_low h1, pot_low h1]
    rcases hd with rfl | hd
    · have e4 : o' = 2 / 5 := by rw [e1]; ring
      rw [e4, sub_self, abs_zero]; exact le_max_left _ _
    · refine le_max_of_le_right ?_
      rcases le_total o (2 / 5) with h | h
      · have k1 : o ≤ o' := by rw [e1]; exact le_mix b0 b1 le_rfl h
        have k2 : o' ≤ 2 / 5 := by rw [e1]; exact mix_le b0 b1 h le_rfl
        have k3 := root (d := o' - o) hρ (by linarith) (by nlinarith)
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · have k1 : o' ≤ o := by rw [e1]; exact mix_le b0 b1 le_rfl h
        have k2 : 2 / 5 ≤ o' := by rw [e1]; exact le_mix b0 b1 h le_rfl
        have k3 := root (d := o - o') hρ (by linarith) (by nlinarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have e3 : o' = o₁ := by rw [e1]; ring
    subst e3
    refine le_max_of_le_right ?_
    rw [pot_high h2 fun q => h1 q.1]
    have k0 := (extra_nonneg (o := o') hρ).1
    by_cases k : h' ≤ h₁
    · rw [pot_low k]; linarith [near_one ho, ho.2]
    · rcases hd with rfl | hd
      · exact absurd (by rw [e2]; linarith) k
      · have k2 : h' ≤ h := by rw [e2]; exact mix_le b0 b1 le_rfl h2.le
        have k3 := root (d := h - h') hρ (by linarith) (by nlinarith)
        rw [pot_high (not_le.1 k) fun q => h1 q.1]
        linarith

end numbers

/-! ## The rule of the break with all its conditions -/

section units

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {b ρ W : ℝ} {i l : Fin n} {z : ℝ × ℝ}

theorem lead_offs (hl : Leads x b l) (hb : b ≠ 0) : -(1 / 3) < offs b (x l).1 ∧ offs b (x l).1 ≤ 1 / 2 := by
  have h := hl.2
  unfold Wide at h
  rw [ite_eq_right hb] at h
  rw [offs_end hb]; exact h

/-- **One *Look* of a leader in a view that is not good**, for followers of least height `W`. -/
theorem rule_break (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z)
    (hH : ¬ ∃ H, HomeX x H) (hWt : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) (hW : ∃ g, Inner n (x g).1 ∧ (x g).2 = W)
    (hlo : ∀ g, Inner n (x g).1 → W ≤ (x g).2) :
    ∃ o₁ h₁ β, 0 ≤ β ∧ β ≤ 1 ∧ Aim (W - 2 * (palette col).card - 2) W (offs b (x i).1) (x i).2 o₁ h₁ ∧
      offs b z.1 = offs b (x i).1 + β * (o₁ - offs b (x i).1) ∧ z.2 = (x i).2 + β * (h₁ - (x i).2) ∧
      (β = 1 ∨ ρ ^ 2 ≤ (offs b z.1 - offs b (x i).1) ^ 2 + (z.2 - (x i).2) ^ 2) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, h, hW', -⟩ | ⟨-, hs⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hWt
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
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
  have hwW : w + (x i).2 = W := by
    refine le_antisymm ?_ ?_
    · obtain ⟨g, hg, rfl⟩ := hW
      have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
      have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
      change w ≤ (x g).2 - (x i).2 at this
      linarith
    · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
      obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
      have h3 := hlo j h2
      have h4 : (x j).2 - (x i).2 = w := hqw
      linarith
  have e1 : offs b' z.1 = offs b' (x i).1 + β * (offs b' t.1 - offs b' (x i).1) := by
    rw [hz]; unfold partWay; simp only; exact offs_mix hb _ _ _
  refine ⟨offs b' t.1, t.2 + (x i).2, β, b0, b1, ?_, e1, by rw [hz]; rfl, hd.imp_right fun hd => ?_⟩
  · have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := offs_half hb
    rcases hB with ⟨h, ⟨-, l, hlQ, ⟨b'', hb'', hne, hw'', ho, h3, h4⟩, rfl⟩ | ⟨-, ⟨h5, rfl⟩ | ⟨h5, rfl⟩⟩⟩ |
      ⟨h, ⟨h5, rfl⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · refine .inl ⟨h, rfl, ?_, ?_⟩
      · show l.1.2 + _ ≤ _; linarith
      · show l.1.2 + _ ≤ _; linarith
    · refine .inl ⟨h, rfl, ?_, ?_⟩
      · show (0 : ℝ) + _ ≤ _; linarith
      · show (0 : ℝ) + _ ≤ _; linarith
    · exact .inr (.inl ⟨h.le, by linarith [not_le.1 h5], half, zero_add _⟩)
    · exact .inr (.inr (.inl ⟨by linarith, offs_out hb _, zero_add _⟩))
    · exact .inr (.inl ⟨h6.1.le, by linarith [h6.2], half, zero_add _⟩)
    · refine .inr (.inr (.inr ⟨h, by linarith [not_le.1 h5], rfl, ?_⟩))
      show w - 2 * _ - 2 + (x i).2 = _
      linarith
  · have e3 : Service.sqDist (x i) z = (offs b' z.1 - offs b' (x i).1) ^ 2 + (z.2 - (x i).2) ^ 2 := by
      unfold Service.sqDist
      rw [offs_end hb, offs_end hb]
      linear_combination (-(z.1 - (x i).1) ^ 2) * sign_sq hb
    rw [e3] at hd; exact hd

end units

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {b b' : ℝ}
  {l l' : Fin w.1.n}

/-- What holds after each *Look* of `i` and is kept holds at the end of an epoch (as `SevenSeen.Team.after`). -/
theorem after {P : ℕ → Prop} {s u : ℕ} (he : r.Epoch s u) (i : Fin w.1.n)
    (h : ∀ t, s ≤ t → t < u → P t ∨ r.Looks t i → P (t + 1)) : P u := by
  obtain ⟨a, d, sa, ad, du, hl, -⟩ := he.2 i
  have key : ∀ t, a + 1 ≤ t → t ≤ u → P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h a sa (by omega) (.inr hl)
    | succ t ht ih => exact fun hu => h t (by omega) (by omega) (.inl (ih (by omega)))
  exact key u (by omega) le_rfl

/-- The target of a leader is at its base too. -/
theorem Duo.lead_tgt (D : Duo r α c e b b' l l') (t : ℕ) : Leads (tgt r α c t) b' l' :=
  Settle.same_lead D.n5 (D.cells t) (fun j => ((D.stay t).2 j).2) (D.lead' t)

/-- **Step 1.**  A leader without good views is outside, or `κ + 1` below the standing follower `g`, after `N` epochs that
begin after one of its *Looks*, and stays so. -/
theorem Duo.bad_out (D : Duo r α c e b b' l l') {s T a u v : ℕ} {N : ℕ} {V : ℝ} {g : Fin w.1.n}
    (hB : ∀ t, s ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l')
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h) (hg : Inner w.1.n (plc r α c s g).1)
    (hV : ∀ t, s ≤ t → t ≤ T → (plc r α c t g).2 = V) (hsa : s ≤ a) (ha : r.Looks a l') (hau : a < u)
    (hE : r.EpochsBetween N u v) (hv : v ≤ T)
    (hN : (plc r α c u l').2 - (V - (palette w.1.col).card - 1) + 1 / 3 ≤ N * (δ / α)) :
    ∀ t, v ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ V - (palette w.1.col).card - 1 := by
  have hρ := D.step_pos
  have huv := epochs_le hE
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = V - (palette w.1.col).card - 1 := ⟨_, rfl⟩
  rw [← hG] at hN ⊢
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hA := D.ahead_run hB hsa ha
  set X : ℕ → ℝ := fun t => Gap G (offs b' (plc r α c t l').1) (plc r α c t l').2 with hX
  set Y : ℕ → ℝ := fun t => Gap G (offs b' (tgt r α c t l').1) (tgt r α c t l').2 with hY
  have hYX : ∀ t, a < t → t ≤ T → Y t ≤ X t := fun t h1 h2 => gap_mono (hA t h1 h2).1 (hA t h1 h2).2
  have hS : Sinks X Y u T := fun t h1 h2 => by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2, -⟩
    · refine ⟨by simp only [hY, e2]; exact le_rfl, le_max_of_le_left ?_⟩
      have h3 := hA t (by omega) (by omega)
      simp only [hX, e1]
      refine gap_mono ?_ ?_
      · unfold partWay; simp only
        rw [offs_mix D.b0']; exact le_mix b0 b1 (min_le_right _ _) h3.1
      · unfold partWay; simp only
        exact mix_le b0 b1 le_rfl h3.2
    · have e3 : X (t + 1) = X t := by simp only [hX, e2]
      have e4 : Y t = X t := by simp only [hX, hY, e1]
      exact ⟨by rw [e4, ← e3]; exact hYX (t + 1) (by omega) (by omega), by rw [e3]; exact le_max_left _ _⟩
  have hF : Falls r l' (δ / α) X Y u T := fun t h1 h2 => by
    refine ⟨fun hl => ?_, fun hc => ?_⟩
    · obtain ⟨-, e2, hT⟩ := D.look hl
      by_cases hz : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ G
      · refine le_max_of_le_left ((hYX (t + 1) (by omega) (by omega)).trans ?_)
        simp only [hX, e2]
        exact (gap_of hz).le
      obtain ⟨z1, z2⟩ := not_or.1 hz
      obtain ⟨k1, k2⟩ := hB t (by omega) h2 hl
      rcases rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
        ⟨-, -, q, -, hq, p, β, b0, b1, hz1, hz2, hGo⟩
      · exact absurd ⟨H, h⟩ k1
      · exact absurd h (hW t h2.le)
      · exact absurd h k2
      have hqV : q ≤ V := by rw [← hV t (by omega) h2.le]; exact hq g (D.inner t hg)
      rcases goes_far D.b0' hρ hGo b0 b1 (not_lt.1 z1) hz1 hz2 with ⟨h, -⟩ | ⟨h3, h4, h5⟩ | ⟨-, h⟩
      · exact le_max_of_le_left (gap_of (.inl (by linarith))).le
      · by_cases h6 : 0 < offs b' (tgt r α c (t + 1) l').1 ∨ (tgt r α c (t + 1) l').2 ≤ G
        · exact le_max_of_le_left (gap_of h6).le
        · refine le_max_of_le_right ?_
          simp only [hX, hY]
          unfold Gap
          rw [ite_eq_right h6, ite_eq_right hz]
          linarith
      · exact le_max_of_le_left (gap_of (.inr (by rw [h, hG]; linarith))).le
    · have := completes_aims (α := α) (c := c) hc
      show Gap G (offs b' (placesAt r α c (t + 1) l').1) (placesAt r α c (t + 1) l').2 = _
      rw [this]
      rfl
  have h0 := epochs_falls hρ.le N hE (fun t h1 h2 => hS t h1 (by omega)) (fun t h1 h2 => hF t h1 (by omega))
  have h1 : X u - N * (δ / α) ≤ 0 := by
    simp only [hX]
    by_cases hz : 0 < offs b' (plc r α c u l').1 ∨ (plc r α c u l').2 ≤ G
    · rw [gap_of hz]
      have : 0 ≤ (N : ℝ) * (δ / α) := by positivity
      linarith
    · unfold Gap
      rw [ite_eq_right hz]
      linarith [(lead_offs (D.lead' u) D.b0').1]
  rw [max_eq_left (hYX u hau (by omega)), max_eq_left h1] at h0
  intro t h2 h3
  have h4 := (hS.mono huv h2 h3).2
  exact gap_zero ((le_max_left _ _).trans (h4.trans h0))

/-- Where step 1 ends no view of any robot is good. -/
theorem Duo.none_good (D : Duo r α c e b b' l l') {t : ℕ} {g : Fin w.1.n} (hg : Inner w.1.n (plc r α c t g).1)
    (h : 0 < offs b' (plc r α c t l').1 ∨ (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1)
    (i : Fin w.1.n) : ¬ Snd w.1.col (plc r α c t) i := by
  rcases h with h | h
  · exact out_not_snd (D.lead' t) h D.b0' i
  · intro hS
    linarith [snd_low hS (D.lead' t) hg]

/-- **Step 2.**  From then on a follower gets no new target, and after an epoch it rests for ever. -/
theorem Duo.foll_stop (D : Duo r α c e b b' l l') {T u v : ℕ} {g f : Fin w.1.n} (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h)
    (hq : ∀ t, u ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨
      (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1)
    (hg : Inner w.1.n (plc r α c u g).1) (hf : Inner w.1.n (plc r α c u f).1) (hE : r.Epoch u v) (hv : v ≤ T) :
    ∀ t, v ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c v f := by
  have hlook : ∀ t, u ≤ t → t < T → r.Looks t f → tgt r α c (t + 1) f = plc r α c (t + 1) f := fun t h1 h2 hl => by
    obtain ⟨-, e2, hT⟩ := D.look hl
    rw [e2]
    rcases rule_foll D.n5 (D.cells t) (D.inner t hf) hT with ⟨-, h⟩ | ⟨h, h', -⟩ | ⟨-, h | h⟩
    · exact h
    · exact absurd ⟨h, h'⟩ (hW t h2.le)
    · exact h
    · obtain ⟨k1, k2⟩ := h.1 b' l' (D.lead' t)
      rcases hq t h1 h2.le with h3 | h3
      · refine absurd ?_ k1
        unfold Outside
        rw [ite_eq_right D.b0', ← offs_end D.b0']; exact h3
      · linarith [k2 g (D.inner t hg)]
  have hstep : ∀ t, u ≤ t → t < T → tgt r α c t f = plc r α c t f →
      tgt r α c (t + 1) f = plc r α c (t + 1) f ∧ plc r α c (t + 1) f = plc r α c t f := fun t h1 h2 h => by
    rcases D.one t f with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : plc r α c (t + 1) f = plc r α c t f := by
        rw [e1, h]; unfold partWay
        refine Prod.ext ?_ ?_ <;> simp
      exact ⟨by rw [e2, h, e3], e3⟩
    · exact ⟨hlook t h1 h2 hl, by rw [e2]⟩
  have huv : u ≤ v := epochs_le (a := 1) ⟨v, hE, le_rfl⟩
  have h0 : tgt r α c v f = plc r α c v f := after (P := fun t => tgt r α c t f = plc r α c t f) hE f fun t h1 h2 h => by
    rcases h with h | h
    · exact (hstep t h1 (by omega) h).1
    · exact hlook t h1 (by omega) h
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨h0, rfl⟩
  | succ t ht ih =>
    intro h3
    obtain ⟨k1, k2⟩ := ih (by omega)
    obtain ⟨k3, k4⟩ := hstep t (by omega) (by omega) k1
    exact ⟨k3, k4.trans k2⟩

/-- **Step 3.**  All followers stay above `W`, one is at `W`, and the leader `l'` has no good view: after `N + 1` epochs it
waits. -/
theorem Duo.leader_waits (D : Duo r α c e b b' l l') {T u v : ℕ} {N : ℕ} {W M : ℝ}
    (hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h) (hH : ∀ t, u ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H)
    (hS : ∀ t, u ≤ t → t ≤ T → ¬ Snd w.1.col (plc r α c t) l')
    (hat : ∀ t, u ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = W)
    (hlo : ∀ t, u ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 → W ≤ (plc r α c t g).2)
    (hE : r.Epoch u v) (hE' : r.EpochsBetween N v T) (hM : 0 ≤ M)
    (hv : (plc r α c v l').2 - (W - 2 * (palette w.1.col).card - 2) ≤ M) (hN : M + 2 + 2 * (δ / α) ≤ N * (δ / α)) :
    (offs b' (plc r α c T l').1 = 2 / 5 ∧ (plc r α c T l').2 ≤ W + 1 / 10) ∧ offs b' (tgt r α c T l').1 = 2 / 5 := by
  have hρ := D.step_pos
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hvT := epochs_le hE'
  have huv : u ≤ v := epochs_le (a := 1) ⟨v, hE, le_rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = W - 2 * (palette w.1.col).card - 2 := ⟨_, rfl⟩
  have hLW : L ≤ W := by rw [hL]; linarith
  rw [← hL] at hv
  have hp : ∀ t, -(1 / 3) < offs b' (plc r α c t l').1 ∧ offs b' (plc r α c t l').1 ≤ 1 / 2 := fun t =>
    lead_offs (D.lead' t) D.b0'
  have hq : ∀ t, -(1 / 3) < offs b' (tgt r α c t l').1 ∧ offs b' (tgt r α c t l').1 ≤ 1 / 2 := fun t =>
    lead_offs (Duo.lead_tgt D t) D.b0'
  set P : ℕ → Prop := fun t =>
    Way L W (offs b' (plc r α c t l').1) (plc r α c t l').2 (offs b' (tgt r α c t l').1) (tgt r α c t l').2 with hP
  set X : ℕ → ℝ := fun t => Pot (δ / α) L W (offs b' (plc r α c t l').1) (plc r α c t l').2 with hX
  set Y : ℕ → ℝ := fun t => Pot (δ / α) L W (offs b' (tgt r α c t l').1) (tgt r α c t l').2 with hY
  have hlook : ∀ t, u ≤ t → t < T → r.Looks t l' → P (t + 1) ∧ Y (t + 1) ≤ max 0 (X t - δ / α) := fun t h1 h2 hl => by
    obtain ⟨-, e2, hT⟩ := D.look hl
    obtain ⟨o₁, h₁, β, b0, b1, ha, k1, k2, k3⟩ := rule_break D.n5 (D.lead' t) D.b0' hT (hH t h1 h2.le)
      (hW t h2.le) (hS t h1 h2.le) (hat t h1 h2.le) (hlo t h1 h2.le)
    rw [← hL] at ha
    have k4 := aim_pot hρ hLW (hp t) ha b0 b1 k1 k2 k3
    refine ⟨?_, k4.2⟩
    simp only [hP, e2]
    exact k4.1
  have hmove : ∀ t, u ≤ t → t < T → P t → P (t + 1) ∧ Y (t + 1) ≤ Y t ∧ X (t + 1) ≤ X t := fun t h1 h2 h => by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
    · have k := Way.mix h b0 b1
      have o1 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 +
          β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
        rw [e1]; unfold partWay; simp only; exact offs_mix D.b0' _ _ _
      have o2 : (plc r α c (t + 1) l').2 = (plc r α c t l').2 + β * ((tgt r α c t l').2 - (plc r α c t l').2) := by
        rw [e1]; rfl
      rw [← o1, ← o2] at k
      refine ⟨by simp only [hP, e2]; exact k.2, by simp only [hY, e2]; exact le_rfl, pot_way hρ hLW (hp t) k.1⟩
    · obtain ⟨k1, k2⟩ := hlook t h1 h2 hl
      have e3 : X (t + 1) = X t := by simp only [hX, e2]
      have e4 : Y t = X t := by simp only [hX, hY, e1]
      refine ⟨k1, ?_, e3.le⟩
      rw [e4]
      refine k2.trans (max_le (pot_nonneg hρ (hp t)) (by linarith))
  have hPv : P v := after hE l' fun t h1 h2 h => by
    rcases h with h | h
    · exact (hmove t h1 (by omega) h).1
    · exact (hlook t h1 (by omega) h).1
  have hPt : ∀ t, v ≤ t → t ≤ T → P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hPv
    | succ t ht ih => exact fun h => (hmove t (by omega) (by omega) (ih (by omega))).1
  have h0 := epochs_falls (r := r) (i := l') hρ.le N hE' (X := X) (Y := Y)
    (fun t h1 h2 => by
      obtain ⟨-, k1, k2⟩ := hmove t (by omega) h2 (hPt t h1 h2.le)
      exact ⟨k1, k2.trans (le_max_left _ _)⟩)
    (fun t h1 h2 => ⟨fun hl => (hlook t (by omega) h2 hl).2, fun hc => by
      have := completes_aims (α := α) (c := c) hc
      show Pot _ L W (offs b' (placesAt r α c (t + 1) l').1) (placesAt r α c (t + 1) l').2 = _
      rw [this]
      rfl⟩)
  have h1 : Y v ≤ X v := pot_way hρ hLW (hp v) hPv
  have h2 : X v ≤ M + 2 + 2 * (δ / α) := pot_bound hρ (hp v) hM hv
  have h3 : X v - N * (δ / α) ≤ 0 := by linarith
  rw [max_eq_left h1, max_eq_left h3] at h0
  exact ⟨pot_zero hρ hLW (hp T) ((le_max_left _ _).trans h0), (pot_zero hρ hLW (hq T) ((le_max_right _ _).trans h0)).1⟩

/-- For even `n` a leader has a partner on the other base. -/
theorem duo_of (D : Even r α c e) {s : ℕ} (hl : Leads (placesAt r α c s) b' l') : ∃ b l, Duo r α c e b b' l l' := by
  have hb0 : b' ≠ 0 := D.ne0 hl.1
  have hb : Base w.1.n (-b') := by
    rcases (base_even D.even).1 hl.1 with h | h
    · exact (base_even D.even).2 (.inr (by rw [h]))
    · exact (base_even D.even).2 (.inl (by rw [h, neg_neg]))
  obtain ⟨l, h⟩ := SevenColumnReturns.lead_at D.n5 (D.cells s) hb
  exact ⟨-b', l, D.pos, D.adm, D.n5, D.two, D.even, D.stay, fun t => D.lead t h, fun t => D.lead t hl,
    fun h => hb0 (by linarith), neg_ne_zero.2 hb0, hb0⟩

/-- **Item (1): every leader has a good view within `2 N + 3` epochs, or the start is over.**  `hR`: all heights are at most
`R` from `Ξ` in the stretch; `N` least moves are at least `2 R + 2 κ + 4` and two more. -/
theorem good_or_over (D : Even r α c e) (hFr : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hF : SevenRowCalm.Full e w.1.col)
    {s T N : ℕ} {Ξ R : ℝ} (h1 : Close e w.1.col Ξ (placesAt r α c s)) (h2 : Close e w.1.col Ξ (aimsAt r α c s))
    (hR : ∀ t, s ≤ t → t ≤ T → ∀ i, |(placesAt r α c t i).2 - Ξ| ≤ R)
    (hN : 2 * R + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (N + (N + 2) + 1) s T) (hl : Leads (placesAt r α c s) b' l') :
    (∃ t ≤ T, Over r α c t) ∨ ∃ t, s ≤ t ∧ t < T ∧ r.Looks t l' ∧ Sees r α c t l' := by
  by_contra hno
  obtain ⟨hno1, hno2⟩ := not_or.1 hno
  have hOv : ∀ t ≤ T, ¬ Over r α c t := fun t h h' => hno1 ⟨t, h, h'⟩
  obtain ⟨b, l, DD⟩ := duo_of D hl
  have hn := D.n5
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hW : ∀ t ≤ T, ¬ ∃ h, WaitX (plc r α c t) h := fun t ht =>
    SevenRowGroups.no_wait D.pos D.adm D.n5 D.two hFr hOv ht
  obtain ⟨C, hC, hrun⟩ := old_calls D hFr hF hOv h1 h2
  have hH : ∀ t, s ≤ t → t ≤ T → ¬ ∃ H, HomeX (plc r α c t) H := fun t t1 t2 ⟨H, hH⟩ => by
    refine anch_home hn (D.cells t) (anchored hF (C := fun f => f ∈ C) (Ξ := Ξ) (fun b hb => ?_) fun f hf hx =>
      ((hrun t t1 t2).1 f hf hx).1) H hH
    have k : (Finset.univ.filter fun f => Own b (colOf e f) ∧ f ∈ C).card ≤ 3 := by
      refine (Finset.card_le_card fun f hf => ?_).trans (hC b hb)
      have := (Finset.mem_filter.1 hf).2
      exact Finset.mem_filter.2 ⟨this.2, this.1⟩
    convert k
  have hB : ∀ t, s ≤ t → t < T → r.Looks t l' → (¬ ∃ H, HomeX (plc r α c t) H) ∧ ¬ Snd w.1.col (plc r α c t) l' :=
    fun t t1 t2 hlk => ⟨hH t t1 t2.le, fun h => hno2 ⟨t, t1, t2, hlk, SevenMixed.Duo.sees_iff.2 (.inr h)⟩⟩
  -- the standing follower
  obtain ⟨g, hgF, hgC⟩ : ∃ g, Far e w.1.col g ∧ g ∉ C := by
    obtain ⟨k, -, -, h6, -⟩ := hF b' hl.1
    by_contra hx
    have : (Finset.univ.filter fun f => Ex e w.1.col b' f ∧ w.1.col f = k).card ≤ 3 := by
      refine (Finset.card_le_card fun f hf => ?_).trans (hC b' hl.1)
      have h := (Finset.mem_filter.1 hf).2.1
      exact Finset.mem_filter.2 ⟨by_contra fun hfC => hx ⟨f, h.1, hfC⟩, h.2⟩
    omega
  have hgI : ∀ t, Inner w.1.n (plc r α c t g).1 := fun t => (fol_iff hn (D.cells t)).1 hgF.1
  have hgV : ∀ t, s ≤ t → t ≤ T → (plc r α c t g).2 = rowOf w.1.col Ξ g := fun t t1 t2 =>
    ((hrun t t1 t2).1 g hgF.1 hgC).1.2 hgF
  -- the epochs
  obtain ⟨u₀, E₀, hE⟩ := hE
  obtain ⟨u₁, H₁, u₂, E₂, u₃, E₃, H₃⟩ := epochs_add N hE
  obtain ⟨a, d, sa, ad, du, hla, -⟩ := E₀.2 l'
  have g1 := epochs_le H₁
  have g2 : u₁ ≤ u₂ := epochs_le (a := 1) ⟨u₂, E₂, le_rfl⟩
  have g3 : u₂ ≤ u₃ := epochs_le (a := 1) ⟨u₃, E₃, le_rfl⟩
  have g4 := epochs_le H₃
  have hR' : ∀ t, s ≤ t → t ≤ T → ∀ i, Ξ - R ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ Ξ + R := fun t t1 t2 i => by
    have : -R ≤ (plc r α c t i).2 - Ξ ∧ (plc r α c t i).2 - Ξ ≤ R := abs_le.1 (hR t t1 t2 i)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR s le_rfl (by omega) l')
  have hρ := DD.step_pos
  have low := Duo.bad_out DD hB hW (hgI s) hgV sa hla (by omega) H₁ (by omega) (by
    have k1 := (hR' u₀ (by omega) (by omega) l').2
    have k2 := (hR' s le_rfl (by omega) g).1
    rw [hgV s le_rfl (by omega)] at k2
    linarith)
  have low' : ∀ t, u₁ ≤ t → t ≤ T → 0 < offs b' (plc r α c t l').1 ∨
      (plc r α c t l').2 ≤ (plc r α c t g).2 - (palette w.1.col).card - 1 := fun t t1 t2 => by
    rw [hgV t (by omega) t2]; exact low t t1 t2
  have hS : ∀ t, u₁ ≤ t → t ≤ T → ∀ i, ¬ Snd w.1.col (plc r α c t) i := fun t t1 t2 i =>
    Duo.none_good DD (hgI t) (low' t t1 t2) i
  have stop : ∀ f, Fol e f → ∀ t, u₂ ≤ t → t ≤ T → tgt r α c t f = plc r α c t f ∧ plc r α c t f = plc r α c u₂ f :=
    fun f hf => Duo.foll_stop DD hW low' (hgI u₁) ((fol_iff hn (D.cells u₁)).1 hf) E₂ (by omega)
  -- the lowest follower
  obtain ⟨g₀, hg₀, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Fol e f) (fun f => (plc r α c u₂ f).2)
    ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgF.1⟩⟩
  have hg₀F := (Finset.mem_filter.1 hg₀).2
  have hat : ∀ t, u₂ ≤ t → t ≤ T → ∃ g, Inner w.1.n (plc r α c t g).1 ∧ (plc r α c t g).2 = (plc r α c u₂ g₀).2 :=
    fun t t1 t2 => ⟨g₀, (fol_iff hn (D.cells t)).1 hg₀F, by rw [(stop g₀ hg₀F t t1 t2).2]⟩
  have hlo : ∀ t, u₂ ≤ t → t ≤ T → ∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c u₂ g₀).2 ≤ (plc r α c t f).2 :=
    fun t t1 t2 f hf => by
      have hf' := (fol_iff hn (D.cells t)).2 hf
      rw [(stop f hf' t t1 t2).2]
      exact hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf'⟩)
  have hWl := (hR' u₂ (by omega) (by omega) g₀).1
  have hM : 0 ≤ 2 * R + 2 * ((palette w.1.col).card : ℝ) + 2 := by linarith
  have w1 := Duo.leader_waits DD hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l') hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l').2]) (by linarith)
  have w2 := Duo.leader_waits DD.symm hW (fun t t1 t2 => hH t (by omega) t2) (fun t t1 t2 => hS t (by omega) t2 l) hat hlo
    E₃ H₃ hM (by linarith [(hR' u₃ (by omega) g4 l).2]) (by linarith)
  have foll : ∀ f, Inner w.1.n (plc r α c T f).1 →
      (plc r α c u₂ g₀).2 ≤ (plc r α c T f).2 ∧ (plc r α c u₂ g₀).2 ≤ (tgt r α c T f).2 := fun f hf => by
    have k1 := hlo T (by omega) le_rfl f hf
    refine ⟨k1, ?_⟩
    rw [(stop f ((fol_iff hn (D.cells T)).2 hf) T (by omega) le_rfl).1]; exact k1
  refine hOv T le_rfl (.inr (.inl fun β j hj => ?_))
  rcases DD.third hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨⟨w2.1.1, w2.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w2.1.2], by linarith [(foll f hf).2, w2.1.2]⟩⟩
  · exact ⟨⟨w1.1.1, w1.2⟩, fun f hf => ⟨by linarith [(foll f hf).1, w1.1.2], by linarith [(foll f hf).2, w1.1.2]⟩⟩

end runs

end SevenCalledBack

end
