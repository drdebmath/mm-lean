module

public import MobilityMatters.Survey.Separation.Async.SevenLooseReturn
public import MobilityMatters.Survey.Separation.Async.SevenLowWide

@[expose] public section

/-!
# Loose even teams: a bound through all inner returns, up to the last phase

Hub task 7477, after 7471.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH).  Nothing here says that the paper is right or wrong, and no survey row is booked.  The bound is for **every even team of at least six robots with at least two
colours**; the counterexample is one run of six robots.

`SevenLooseReturn` ends at an **inner return** (a leader exactly on its base column looks with a good view, nothing is outside) or at a **last signal that lifts** a follower (`LastRise`).

## Results

1. **A `LastRise` does occur** in an open run from a frame with both leaders inside (`last_rise`, `not_noLastRise`): six robots, two colours, every least move `δ ≤ 1/10`.
2. **Inner returns do not break the order of the calls** (`kept_through`, `order_through`).  Up to a **last step** (`LastStep`) no leader goes outside, `Loose` and `HalfKept` hold, and the
   nearest follower of a half is not called after another one of this half.  A last step is one of two events: a follower gets a new target while all leaders are exactly on their base columns
   (every `LastRise` is one, `LastRise.last`); or a leader on its base column has a good view and gets a new target on this column.
3. **The bound through any number of inner returns** (`over_or_last`, `start_over_or_last`): within `boundLast` epochs the start is over, or there is a last step, or a **halt** (`Halt`): all
   robots rest, all leaders are exactly on their base columns, and one of them looks and sees a final phase.
4. The bound holds from every frame in which each leader is inside **or exactly on its base column** (`start_order`).

So inner returns alone do not keep a start open.  What is **not** proved is that the start ends after a last step or a halt.

## Why

* A leader on its base column with a good view that gets a target off this column goes out on the signal ray for the nearest follower that is not on its row (`out_of`).  This is the same ray as for a
  leader inside, so `Fit` and `Kept` of `SevenLooseHalves` last (`fit_out`, `kept_out`).
* While the followers rest there is at most one outward ray.  The rank of `SevenLooseCut.rank_exists`, doubled, plus `1` while the leader is off its base column, falls at each new target, also when
  the leader comes home and when it goes out again (`rank_home`, `rank_in`).  So resting followers do not keep the start open (`rest_end_in`), and some follower is called (`call_ex`).
* While one follower of each half waits the number of calls is bounded (`all_called`), so in each of three blocks of epochs one half is fully called.  One half is then fully called twice, against
  the order.

## The run of the counterexample

Colours `0, 1, 1, 0, 0, 1` from left to right.  The left leader is on a signal point of follower `1`; the right leader is on the signal point that sends follower `4` to the row of the other colour.
Follower `4` goes there.  The right leader begins a break and is stopped on the signal ray of follower `3`.  Now all followers are at `-3/2`, on their rows, and both leaders go
home.  With both leaders exactly on their base columns follower `3` looks, sees a leader of its colour and gives the last signal, `1/4` up.  Follower `4` has not looked again: its old target
is kept, and the start is open.

## The search

Programs outside the library (evidence, no proof): random walks for six robots with 2 and 3 colours, three runs of 55 seconds, started at 524 open inner returns and one open `LastRise`, and cut
at 600 events.  "Open" is a sampled test there.  Largest number of epochs after an inner return: 8; after the `LastRise`: 5.  Most inner returns in one run: 96 (each *Look* of a leader that rests at
home with a good view counts).  118 of the 3032 walks reached the cut, so they decide nothing.

## Status

`O : Opn` is an open run up to `T` from a frame.  `D : Duo` is an admitted run, even `n ≥ 5`, two colours, the two leaders.  *Sizes* are `hB0`, `hR` (the heights) and `hN` (the size of `N`; it exists
by `SevenLooseBreak.count_exists`).  *Late* is `hE`: that many epochs of the open run are left.  *Frame* is `hF : IsFrame`, `hH : Low` (the heights of the start) and `hN`.

| Statement (with its hypotheses) | Status |
|---|---|
| No `LastRise` from a frame with both leaders inside: `not_noLastRise : ¬ NoLastRise 6`, from `last_rise` (`0 < δ`, `δ ≤ 1/10`) | REFUTED here, `n = 6` |
| `kept_through`, `order_through` (`D`, `6 ≤ n`, frame, `K : LooseOrder` at `s`, `hO` open up to `T`, late, `hL` no `LastStep` before `T`; for the second `hs : s ≤ T₁`) | PROVED here |
| `rank_in`, `moves_in`, `rest_end_in` (`O`, `6 ≤ n`, sizes, late, `J : Serving`, `R : Rest` the followers rest) | PROVED here |
| `call_ex`, `all_called` (`O`, `6 ≤ n`, `hH`, `hN`, `J : Serving`, `hE` the epochs) | PROVED here |
| After an inner return, up to the last phase: `over_or_last` (`D`, `6 ≤ n`, frame, `K : LooseOrder`, `hE : boundLast`) | PROVED here |
| The same from the start: `start_over_or_last`; `start_order_through` (`hO`, late, `hL`) (both: `D`, `6 ≤ n`, frame, `W` each leader inside or on its base column) | PROVED here |
| Item 4, a leader exactly on its base column at the start: `start_order` (`D`, `6 ≤ n`, `hF`, `W`) | PROVED here, up to the last phase |
| A bound after a last step (so also after a `LastRise`) or after a halt | OPEN |
| Item 3, the start is over within a fixed number of epochs, without exception | OPEN |
| Item 4, a leader outside by at most `2/5` at the start | NOT TREATED |
| Odd teams | NOT TREATED here |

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

namespace SevenLooseInner

section order

open Settle (Cells mix_le)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (ne_zero Fol colOf fol_iff at_col on_col foll_far)
open SevenRowsNear (foll_of)
open SevenSeenService (On Seen1 halfOf sigA sigD below far mem_half same_half on_iff)
open SevenLooseBreak (Opn Low Rel)
open SevenLooseCut (Fan Ride Outs inA sig_num fan_of on_in)
open SevenLooseHalves (Lie Fit Kept Leg Under Nearest nearest_ex folls mem_folls FitAt KeptAt Beside offs_way)
open SevenLoosePending (AllSink HalfKept PendingOrder team_le sigNum_eq folls_eq kept_of_call)
open SevenLooseReturn (LastRise Loose loose_on loose_of_tracked over_of_target_out outEpochs)

/-! ## An inner return in a service keeps the order of the calls -/

section half

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ y : Fin N → ℝ} {ν q : Fin N} {τ a P v P' v' X z ε : ℝ}

/-- **The leader goes out from its base column** at the height `v`, in a good view: `v` is the reading, and it goes on the ray for the nearest follower that is not on its row, to its end or
at least `ε` far. -/
def GoOut (H : Finset (Fin N)) (A d ρ κ y : Fin N → ℝ) (ε v P' v' : ℝ) : Prop :=
  ∃ q ∈ H, ∃ s' : ℝ, 0 ≤ s' ∧ s' ≤ 1 ∧ On (A q) (d q) v s' P' v' ∧ Outs H ρ κ y v q ∧ (s' = 1 ∨ 3 * ε ≤ s')

/-- What the nearest follower `ν` has then: it is on its row, or the leader goes out for it. -/
theorem GoOut.cases (F : Fan H A d ρ κ) (hν : ν ∈ H) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (ha : ∀ g ∈ H, g ≠ ν → A g < a) (hd : ∀ g ∈ H, d g ≤ 1 / 3)
    (hG : GoOut H A d ρ κ y ε v P' v') : (∀ q ∈ H, y q + 3 / 4 < v → y q + 3 / 4 < v') ∧ v - 1 / 3 ≤ v' ∧ v' ≤ v ∧ 0 ≤ P' ∧
      ((y ν = v - ρ ν ∧ P' < a) ∨ (y ν = v ∧ v' + P' * (d ν / A ν) = v ∧ ∀ q ∈ H, y q = v ∨ y q = v - ρ q)) := by
  obtain ⟨q, hq, s, s0, s1, ⟨e1, e2⟩, ⟨o1, o2, o3⟩, -⟩ := hG
  obtain ⟨p1, p2⟩ := F.pos q hq
  have d3 := hd q hq
  have v1 : v - 1 / 3 ≤ v' := by rw [e2]; nlinarith
  refine ⟨fun g hg h => ?_, v1, by rw [e2]; nlinarith, by rw [e1]; positivity, ?_⟩
  · rcases o3 g hg with h' | h'
    · linarith
    · linarith [F.row g hg]
  by_cases e : q = ν
  · subst e
    exact .inr ⟨o1, by rw [e1, e2]; field_simp; ring, o3⟩
  · refine .inl ⟨o2 ν hν (hmin q hq e), ?_⟩
    have := ha q hq e
    rw [e1]; nlinarith

/-- **`Fit` lasts when the leader goes out from its base column.** -/
theorem fit_out (T : Fit H I ρ y ν τ a P v P v z) (hP : P = 0) (F : Fan H A d ρ κ) (hν : ν ∈ H) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (hq : q ∈ H ∧ q ≠ ν)
    (ha : ∀ g ∈ H, g ≠ ν → A g < a) (hd : ∀ g ∈ H, d g ≤ 1 / 3) (hτ : τ = d ν / A ν) (hG : GoOut H A d ρ κ y ε v P' v') : Fit H I ρ y ν τ a P v P' v' z := by
  subst hP
  have a0 : 0 < a := (F.pos q hq.1).1.trans (ha q hq.1 hq.2)
  have hr := F.row ν hν
  obtain ⟨ho, v1, v2, p0, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩⟩ := hG.cases F hν hmin ha hd
  · have hL : Lie (ρ ν) a 0 v P' v' (y ν) := ⟨by linarith, by linarith, fun _ => h2⟩
    exact ⟨.inl hL, fun _ _ => hL, fun q hq _ => ho q hq, fun _ => .inl hL⟩
  · rw [← hτ] at h2
    refine ⟨.inr ⟨v2, by linarith, fun h => absurd h (not_lt.2 p0)⟩, fun _ h => by linarith, fun q hq _ => ho q hq, fun hz => .inr ?_⟩
    rcases T.pend hz with h | ⟨X₁, k1, k2, k3, k4⟩
    · linarith [h.1]
    refine ⟨X₁, k1, k2, k3, k4.imp_right fun ⟨m1, m2⟩ => ⟨m1, fun hP => ?_⟩⟩
    have e : X₁ = v := by
      have r := F.row q hq.1
      rcases k1 q hq.1 hq.2 with h | ⟨h, h'⟩ <;> rcases h3 q hq.1 with h'' | h'' <;> linarith
    have := (m2 hP).2.1
    linarith

/-- **`Kept` lasts when the leader goes out from its base column.** -/
theorem kept_out (T : Kept (ρ ν) a P v P v (y ν)) (F : Fan H A d ρ κ) (hν : ν ∈ H) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (ha : ∀ g ∈ H, g ≠ ν → A g < a)
    (hd : ∀ g ∈ H, d g ≤ 1 / 3) (hG : GoOut H A d ρ κ y ε v P' v') : Kept (ρ ν) a P v P' v' (y ν) := by
  obtain ⟨h1, -, h3, -⟩ := T
  have hr := F.row ν hν
  obtain ⟨-, v1, v2, -, ⟨k1, k2⟩ | ⟨k1, -⟩⟩ := hG.cases F hν hmin ha hd
  · exact ⟨h1, by linarith, h3, k2⟩
  · linarith

/-- **The rank of `SevenLooseCut.rank_exists`, for a leader that may also be on its base column** (`P = 0`).  It falls also when the leader comes home (from above the one outward ray), and when it
goes out from its base column. -/
theorem rank_home {C lo hi : ℝ} (F : Fan H A d ρ κ) (y : Fin N → ℝ) (hε : 0 < ε) (hC1 : 1 ≤ C) (hC : ∀ g ∈ H, 1 ≤ C * A g) :
    ∃ Φ : ℝ → ℝ → ℕ, (∀ P v, 0 ≤ P → P ≤ 1 / 3 → v ≤ hi → Φ P v ≤ 2 * (2 * Service.need ε (hi - lo + C) + Service.need (3 * ε) 1 + 2) + 1) ∧
      ∀ P v P' v', 0 ≤ P → P ≤ 1 / 3 → v ≤ hi → 0 ≤ P' → lo ≤ v' →
        ((0 < P ∧ Ride H A d ρ κ y ε P v P' v') ∨ SevenLooseCut.Fall ε P v P' v' ∨ (P = 0 ∧ GoOut H A d ρ κ y ε v P' v')) → Φ P' v' < Φ P v := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ → ℕ, m = fun P v => Service.need ε (v + C * P - lo) := ⟨_, rfl⟩
  have m_le : ∀ P v, P ≤ 1 / 3 → v ≤ hi → m P v ≤ Service.need ε (hi - lo + C) := fun P v h1 h2 => by
    rw [hm]; exact Service.need_mono hε (by nlinarith)
  have drop : ∀ P v P' v', 0 ≤ P' → lo ≤ v' → v' + C * P' + ε ≤ v + C * P → m P' v' + 1 ≤ m P v := fun P v P' v' h1 h2 h3 => by
    rw [hm]
    have : 0 ≤ C * P' := by positivity
    exact Service.need_drop hε (by linarith) (.inr (by linarith))
  have fall : ∀ P v P' v', 0 ≤ P' → lo ≤ v' → SevenLooseCut.Fall ε P v P' v' → m P' v' + 1 ≤ m P v := fun P v P' v' h1 h2 ⟨h3, h4, h5⟩ => by
    refine drop P v P' v' h1 h2 ?_
    rcases h5 with h5 | h5 <;> nlinarith
  have home : ∀ g ∈ H, ∀ X s s' P v P' v', 0 ≤ P' → lo ≤ v' → On (A g) (d g) X s P v → On (A g) (d g) X s' P' v' → s' < s → (s' = 0 ∨ s' + 3 * ε ≤ s) →
      m P' v' ≤ m P v ∧ (m P' v' + 1 ≤ m P v ∨ P' = 0) := fun g hg X s s' P v P' v' h1 h2 h3 h4 h5 h6 => by
    have hd : d g ≤ 1 / 3 := by nlinarith [F.norm g hg, sq_nonneg (A g), (F.pos g hg).2]
    have h8 := mul_nonneg (sub_pos.2 h5).le (by linarith [hC g hg] : 0 ≤ C * A g - d g - 2 / 3)
    rcases h6 with h6 | h6
    · refine ⟨?_, .inr (by rw [h4.1, h6, zero_mul])⟩
      rw [hm]
      refine Service.need_mono hε ?_
      rw [h3.1, h3.2, h4.1, h4.2]
      nlinarith
    · have := drop P v P' v' h1 h2 (by rw [h3.1, h3.2, h4.1, h4.2]; nlinarith)
      exact ⟨by omega, .inl this⟩
  by_cases hq : ∃ X, ∃ q ∈ H, Outs H ρ κ y X q
  swap
  · refine ⟨fun P v => 2 * m P v + if 0 < P then 1 else 0, fun P v _ h1 h2 => by have := m_le P v h1 h2; dsimp only; split_ifs <;> omega, fun P v P' v' p0 p1 v1 p0' v0 h => ?_⟩
    dsimp only
    rcases h with ⟨hP, X, g, hg, s, s', s0, s1, s0', s1', e1, e2, hs, hc, ⟨h1, h2, -⟩ | ⟨h1, -, h3⟩⟩ | h | ⟨-, g, hg, -, -, -, -, h, -⟩
    · exact absurd ⟨X, g, hg, F.outs hg s0 (by linarith) e1 hs hc h2⟩ hq
    · obtain ⟨k1, k2 | k2⟩ := home g hg X s s' P v P' v' p0' v0 e1 e2 h1 h3
      · split_ifs <;> omega
      · rw [ite_eq_left hP, ite_eq_right (by rw [k2]; exact lt_irrefl _)]; omega
    · have := fall P v P' v' p0' v0 h
      split_ifs <;> omega
    · exact absurd ⟨v, g, hg, h⟩ hq
  obtain ⟨X, q, hq, ho⟩ := hq
  obtain ⟨A0, d0⟩ := F.pos q hq
  have m1_le : ∀ P, 0 ≤ P → Service.need (3 * ε) (1 - P / A q) ≤ Service.need (3 * ε) 1 := fun P h => Service.need_mono (by linarith) (by
    have : 0 ≤ P / A q := by positivity
    linarith)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ → ℕ, Φ = fun P v => if (X - v) * A q < P * d q then Service.need ε (hi - lo + C) + Service.need (3 * ε) 1 + 2 + m P v else
    if (X - v) * A q = P * d q then Service.need ε (hi - lo + C) + 1 + Service.need (3 * ε) (1 - P / A q) else m P v := ⟨_, rfl⟩
  refine ⟨fun P v => 2 * Φ P v + if 0 < P then 1 else 0, fun P v h0 h1 h2 => ?_, fun P v P' v' p0 p1 v1 p0' v0 h => ?_⟩
  · have := m_le P v h1 h2
    have := m1_le P h0
    have : Φ P v ≤ 2 * Service.need ε (hi - lo + C) + Service.need (3 * ε) 1 + 2 := by
      rw [hΦ]; dsimp only; split_ifs <;> omega
    dsimp only
    split_ifs <;> omega
  have b1 := m_le P v p1 v1
  have b2 := m1_le P' p0'
  dsimp only
  rcases h with ⟨hP, X', g, hg, s, s', s0, s1, s0', s1', e1, e2, hs, hc, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ | h | ⟨hP, g, hg, s', s0', s1', e2, hG, h3⟩
  · -- outwards: on the one outward ray
    obtain ⟨rfl, rfl⟩ := F.one_out hq hg ho (F.outs hg s0 (by linarith) e1 hs hc h2)
    have k1 : (X' - v) * A g = P * d g := by rw [e1.1, e1.2]; ring
    have k2 : (X' - v') * A g = P' * d g := by rw [e2.1, e2.2]; ring
    have k : Φ P' v' < Φ P v := by
      rw [hΦ]; dsimp only
      rw [ite_eq_right k2.not_lt, ite_eq_left k2, ite_eq_right k1.not_lt, ite_eq_left k1]
      have e3 : P / A g = s := by rw [e1.1]; field_simp
      have e4 : P' / A g = s' := by rw [e2.1]; field_simp
      rw [e3, e4]
      have := Service.need_drop (q := 3 * ε) (d := 1 - s) (d' := 1 - s') (by linarith) (by linarith) (h3.imp (fun h => by linarith) fun h => by linarith)
      omega
    split_ifs <;> omega
  · -- inwards: only above the outward ray
    have k := home g hg X' s s' P v P' v' p0' v0 e1 e2 h1 h3
    have k1 : (X - v) * A q < P * d q := by
      have g0 := F.pos g hg
      have hgq : g ≠ q ∨ X' ≠ X := by
        by_contra hh
        push Not at hh
        obtain ⟨rfl, rfl⟩ := hh
        linarith [ho.1, F.row g hg]
      by_cases hX : X' = X
      · subst hX
        have hlt : κ g < κ q := by
          rcases lt_trichotomy (κ g) (κ q) with h | h | h
          · exact h
          · exact absurd (F.key g hg q hq h) (hgq.resolve_right fun h => h rfl)
          · linarith [hc q hq h, ho.1, F.row q hq]
        have t1 := F.turn g hg q hq hlt
        have t2 : A q < A g := by nlinarith [F.norm g hg, F.norm q hq]
        rw [e1.1, e1.2]
        have : d g * A q < A g * d q := by nlinarith
        nlinarith
      · have r1 := F.row q hq
        have hX' : X = X' - ρ q := by
          rcases hs q hq with h | h | ⟨-, -, h⟩
          · exact absurd (h.symm.trans ho.1) hX
          · exact ho.1.symm.trans h
          · obtain ⟨-, rfl⟩ := F.ray hg hq s0 one_pos e1 h
            exact ho.1.symm.trans h2
        have hd : d g ≤ 1 / 3 := by nlinarith [F.norm g hg, sq_nonneg (A g)]
        have : X - v < 0 := by rw [e1.2, hX']; nlinarith
        nlinarith [mul_pos hP d0, mul_pos_of_neg_of_neg this (neg_neg_of_pos A0)]
    have k3 : Φ P' v' ≤ Φ P v ∧ (Φ P' v' < Φ P v ∨ P' = 0) := by
      obtain ⟨k4, k5⟩ := k
      rw [hΦ]; dsimp only
      rw [ite_eq_left k1]
      constructor
      · split_ifs <;> omega
      · rcases k5 with k5 | k5
        · left; split_ifs <;> omega
        · exact .inr k5
    obtain ⟨k3, k4 | k4⟩ := k3
    · split_ifs <;> omega
    · rw [ite_eq_left hP, ite_eq_right (by rw [k4]; exact lt_irrefl _)]; omega
  · have k := fall P v P' v' p0' v0 h
    have k1 : (X - v) * A q - P * d q < (X - v') * A q - P' * d q := by
      obtain ⟨h1, h2, h3⟩ := h
      have i1 := mul_nonneg (sub_nonneg.2 h2) A0.le
      have i2 := mul_nonneg (sub_nonneg.2 h1) d0.le
      rcases h3 with h3 | h3
      · have := mul_pos (by linarith : 0 < v - v') A0
        nlinarith
      · have := mul_pos (by linarith : 0 < P - P') d0
        nlinarith
    have k : Φ P' v' < Φ P v := by
      rw [hΦ]; dsimp only
      split_ifs <;> first | omega | (exfalso; linarith)
    split_ifs <;> omega
  · -- out from the base column
    obtain ⟨rfl, rfl⟩ := F.one_out hq hg ho hG
    subst hP
    have k1 : (v - v) * A g = 0 * d g := by ring
    have k2 : (v - v') * A g = P' * d g := by rw [e2.1, e2.2]; ring
    have k : Φ P' v' < Φ 0 v := by
      rw [hΦ]; dsimp only
      rw [ite_eq_right k2.not_lt, ite_eq_left k2, ite_eq_right k1.not_lt, ite_eq_left k1]
      have e4 : P' / A g = s' := by rw [e2.1]; field_simp
      rw [e4, zero_div]
      have := Service.need_drop (q := 3 * ε) (d := 1 - 0) (d' := 1 - s') (by linarith) (by norm_num) (h3.imp (fun h => by linarith) fun h => by linarith)
      omega
    split_ifs <;> omega

/-- `GoOut` depends only on the numbers of the half. -/
theorem GoOut.same {A' d' κ' y' : Fin N → ℝ} (h : GoOut H A d ρ κ y ε v P' v') (e : ∀ g ∈ H, A g = A' g ∧ d g = d' g ∧ κ g = κ' g ∧ y g = y' g) :
    GoOut H A' d' ρ κ' y' ε v P' v' := by
  obtain ⟨q, hq, s', s0, s1, h1, ⟨o1, o2, o3⟩, h2⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := e q hq
  refine ⟨q, hq, s', s0, s1, by rw [← e1, ← e2]; exact h1, ⟨by rw [← e4]; exact o1, fun g hg hlt => ?_, fun g hg => ?_⟩, h2⟩
  · rw [← (e g hg).2.2.2]; exact o2 g hg (by rw [(e g hg).2.2.1, e3]; exact hlt)
  · rw [← (e g hg).2.2.2]; exact o3 g hg

end half

section grid

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ε Ξ : ℝ} {l : Fin n} {z : ℝ × ℝ} {a : Fin m} {I : Finset (Fin n)}

/-- **In the final phase of an even team of at least six robots some follower is exactly on its row**: the followers that are off their rows have one colour, and each of them is the nearest one
of its colour to some base; the second follower of a half is not. -/
theorem row_ex (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hl : Leads x b l) (hI : InFinal n (palette col) (SevenSeenInside.seenBy col x l a) Ξ) :
    ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0 := by
  by_contra hno
  push Not at hno
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hb0 := ne_zero h.n5 hodd hl.1
  have hb' : Base n (-b) := (base_neg n b).2 hl.1
  obtain ⟨ν, _, V, q, hq, hqν⟩ := nearest_ex h hc hn hodd hl.1
  obtain ⟨ν', _, V', -⟩ := nearest_ex h hc hn hodd hb'
  obtain ⟨f1, o1⟩ := mem_half.1 V.mem
  obtain ⟨f2, o2⟩ := mem_half.1 V'.mem
  obtain ⟨f3, o3⟩ := mem_half.1 hq
  have mem : ∀ {f}, Foll n (x f).1 → (x f, col f) ∈ SevenSeenInside.seenBy col x l a := fun hf => SevenSeenInside.mem_seenBy (fne hf)
  obtain ⟨-, hoff⟩ := hI.1 _ (mem f3) f3
  obtain ⟨hcol, ⟨β, p, -, -, -, hβ, hcl, -⟩, -⟩ := hoff (hno q f3)
  have near : ∀ {f}, Foll n (x f).1 → |(x q).1 - β| ≤ |(x f).1 - β| := fun {f} hf => hcl _ (mem hf) hf (hcol _ (mem hf) hf (hno f hf))
  have hlt := V.min q hq hqν
  unfold far at hlt
  have key : β = b ∨ β = -b := by
    have h1 := (base_even hodd).1 hβ
    have h2 := (base_even hodd).1 hl.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> simp
  rcases key with rfl | rfl
  · exact absurd (near f1) (not_le.2 hlt)
  · have h1 := near f2
    have pos : ∀ {f}, Foll n (x f).1 → (x f).1 = (e f : ℕ) - half n ∧ ((e f : ℕ) : ℝ) + 1 ≤ n ∧ (x f).1 ≠ 0 := fun {f} hf => by
      have hF : Fol e f := (fol_iff h.n5 hc).2 fun β hβ hw => h.not_foll ⟨hβ, hw⟩ hf
      have h1 : (x f).1 = (e f : ℕ) - half n := at_col h.n5 hc hF
      refine ⟨h1, by exact_mod_cast (e f).isLt, fun h0 => hodd ⟨e f, ?_⟩⟩
      rw [h0] at h1
      unfold half at h1
      have : (n : ℝ) = 2 * ((e f : ℕ) : ℝ) + 1 := by linarith
      exact_mod_cast this
    obtain ⟨a1, a2, a3⟩ := pos f2
    obtain ⟨c1, c2, c3⟩ := pos f3
    have a0 : (0 : ℝ) ≤ (e ν' : ℕ) := Nat.cast_nonneg _
    have c0 : (0 : ℝ) ≤ (e q : ℕ) := Nat.cast_nonneg _
    have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    unfold Own at o2 o3
    rcases (base_even hodd).1 hl.1 with hb | hb <;> rw [hb] at h1 o2 o3
    · have p1 : 0 ≤ (x q).1 := by nlinarith
      have p2 : (x ν').1 ≤ 0 := by nlinarith
      have p3 := lt_of_le_of_ne p1 (Ne.symm c3)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
      linarith
    · have p1 : (x q).1 ≤ 0 := by nlinarith
      have p2 : 0 ≤ (x ν').1 := by nlinarith
      have p3 := lt_of_le_of_ne p1 c3
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
      linarith

/-- **One *Look* of a leader exactly on its base column, in a good view**: it gets no new target, or one on its base column, or it goes out for the nearest follower that is not on its row. -/
theorem out_of (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hl : Leads x b l) (h0 : b ≠ 0) (hε : 0 < ε) (hT : Turn col x l ε z) (hS : Snd col x l)
    (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0) (hx : (x l).1 = b) (hz : z ≠ x l) (hzb : z.1 ≠ b) :
    GoOut (halfOf x b) (inA col x b) (sigD col x b) (below col) (far x b) (fun g => (x g).2) ε (x l).2 (-offs b z.1) z.2 := by
  have hW : ¬ ∃ H, WaitX x H := SevenLooseOver.no_wait hl hin
  have hH : ¬ ∃ H, HomeX x H := SevenLooseOver.no_home hin hodd h.n5
  have hout : ∀ β p, Leads x β p → ¬ Outside β (x p).1 := fun β p hp ho => by
    have hβ := ne_zero h.n5 hodd hp.1
    unfold Outside at ho
    rw [ite_eq_right hβ, ← offs_end hβ] at ho
    linarith [hin β p hp]
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf e' => h.not_foll hl (e' ▸ hf)
  have onB : ∀ (β : ℝ) (p q : ℝ × ℝ), p.1 = b → q.1 = b → (partWay p q β).1 = b := fun β p q h1 h2 => by unfold partWay; simp only; rw [h1, h2]; ring
  by_cases hF : ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (SevenSeenInside.seenBy col x l a) Ξ
  · obtain ⟨a, ha, Ξ, hI⟩ := hF
    obtain ⟨zt, β, -, -, e1, -, h1⟩ := SevenSeenOver.lead_go h hodd hl hT hH hW hout ha hI (row_ex h hc hn hodd hl hI)
    refine absurd ?_ hzb
    rw [e1]
    exact onB _ _ _ hx (by rcases h1 with ⟨-, h1⟩ | ⟨-, h1, -⟩; exacts [congrArg Prod.fst h1, h1])
  obtain ⟨a, ha, -, Ξ, hI⟩ := hS
  have hI : InService n (palette col) (SevenSeenInside.seenBy col x l a) Ξ := hI.resolve_right fun h => hF ⟨a, ha, Ξ, h⟩
  obtain ⟨S, O⟩ := SevenSeenService.serve_of h hl hI
  have V := (SevenSeenService.view_of h h hl S O fun _ _ => rfl).1
  have todo : ∃ f, Service.OffRow col x Ξ f := by
    by_contra hno
    have rows : ∀ g, Foll n (x g).1 → (x g).2 = rowOf col Ξ g := fun g hg => by
      by_contra h1; exact hno ⟨g, hg, h1⟩
    have right : ∀ q ∈ SevenSeenInside.seenBy col x l a, Foll n q.1.1 → Right (palette col) Ξ q := fun q hq hf => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      have hj : j ≠ l := fne hf
      simp only [hj, ite_false]
      exact rows j hf
    refine hF ⟨a, ha, Ξ, fun q hq hf => ?_, fun β hβ p hp hw => .inr (.inr (.inr ⟨right, .inl (hI.2.2 β hβ p hp hw)⟩))⟩
    have : off (palette col) Ξ q = 0 := sub_eq_zero.2 (right q hq hf)
    exact ⟨by rw [this]; norm_num, fun h => absurd this h⟩
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz', hd⟩ := id hT
  have hTl := Service.team_shift h (x l).2
  have hv0 : (lower (x l).2 x l).2 = 0 := sub_self _
  have hC : Service.InOrder col x x Ξ := ⟨.inl ⟨S, O⟩, SevenSeenService.serve_notLow h S⟩
  have hs6 := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hs3 := (Service.look_same hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs6
  have hu : Service.UnitDest col x l (t.1, t.2 + (x l).2) := ⟨Q, σ, t, hσ, hQ, hs3, rfl⟩
  rcases Service.serve_dest_lead h S todo hl hu with ⟨e1, -⟩ | ⟨f, hf, ho, s, s0, s1, ex, hgo⟩
  · exact absurd (by rw [hz', e1]; exact mix_self _ _) hz
  have hm : f ∈ halfOf x b := mem_half.2 ⟨hf, ho⟩
  have F := fan_of h hodd hn hl.1 h0
  have ev : x l = (b, Ξ) := by rw [ex]; exact Service.onWay_col h hl.1 hf ho s0 s1 (by rw [← ex]; exact hx)
  have hs00 : s = 0 := by
    have h1 := (on_in (col := col) h0 (on_iff.2 ex)).1
    rw [hx, SevenOver.offs_self, neg_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right (F.pos f hm).1.ne'
  subst hs00
  rcases hgo with ⟨e1, ⟨-, e2⟩, e3⟩ | ⟨-, e2, -⟩
  swap
  · exact absurd e2 (lt_irrefl _)
  have hfar : β = 1 ∨ 3 * ε ≤ β := by
    refine hd.imp_right fun h1 => ?_
    have e4 := mix_onWay b Ξ (signalFor col x b Ξ f) 0 1 β
    rw [onWay_one, ← ex, zero_add, sub_zero, mul_one] at e4
    have e5 : z = onWay b Ξ (signalFor col x b Ξ f) β := by rw [hz', e1]; exact e4
    rw [e5] at h1
    nth_rewrite 1 [ex] at h1
    rw [Service.sqDist_way h hl.1 hf ho] at h1
    have := SevenCalledBack.root hε (by linarith : 0 ≤ (β - 0) / 3) h1
    linarith
  have good : ∀ g ∈ halfOf x b, (x g).2 = Ξ ∨ (x g).2 = Ξ - below col g := fun g hg => by
    rcases V g hg with h1 | h1 | ⟨-, -, h1⟩
    · exact .inl h1
    · exact .inr h1
    · have h2 := (on_in (col := col) h0 h1).1
      rw [hx, SevenOver.offs_self, neg_zero, one_mul] at h2
      exact absurd h2.symm (F.pos g hg).1.ne'
  have hΞ : Ξ = (x l).2 := by rw [ev]
  subst hΞ
  refine ⟨f, hm, β, b0, b1, on_in h0 (on_iff.2 ?_), ⟨(good f hm).resolve_right e2, fun g hg hlt => ?_, good⟩, hfar⟩
  · have e4 := mix_onWay b (x l).2 (signalFor col x b (x l).2 f) 0 1 β
    rw [onWay_one, ← ex, zero_add, sub_zero, mul_one] at e4
    rw [hz', e1]; exact e4
  · by_contra h1
    exact absurd (e3 rfl g ⟨(mem_half.1 hg).1, h1⟩ (mem_half.1 hg).2) (not_le.2 hlt)

/-- **One *Look* of a leader exactly on its base column, in a view that is not good**, that does not go outside: a `Leg`, or the leader is `2 κ + 2` or more below all followers. -/
theorem leg_base (hn : 5 ≤ n) (hodd : ¬ Odd n) (hl : Leads x b l) (h0 : b ≠ 0) (hT : Turn col x l ε z) (hS : ¬ Snd col x l)
    (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0) (hI : ∀ g, g ∈ I ↔ Inner n (x g).1) {H : Finset (Fin n)} {A d ρ κ : Fin n → ℝ} :
    (∃ W, ((∃ g, Inner n (x g).1 ∧ (x g).2 = W) ∧ ∀ g, Inner n (x g).1 → W ≤ (x g).2) ∧ (x l).2 ≤ W - 2 * (palette col).card - 2) ∨
      Leg H I A d ρ κ (fun g => (x g).2) ε (-offs b (x l).1) (x l).2 (-offs b z.1) z.2 := by
  obtain ⟨W, ⟨⟨g, hg, hgW⟩, hW⟩, h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := SevenLooseHalves.break_in hn hl h0 hT (by linarith [hin b l hl]) (SevenLooseOver.no_home hin hodd hn)
    (SevenLooseOver.no_wait hl hin) hS
  · exact .inl ⟨W, ⟨⟨g, hg, hgW⟩, hW⟩, h1⟩
  · exact .inr (.inr (.inr (.inl ⟨h1, by linarith, g, (hI g).2 hg, by simp only [hgW]; exact h3⟩)))
  · exact .inr (.inr (.inr (.inr ⟨by rw [h1], h2, fun g hg => h3.trans (hW g ((hI g).1 hg))⟩)))

/-- **One new target of a follower while not all leaders are exactly on their base columns** (`SevenLooseCut.call_of` asks all leaders strictly inside). -/
theorem call_off {i : Fin n} (h : Team x col e) (hodd : ¬ Odd n) (hε : 0 < ε) (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0)
    (hoff : ∃ β p, Leads x β p ∧ (x p).1 ≠ β) (hi : Foll n (x i).1) (hT : Turn col x i ε z)
    (hz : z ≠ x i) (hc : z.1 = (x i).1) : ∃ b l, Leads x b l ∧ Own b (x i).1 ∧ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧
      (∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) ∧ (x i).2 ≤ Ξ ∧ row Ξ k ≤ z.2 ∧ z.2 < (x i).2 ∧
      (z.2 = row Ξ k ∨ z.2 + ε ≤ (x i).2) := by
  obtain ⟨b₁, l₁, hl₁, hne⟩ := hoff
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ (SevenLooseOver.no_home hin hodd h.n5)
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ (SevenLooseOver.no_wait hl₁ hin)
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho, -, hg⟩, r1, r2, rfl⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have hw : Wide (x l).1 b := wide_of_near hn
    have ez : z.2 = (x i).2 + β * row Ξ k := by rw [hz']; unfold partWay; simp only; ring
    have er : ∀ j, row (Ξ + (x i).2) j = row Ξ j + (x i).2 := fun j => by unfold row; ring
    have hlt : z.2 < (x i).2 := lt_of_le_of_ne (by rw [ez]; nlinarith) fun e' => hz (Prod.ext hc e')
    refine ⟨b, l, ⟨hb, hw⟩, ho, Ξ + (x i).2, k, k1, k2, fun g hgf hgo hgi => ?_, by linarith, ?_, hlt, ?_⟩
    · have := hg _ (hQ.mem hgi) hgf hgo fun e' => hgi (h.foll_inj hgf hi (by have := congrArg Prod.fst e'; exact this))
      rcases this with h1 | h1
      · have h1 : (x g).2 - (x i).2 = Ξ := h1
        exact .inl (by linarith)
      · have h1 : (x g).2 - (x i).2 = row Ξ _ := h1
        refine .inr ?_
        unfold rowOf; rw [er]; linarith
    · rw [er, ez]; nlinarith
    · rcases hd with rfl | hd
      · left; rw [er, ez]; ring
      · right
        unfold Service.sqDist at hd
        rw [hc, sub_self, zero_pow two_ne_zero, zero_add] at hd
        have := SevenCalledBack.root hε (sub_pos.2 hlt).le (by rw [← neg_sub, neg_sq]; exact hd)
        linarith
  · exact absurd ht stay
  · exact absurd ht stay
  · exact absurd ⟨b₁, hl₁.1, _, hQ.mem fun e' => hu b₁ hl₁.1 (e' ▸ hl₁.2), hl₁.2, hne⟩ hno

end grid

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g q ν : Fin w.1.n}
  {s t u T T₁ N : ℕ} {a B H : ℝ}

/-- **A last step at `t`**: a follower gets a new target while all leaders are exactly on their base columns; or a leader exactly on its base column has a good view and gets a new target on the
base column.  In the service of a run there is neither. -/
def LastStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (∃ g, SevenLooseCut.Called r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∨
    ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 = β ∧ r.Looks t p ∧ Snd w.1.col (plc r α c t) p ∧ tgt r α c (t + 1) p ≠ plc r α c t p ∧ (tgt r α c (t + 1) p).1 = β

theorem LastRise.last (h : LastRise r α c t) : LastStep r α c t := by
  obtain ⟨g, h1, h2, h3, h4⟩ := h
  exact .inl ⟨g, ⟨h1, h2, fun h => by rw [h] at h3; exact lt_irrefl _ h3⟩, h4⟩

/-- No leader is outside at `t`, and none has its target outside. -/
def Indoors (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (offs b (plc r α c t l).1 ≤ 0 ∧ offs b (tgt r α c t l).1 ≤ 0) ∧ offs b' (plc r α c t l').1 ≤ 0 ∧ offs b' (tgt r α c t l').1 ≤ 0

theorem Indoors.symm (h : Indoors r α c b b' l l' t) : Indoors r α c b' b l' l t := ⟨h.2, h.1⟩

theorem Indoors.all (h : Indoors r α c b b' l l' t) (D : Duo r α c e b b' l l') : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h.1.1, h.2.1]

/-- **A follower of the half of `l'` is called only while `l'` is strictly inside**, unless there is a last step. -/
theorem called_inside (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (J : Indoors r α c b b' l l' t) (hL : ¬ LastStep r α c t) (hg : g ∈ halfOf (plc r α c t) b')
    (hC : SevenLooseCut.Called r α c t g) : offs b' (plc r α c t l').1 < 0 := by
  have D := O.duo
  have hin := J.all D
  obtain ⟨hi, hl, hz⟩ := hC
  rcases SevenSeenService.foll_look (team_le D hin) (O.no_wait ht) (SevenLooseOver.no_home hin D.even D.n5) hi.foll (D.look hl).2.2 with h | h | ⟨β, p, hp, hown, X, k, k1, k2, hs, -⟩
  · exact absurd h hz
  · exact absurd (.inl ⟨g, ⟨hi, hl, hz⟩, h⟩) hL
  · obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hi⟩ hown (mem_half.1 hg).2
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    have hf := (fol_iff D.n5 (D.cells t)).2 hi
    rw [hs, at_col D.n5 (D.cells t) hf]
    exact (SevenRowGroups.sig_point D.n5 D.even hp.1 (on_col g) (by rw [← at_col D.n5 (D.cells t) hf]; exact hown) (foll_far hf hp.1) k1 k2).1

/-- The half of a leader and its nearest follower stay the same. -/
theorem nearest_at {t' : ℕ} (D : Duo r α c e b b' l l') (J : Indoors r α c b b' l l' t) (J' : Indoors r α c b b' l l' t') (V : Nearest (plc r α c t) w.1.col b' ν a) :
    halfOf (plc r α c t') b' = halfOf (plc r α c t) b' ∧ Nearest (plc r α c t') w.1.col b' ν a := by
  have h1 := team_le D (J.all D)
  have h2 := team_le D (J'.all D)
  have hh : halfOf (plc r α c t') b' = halfOf (plc r α c t) b' := by
    ext g; rw [same_half h1 h2, mem_half]
  have hc : ∀ g ∈ halfOf (plc r α c t) b', (plc r α c t' g).1 = (plc r α c t g).1 := fun g hg => by
    have hi : Inner w.1.n (plc r α c t g).1 := fun β hβ hw => h1.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1
    rw [D.column t' (D.inner 0 hi), D.column t (D.inner 0 hi)]
  refine ⟨hh, by rw [hh]; exact V.mem, fun g hg hne => ?_, ?_, fun g hg hne => ?_⟩
  · rw [hh] at hg
    have := V.min g hg hne
    unfold far at this ⊢
    rwa [hc ν V.mem, hc g hg]
  · rw [(sigNum_eq (hc ν V.mem)).1, (sigNum_eq (hc ν V.mem)).2, hc ν V.mem]; exact V.own
  · rw [hh] at hg
    rw [hc g hg]; exact V.oth g hg hne

/-- The numbers of the half of `l'`. -/
theorem nums_at (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (J : Indoors r α c b b' l l' t) (V : Nearest (plc r α c t) w.1.col b' ν a) :
    Fan (halfOf (plc r α c t) b') (inA w.1.col (plc r α c t) b') (sigD w.1.col (plc r α c t) b') (below w.1.col) (far (plc r α c t) b') ∧
      (∀ g ∈ halfOf (plc r α c t) b', Inner w.1.n (plc r α c t g).1) ∧ (∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → inA w.1.col (plc r α c t) b' g < a) ∧
      ∀ g ∈ halfOf (plc r α c t) b', sigD w.1.col (plc r α c t) b' g ≤ 1 / 3 := by
  have h₀ := team_le D (J.all D)
  have F := fan_of h₀ D.even hn (D.lead' t).1 D.b0'
  refine ⟨F, fun g hg β hβ hw => h₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1, fun g hg hne => ?_, fun g hg => ?_⟩
  · have h3 := V.oth g hg hne _ 0 (rk_pos (mem_palette w.1.col g)) (rk_le _ _)
    rw [offs_end D.b0'] at h3
    exact h3
  · obtain ⟨p1, p2⟩ := F.pos g hg
    nlinarith [F.norm g hg]

/-- **One *Look* of the leader `l'`, inside or on its base column**: a `Leg`, or it goes out from its base column. -/
theorem leg_or_out (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (J : Indoors r α c b b' l l' t)
    (J' : Indoors r α c b b' l l' (t + 1)) (hL : ¬ LastStep r α c t) (hl : r.Looks t l') (e1 : plc r α c (t + 1) l' = plc r α c t l') :
    Leg (halfOf (plc r α c t) b') (folls (plc r α c t)) (inA w.1.col (plc r α c t) b') (sigD w.1.col (plc r α c t) b') (below w.1.col) (far (plc r α c t) b')
        (fun g => (plc r α c t g).2) (δ / α) (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 ∨
      (offs b' (plc r α c t l').1 = 0 ∧ GoOut (halfOf (plc r α c t) b') (inA w.1.col (plc r α c t) b') (sigD w.1.col (plc r α c t) b') (below w.1.col) (far (plc r α c t) b')
        (fun g => (plc r α c t g).2) (δ / α) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2) := by
  have D := O.duo
  rcases J.2.1.lt_or_eq with h | h
  · exact .inl (SevenLooseHalves.leg_ev O hB0 hR (s := t) (T₁ := t + 1) (fun v h1 h2 => by
      obtain rfl | rfl : v = t ∨ v = t + 1 := by omega
      · exact ⟨J.1.1, h⟩
      · exact ⟨J'.1.1, by rw [e1]; exact h⟩) hN hE le_rfl (Nat.lt_succ_self t) hl)
  have hin := J.all D
  have hx : (plc r α c t l').1 = b' := SevenOver.offs_zero h
  have hT := (D.look hl).2.2
  by_cases hz : tgt r α c (t + 1) l' = plc r α c t l'
  · exact .inl (.inl ⟨by rw [hz], by rw [hz]⟩)
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exact .inr ⟨h, out_of (team_le D hin) (D.cells t) hn D.even (D.lead' t) D.b0' D.step_pos hT hS hin hx hz fun h1 => hL (.inr ⟨b', l', D.lead' t, hx, hl, hS, hz, h1⟩)⟩
  · rcases leg_base (I := folls (plc r α c t)) D.n5 D.even (D.lead' t) D.b0' hT hS hin fun g => mem_folls with ⟨Z, hZ, h3⟩ | h3
    · exact (O.finished_end hB0 hR hl (SevenLooseOver.no_home hin D.even D.n5) hS (.inr ⟨Z, hZ, .inl h3⟩) hN hE).elim
    · exact .inl h3

/-- **`Kept` lasts, also through an inner return**, unless there is a last step. -/
theorem kept_next (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (J : Indoors r α c b b' l l' t)
    (J' : Indoors r α c b b' l l' (t + 1)) (hL : ¬ LastStep r α c t) (S : AllSink r α c t) (V : Nearest (plc r α c t) w.1.col b' ν a) (K : KeptAt r α c b' l' ν a t) :
    KeptAt r α c b' l' ν a (t + 1) := by
  have D := O.duo
  obtain ⟨F, hi, ha, hd⟩ := nums_at D hn J V
  have d2 := (S.fall D (hi ν V.mem)).1
  unfold KeptAt at K ⊢
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
  · rw [e2, e1, offs_way D.b0']
    exact K.move b0 b1 d2
  · have K₀ := K
    rw [(D.look hl).1] at K₀
    have K₁ : Kept (below w.1.col ν) a (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 (plc r α c t ν).2 := by
      rcases leg_or_out O hn hB0 hR hN hE J J' hL hl (congrFun e2 l') with h | ⟨-, h⟩
      · exact Kept.look (y := fun g => (plc r α c t g).2) K₀ F V.mem (fun g hg => mem_folls.2 (hi g hg)) V.min ha hd h
      · exact kept_out (y := fun g => (plc r α c t g).2) K₀ F V.mem V.min ha hd h
    rw [e2]; exact K₁

/-- **`HalfKept` lasts, also through an inner return**, unless there is a last step. -/
theorem half_next (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) (J : Indoors r α c b b' l l' t)
    (J' : Indoors r α c b b' l l' (t + 1)) (hL : ¬ LastStep r α c t) (S : AllSink r α c t) (K : HalfKept r α c b' l' t) : HalfKept r α c b' l' (t + 1) := by
  have D := O.duo
  have ht : t ≤ T := by have := epochs_le hE; omega
  obtain ⟨ν, a, V, K⟩ := K
  obtain ⟨hh, V'⟩ := nearest_at (t' := t + 1) D J J' V
  have kept : KeptAt r α c b' l' ν a t → HalfKept r α c b' l' (t + 1) := fun K => ⟨ν, a, V', .inr (kept_next O hn hB0 hR hN hE J J' hL S V K)⟩
  have beside : offs b' (plc r α c t l').1 < 0 → Beside r α c b b' l l' t t := fun h v h1 h2 => by
    obtain rfl : v = t := by omega
    exact ⟨J.1.1, h⟩
  by_cases hc : ∃ g ∈ halfOf (plc r α c t) b', g ≠ ν ∧ SevenLooseCut.Called r α c t g
  · obtain ⟨g, hg, hne, hC⟩ := hc
    exact kept (kept_of_call D hn (beside (called_inside O ht J hL hg hC)) le_rfl V hg hne hC (K.imp_left And.left))
  rcases K with ⟨K, hw⟩ | K
  swap
  · exact kept K
  obtain ⟨F, hi, ha, hd⟩ := nums_at D hn J V
  have hI : halfOf (plc r α c t) b' ⊆ folls (plc r α c t) := fun g hg => mem_folls.2 (hi g hg)
  have hq : ∃ q ∈ halfOf (plc r α c t) b', q ≠ ν := by
    obtain ⟨ν₁, a₁, V₁, q₁, hq₁, hne⟩ := nearest_ex (team_le D (J.all D)) (D.cells t) hn D.even (D.lead' t).1
    by_cases h : q₁ = ν
    · exact ⟨ν₁, V₁.mem, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨q₁, hq₁, h⟩
  obtain ⟨q, hq⟩ := hq
  have hτ : 0 < sigD w.1.col (plc r α c t) b' ν / inA w.1.col (plc r α c t) b' ν := div_pos (F.pos ν V.mem).2 (F.pos ν V.mem).1
  -- the others of the half rest
  have rest : ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → tgt r α c (t + 1) g = plc r α c (t + 1) g ∧ plc r α c (t + 1) g = plc r α c t g := fun g hg hne => by
    rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : plc r α c (t + 1) g = plc r α c t g := by rw [e1, hw g hg hne]; exact mix_self _ _
      exact ⟨by rw [e2, e3, hw g hg hne], e3⟩
    · rw [e1]
      refine ⟨?_, rfl⟩
      by_contra h; exact hc ⟨g, hg, hne, hi g hg, hl, h⟩
  refine ⟨ν, a, V', .inl ⟨?_, fun g hg hne => (rest g (by rw [← hh]; exact hg) hne).1⟩⟩
  have hcol : (plc r α c (t + 1) ν).1 = (plc r α c t ν).1 := by rw [D.column (t + 1) (D.inner 0 (hi ν V.mem)), D.column t (D.inner 0 (hi ν V.mem))]
  unfold FitAt at K ⊢
  rw [hh, folls_eq D (t := t + 1) (s := t), (sigNum_eq hcol).1, (sigNum_eq hcol).2]
  -- the leader
  have S1 : Fit (halfOf (plc r α c t) b') (folls (plc r α c t)) (below w.1.col) (fun g => (plc r α c t g).2) ν (sigD w.1.col (plc r α c t) b' ν / inA w.1.col (plc r α c t) b' ν) a
      (-offs b' (plc r α c (t + 1) l').1) (plc r α c (t + 1) l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 (tgt r α c t ν).2 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
    · rw [e2, e1, offs_way D.b0']
      exact K.move hτ b0 b1
    · rw [e1] at K
      rw [e2]
      rcases leg_or_out O hn hB0 hR hN hE J J' hL hl (congrFun e2 l') with h | ⟨h0, h⟩
      · exact K.look F V.mem hI V.min hq ha hd rfl h
      · exact fit_out K (by rw [h0, neg_zero]) F V.mem V.min hq ha hd rfl h
  -- the followers go on
  have S2 := S1.fall (y' := fun g => (plc r α c (t + 1) g).2) (hI V.mem) (fun g hg => (S.fall D (mem_folls.1 hg)).1) (S.fall D (hi ν V.mem)).2
    fun g hg hne => by simp only [(rest g hg hne).2]
  -- a call of `ν`
  rcases D.one t ν with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2]; exact S2
  refine S2.call F.row ?_
  by_cases hz : tgt r α c (t + 1) ν = plc r α c t ν
  · left; rw [hz, e1]
  have W := beside (called_inside O ht J hL V.mem ⟨hi ν V.mem, hl, hz⟩)
  rcases SevenLooseHalves.call_in D W le_rfl le_rfl hl V.mem with h | ⟨X, k, hK, hs, m1, m2, -⟩
  · exact absurd h hz
  obtain ⟨o1, o2, o3, o4⟩ := V.own k X hK.pos hK.le
  rw [← hs] at o1 o2 o3 o4
  refine .inr ⟨by rw [e1]; exact o1, X, fun g hg hne => ?_, by simp only [e1]; exact m1, by rw [e1]; exact o3, by rw [e1]; exact o2, ?_⟩
  · simp only [e1]; exact hK.rest g hne (SevenLooseHalves.half_at D W le_rfl le_rfl hg).2.2.1
  · rw [e1]
    refine o4.imp_left fun h => ?_
    have h3 : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast h
    unfold row at m2
    unfold SevenSeenService.below; linarith

/-- **What is kept through inner returns**: `SevenLooseReturn.Loose`, and `HalfKept` for both halves.  `SevenLoosePending.PendingOrder` implies it. -/
structure LooseOrder (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  loose : Loose r α c b b' l l' t
  half : HalfKept r α c b l t
  half' : HalfKept r α c b' l' t

theorem LooseOrder.symm (h : LooseOrder r α c b b' l l' t) : LooseOrder r α c b' b l' l t := ⟨h.loose.symm, h.half', h.half⟩

theorem order_of_pending (h : PendingOrder r α c b b' l l' t) : LooseOrder r α c b b' l l' t := ⟨loose_of_tracked h.track, h.half, h.half'⟩

/-- A half whose robots all rest is `HalfKept`, also with its leader on its base column. -/
theorem half_at_rest (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hin : ∀ β p, Leads (plc r α c s) β p → offs β (plc r α c s p).1 ≤ 0) (h0 : tgt r α c s = plc r α c s) :
    HalfKept r α c b' l' s := by
  obtain ⟨ν, a, V, -⟩ := nearest_ex (team_le D hin) (D.cells s) hn D.even (D.lead' s).1
  refine ⟨ν, a, V, .inl ⟨?_, fun g _ _ => by rw [h0]⟩⟩
  unfold FitAt
  rw [h0]
  exact ⟨.inr ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun _ h => ⟨h, h, id⟩, fun _ _ _ h => h, fun h => absurd h (lt_irrefl _)⟩

/-- **The start of a run**: `LooseOrder` holds in every frame in which each leader is inside or exactly on its base column. -/
theorem start_order (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) : LooseOrder r α c b b' l l' 0 := by
  have h0 : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]
  have hin : ∀ β p, Leads (plc r α c 0) β p → offs β (plc r α c 0 p).1 ≤ 0 := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [W.1, W.2]
  exact ⟨SevenLooseReturn.loose_start D hF (.inl W.1) (.inl W.2), half_at_rest D.symm hn hin h0, half_at_rest D hn hin h0⟩

/-- **What lasts through all inner returns of an open run without a last step.**  Every even team of at least six robots, from a time `s` with `LooseOrder`; the run is
open up to `T`, there is no last step before `T`, and `T₁` is `outEpochs N` epochs before `T`.  Then up to `T₁` no leader is outside or goes outside, `Loose` holds, and both halves
are `HalfKept`. -/
theorem kept_through (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (hE : r.EpochsBetween (outEpochs N) T₁ T) (hL : ∀ t, s ≤ t → t < T → ¬ LastStep r α c t) :
    ∀ t, s ≤ t → t ≤ T₁ → Indoors r α c b b' l l' t ∧ Loose r α c b b' l l' t ∧ HalfKept r α c b l t ∧ HalfKept r α c b' l' t := by
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hT := epochs_le hE
  have hE' : r.EpochsBetween (N + 2 + 1) T₁ T := by
    obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
    exact epochs_earlier (epochs_le E₁) E₂
  have S := K.loose
  have L := loose_on O hB0 hR hN' hE' S fun t h1 h2 h => hL t h1 (by omega) (LastRise.last h)
  have J : ∀ t, s ≤ t → t ≤ T₁ → Indoors r α c b b' l l' t := fun t h1 h2 => by
    have h3 : ¬ (0 < offs b (tgt r α c t l).1 ∨ 0 < offs b' (tgt r α c t l').1) := fun h => by
      rcases over_of_target_out D hF hH hN S h1 h (epochs_earlier h2 hE) with ⟨u, hu, h⟩ | ⟨u, h4, h5, h⟩
      · exact hO u hu h
      · exact hL u h4 h5 (LastRise.last h)
    obtain ⟨h4, h5⟩ := not_or.1 h3
    exact ⟨⟨not_lt.1 fun h => h4 ((L t h1 h2).way.out h), not_lt.1 h4⟩, not_lt.1 fun h => h5 ((L t h1 h2).way'.out h), not_lt.1 h5⟩
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun h => ⟨J s le_rfl h, L s le_rfl h, K.half, K.half'⟩
  | succ t ht ih =>
    intro h
    obtain ⟨-, i2, i3, i4⟩ := ih (by omega)
    have j1 := J t ht (by omega)
    have j2 := J (t + 1) (by omega) h
    have hl := hL t ht (by omega)
    have E := epochs_earlier h hE'
    exact ⟨j2, L (t + 1) (by omega) h, half_next O.symm hn hB0 (fun t ht => (hR t ht).symm) hN' E j1.symm j2.symm hl i2.sink i3, half_next O hn hB0 hR hN' E j1 j2 hl i2.sink i4⟩

/-- **The order of the calls lasts through all inner returns** of an open run without a last step: the nearest follower `ν` of a half is not called after another one of this half.
(`SevenLooseReturn.order_before_return` ends at the first good return.) -/
theorem order_through (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (hE : r.EpochsBetween (outEpochs N) T₁ T) (hL : ∀ t, s ≤ t → t < T → ¬ LastStep r α c t) (hs : s ≤ T₁) :
    ∃ ν ∈ halfOf (plc r α c s) b', (∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → far (plc r α c s) b' ν < far (plc r α c s) b' g) ∧
      ∀ u g t, s ≤ u → g ∈ halfOf (plc r α c s) b' → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hT := epochs_le hE
  have hE' : r.EpochsBetween (N + 2 + 1) T₁ T := by
    obtain ⟨u, E₁, E₂⟩ := epochs_add _ hE
    exact epochs_earlier (epochs_le E₁) E₂
  have P := kept_through D hn hF hH hN K hO hE hL
  have J := fun t h1 h2 => (P t h1 h2).1
  obtain ⟨ν, a, V, -⟩ := K.half'
  refine ⟨ν, V.mem, V.min, fun u g t h1 hg hne hC h2 h3 hν => ?_⟩
  have beside : ∀ v, s ≤ v → v ≤ T₁ → offs b' (plc r α c v l').1 < 0 → Beside r α c b b' l l' v v := fun v h1 h2 h v' h3 h4 => by
    obtain rfl : v' = v := by omega
    exact ⟨(J v' h1 h2).1.1, h⟩
  have hu : u ≤ T₁ := by omega
  obtain ⟨ν', a', V', K'⟩ := (P u h1 hu).2.2.2
  obtain ⟨hh, V₂⟩ := nearest_at (t' := u) D (J s le_rfl hs) (J u h1 hu) V
  obtain rfl : ν' = ν := by
    by_contra h
    exact lt_asymm (V'.min ν V₂.mem (Ne.symm h)) (V₂.min ν' V'.mem h)
  have hg' : g ∈ halfOf (plc r α c u) b' := by rw [hh]; exact hg
  have C := kept_of_call D hn (beside u h1 hu (called_inside O (by omega) (J u h1 hu) (hL u h1 (by omega)) hg' hC)) le_rfl V' hg' hne hC (K'.imp_left And.left)
  have key : ∀ v, u ≤ v → v ≤ t → KeptAt r α c b' l' ν' a' v := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact fun _ => C
    | succ v hv ih =>
      intro h
      exact kept_next O hn hB0 hR hN' (epochs_earlier (by omega) hE') (J v (by omega) (by omega)) (J (v + 1) (by omega) (by omega)) (hL v (by omega) (by omega))
        (P v (by omega) (by omega)).2.1.sink (nearest_at D (J u h1 hu) (J v (by omega) (by omega)) V').2 (ih (by omega))
  have Vt := (nearest_at (t' := t) D (J u h1 hu) (J t (by omega) h3.le) V').2
  exact SevenLooseHalves.kept_no_call D (beside t (by omega) h3.le (called_inside O (by omega) (J t (by omega) h3.le) (hL t (by omega) (by omega)) Vt.mem hν)) Vt le_rfl le_rfl
    (key t h2 le_rfl) hν

/-- **In every run from a frame with each leader inside or on its base column**: while the start is open and there is no last step, no leader goes outside, and the order of the calls in both halves lasts through all
inner returns, up to `outEpochs N` epochs before the end.  (`D.symm` gives the other half.) -/
theorem start_order_through (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hO : ∀ u ≤ T, ¬ Over r α c u)
    (hE : r.EpochsBetween (outEpochs N) T₁ T) (hL : ∀ t < T, ¬ LastStep r α c t) :
    (∀ t ≤ T₁, Indoors r α c b b' l l' t) ∧
      ∃ ν ∈ halfOf (plc r α c 0) b', (∀ g ∈ halfOf (plc r α c 0) b', g ≠ ν → far (plc r α c 0) b' ν < far (plc r α c 0) b' g) ∧
        ∀ u g t, g ∈ halfOf (plc r α c 0) b' → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
  have K := start_order D hn hF W
  refine ⟨fun t ht => (kept_through D hn hF hH hN K hO hE (fun t _ h => hL t h) t (Nat.zero_le t) ht).1, ?_⟩
  obtain ⟨ν, h1, h2, h3⟩ := order_through D hn hF hH hN K hO hE (fun t _ h => hL t h) (Nat.zero_le T₁)
  exact ⟨ν, h1, h2, fun u g t => h3 u g t (Nat.zero_le u)⟩

/-! ## The bound up to a last step -/

/-- **A halt at `t`**: all robots rest, all leaders are exactly on their base columns, and one of them looks and sees a final phase. -/
def Halt (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  tgt r α c t = plc r α c t ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
    ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a) Ξ

/-- From `s` to `T` no leader is outside or goes outside, and there is neither a last step nor a halt. -/
def Serving (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t ≤ T → Indoors r α c b b' l l' t ∧ ¬ LastStep r α c t ∧ ¬ Halt r α c t

theorem Serving.symm (J : Serving r α c b b' l l' s T) : Serving r α c b' b l' l s T := fun t h1 h2 => ⟨(J t h1 h2).1.symm, (J t h1 h2).2⟩

theorem Serving.mono (J : Serving r α c b b' l l' s T) (h : s ≤ u) (h' : T₁ ≤ T) : Serving r α c b b' l l' u T₁ := fun t h1 h2 => J t (by omega) (by omega)

/-- **A break of a leader inside or on its base column that does not go outside**: it is cut short, or it is a dive to `2 κ + 2` below all followers; and it changes the target. -/
theorem cut_base (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (hP : offs b' (plc r α c t l').1 ≤ 0)
    (hb : SevenLooseOver.Breaks r α c t l') (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    (SevenLooseCut.Fall (δ / α) (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 ∨
      ∃ W, SevenLooseBreak.Least r α c t W ∧ (tgt r α c (t + 1) l').2 = W - 2 * (palette w.1.col).card - 2) ∧ tgt r α c (t + 1) l' ≠ plc r α c t l' := by
  have hρ := O.duo.step_pos
  have := epochs_le hE
  rcases O.break_leg (by omega) hb (by linarith) with h | ⟨-, -, W, hW, h3⟩ | h
  · exact (O.finished_end hB0 hR hb.1 hb.2.2.1 hb.2.1 h hN hE).elim
  · exact ⟨.inr ⟨W, hW, h3⟩, fun h4 => O.finished_end hB0 hR hb.1 hb.2.2.1 hb.2.1 (.inr ⟨W, hW, .inl (by rw [← h4, h3])⟩) hN hE⟩
  · rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨.inl ⟨by rw [h1], by linarith, .inl (by linarith)⟩, fun h => by rw [h] at h2; linarith⟩
    · exact ⟨.inl ⟨by linarith, h1.le, .inr (by linarith)⟩, fun h => by rw [h] at h2; linarith⟩

/-- **The rank of the leader `l'` in a run** while the followers rest, inner returns included. -/
theorem rank_in (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (J : Serving r α c b b' l l' s T)
    (R : SevenLooseCut.Rest r α c s T) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hs : s ≤ T₁) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) :
    ∃ Φ : ℕ → ℕ, (∀ t, s ≤ t → t ≤ T₁ → Φ t ≤ 2 * SevenLooseCut.rounds w.1.n (palette w.1.col).card (δ / α) B + 1) ∧
      ∀ t, s ≤ t → t < T₁ → (tgt r α c (t + 1) l' = tgt r α c t l' ∧ Φ (t + 1) = Φ t) ∨ Φ (t + 1) < Φ t := by
  have D := O.duo
  have hρ := D.step_pos
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hT := epochs_le hE
  have h₀ := team_le D ((J s le_rfl (by omega)).1.all D)
  have hb := (D.lead' s).1
  have F := fan_of h₀ D.even hn hb D.b0'
  obtain ⟨g₀, hg₀⟩ := SevenSpan.inner_ex D.n5 (D.cells s)
  obtain ⟨Φ, hΦ1, hΦ2⟩ := rank_home F (fun g => (plc r α c s g).2) (C := 3 * (w.1.n : ℝ) / 2) (lo := (plc r α c s g₀).2 - (palette w.1.col).card - 1)
    (hi := (plc r α c s g₀).2 + B) hρ (by have : (6 : ℝ) ≤ w.1.n := by exact_mod_cast hn
                                          linarith) (fun g hg => (sig_num h₀ D.even hb D.b0' hg).1.2.2.2)
  -- a pending target is a later place
  have good : ∀ t, s ≤ t → t ≤ T₁ → 0 ≤ -offs b' (tgt r α c t l').1 ∧ -offs b' (tgt r α c t l').1 ≤ 1 / 3 ∧ (tgt r α c t l').2 ≤ (plc r α c s g₀).2 + B ∧
      (plc r α c s g₀).2 - (palette w.1.col).card - 1 ≤ (tgt r α c t l').2 := by
    intro t h1 h2
    obtain ⟨u, E, hE'⟩ := epochs_earlier h2 hE
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := SevenLooseCut.next_look D E l'
    have h3 := epochs_le hE'
    obtain ⟨r1, r2⟩ := R v (by omega) (by omega) g₀ (D.inner v hg₀)
    rw [← v4]
    refine ⟨by linarith [(J v (by omega) (by omega)).1.2.1], by linarith [(SevenCalledBack.lead_offs (D.lead' v) D.b0').1], ?_, not_lt.1 fun h => ?_⟩
    · rw [← r2]; exact ((hR v (by omega)).2 g₀ (D.inner v hg₀)).1.1
    · refine (O.lost_end hB0 hR (D.inner 0 hg₀) (s := v) (.inr (SevenLooseBreak.deep_iff.2 ?_)) hN (epochs_earlier v2.le hE')).elim
      rw [v5, ← v4, r1, r2]
      exact ⟨⟨h.le, h.le⟩, h.le, h.le⟩
  refine ⟨fun t => Φ (-offs b' (tgt r α c t l').1) (tgt r α c t l').2, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := good t h1 h2
    refine (hΦ1 _ _ a1 a2 a3).trans (le_of_eq ?_)
    unfold SevenLooseCut.rounds
    rw [show (plc r α c s g₀).2 + B - ((plc r α c s g₀).2 - (palette w.1.col).card - 1) + 3 * (w.1.n : ℝ) / 2 = B + (palette w.1.col).card + 1 + 3 * w.1.n / 2 by ring]
  rcases D.one t l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e1, -, hT'⟩
  · exact .inl ⟨e2, by simp only [e2]⟩
  by_cases hz : tgt r α c (t + 1) l' = plc r α c t l'
  · have e2 := hz.trans e1.symm
    exact .inl ⟨e2, by simp only [e2]⟩
  right
  obtain ⟨a1, a2, a3, -⟩ := good t h1 h2.le
  obtain ⟨c1, -, -, c4⟩ := good (t + 1) (by omega) h2
  obtain ⟨Jt, hL, -⟩ := J t h1 (by omega : t ≤ T)
  have hin := Jt.all D
  have ht := team_le D hin
  have hfix : ∀ g ∈ halfOf (plc r α c s) b', plc r α c t g = plc r α c s g := fun g hg => by
    have hg' : Inner w.1.n (plc r α c s g).1 := fun β hβ hw => h₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1
    exact (R t h1 (by omega) g (D.inner t hg')).2
  refine hΦ2 _ _ _ _ a1 a2 a3 c1 c4 ?_
  rw [e1]
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · rcases Jt.2.1.lt_or_eq with hP | hP
    · exact .inl ⟨by linarith, SevenLooseCut.ride_of h₀ ht D.even (D.lead' t) D.b0' hρ hT' hS hin hP hz fun g hg => congrArg Prod.snd (hfix g hg).symm⟩
    · have hx : (plc r α c t l').1 = b' := SevenOver.offs_zero hP
      have G := out_of ht (D.cells t) hn D.even (D.lead' t) D.b0' hρ hT' hS hin hx hz fun h1 => hL (.inr ⟨b', l', D.lead' t, hx, hl, hS, hz, h1⟩)
      have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s) b' := by ext g; rw [same_half h₀ ht, mem_half]
      rw [hh] at G
      refine .inr (.inr ⟨by rw [hP, neg_zero], G.same fun g hg => ?_⟩)
      have e3 := congrArg Prod.fst (hfix g hg)
      exact ⟨(sigNum_eq e3).2, (sigNum_eq e3).1, by unfold far; rw [e3], congrArg Prod.snd (hfix g hg)⟩
  · have hb' : SevenLooseOver.Breaks r α c t l' := ⟨hl, hS, SevenLooseOver.no_home hin D.even D.n5, O.no_wait (by omega)⟩
    rcases (cut_base O hB0 hR Jt.2.1 hb' hN (epochs_earlier (by omega) hE)).1 with h | ⟨W, hW, h⟩
    · exact .inr (.inl h)
    · have h3 := hW.2 g₀ (D.inner t hg₀)
      rw [(R t h1 (by omega) g₀ (D.inner t hg₀)).2] at h3
      linarith

/-- **A leader that looks while all robots rest gets a new target**, if it is off its base column or both leaders are on theirs; else the start is over, or there is a halt. -/
theorem turn_ne (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (J : Indoors r α c b b' l l' t)
    (hH : ¬ Halt r α c t) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T)
    (h0 : tgt r α c t = plc r α c t) (hl : r.Looks t l') (hx : (plc r α c t l').1 ≠ b' ∨ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) :
    tgt r α c (t + 1) l' ≠ plc r α c t l' := by
  have D := O.duo
  have ht : t ≤ T := by have := epochs_le hE; omega
  have hin := J.all D
  by_cases hS : Snd w.1.col (plc r α c t) l'
  swap
  · exact (cut_base O hB0 hR J.2.1 ⟨hl, hS, SevenLooseOver.no_home hin D.even D.n5, O.no_wait ht⟩ hN hE).2
  exfalso
  rcases hx with hx | hx
  · have Q : SevenLooseOver.Quiet r α c t t := ⟨fun _ q _ => congrFun h0 q, fun u hu hut => by omega⟩
    rcases SevenLooseOver.over_of_view D.symm hn Q h0 le_rfl hx (D.lead' t) hS with h | ⟨h, -⟩
    · exact O.opn t ht h
    · have h1 := D.lead' t
      rw [h] at h1
      exact D.ne (wide_unique D.n5 (D.lead t).1 h1.1 (D.lead t).2 h1.2)
  obtain ⟨a, ha, -, X, hX | hX⟩ := hS
  · have tm := team_le D hin
    obtain ⟨S, OO⟩ := SevenSeenService.serve_of tm (D.lead' t) hX
    have hO : Service.InOrder w.1.col (plc r α c t) (tgt r α c t) X := by rw [h0]; exact ⟨.inl ⟨S, OO⟩, SevenSeenService.serve_notLow tm S⟩
    exact O.opn t ht (.inl ((Service.clean_iff D.n5 D.two w.2.2.2).2 ⟨(D.stay t).framed, fun β q hq => tm.lead_near hq, X, hO⟩))
  · exact hH ⟨h0, hx, b', l', D.lead' t, hl, a, ha, X, hX⟩

/-- **In two epochs a leader gets a new target**, if the followers rest. -/
theorem moves_in (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (J : Serving r α c b b' l l' s T)
    (R : SevenLooseCut.Rest r α c s T) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) {v : ℕ} (E₁ : r.Epoch s u) (E₂ : r.Epoch u v)
    (hE : r.EpochsBetween (N + 2 + 1) v T) : ∃ t, s ≤ t ∧ t < v ∧ (tgt r α c (t + 1) l ≠ tgt r α c t l ∨ tgt r α c (t + 1) l' ≠ tgt r α c t l') := by
  have D := O.duo
  by_contra hno
  push Not at hno
  have h1 := E₁.1
  have h2 := E₂.1
  have h3 := epochs_le hE
  have stop : ∀ p, (∀ t, s ≤ t → t < v → tgt r α c (t + 1) p = tgt r α c t p) → ∀ t, u ≤ t → t ≤ v → tgt r α c t p = plc r α c t p := fun p hp t t1 t2 => by
    obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E₁ p
    exact (SevenLooseCut.rest_on D (T := v) (D.look q3).1 (fun t t1 t2 hl => by rw [hp t (by omega) (by omega), (D.look hl).1]) t (by omega) t2).1
  have hrest : ∀ t, u ≤ t → t ≤ v → tgt r α c t = plc r α c t := fun t t1 t2 => funext fun j => by
    rcases Settle.inner_or D.n5 (D.cells t) j with hj | ⟨β, hj⟩
    · exact (R t (by omega) (by omega) j hj).1
    · rcases D.third hj with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact stop _ (fun t t1 t2 => (hno t t1 t2).1) t t1 t2
      · exact stop _ (fun t t1 t2 => (hno t t1 t2).2) t t1 t2
  obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E₂ l
  obtain ⟨q', q1', q2', q3'⟩ := SevenSeenService.Sys.look_in E₂ l'
  obtain ⟨j1, -, j3⟩ := J q (by omega) (by omega)
  obtain ⟨j1', -, j3'⟩ := J q' (by omega) (by omega)
  have k : ∀ (_ : (plc r α c q l).1 ≠ b ∨ ∀ β p, Leads (plc r α c q) β p → (plc r α c q p).1 = β), False := fun h =>
    turn_ne O.symm hn hB0 (fun t ht => (hR t ht).symm) j1.symm j3 hN (epochs_earlier (by omega) hE) (hrest q q1 q2.le) q3 h
      (((hno q (by omega) q2).1).trans (D.look q3).1)
  have hx : (plc r α c q l).1 = b := not_not.1 fun h => k (.inl h)
  have hx' : (plc r α c q' l').1 = b' := not_not.1 fun h =>
    turn_ne O hn hB0 hR j1' j3' hN (epochs_earlier (by omega) hE) (hrest q' q1' q2'.le) q3' (.inl h) (((hno q' (by omega) q2').2).trans (D.look q3').1)
  -- `l'` has the same place at both times
  have same : ∀ t, u ≤ t → t ≤ v → plc r α c t l' = plc r α c u l' := fun t t1 t2 =>
    (SevenLooseCut.rest_on D (T := v) (congrFun (hrest u le_rfl h2) l') (fun t t1 t2 hl => by rw [(hno t (by omega) t2).2, (D.look hl).1]) t t1 t2).2
  refine k (.inr fun β p hp => ?_)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · rw [same q q1 q2.le, ← same q' q1' q2'.le]; exact hx'

/-- The number of epochs in which a follower is called, inner returns included. -/
def spanIn (n κ : ℕ) (ρ H : ℝ) (N : ℕ) : ℕ := 2 * (2 * (2 * SevenLooseCut.rounds n κ ρ (H + 4 * κ + 5) + 1) + 1) + (N + 2 + 1) + 1

/-- **Resting followers do not keep a start open**, inner returns included. -/
theorem rest_end_in (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (J : Serving r α c b b' l l' s T)
    (R : SevenLooseCut.Rest r α c s T) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (2 * (2 * (2 * SevenLooseCut.rounds w.1.n (palette w.1.col).card (δ / α) B + 1) + 1) + (N + 2 + 1)) s T) : False := by
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hs := epochs_le E₁
  have hT := epochs_le E₂
  obtain ⟨Φ', a1, a2⟩ := rank_in O hn hB0 hR J R hN hs E₂
  obtain ⟨Φ, c1, c2⟩ := rank_in O.symm hn hB0 (fun t ht => (hR t ht).symm) J.symm R hN hs E₂
  have mono : ∀ a, s ≤ a → ∀ t, a ≤ t → t ≤ T₁ → Φ t + Φ' t ≤ Φ a + Φ' a := by
    intro a ha t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih =>
      intro h1
      have := ih (by omega)
      rcases a2 t (by omega) (by omega) with ⟨-, h2⟩ | h2 <;> rcases c2 t (by omega) (by omega) with ⟨-, h3⟩ | h3 <;> omega
  have key : ∀ k a, s ≤ a → Φ a + Φ' a ≤ k → r.EpochsBetween (2 * (k + 1)) a T₁ → False := by
    intro k
    induction k with
    | zero =>
      intro a ha h1 hE'
      obtain ⟨u, E, v, E', hv⟩ := hE'
      have hv := epochs_le hv
      obtain ⟨t, t1, t2, h2⟩ := moves_in O hn hB0 hR (J.mono ha le_rfl) (fun t h1 h2 g hg => by
        obtain ⟨q1, q2⟩ := R t (by omega) h2 g hg
        exact ⟨q1, q2.trans (R a ha (by omega) g (O.duo.inner a hg)).2.symm⟩) hN E E' (epochs_earlier hv E₂)
      have h3 := mono a ha t t1 (by omega)
      rcases a2 t (by omega) (by omega) with ⟨h4, -⟩ | h4 <;> rcases c2 t (by omega) (by omega) with ⟨h5, -⟩ | h5
      · exact h2.elim (fun h => h h5) fun h => h h4
      all_goals omega
    | succ k ih =>
      intro a ha h1 hE'
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 by ring] at hE'
      obtain ⟨u, E, v, E', hv⟩ := hE'
      have hv' := epochs_le hv
      obtain ⟨t, t1, t2, h2⟩ := moves_in O hn hB0 hR (J.mono ha le_rfl) (fun t h1 h2 g hg => by
        obtain ⟨q1, q2⟩ := R t (by omega) h2 g hg
        exact ⟨q1, q2.trans (R a ha (by omega) g (O.duo.inner a hg)).2.symm⟩) hN E E' (epochs_earlier hv' E₂)
      have h3 := mono a ha t t1 (by omega)
      refine ih (t + 1) (by omega) ?_ (epochs_earlier (by omega) hv)
      rcases a2 t (by omega) (by omega) with ⟨h4, h6⟩ | h4 <;> rcases c2 t (by omega) (by omega) with ⟨h5, h7⟩ | h5
      · exact (h2.elim (fun h => h h5) fun h => h h4).elim
      all_goals omega
  exact key _ s le_rfl (by have := a1 s le_rfl hs; have := c1 s le_rfl hs; omega) E₁

/-- **Within `spanIn` epochs some follower gets a new target.** -/
theorem call_ex (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (J : Serving r α c b b' l l' s T)
    (hE : r.EpochsBetween (spanIn w.1.n (palette w.1.col).card (δ / α) H N) s T) : ∃ t g, s ≤ t ∧ t < T ∧ SevenLooseCut.Called r α c t g := by
  by_contra hc
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hH
  obtain ⟨u, E, hE⟩ := hE
  have h1 := E.1
  have h2 := epochs_le hE
  have still : ∀ t g, s ≤ t → t < T → Inner w.1.n (plc r α c t g).1 → r.Looks t g → tgt r α c (t + 1) g = plc r α c t g := fun t g t1 t2 hg hl => by
    by_contra h; exact hc ⟨t, g, t1, t2, hg, hl, h⟩
  refine rest_end_in O hn hB0 hR (J.mono h1 le_rfl) (fun t t1 t2 g hg => ?_) (by linarith) hE
  obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E g
  have key := SevenLooseCut.rest_on D (T := T) (D.look q3).1 fun t t1 t2 hl => still t g (by omega) t2 (D.inner t hg) hl
  exact ⟨(key t (by omega) t2).1, (key t (by omega) t2).2.trans (key u q2.le (by omega)).2.symm⟩

/-- The number of epochs in which all followers of one half are called. -/
def blockIn (n κ : ℕ) (ρ H : ℝ) (N : ℕ) : ℕ := (SevenLooseCut.calls n κ ρ + 1) * spanIn n κ ρ H N + 1

/-- **Within `blockIn` epochs every follower of some half gets a new target**, inner returns included. -/
theorem all_called (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (J : Serving r α c b b' l l' s T)
    (hE : r.EpochsBetween (blockIn w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    ∃ β, (β = b ∨ β = b') ∧ ∀ g, Inner w.1.n (plc r α c s g).1 → Own β (plc r α c s g).1 → ∃ t, s ≤ t ∧ t < T ∧ SevenLooseCut.Called r α c t g := by
  by_contra hc
  have D := O.duo
  push Not at hc
  obtain ⟨f, hf, of, cf⟩ := hc b (.inl rfl)
  obtain ⟨f', hf', of', cf'⟩ := hc b' (.inr rfl)
  have hρ := D.step_pos
  obtain ⟨u, E, hE⟩ := hE
  have h1 := E.1
  have h2 := epochs_le hE
  have wait : ∀ q, Inner w.1.n (plc r α c s q).1 → (∀ t, s ≤ t → t < T → ¬ SevenLooseCut.Called r α c t q) → ∀ t, u ≤ t → t ≤ T → plc r α c t q = plc r α c u q :=
    fun q hq hk => by
      obtain ⟨τ, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E q
      have key := SevenLooseCut.rest_on D (T := T) (D.look q3).1 fun t t1 t2 hl => by
        by_contra h; exact hk t (by omega) t2 ⟨D.inner t hq, hl, h⟩
      exact fun t t1 t2 => (key t (by omega) t2).2.trans (key u q2.le h2).2.symm
  have wf := wait f hf cf
  have wf' := wait f' hf' cf'
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Fin w.1.n → ℕ, Λ = fun t g => if Own b (plc r α c s g).1 then
      SevenLooseCut.left (palette w.1.col).card (δ / α) (plc r α c u f).2 (below w.1.col f) (tgt r α c t g).2 else
      SevenLooseCut.left (palette w.1.col).card (δ / α) (plc r α c u f').2 (below w.1.col f') (tgt r α c t g).2 := ⟨_, rfl⟩
  have hbel : ∀ q, 0 ≤ below w.1.col q ∧ below w.1.col q ≤ (palette w.1.col).card + 1 / 2 := fun q => by
    have : (rk (palette w.1.col) (w.1.col q) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := Nat.cast_nonneg _
    unfold SevenSeenService.below; constructor <;> linarith
  -- one event
  have ev : ∀ t, u ≤ t → t < T → ∀ g, Inner w.1.n (plc r α c s g).1 → Λ (t + 1) g ≤ Λ t g ∧ (SevenLooseCut.Called r α c t g → Λ (t + 1) g < Λ t g) := by
    intro t t1 t2 g hg
    have hgt := D.inner t hg
    rcases D.one t g with ⟨β, -, -, -, e2⟩ | ⟨hl, e1, -, hT⟩
    · have : Λ (t + 1) g = Λ t g := by rw [hΛ]; simp only [e2]
      refine ⟨this.le, fun h => absurd ?_ h.2.2⟩
      rw [e2]; exact (D.look h.2.1).1
    by_cases hz : tgt r α c (t + 1) g = plc r α c t g
    · have : Λ (t + 1) g = Λ t g := by rw [hΛ]; simp only [hz, e1]
      exact ⟨this.le, fun h => absurd hz h.2.2⟩
    have hcal : SevenLooseCut.Called r α c t g := ⟨hgt, hl, hz⟩
    obtain ⟨Jt, hL, -⟩ := J t (by omega) t2.le
    have hin := Jt.all D
    have tm := team_le D hin
    have hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β := by
      by_contra h
      push Not at h
      exact hL (.inl ⟨g, hcal, h⟩)
    have ff : ∀ {q}, Inner w.1.n (plc r α c t q).1 → Foll w.1.n (plc r α c t q).1 := fun hq => hq.foll
    have hcol : (tgt r α c (t + 1) g).1 = (plc r α c t g).1 := by
      have k1 := Settle.inner_at D.n5 (D.cells t) hgt
      have hcy : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
      rw [Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells t) hcy hgt), k1]
    obtain ⟨β, p, hp, hown, X, k, k1, k2, hoth, m1, m2, m3, m4⟩ := call_off tm D.even hρ hin hoff (ff hgt) hT hz hcol
    have own_s : ∀ β q, Inner w.1.n (plc r α c s q).1 → (Own β (plc r α c t q).1 ↔ Own β (plc r α c s q).1) := fun β q hq => by rw [D.column t hq]
    have hlt : Λ (t + 1) g < Λ t g := by
      rw [hΛ]
      simp only
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have o1 := (own_s _ g hg).1 hown
        rw [ite_eq_left o1, ite_eq_left o1, e1]
        have hfg : f ≠ g := fun h => cf t (by omega) t2 (h ▸ hcal)
        have h3 := hoth f (ff (D.inner t hf)) ((own_s _ f hf).2 of) hfg
        rw [wf t t1 t2.le] at h3
        exact SevenLooseCut.left_lt hρ (hbel f) h3 k1 k2 m1 m2 m3 m4
      · have o1 := (own_s _ g hg).1 hown
        have o2 : ¬ Own b (plc r α c s g).1 := fun h => D.ne (own_unique (D.lead s).1 (D.lead' s).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells s) hg⟩ h o1)
        rw [ite_eq_right o2, ite_eq_right o2, e1]
        have hfg : f' ≠ g := fun h => cf' t (by omega) t2 (h ▸ hcal)
        have h3 := hoth f' (ff (D.inner t hf')) ((own_s _ f' hf').2 of') hfg
        rw [wf' t t1 t2.le] at h3
        exact SevenLooseCut.left_lt hρ (hbel f') h3 k1 k2 m1 m2 m3 m4
    exact ⟨hlt.le, fun _ => hlt⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin w.1.n), I = Finset.univ.filter fun g => Inner w.1.n (plc r α c s g).1 := ⟨_, rfl⟩
  have mI : ∀ {g}, g ∈ I ↔ Inner w.1.n (plc r α c s g).1 := by rw [hI]; simp
  have mono : ∀ a, u ≤ a → ∀ t, a ≤ t → t ≤ T → ∑ g ∈ I, Λ t g ≤ ∑ g ∈ I, Λ a g := by
    intro a ha t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h3 => (Finset.sum_le_sum fun g hg => (ev t (by omega) (by omega) g (mI.1 hg)).1).trans (ih (by omega))
  have key : ∀ k a, u ≤ a → ∑ g ∈ I, Λ a g ≤ k → r.EpochsBetween ((k + 1) * spanIn w.1.n (palette w.1.col).card (δ / α) H N) a T → False := by
    have step : ∀ a T', u ≤ a → T' ≤ T → r.EpochsBetween (spanIn w.1.n (palette w.1.col).card (δ / α) H N) a T' → ∃ t, a ≤ t ∧ t < T' ∧ ∑ g ∈ I, Λ (t + 1) g < ∑ g ∈ I, Λ a g := by
      intro a T' ha hT' hE'
      obtain ⟨t, g, t1, t2, hcal⟩ := call_ex ⟨D, O.frame, fun t ht => O.opn t (by omega)⟩ hn hH hN (J.mono (by omega) hT') hE'
      have hg := D.inner s hcal.1
      exact ⟨t, t1, t2, (Finset.sum_lt_sum (fun g hg => (ev t (by omega) (by omega) g (mI.1 hg)).1) ⟨g, mI.2 hg, (ev t (by omega) (by omega) g hg).2 hcal⟩).trans_le
        (mono a ha t t1 (by omega))⟩
    intro k
    induction k with
    | zero =>
      intro a ha h3 hE'
      rw [zero_add, one_mul] at hE'
      obtain ⟨t, -, -, h4⟩ := step a T ha le_rfl hE'
      omega
    | succ k ih =>
      intro a ha h3 hE'
      rw [show (k + 1 + 1) * spanIn w.1.n (palette w.1.col).card (δ / α) H N = spanIn w.1.n (palette w.1.col).card (δ / α) H N +
        (k + 1) * spanIn w.1.n (palette w.1.col).card (δ / α) H N by ring] at hE'
      obtain ⟨T', F₁, F₂⟩ := epochs_add _ hE'
      obtain ⟨t, t1, t2, h4⟩ := step a T' ha (epochs_le F₂) F₁
      exact ih (t + 1) (by omega) (by omega) (epochs_earlier (by omega) F₂)
  refine key _ u le_rfl ?_ hE
  calc ∑ g ∈ I, Λ u g ≤ ∑ _g ∈ I, (Service.need (δ / α) (2 * (palette w.1.col).card + 1) + 2 * (palette w.1.col).card) := Finset.sum_le_sum fun g _ => by
        rw [hΛ]; simp only; split_ifs <;> exact SevenLooseCut.left_le hρ _ _ _
    _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ I).trans (by simp))

/-- The number of epochs until the start is over or its last phase begins. -/
def boundLast (n κ : ℕ) (ρ H : ℝ) (N : ℕ) : ℕ := 3 * blockIn n κ ρ H N + outEpochs N

/-- **The bound with any number of inner returns**: every even team of at least six robots, from any time `s` with `LooseOrder`: within `boundLast` epochs the start is
over, or there is a last step, or a halt. -/
theorem over_or_last (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (boundLast w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t < T ∧ (LastStep r α c t ∨ Halt r α c t) := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have hO' : ∀ u ≤ T, ¬ Over r α c u := fun t ht h => hO ⟨t, ht, h⟩
  unfold boundLast at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  generalize hM : blockIn w.1.n (palette w.1.col).card (δ / α) H N = M at E₁
  rw [show 3 * M = M + (M + M) by ring] at E₁
  obtain ⟨u₁, F₁, E₁⟩ := epochs_add _ E₁
  obtain ⟨u₂, F₂, F₃⟩ := epochs_add _ E₁
  have g1 := epochs_le F₁
  have g2 := epochs_le F₂
  have g3 := epochs_le F₃
  have g4 := epochs_le E₂
  have g5 : T₁ < T := by
    obtain ⟨v, E, h⟩ := E₂
    have := E.1
    have := epochs_le h
    obtain ⟨q, _, _, _⟩ := SevenSeenService.Sys.look_in E l
    omega
  have hL : ∀ t, s ≤ t → t < T → ¬ LastStep r α c t := fun t h1 h2 h => hx ⟨t, h1, h2, .inl h⟩
  have P := kept_through D hn hF hH hN K hO' E₂ hL
  have J : Serving r α c b b' l l' s T₁ := fun t h1 h2 => ⟨(P t h1 h2).1, hL t h1 (by omega), fun h => hx ⟨t, h1, by omega, .inr h⟩⟩
  have tm := team_le D ((P s le_rfl (by omega)).1.all D)
  have inn : ∀ {β g}, g ∈ halfOf (plc r α c s) β → Inner w.1.n (plc r α c s g).1 := fun hg β hβ hw => tm.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1
  -- in each block one half is fully called
  have block : ∀ a z, s ≤ a → a ≤ z → z ≤ T₁ → r.EpochsBetween M a z →
      ∃ β, (β = b ∨ β = b') ∧ ∀ g ∈ halfOf (plc r α c s) β, ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g := by
    intro a z h1 h2 h3 hE'
    rw [← hM] at hE'
    obtain ⟨β, hβ, h⟩ := all_called ⟨D, hF, fun t ht => hO' t (by omega)⟩ hn hH hN (J.mono h1 h3) hE'
    refine ⟨β, hβ, fun g hg => h g (D.inner a (inn hg)) ?_⟩
    rw [D.column a (inn hg)]; exact (mem_half.1 hg).2
  have two : ∀ β, Base w.1.n β → ∀ ν, ∃ q ∈ halfOf (plc r α c s) β, q ≠ ν := fun β hβ ν => by
    obtain ⟨ν₁, a₁, V₁, q₁, hq₁, hne⟩ := nearest_ex tm (D.cells s) hn D.even hβ
    by_cases h : q₁ = ν
    · exact ⟨ν₁, V₁.mem, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨q₁, hq₁, h⟩
  -- the same half cannot be fully called twice
  have one : ∀ β, (β = b ∨ β = b') → ∀ a z a' z', s ≤ a → z ≤ a' → z' ≤ T₁ → (∀ g ∈ halfOf (plc r α c s) β, ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g) →
      (∀ g ∈ halfOf (plc r α c s) β, ∃ t, a' ≤ t ∧ t < z' ∧ SevenLooseCut.Called r α c t g) → False := by
    intro β hβ a z a' z' h1 h2 h3 h4 h5
    obtain ⟨ν, hν, ⟨q, hq, hne⟩, hk⟩ : ∃ ν ∈ halfOf (plc r α c s) β, (∃ q ∈ halfOf (plc r α c s) β, q ≠ ν) ∧
        ∀ u g t, s ≤ u → g ∈ halfOf (plc r α c s) β → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
      rcases hβ with rfl | rfl
      · have hH' : Low r α c H l' l := by
          exact hH.symm
        obtain ⟨ν, hν, -, h⟩ := order_through D.symm hn hF hH' hN K.symm hO' E₂ hL (by omega)
        exact ⟨ν, hν, two _ (D.lead s).1 ν, h⟩
      · obtain ⟨ν, hν, -, h⟩ := order_through D hn hF hH hN K hO' E₂ hL (by omega)
        exact ⟨ν, hν, two _ (D.lead' s).1 ν, h⟩
    obtain ⟨t, t1, t2, t3⟩ := h4 q hq
    obtain ⟨t', t1', t2', t3'⟩ := h5 ν hν
    exact hk t q t' (by omega) hq hne t3 (by omega) (by omega) t3'
  obtain ⟨β₁, k1, c1⟩ := block s u₁ le_rfl g1 (by omega) F₁
  obtain ⟨β₂, k2, c2⟩ := block u₁ u₂ g1 g2 (by omega) F₂
  obtain ⟨β₃, k3, c3⟩ := block u₂ T₁ (by omega) g3 le_rfl F₃
  by_cases h12 : β₁ = β₂
  · subst h12; exact one β₁ k1 _ _ _ _ le_rfl le_rfl (by omega) c1 c2
  by_cases h23 : β₂ = β₃
  · subst h23; exact one β₂ k2 _ _ _ _ g1 le_rfl le_rfl c2 c3
  have h13 : β₁ = β₃ := by
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> rcases k3 with rfl | rfl <;> first
      | rfl
      | exact absurd rfl h12
      | exact absurd rfl h23
  subst h13
  exact one β₁ k1 _ _ _ _ le_rfl g2 le_rfl c1 c3

/-- **From a frame with each leader inside or exactly on its base column**: within `boundLast` epochs the start is over, or its last phase begins (a last step or a halt), whatever the number of inner returns before. -/
theorem start_over_or_last (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (boundLast w.1.n (palette w.1.col).card (δ / α) H N) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t < T, LastStep r α c t ∨ Halt r α c t :=
  (over_or_last D hn hF hH hN (start_order D hn hF W) hE).imp_right fun ⟨t, _, h1, h2⟩ => ⟨t, h1, h2⟩

end runs

end order

section rise

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn)
open SevenCalls (Even)
open SevenRowGroups (ne_zero on_col foll_far sig_point Fol Shows fol_iff at_col shows_lead offs_base)
open SevenRowsNear (foll_of shown)
open SevenPoor (In one_height called_step)
open SevenNotRich (points framed_points team)
open SevenLooseReturn (LastRise)
open SevenLooseRun (st five6 odd6 Ends cells6 leads0 leads5 base6 baseL baseR c_1 c_2 c_3 c_4 in_l in_r fol6 cell_f cell_l cell_r c₁ s₁ sig_4 upd part_one part_out vis init look_ext move_ext
  fair_run even_run r1 r2 offs_l Stand)

/-! ## A last signal that lifts a follower, from a frame with both leaders inside -/

section six

/-- The colours: from the left base to the right one `0, 1, 1, 0, 0, 1`; the rank of `0` is `1` and the rank of `1` is `2`. -/
def hue : Fin 6 → Fin 2 := ![0, 1, 1, 0, 0, 1]

theorem two_hues : ∃ i j : Fin 6, hue i ≠ hue j := by decide
theorem twice : ∀ i : Fin 6, ∃ j, j ≠ i ∧ hue j = hue i := by decide
theorem pal : palette hue = Finset.univ := by unfold palette; decide
theorem card6 : (palette hue).card = 2 := by rw [pal]; rfl
theorem rk0 : rk (palette hue) 0 = 1 := by rw [pal]; unfold rk; decide
theorem rk1 : rk (palette hue) 1 = 2 := by rw [pal]; unfold rk; decide
theorem mem6 (a : Fin 2) : a ∈ palette hue := by rw [pal]; exact Finset.mem_univ a

/-- The left leader at the start: on the signal point that calls follower `1` to its own row under `0`. -/
def A : ℝ × ℝ := (-(5 / 2) + √3 / 6, -(1 / 6))
/-- The right leader at the start: on the signal point that calls follower `4` to the row of rank `2` under `0`, the wrong one. -/
def B : ℝ × ℝ := (5 / 2 - √3 / 6, -(1 / 6))
/-- The right leader on the signal ray of follower `3` for its own row. -/
def D : ℝ × ℝ := (5 / 2 - 1 / 6, -(1 / 6))
/-- The leaders exactly on their base columns at `0`. -/
def hL : ℝ × ℝ := (-(5 / 2), 0)
@[inherit_doc hL] def hR : ℝ × ℝ := (5 / 2, 0)

/-- The places: only the leaders and follower `4` change. -/
abbrev pos (L R : ℝ × ℝ) (a : ℝ) : Fin 6 → ℝ × ℝ := st L R (-(5 / 2)) (-(5 / 2)) (-(3 / 2)) a

/-- **The start**, all robots idle, both leaders inside. -/
abbrev first : Fin 6 → ℝ × ℝ := pos A B 0

theorem q3 : (17 / 10 < √3 ∧ √3 < 9 / 5) ∧ (7 / 5 < √2 ∧ √2 < 3 / 2) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have := Real.sqrt_nonneg 3
  have := Real.sqrt_nonneg 2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem sig1 (X : ℝ) : sig 6 2 (-(5 / 2)) X (-(3 / 2)) 2 = (-(5 / 2) + √3 / 6, X - 1 / 6) := by
  have h : ang 6 2 (-(5 / 2)) (-(3 / 2)) 2 = Real.pi / 6 := by
    unfold ang; rw [show (-(3 / 2) - -(5 / 2) : ℝ) = 1 by norm_num, abs_one]; push_cast; ring
  unfold sig; rw [h, show (-(3 / 2) - -(5 / 2) : ℝ) = 1 by norm_num, Real.sign_one, Real.cos_pi_div_six, Real.sin_pi_div_six]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem sig4 (X : ℝ) : sig 6 2 (5 / 2) X (3 / 2) 2 = (5 / 2 - √3 / 6, X - 1 / 6) := by
  have h : ang 6 2 (5 / 2) (3 / 2) 2 = Real.pi / 6 := by
    unfold ang; rw [show (3 / 2 - 5 / 2 : ℝ) = -1 by norm_num, abs_neg, abs_one]; push_cast; ring
  unfold sig; rw [h, show (3 / 2 - 5 / 2 : ℝ) = -1 by norm_num, Real.sign_neg, Real.sign_one, Real.cos_pi_div_six, Real.sin_pi_div_six]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem sig3 (X : ℝ) : sig 6 2 (5 / 2) X (1 / 2) 1 = (5 / 2 - √2 / 6, X - √2 / 6) := by
  have h : ang 6 2 (5 / 2) (1 / 2) 1 = Real.pi / 4 := by
    unfold ang; rw [show (1 / 2 - 5 / 2 : ℝ) = -2 by norm_num, abs_of_neg (by norm_num)]; push_cast; ring
  unfold sig; rw [h, show (1 / 2 - 5 / 2 : ℝ) = -2 by norm_num, Real.sign_of_neg (by norm_num), Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

variable {L R : ℝ × ℝ} {a v Ξ : ℝ} {S Q : GridView 2} {s : ℝ × ℝ} {j : Fin 6}

/-- The left leader is on its signal point or at home. -/
def LeftOk (L : ℝ × ℝ) : Prop := L = A ∨ L = hL
/-- The right leader is on the ray of follower `3` or at home. -/
def RightOk (R : ℝ × ℝ) : Prop := R = D ∨ R = hR

theorem left_ok (h : LeftOk L) : -(5 / 2) ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := q3
  rcases h with rfl | rfl
  · unfold A; simp only; constructor <;> linarith
  · unfold hL; norm_num
theorem right_ok (h : RightOk R) : 5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5 / 2 := by
  rcases h with rfl | rfl
  · unfold D; norm_num
  · unfold hR; norm_num
theorem right_B : 5 / 2 - 1 / 3 < B.1 ∧ B.1 ≤ 5 / 2 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := q3
  unfold B; simp only; constructor <;> linarith
theorem ends_of (h : -(5 / 2) ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3) (h' : 5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5 / 2) : Ends L R :=
  ⟨⟨by linarith [h.1], h.2⟩, h'.1, by linarith [h'.2]⟩

theorem lead_of (h : Ends L R) {b : ℝ} {l : Fin 6} (hl : Leads (pos L R a) b l) : (b = 5 / 2 ∧ l = 5) ∨ (b = -(5 / 2) ∧ l = 0) := by
  rcases (base6 b).1 hl.1 with rfl | rfl
  · exact .inl ⟨rfl, Settle.lead_one five6 (cells6 h) hl (leads5 h)⟩
  · exact .inr ⟨rfl, Settle.lead_one five6 (cells6 h) hl (leads0 h)⟩

theorem offs_r {u : ℝ} : offs (5 / 2) u = u - 5 / 2 := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num), one_mul]

theorem inn (h : Ends L R) (hj : j ≠ 0 ∧ j ≠ 5) : Inner 6 (pos L R a j).1 := (fol_iff five6 (cells6 h)).1 (fol6.2 hj)

/-- The leader near its base, and not outside. -/
theorem near_of (hl : -(5 / 2) ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3) (hr : 5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5 / 2) {b : ℝ} {l : Fin 6} (h : Leads (pos L R a) b l) :
    Near (pos L R a l).1 b ∧ ¬ Outside b (pos L R a l).1 := by
  rcases lead_of (ends_of hl hr) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · show Near R.1 (5 / 2) ∧ ¬ Outside (5 / 2) R.1
    unfold Near Outside
    rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num), abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · show Near L.1 (-(5 / 2)) ∧ ¬ Outside (-(5 / 2)) L.1
    unfold Near Outside
    rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num), abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem no_home (h : Ends L R) : ¬ ∃ H, HomeX (pos L R a) H := by
  rintro ⟨H, h1, -⟩
  have a1 : (-(5 / 2) : ℝ) = H := h1 1 (inn h (by decide))
  have a2 : (-(3 / 2) : ℝ) = H := h1 3 (inn h (by decide))
  linarith

theorem no_wait (hl : -(5 / 2) ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3) (hr : 5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5 / 2) : ¬ ∃ H, WaitX (pos L R a) H := by
  rintro ⟨H, h1, -⟩
  have h := (h1 _ 0 (leads0 (ends_of hl hr))).1
  rw [offs_l] at h
  have h : -(L.1 + 5 / 2) = 2 / 5 := h
  linarith

/-- The left leader calls follower `1` to its own row under `0`. -/
theorem call_l (h : Ends A R) : SevenPoor.Called (Equiv.refl _) hue (pos A R a) (-(5 / 2)) 1 0 2 := by
  refine ⟨baseL, in_l.2 (.inl rfl), by norm_num, by rw [card6], ⟨0, leads0 h, ?_⟩, fun f hf h => ?_⟩
  · rw [card6, c_1, sig1, zero_sub]; rfl
  · obtain rfl := (in_l.1 h).resolve_left hf
    refine .inr ?_
    show -(5 / 2) = row 0 (rk (palette hue) (hue 2))
    rw [show hue 2 = 1 by decide, rk1, r2, zero_sub]

/-- **The places are not sound while the right leader is at `B`**, for the true colours of the followers: it is on no signal ray under `0`. -/
theorem blind (hj : j = 0 ∨ j = 5) (hV : Shows hue (pos A B a) j v S) : ¬ Sound 6 (palette hue) S := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := q3
  obtain ⟨⟨s0, s1⟩, -, -⟩ := SevenLooseRun.nums
  have hE : Ends A B := ends_of (left_ok (.inl rfl)) right_B
  have hc : Cells (pos A B a) (Equiv.refl _) := cells6 hE
  have nj : ∀ f : Fin 6, f ≠ 0 ∧ f ≠ 5 → f ≠ j := fun f hf h => by rcases hj with rfl | rfl; exacts [hf.1 h, hf.2 h]
  rintro ⟨-, Y, hX⟩
  have eY := one_height (by norm_num) odd6 hc (call_l hE) hV (fun q _ => mem6 _) hX
  obtain ⟨c, hcS, -⟩ := hV.all 5
  have ne : (5 / 2 - √3 / 6 : ℝ) ≠ 5 / 2 := by linarith
  have key : ¬ Reach 6 (palette hue) S (5 / 2) Y ((pos A B a 5).1, (pos A B a 5).2 - v) := by
    rintro (h | ⟨q, hq, hf, ho, ⟨t, t0, t1, e1, e2⟩, -⟩)
    · exact ne (congrArg Prod.fst h)
    obtain ⟨k, hk, hkc⟩ := hV.back q hq
    have hin : Inner 6 (pos A B a k).1 := by
      refine (Settle.inner_or five6 hc k).resolve_right ?_
      rintro ⟨b, hb⟩
      have hn := (near_of (left_ok (.inl rfl)) right_B hb).1
      rw [hk] at hf
      exact hf b hb.1 hn
    have hkf := (fol_iff five6 hc).2 hin
    rw [hk] at ho
    have ho : Own (5 / 2) (pos A B a k).1 := ho
    rw [at_col five6 hc hkf] at ho
    have hq2 := hkc hin (nj k (fol6.1 hkf))
    have e1 : (5 / 2 - √3 / 6 : ℝ) - 5 / 2 = t * ((sigOf 6 (palette hue) (5 / 2) Y q).1 - 5 / 2) := e1
    have e2 : -(1 / 6) - v - Y = t * ((sigOf 6 (palette hue) (5 / 2) Y q).2 - Y) := e2
    rcases in_r.1 ⟨hkf, ho⟩ with rfl | rfl
    · have es : sigOf 6 (palette hue) (5 / 2) Y q = (5 / 2 - √2 / 6, Y - √2 / 6) := by
        unfold sigOf; rw [hk, hq2, show hue 3 = 0 by decide, rk0, card6]; exact sig3 Y
      rw [es] at e1 e2
      simp only at e1 e2
      have e3 : t * (5 / 2 - √2 / 6 - 5 / 2) = t * (Y - √2 / 6 - Y) := by ring
      linarith
    · have es : sigOf 6 (palette hue) (5 / 2) Y q = (5 / 2 - c₁, Y - s₁) := by
        unfold sigOf; rw [hk, hq2, show hue 4 = 0 by decide, rk0, card6]; exact sig_4 Y
      rw [es] at e2
      simp only at e2
      have e3 : t * (Y - s₁ - Y) = -(t * s₁) := by ring
      nlinarith
  have hw := (leads5 (p := -(5 / 2)) (q := -(5 / 2)) (g := -(3 / 2)) (a := a) hE).2
  rcases hX with hX | hX
  · exact key (hX.2.2 _ baseR _ hcS hw)
  · rcases hX.2 _ baseR _ hcS hw with h | h | h | ⟨-, h | h⟩
    · exact ne h.2.1
    · exact ne (congrArg Prod.fst h)
    · exact ne h.1
    · exact key h
    · exact ne h.2.1

/-- The places of `S` are those of `x` at heights from `v`, with the true colours of the followers. -/
structure Seen (x : Fin 6 → ℝ × ℝ) (v : ℝ) (S : GridView 2) : Prop where
  back : ∀ q ∈ S, ∃ j, q.1 = lower v x j ∧ (Fol (Equiv.refl _) j → q.2 = hue j)
  all : ∀ j, ∃ a, (lower v x j, a) ∈ S ∧ (Fol (Equiv.refl _) j → a = hue j)

/-- **With all followers on their rows under `0`** and the leaders on a ray or at home, the places are those of the final phase. -/
theorem final_of (hl : LeftOk L) (hr : RightOk R) (hS : Seen (pos L R (-(3 / 2))) v S) : InFinal 6 (palette hue) S (0 - v) ∧ Sound 6 (palette hue) S ∧
    ∀ q ∈ S, Foll 6 q.1.1 → Right (palette hue) (0 - v) q := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := q3
  have hE := ends_of (left_ok hl) (right_ok hr)
  have hc : Cells (pos L R (-(3 / 2))) (Equiv.refl _) := cells6 hE
  have fol : ∀ {j}, Foll 6 (lower v (pos L R (-(3 / 2))) j).1 → Fol (Equiv.refl _) j := fun {j} hf => (fol_iff five6 hc).2 <|
    (Settle.inner_or five6 hc j).resolve_right fun ⟨b, hb⟩ => hf _ hb.1 (near_of (left_ok hl) (right_ok hr) hb).1
  have mem : ∀ {j}, Fol (Equiv.refl _) j → (lower v (pos L R (-(3 / 2))) j, hue j) ∈ S := fun {j} hj => by
    obtain ⟨a, h1, h2⟩ := hS.all j
    rwa [h2 hj] at h1
  have rows : ∀ q ∈ S, Foll 6 q.1.1 → Right (palette hue) (0 - v) q := fun q hq hf => by
    obtain ⟨j, hj, hjc⟩ := hS.back q hq
    rw [hj] at hf
    have hjf := fol hf
    obtain rfl : q = (lower v (pos L R (-(3 / 2))) j, hue j) := Prod.ext hj (hjc hjf)
    show (pos L R (-(3 / 2)) j).2 - v = row (0 - v) (rk (palette hue) (hue j))
    obtain h | h | h | h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by have := fol6.1 hjf; revert this; clear * -; revert j; decide
    · subst h; rw [show hue 1 = 1 by decide, rk1, r2]; show -(5 / 2) - v = _; ring
    · subst h; rw [show hue 2 = 1 by decide, rk1, r2]; show -(5 / 2) - v = _; ring
    · subst h; rw [show hue 3 = 0 by decide, rk0, r1]; show -(3 / 2) - v = _; ring
    · subst h; rw [show hue 4 = 0 by decide, rk0, r1]; show -(3 / 2) - v = _; ring
  have F1 : Fol (Equiv.refl (Fin 6)) 1 := fol6.2 (by decide)
  have F3 : Fol (Equiv.refl (Fin 6)) 3 := fol6.2 (by decide)
  have reach : ∀ b, Base 6 b → ∀ l ∈ S, Wide l.1.1 b → Reach 6 (palette hue) S b (0 - v) l.1 := fun b hb q hq hw => by
    obtain ⟨l, hlq, -⟩ := hS.back q hq
    rw [hlq] at hw ⊢
    have near : ∀ q' ∈ S, Foll 6 q'.1.1 → Right (palette hue) (0 - v) q' := rows
    rcases lead_of hE (⟨hb, hw⟩ : Leads (pos L R (-(3 / 2))) b l) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hr with rfl | rfl
      · refine .inr ⟨_, mem F3, foll_of five6 hc F3, ?_, ⟨1 / √2, by positivity, ?_, ?_, ?_⟩, fun q' hq' hf _ _ => rows q' hq' hf⟩
        · show (0 : ℝ) ≤ 1 / 2 * (5 / 2); norm_num
        · rw [div_le_one (by linarith)]; linarith
        all_goals
          have es : sigOf 6 (palette hue) (5 / 2) (0 - v) (lower v (pos L D (-(3 / 2))) 3, hue 3) = (5 / 2 - √2 / 6, 0 - v - √2 / 6) := by
            unfold sigOf; rw [show hue 3 = 0 by decide, rk0, card6]; exact sig3 _
          have h0 : √2 ≠ 0 := by linarith
          rw [es]
        · show (5 / 2 - 1 / 6 : ℝ) - 5 / 2 = 1 / √2 * (5 / 2 - √2 / 6 - 5 / 2); field_simp; ring
        · show -(1 / 6) - v - (0 - v) = 1 / √2 * (0 - v - √2 / 6 - (0 - v)); field_simp; ring
      · exact .inl rfl
    · rcases hl with rfl | rfl
      · have es : sigOf 6 (palette hue) (-(5 / 2)) (0 - v) (lower v (pos A R (-(3 / 2))) 1, hue 1) = (-(5 / 2) + √3 / 6, 0 - v - 1 / 6) := by
          unfold sigOf; rw [show hue 1 = 1 by decide, rk1, card6]; exact sig1 _
        refine .inr ⟨_, mem F1, foll_of five6 hc F1, ?_, ⟨1, zero_le_one, le_rfl, ?_, ?_⟩, fun q' hq' hf _ _ => rows q' hq' hf⟩
        · show (0 : ℝ) ≤ -(3 / 2) * -(5 / 2); norm_num
        · rw [one_mul, es]; rfl
        · rw [one_mul, es]; show -(1 / 6) - v - (0 - v) = 0 - v - 1 / 6 - (0 - v); ring
      · exact .inl rfl
  have hF : InFinal 6 (palette hue) S (0 - v) := by
    refine ⟨fun q hq hf => ?_, fun b hb l hl hw => .inr (.inr (.inr ⟨rows, .inl (reach b hb l hl hw)⟩))⟩
    have h0 : off (palette hue) (0 - v) q = 0 := sub_eq_zero.2 (rows q hq hf)
    exact ⟨by rw [h0]; norm_num, fun h => absurd h0 h⟩
  refine ⟨hF, ⟨fun b hb q hq hw => ?_, _, .inr hF⟩, rows⟩
  obtain ⟨l, hlq, -⟩ := hS.back q hq
  rw [hlq] at hw ⊢
  exact near_of (left_ok hl) (right_ok hr) (⟨hb, hw⟩ : Leads (pos L R (-(3 / 2))) b l)

/-- **A leader off its base column goes home** when all followers are on their rows. -/
theorem look_home (hl : LeftOk L) (hr : RightOk R) {b : ℝ} {i : Fin 6} (hi : Leads (pos L R (-(3 / 2))) b i) (hne : (pos L R (-(3 / 2)) i).1 ≠ b)
    (hQ : Sight (lower (pos L R (-(3 / 2)) i).2 (pos L R (-(3 / 2)))) hue i Q) (hs : GridStep 1 6 (palette hue) Q (pos L R (-(3 / 2)) i).1 s) :
    (s.1, s.2 + (pos L R (-(3 / 2)) i).2) = (b, 0) := by
  have hE := ends_of (left_ok hl) (right_ok hr)
  have h0 : ∀ j, lower 0 (pos L R (-(3 / 2))) j = pos L R (-(3 / 2)) j := fun j => Prod.ext rfl (sub_zero _)
  have hF := (final_of (v := 0) (S := SevenSeenInside.seenBy hue (pos L R (-(3 / 2))) i (hue i)) hl hr ⟨fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, (h0 j).symm, fun _ => by by_cases h : j = i <;> simp [h]⟩,
    fun j => ⟨hue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, by rw [h0]; by_cases h : j = i <;> simp [h]⟩, fun _ => rfl⟩⟩).1
  rw [sub_zero] at hF
  set x := pos L R (-(3 / 2)) with hx
  have hC : Cells x (Equiv.refl _) := cells6 hE
  have hT : Team x hue (Equiv.refl _) := ⟨five6, fun j => (hC j).elim (fun h => .inl ⟨h.1, (near_of (left_ok hl) (right_ok hr) (⟨h.1, h.2⟩ : Leads x _ j)).1⟩) .inr, two_hues, twice⟩
  set z : ℝ × ℝ := (s.1, s.2 + (x i).2) with hz
  have hturn : Turn hue x i (Service.sqDist (x i) z + 1) z := ⟨Q, 1, 1, s, .inl rfl, hQ, hs, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩
  obtain ⟨zt, β, -, -, e, hβ, h⟩ := SevenSeenOver.lead_go hT odd6 hi hturn (no_home hE) (no_wait (left_ok hl) (right_ok hr))
    (fun b l h => (near_of (left_ok hl) (right_ok hr) h).2) (mem6 _) hF
    ⟨1, (inn hE (by decide)).foll, by
      show (-(5 / 2) : ℝ) - _ = 0
      rw [show rowOf hue 0 1 = -(5 / 2) by show row 0 (rk (palette hue) (hue 1)) = _; rw [show hue 1 = 1 by decide, rk1, r2, zero_sub]]; ring⟩
  have h1 : β = 1 := hβ.resolve_right fun h => by
    have : 0 ≤ Service.sqDist (x i) z := by unfold Service.sqDist; positivity
    nlinarith
  rw [e, h1, part_one]
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h hne

/-- The places of a service under `0` if follower `4` takes `1` for its colour. -/
theorem stand_first : Stand (Equiv.refl _) hue (Function.update hue 4 1) 0 first := by
  have hE : Ends A B := ends_of (left_ok (.inl rfl)) right_B
  refine ⟨cells6 hE, fun j => mem6 _, ⟨1, 3, fol6.2 (by decide), fol6.2 (by decide), by decide⟩, fun b hb => ?_⟩
  rcases (base6 b).1 hb with rfl | rfl
  · refine ⟨5, 4, leads5 hE, in_r.2 (.inr rfl), ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
    · rw [show Function.update hue 4 1 4 = 1 by decide, rk1, card6, c_4, sig4, zero_sub]; rfl
    · rcases in_r.1 hf with rfl | rfl
      · rw [c_3, c_4] at hlt; norm_num [abs_of_neg] at hlt
      · exact absurd hlt (lt_irrefl _)
    · rcases in_r.1 hf with rfl | rfl
      · exact .inr (.inl (by rw [show Function.update hue 4 1 3 = 0 by decide, rk0, r1, zero_sub]; rfl))
      · exact .inl rfl
  · refine ⟨0, 1, leads0 hE, in_l.2 (.inl rfl), ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
    · rw [show Function.update hue 4 1 1 = 1 by decide, rk1, card6, c_1, sig1, zero_sub]; rfl
    · rcases in_l.1 hf with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rw [c_1, c_2] at hlt; norm_num [abs_of_pos] at hlt
    · refine .inr (.inl ?_)
      rcases in_l.1 hf with rfl | rfl
      · rw [show Function.update hue 4 1 1 = 1 by decide, rk1, r2, zero_sub]; rfl
      · rw [show Function.update hue 4 1 2 = 1 by decide, rk1, r2, zero_sub]; rfl

/-- **The wrong call**: follower `4` goes down to the row of the other colour. -/
theorem look_4 (hQ : Sight (lower (first 4).2 first) hue 4 Q) (hs : GridStep 1 6 (palette hue) Q (first 4).1 s) :
    (s.1, s.2 + (first 4).2) = (3 / 2, -(5 / 2)) := by
  have hE : Ends A B := ends_of (left_ok (.inl rfl)) right_B
  have H : SevenPoor.Called (Equiv.refl _) hue first (5 / 2) 4 0 2 := by
    refine ⟨baseR, in_r.2 (.inr rfl), by norm_num, by rw [card6], ⟨5, leads5 hE, ?_⟩, fun f hf h => ?_⟩
    · rw [card6, c_4, sig4, zero_sub]; rfl
    · obtain rfl := (in_r.1 h).resolve_right hf
      refine .inr ?_
      show -(3 / 2) = row 0 (rk (palette hue) (hue 3))
      rw [show hue 3 = 0 by decide, rk0, r1, zero_sub]
  rw [called_step five6 odd6 (cells6 hE) H (by rw [r2]; show (0 : ℝ) - 5 / 2 ≤ 0; norm_num) (le_refl (0 : ℝ)) hQ
    (stand_first.gate five6 odd6 (fun _ h => Function.update_of_ne h _ _) hQ) hs, r2]
  refine Prod.ext rfl ?_
  show 0 - 5 / 2 - (0 : ℝ) + 0 = _; norm_num

/-- **The right leader begins a break** at `B`, sideways. -/
theorem look_5 (hQ : Sight (lower (pos A B a 5).2 (pos A B a)) hue 5 Q) (hs : GridStep 1 6 (palette hue) Q (pos A B a 5).1 s) : s = (3, 0) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := q3
  have hE : Ends A B := ends_of (left_ok (.inl rfl)) right_B
  have hl : Leads (pos A B a) (5 / 2) 5 := leads5 hE
  have hv := view_pts hQ
  have ho : offs (5 / 2) (pos A B a 5).1 < 0 := by rw [offs_r]; show (5 / 2 - √3 / 6 : ℝ) - 5 / 2 < 0; linarith
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨⟨h, hW⟩, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 h⟩ (no_home hE)
  · exact absurd ⟨_, (waitAt_iff hv).1 hW⟩ (no_wait (left_ok (.inl rfl)) right_B)
  · exact absurd hl.2 (h' _ hl.1)
  have e1 := wide_unique five6 hb₁ hl.1 hw₁ hl.2
  subst e1
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hS (blind (.inr rfl) (shows_lead hQ k))
  have hwf : w ≤ (pos A B a 1).2 - (pos A B a 5).2 := hw _ (inner_tidy (hQ.mem (j := 1) (by decide)) (inn hE (by decide))) (inn (a := a) hE (j := 1) (by decide)).foll
  have hwf : w ≤ -(5 / 2) - -(1 / 6) := hwf
  have hκ : (0 : ℝ) ≤ (palette hue).card := Nat.cast_nonneg _
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · linarith
  · linarith
  · unfold outward
    rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]; norm_num
  · exact absurd ⟨by linarith, by linarith⟩ h

/-- **The last signal**: with both leaders at home, follower `3` calls the left leader, which has its colour, and goes `1/4` up. -/
theorem look_3 (hQ : Sight (lower (pos hL hR (-(3 / 2)) 3).2 (pos hL hR (-(3 / 2)))) hue 3 Q) (hs : GridStep 1 6 (palette hue) Q (pos hL hR (-(3 / 2)) 3).1 s) :
    (s.1, s.2 + (pos hL hR (-(3 / 2)) 3).2) = (1 / 2, -(5 / 4)) := by
  have ol : LeftOk hL := .inr rfl
  have or' : RightOk hR := .inr rfl
  have hE : Ends hL hR := ends_of (left_ok ol) (right_ok or')
  have hc : Cells (pos hL hR (-(3 / 2))) (Equiv.refl _) := cells6 hE
  have hv := view_pts hQ
  set x := pos hL hR (-(3 / 2)) with hx
  have near : ∀ {b l}, Leads x b l → Near (x l).1 b := fun h => (near_of (left_ok ol) (right_ok or') h).1
  have home : ∀ {b l}, Leads x b l → x l = (b, 0) := fun {b l} h => by
    rcases lead_of hE h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have e3 : (((x 3).1, (0 : ℝ)), (0 : Fin 2)) = (lower (x 3).2 x 3, hue 3) := Prod.ext (Prod.ext rfl (sub_self _).symm) rfl
  have hT : ∀ q, q ∈ insert (((x 3).1, (0 : ℝ)), (0 : Fin 2)) Q ↔ ∃ j, q = (lower (x 3).2 x j, hue j) := fun q => by
    rw [Finset.mem_insert, e3, hQ q]
    exact ⟨fun h => h.elim (fun h => ⟨3, h⟩) fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => by
      by_cases hj : j = 3
      · subst hj; exact .inl h
      · exact .inr ⟨j, hj, h⟩⟩
  have hSeen : Seen x (x 3).2 (insert (((x 3).1, (0 : ℝ)), (0 : Fin 2)) Q) := ⟨fun q hq => by
    obtain ⟨j, rfl⟩ := (hT q).1 hq; exact ⟨j, rfl, fun _ => rfl⟩, fun j => ⟨hue j, (hT _).2 ⟨j, rfl⟩, fun _ => rfl⟩⟩
  obtain ⟨-, -, rows⟩ := final_of ol or' hSeen
  have hI : Inner 6 (x 3).1 := inn hE (by decide)
  have hG : Gate 6 (palette hue) Q (x 3).1 := by
    refine ⟨0, mem6 _, fun _ => 0, fun _ => mem6 _, (final_of ol or' (v := (x 3).2) ⟨fun q hq => ?_, fun j => ?_⟩).2.1⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, rfl⟩ := (hT p).1 hp
      exact ⟨j, rfl, fun hf => ite_eq_left ((fol_iff five6 hc).1 hf)⟩
    · exact ⟨_, Finset.mem_image.2 ⟨_, (hT _).2 ⟨j, rfl⟩, Prod.ext rfl rfl⟩, fun hf => ite_eq_left ((fol_iff five6 hc).1 hf)⟩
  have tid : tidy 6 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near (b := b') (l := j) ⟨hb', hw⟩
  have noSig : ∀ b, Base 6 b → ∀ l ∈ Q, Near l.1.1 b → ∀ Ξ k, ¬ Signals 6 (palette hue) Q b l.1 Ξ ((x 3).1, 0) k := fun b hb l hl hn Ξ k h => by
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    have hj := home (b := b) (l := j) ⟨hb, wide_of_near hn⟩
    have a1 := (sig_point (Ξ := Ξ) five6 odd6 hb (u := (x 3).1) (by rw [at_col five6 hc (fol6.2 (by decide))]; exact on_col 3) h.2.2.2.1 hI.foll h.2.1 h.2.2.1).1
    rw [← h.1] at a1
    have a1 : offs b (x j).1 < 0 := a1
    rw [hj, offs_base (ne_zero five6 odd6 hb)] at a1
    exact lt_irrefl _ a1
  have hR := SevenLowWide.reading_right ⟨_, Finset.mem_insert_self _ _, hI.foll⟩ rows
  have off0 : ∀ q ∈ insert (((x 3).1, (0 : ℝ)), (0 : Fin 2)) Q, Foll 6 q.1.1 → off (palette hue) (0 - (x 3).2) q = 0 := fun q hq hf => sub_eq_zero.2 (rows q hq hf)
  have hrow : row (0 - (x 3).2) (rk (palette hue) 0) = 0 := by rw [rk0, r1]; show 0 - (-(3 / 2) : ℝ) - 3 / 2 = 0; norm_num
  have cols : ∀ {b : ℝ} {j : Fin 6}, Base 6 b → Near (x j).1 b → (b = 5 / 2 ∧ j = 5) ∨ (b = -(5 / 2) ∧ j = 0) := fun hb hn => lead_of hE ⟨hb, wide_of_near hn⟩
  have step : GridStep 1 6 (palette hue) Q (x 3).1 ((x 3).1, 1 / 4) := by
    refine .inr ⟨fun ⟨H, h⟩ => no_home hE ⟨_, (homeAt_iff hv).1 h⟩, .inr ⟨fun ⟨H, h⟩ => no_wait (left_ok ol) (right_ok or') ⟨_, (waitAt_iff hv).1 h⟩, .inl ⟨hI, .inl ⟨hG, ?_⟩⟩⟩⟩
    unfold Three.FollowerStep
    rw [tid]
    refine .inr ⟨fun ⟨_, b, hb, l, hl, hn, Ξ, k, h, _⟩ => noSig b hb l hl hn Ξ k h, .inr ⟨?_, .inl ⟨⟨0, mem6 _, _, hR⟩, 0, mem6 _, _, hR, ?_⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hw, hne⟩
      obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
      exact hne (congrArg Prod.fst (home (b := b) (l := j) ⟨hb, hw⟩))
    refine .inr ⟨fun h => h.2 fun q hq hf b hC => ?_, .inl ⟨⟨⟨-(5 / 2), baseL, fun q hq hf hq2 => ?_, _, (hT _).2 ⟨0, rfl⟩, rfl, by decide, ?_⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => rows q hq hf⟩, .inr ⟨?_, ?_⟩⟩⟩⟩
    · rcases hC.2.2 with h | h <;> rw [off0 q hq hf] at h <;> exact absurd h.1 (lt_irrefl _)
    · obtain ⟨j, rfl⟩ := (hT q).1 hq
      have hq2 : hue j = 0 := hq2
      have hjb : j ≠ 0 := by
        rintro rfl
        exact hf _ baseL (near (leads0 hE))
      obtain rfl | rfl : j = 3 ∨ j = 4 := by revert hq2 hjb; clear * -; revert j; decide
      · exact le_rfl
      · show |(1 / 2 : ℝ) - -(5 / 2)| ≤ |(3 / 2 : ℝ) - -(5 / 2)|
        rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
    · rw [hrow]; show (0 : ℝ) - -(3 / 2) ≠ 0; norm_num
    · rintro ⟨b, -, l, -, -, h, -⟩
      exact absurd h (Fin.not_lt_zero _)
    · obtain ⟨j, rfl⟩ := (hT l).1 hl
      have := home (b := b) (l := j) ⟨hb, wide_of_near hn⟩
      exact ⟨congrArg Prod.fst this, .inl (by show (x j).2 - _ = _; rw [this])⟩
    · rintro ⟨b, ⟨hb, -, l, hl, hlb, hl2, -⟩, ho⟩
      obtain ⟨j, rfl⟩ := (hT l).1 hl
      rcases cols (b := b) (j := j) hb (by show Near (lower (x 3).2 x j).1 b; rw [hlb]; unfold Near; norm_num) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hl2 (by decide)
      · have ho : (0 : ℝ) ≤ 1 / 2 * -(5 / 2) := ho
        norm_num at ho
    · rw [hrow, zero_add]
  have hF := Settle.facts_of (x := lower (x 3).2 x) five6 hc hQ
  rw [(gridStep_existsUnique (σ := 1) (.inl rfl) hF).unique hs step]
  refine Prod.ext rfl ?_
  show 1 / 4 + (-(3 / 2) : ℝ) = _; norm_num

/-! ### The start stays open -/

/-- **The run is open**: the start itself; or follower `4` is still going to the row of the wrong colour. -/
def Now (q : (Fin 6 → ℝ × ℝ) × (Fin 6 → ℝ × ℝ)) : Prop := q = (first, first) ∨
  ∃ L R a, q.1 = pos L R a ∧ (-(5 / 2) ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3) ∧ (5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5 / 2) ∧ -(1 / 6) ≤ R.2 ∧ q.2 4 = (3 / 2, -(5 / 2))

theorem now_open {δ : ℝ} {x₀ : Fin 6 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : SevenLooseRun.Run five6 twice δ x₀ h₀} {t : ℕ}
    (h : Now (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  have hin : ∃ L R a, plc r 1 0 t = pos L R a ∧ (-(5 / 2) ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3) ∧ (5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 5 / 2) := by
    rcases h with h | ⟨L, R, a, h, h1, h2, -⟩
    · exact ⟨_, _, _, congrArg Prod.fst h, left_ok (.inl rfl), right_B⟩
    · exact ⟨L, R, a, h, h1, h2⟩
  obtain ⟨L, R, a, ex, hl, hr⟩ := hin
  have hE := ends_of hl hr
  rintro (hC | hS | hH)
  · have hC := hC.2
    rcases h with h | ⟨L, R, a, ex, hl, hr, hr2, hy⟩
    · have ex : plc r 1 0 t = first := congrArg Prod.fst h
      refine blind (j := 0) (a := 0) (.inl rfl) (v := 0) ?_ (hC (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩)
      have e : ∀ j : Fin 6, (((plc r 1 0 t j).1 + 0 * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + 0 * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
          ((first j).1, (first j).2 - 0) := fun j => by rw [ex]; exact Prod.ext (by simp) (by simp)
      refine ⟨fun q hq => ?_, fun j => ?_⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        exact ⟨j, e j, fun _ _ => rfl⟩
      · exact ⟨hue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩
    · have ex : plc r 1 0 t = pos L R a := ex
      have hy : tgt r 1 0 t 4 = (3 / 2, -(5 / 2)) := hy
      have hE := ends_of hl hr
      set s : Fin 6 → ℝ := fun j => if j = 4 then 1 else 0 with hsd
      have hS := hC s fun i => by by_cases h : i = 4 <;> simp [hsd, h]
      have e : ∀ j : Fin 6, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
          pos L R (-(5 / 2)) j := fun j => by
        by_cases h : j = 4
        · subst h
          rw [hy, show s 4 = 1 by simp [hsd]]
          refine Prod.ext ?_ ?_ <;> simp only <;> [show _ = (3 / 2 : ℝ); show _ = (-(5 / 2) : ℝ)] <;> ring
        · rw [show s j = 0 by simp [hsd, h], ex]
          have : pos L R (-(5 / 2)) j = pos L R a j := by fin_cases j <;> first | rfl | exact absurd rfl h
          rw [this]; exact Prod.ext (by simp) (by simp)
      set S : GridView 2 := Finset.univ.image fun i => ((((plc r 1 0 t i).1 + s i * ((tgt r 1 0 t i).1 - (plc r 1 0 t i).1),
        (plc r 1 0 t i).2 + s i * ((tgt r 1 0 t i).2 - (plc r 1 0 t i).2)) : ℝ × ℝ), hue i) with hSd
      have hS : Sound 6 (palette hue) S := hS
      have mem : ∀ j, (pos L R (-(5 / 2)) j, hue j) ∈ S := fun j => Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩
      obtain ⟨-, Y, hX⟩ := hS
      have f3 := (inn (a := -(5 / 2)) hE (j := 3) (by decide)).foll
      have f4 := (inn (a := -(5 / 2)) hE (j := 4) (by decide)).foll
      rcases hX with hX | hX
      · have desc : ∀ j : Fin 6, j = 3 ∨ j = 4 → Descends 6 (palette hue) S Y (pos L R (-(5 / 2)) j, hue j) → -(1 / 6) < Y := fun j hj h => by
          obtain ⟨b, hb, ho, -, l, hlS, hw, hls⟩ := h
          obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hlS
          have hw : Wide _ b := hw
          rw [show (((plc r 1 0 t p).1 + s p * ((tgt r 1 0 t p).1 - (plc r 1 0 t p).1), (plc r 1 0 t p).2 + s p * ((tgt r 1 0 t p).2 - (plc r 1 0 t p).2)) : ℝ × ℝ) = _ from e p] at hls
          have hw : Wide (pos L R (-(5 / 2)) p).1 b := by rw [← e p]; exact hw
          have hjf : Fol (Equiv.refl _) j := fol6.2 (by rcases hj with rfl | rfl <;> decide)
          have hcx := at_col five6 (cells6 (p := -(5 / 2)) (q := -(5 / 2)) (g := -(3 / 2)) (a := -(5 / 2)) hE) hjf
          have a2 := (sig_point (Ξ := Y) five6 odd6 hb (u := (pos L R (-(5 / 2)) j).1) (by rw [hcx]; exact on_col j) ho
            (inn hE (fol6.1 hjf)).foll (rk_pos (mem6 (hue j))) (rk_le _ _)).2.1
          have hls : pos L R (-(5 / 2)) p = sig 6 (palette hue).card b Y (pos L R (-(5 / 2)) j).1 (rk (palette hue) (hue j)) := hls
          rw [← hls] at a2
          rcases lead_of hE ⟨hb, hw⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have a2 : R.2 < Y := a2
            linarith
          · exfalso
            rcases hj with rfl | rfl
            · have ho : (0 : ℝ) ≤ 1 / 2 * -(5 / 2) := ho
              norm_num at ho
            · have ho : (0 : ℝ) ≤ 3 / 2 * -(5 / 2) := ho
              norm_num at ho
        have g3 : (-(3 / 2) : ℝ) = Y ∨ Y = 0 ∨ -(1 / 6) < Y := by
          rcases hX.2.1 _ (mem 3) f3 with (h | h) | h
          · exact .inl h
          · have h : (-(3 / 2) : ℝ) = row Y (rk (palette hue) (hue 3)) := h
            rw [show hue 3 = 0 by decide, rk0, r1] at h
            exact .inr (.inl (by linarith))
          · exact .inr (.inr (desc 3 (.inl rfl) h))
        have g4 : (-(5 / 2) : ℝ) = Y ∨ Y = -1 ∨ (Y < -1 ∧ -(1 / 6) < Y) := by
          rcases hX.2.1 _ (mem 4) f4 with (h | h) | h
          · exact .inl h
          · have h : (-(5 / 2) : ℝ) = row Y (rk (palette hue) (hue 4)) := h
            rw [show hue 4 = 0 by decide, rk0, r1] at h
            exact .inr (.inl (by linarith))
          · refine .inr (.inr ⟨?_, desc 4 (.inr rfl) h⟩)
            obtain ⟨-, -, -, ⟨h, -⟩, -⟩ := h
            have h : row Y (rk (palette hue) (hue 4)) < -(5 / 2) := h
            rw [show hue 4 = 0 by decide, rk0, r1] at h
            linarith
        rcases g3 with h | h | h <;> rcases g4 with h' | h' | ⟨h', h''⟩ <;> linarith
      · have g3 := (hX.1 _ (mem 3) f3).1
        have g4 := (hX.1 _ (mem 4) f4).1
        have g3 : |(-(3 / 2) : ℝ) - row Y (rk (palette hue) (hue 3))| ≤ 1 / 4 := g3
        have g4 : |(-(5 / 2) : ℝ) - row Y (rk (palette hue) (hue 4))| ≤ 1 / 4 := g4
        rw [show hue 3 = 0 by decide, rk0, abs_le] at g3
        rw [show hue 4 = 0 by decide, rk0, abs_le] at g4
        linarith [g3.1, g4.2]
  · have h := (hS _ 0 (by show Leads (plc r 1 0 t) (-(5 / 2)) 0; rw [ex]; exact leads0 hE)).1.1
    have h : offs (-(5 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := h
    rw [ex, offs_l] at h
    have h : -(L.1 + 5 / 2) = 2 / 5 := h
    linarith
  · obtain ⟨H, h, -, -⟩ := hH
    have h : HomeAt 6 (Finset.univ.image (plc r 1 0 t)) H := h
    rw [ex] at h
    exact no_home hE (SevenMixed.home_x.1 ⟨H, h⟩)

/-! ### The run -/

theorem ends_first : Ends A B := ends_of (left_ok (.inl rfl)) right_B

theorem cells_of {p q g a : ℝ} (hl : LeftOk L) (hr : R = B ∨ RightOk R) : Cells (st L R p q g a) (Equiv.refl _) :=
  cells6 (ends_of (left_ok hl) (by rcases hr with rfl | h; exacts [right_B, right_ok h]))

theorem now_mk {L' R' : ℝ × ℝ} {p q g : ℝ} (hl : LeftOk L) (hr : R = B ∨ RightOk R) : Now (pos L R a, st L' R' p q g (-(5 / 2))) := by
  refine .inr ⟨_, _, _, rfl, left_ok hl, by rcases hr with rfl | h; exacts [right_B, right_ok h], ?_, rfl⟩
  rcases hr with rfl | rfl | rfl
  · exact le_rfl
  · exact le_rfl
  · show (-(1 / 6) : ℝ) ≤ 0; norm_num

/-- **The run up to the ray of follower `3`**: the wrong call, and the break of the right leader that is stopped. -/
theorem chain_one {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : SevenLooseRun.Run five6 twice δ first (cells6 ends_first)) (N : ℕ), SevenLooseRun.Good r ∧
    (∀ s ≤ N, Now (vis (r.state s))) ∧ SevenLooseRun.Norm hue (r.state N) (pos A D (-(3 / 2))) (pos A D (-(5 / 2))) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := q3
  obtain ⟨r₀, g₀, m₀⟩ := init five6 twice δ first (cells6 ends_first)
  -- the wrong call
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := Now) (i := 4) odd6 two_hues g₀ m₀ rfl (fun Q s => look_4)
    (by have := cell_f (j := 4) (by decide); rw [c_4] at this; exact this) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd 0 _).2.2.2.2
    (cells_of (.inl rfl) (.inl rfl)) (.inl rfl) (now_mk (.inl rfl) (.inl rfl))
  -- it is stopped on its own row
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := Now) (i := 4) (β := 3 / 5) (x' := pos A B (-(3 / 2))) odd6 g₁ m₁ (by norm_num) (by norm_num) (now_mk (.inl rfl) (.inl rfl))
    (by
      show Function.update first 4 (partWay (3 / 2, 0) (3 / 2, -(5 / 2)) (3 / 5)) = _
      rw [show partWay ((3 / 2, 0) : ℝ × ℝ) (3 / 2, -(5 / 2)) (3 / 5) = (3 / 2, -(3 / 2)) by unfold partWay; refine Prod.ext ?_ ?_ <;> norm_num]
      exact (upd 0 _).2.2.2.2) (cells6 ends_first) (now_mk (.inl rfl) (.inl rfl))
  -- the right leader begins a break, and is stopped on the ray of follower 3
  obtain ⟨b0, b1, b3⟩ := SevenLooseRun.frac (A := √3 / 6 - 1 / 6) (B := √3 / 6 + 1 / 2) (by linarith) (by linarith) (by linarith)
  have hz : D = partWay B (3, -(1 / 6)) ((√3 / 6 - 1 / 6) / (√3 / 6 + 1 / 2)) := by
    unfold D B; rw [part_out (γ := 5 / 2 - 1 / 6) (by linarith)]
  obtain ⟨r₃, N₃, g₃, E₃, m₃, -⟩ := look_ext (O := Now) (i := 5) (d := (3, -(1 / 6))) (z := D) odd6 two_hues g₂ m₂ rfl
    (fun Q s hQ hs => by rw [look_5 hQ hs]; exact Prod.ext rfl (zero_add _))
    (cell_r ⟨by norm_num, le_rfl⟩) b0 b1 hz
    (.inr (by show δ ^ 2 ≤ Six.Service.sqDist B D; unfold Six.Service.sqDist B D; simp only; nlinarith))
    (upd _ 0).2.1 (cells_of (.inl rfl) (.inr (.inl rfl))) (now_mk (.inl rfl) (.inl rfl)) (now_mk (.inl rfl) (.inl rfl))
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := move_ext (O := Now) (i := 5) (β := 1) (x' := pos A D (-(3 / 2))) odd6 g₃ m₃ zero_le_one le_rfl (now_mk (.inl rfl) (.inl rfl))
    (by show Function.update (pos A B (-(3 / 2))) 5 (partWay B D 1) = _; rw [part_one]; exact (upd _ 0).2.1) (cells_of (.inl rfl) (.inr (.inl rfl))) (now_mk (.inl rfl) (.inr (.inl rfl)))
  exact ⟨r₄, N₄, g₄, fun s hs => (((E₁.trans E₂).trans E₃).trans E₄).ok s (Nat.zero_le s) hs, m₄⟩

theorem look_a (hQ : Sight (lower (pos A D (-(3 / 2)) 0).2 (pos A D (-(3 / 2)))) hue 0 Q) (hs : GridStep 1 6 (palette hue) Q (pos A D (-(3 / 2)) 0).1 s) :
    (s.1, s.2 + (pos A D (-(3 / 2)) 0).2) = hL :=
  look_home (.inl rfl) (.inl rfl) (leads0 (ends_of (left_ok (.inl rfl)) (right_ok (.inl rfl)))) (by
    obtain ⟨⟨h1, h2⟩, -⟩ := q3
    show (-(5 / 2) + √3 / 6 : ℝ) ≠ -(5 / 2); linarith) hQ hs

theorem look_b (hQ : Sight (lower (pos hL D (-(3 / 2)) 5).2 (pos hL D (-(3 / 2)))) hue 5 Q) (hs : GridStep 1 6 (palette hue) Q (pos hL D (-(3 / 2)) 5).1 s) :
    (s.1, s.2 + (pos hL D (-(3 / 2)) 5).2) = hR :=
  look_home (.inr rfl) (.inl rfl) (leads5 (ends_of (left_ok (.inr rfl)) (right_ok (.inl rfl)))) (by show (5 / 2 - 1 / 6 : ℝ) ≠ 5 / 2; norm_num) hQ hs

theorem cell_a : FCol 6 ((0 : Fin 6) : ℕ) hL.1 := cell_l ⟨by show (-3 : ℝ) ≤ -(5 / 2); norm_num, (left_ok (.inr rfl)).2⟩
theorem cell_b : FCol 6 ((5 : Fin 6) : ℕ) hR.1 := cell_r ⟨(right_ok (.inr rfl)).1, by show (5 / 2 : ℝ) ≤ 3; norm_num⟩
theorem cell_c : FCol 6 ((3 : Fin 6) : ℕ) ((1 / 2, -(5 / 4)) : ℝ × ℝ).1 := by have := cell_f (j := 3) (by decide); rw [c_3] at this; exact this

theorem upd_a {L R z : ℝ × ℝ} {p q g a : ℝ} : Function.update (st L R p q g a) 0 (partWay (st L R p q g a 0) z 1) = st z R p q g a := by rw [part_one]; exact (upd _ 0).1
theorem upd_b {L R z : ℝ × ℝ} {p q g a : ℝ} : Function.update (st L R p q g a) 5 (partWay (st L R p q g a 5) z 1) = st L z p q g a := by rw [part_one]; exact (upd _ 0).2.1
theorem upd_c {L R : ℝ × ℝ} {p q g a z : ℝ} : Function.update (st L R p q g a) 3 (1 / 2, z) = st L R p q z a := by funext j; fin_cases j <;> rfl

/-- **The run up to the time when both leaders are at home.** -/
theorem chain_two {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : SevenLooseRun.Run five6 twice δ first (cells6 ends_first)) (N : ℕ), SevenLooseRun.Good r ∧
    (∀ s ≤ N, Now (vis (r.state s))) ∧ SevenLooseRun.Norm hue (r.state N) (pos hL hR (-(3 / 2))) (pos hL hR (-(5 / 2))) := by
  obtain ⟨r₄, N₄, g₄, o₄, m₄⟩ := chain_one hδ hδ'
  obtain ⟨r₅, N₅, g₅, E₅, m₅, -⟩ := look_ext (O := Now) (i := 0) (d := hL) (z := hL) (y' := pos hL D (-(5 / 2))) odd6 two_hues g₄ m₄ (show A = A from rfl) (fun Q s => look_a)
    cell_a zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1 (cells_of (.inr rfl) (.inr (.inl rfl))) (now_mk (.inl rfl) (.inr (.inl rfl))) (now_mk (.inl rfl) (.inr (.inl rfl)))
  obtain ⟨r₆, N₆, g₆, E₆, m₆⟩ := move_ext (O := Now) (i := 0) (β := 1) (x' := pos hL D (-(3 / 2))) odd6 g₅ m₅ zero_le_one le_rfl (now_mk (.inl rfl) (.inr (.inl rfl)))
    upd_a (cells_of (.inr rfl) (.inr (.inl rfl))) (now_mk (.inr rfl) (.inr (.inl rfl)))
  obtain ⟨r₇, N₇, g₇, E₇, m₇, -⟩ := look_ext (O := Now) (i := 5) (d := hR) (z := hR) (y' := pos hL hR (-(5 / 2))) odd6 two_hues g₆ m₆ (show D = D from rfl) (fun Q s => look_b)
    cell_b zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).2.1 (cells_of (.inr rfl) (.inr (.inr rfl))) (now_mk (.inr rfl) (.inr (.inl rfl))) (now_mk (.inr rfl) (.inr (.inl rfl)))
  obtain ⟨r₈, N₈, g₈, E₈, m₈⟩ := move_ext (O := Now) (i := 5) (β := 1) (x' := pos hL hR (-(3 / 2))) odd6 g₇ m₇ zero_le_one le_rfl (now_mk (.inr rfl) (.inr (.inl rfl)))
    upd_b (cells_of (.inr rfl) (.inr (.inr rfl))) (now_mk (.inr rfl) (.inr (.inr rfl)))
  have F := ((E₅.trans E₆).trans E₇).trans E₈
  refine ⟨r₈, N₈, g₈, fun s hs => ?_, m₈⟩
  rcases Nat.le_total s N₄ with h | h
  · rw [F.old s h]; exact o₄ s h
  · exact F.ok s h hs

/-- **The run up to the last signal.** -/
theorem chain {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : SevenLooseRun.Run five6 twice δ first (cells6 ends_first)) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧
    (∀ s ≤ N, Now (vis (r.state s))) ∧ r.Looks t 3 ∧ (vis (r.state t)).1 = pos hL hR (-(3 / 2)) ∧ (vis (r.state (t + 1))).2 3 = (1 / 2, -(5 / 4)) := by
  obtain ⟨r₈, N₈, g₈, o₈, m₈⟩ := chain_two hδ hδ'
  obtain ⟨r₉, N₉, g₉, E₉, -, t, t1, t2, hlt, vt, vt', -⟩ := look_ext (O := Now) (i := 3) (d := (1 / 2, -(5 / 4))) (z := (1 / 2, -(5 / 4)))
    (y' := st hL hR (-(5 / 2)) (-(5 / 2)) (-(5 / 4)) (-(5 / 2))) odd6 two_hues g₈ m₈ (show ((1 / 2, -(3 / 2)) : ℝ × ℝ) = (1 / 2, -(3 / 2)) from rfl) (fun Q s => look_3)
    cell_c zero_le_one le_rfl (part_one _ _).symm (.inl rfl) upd_c (cells_of (.inr rfl) (.inr (.inr rfl))) (now_mk (.inr rfl) (.inr (.inr rfl))) (now_mk (.inr rfl) (.inr (.inr rfl)))
  refine ⟨r₉, N₉, t, g₉, t2, fun s hs => ?_, hlt, by rw [vt], by rw [vt']; rfl⟩
  rcases Nat.le_total s N₈ with h | h
  · rw [E₉.old s h]; exact o₈ s h
  · exact E₉.ok s h hs

/-- **A last signal lifts a follower while the start is open.**  Six robots, two colours, every least move `δ ≤ 1/10`: an admitted run from idle robots in a frame, both leaders inside,
in which the start is open up to `t + 1` and `LastRise` holds at `t`: both leaders are exactly on their base columns, and follower `3` gets a target `1/4` above its place. -/
theorem last_rise {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 10) : ∃ (r : SevenLooseRun.Run five6 twice δ first (cells6 ends_first)) (t : ℕ),
    EAdmitted (axesAt δ) (team five6 hue twice first (cells6 ends_first)).1 r ∧ Even r 1 0 (Equiv.refl _) ∧ IsFrame 6 1 0 (Finset.univ.image (points first)) ∧
      (∀ β p, Leads (plc r 1 0 0) β p → offs β (plc r 1 0 0 p).1 < 0) ∧ (∀ s ≤ t + 1, ¬ Over r 1 0 s) ∧ LastRise r 1 0 t := by
  obtain ⟨r₀, N, t, g, htN, hO, lt, vt, vt'⟩ := chain hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨E, e0⟩ := even_run odd6 two_hues hδ hr
  obtain ⟨⟨h1, h2⟩, -⟩ := q3
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have xt : plc r 1 0 t = pos hL hR (-(3 / 2)) := (congrArg Prod.fst (V t htN.le)).trans vt
  have yt : tgt r 1 0 (t + 1) 3 = _ := (congrArg (fun q => q.2 3) (V (t + 1) htN)).trans vt'
  have e0 : plc r 1 0 0 = first := e0
  have hE : Ends hL hR := ends_of (left_ok (.inr rfl)) (right_ok (.inr rfl))
  refine ⟨r, t, hr, E, (framed_points five6 (cells6 ends_first)).isFrame, fun β p hp => ?_, fun s h => now_open (by rw [V s (by omega)]; exact hO s (by omega)),
    3, by rw [xt]; exact inn hE (by decide), ⟨(he _ htN).trans lt.1, by rw [hs _ htN.le]; exact lt.2⟩, by rw [xt, yt]; show (-(3 / 2) : ℝ) < -(5 / 4); norm_num, fun β p hp => ?_⟩
  · rw [e0] at hp ⊢
    rcases lead_of ends_first hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [offs_r]; show (5 / 2 - √3 / 6 : ℝ) - 5 / 2 < 0; linarith
    · rw [offs_l]; show -(-(5 / 2) + √3 / 6 + 5 / 2 : ℝ) < 0; linarith
  · rw [xt] at hp ⊢
    rcases lead_of hE hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The statement asked for, for teams of `n` robots: from a frame with both leaders inside, no last signal lifts a follower while the start is open. -/
def NoLastRise (n : ℕ) : Prop := ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n), 0 < δ → w.1.n = n →
  EAdmitted (axesAt δ) w.1 r → Even r α c e → IsFrame w.1.n α c (Finset.univ.image w.1.start) → (∀ β p, Leads (plc r α c 0) β p → offs β (plc r α c 0 p).1 < 0) →
  ∀ t, (∀ s ≤ t + 1, ¬ Over r α c s) → ¬ LastRise r α c t

/-- **It is false for six robots.** -/
theorem not_noLastRise : ¬ NoLastRise 6 := fun h => by
  obtain ⟨r, t, hr, E, hF, hW, hO, hL⟩ := last_rise (δ := 1 / 10) (by norm_num) le_rfl
  exact h _ _ r 1 0 (Equiv.refl _) (by norm_num) rfl hr E hF hW t hO hL

end six

end rise

end SevenLooseInner

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
