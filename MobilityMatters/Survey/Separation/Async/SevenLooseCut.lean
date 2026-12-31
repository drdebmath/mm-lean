module

public import MobilityMatters.Survey.Separation.Async.SevenLooseBreak

@[expose] public section

/-!
# Loose even teams: break legs that are cut short, again and again (our revised program, seventh revision)

Hub task 7446, after task 7439 (`SevenLooseBreak`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says that the
paper is right or wrong.  No survey row is booked.

A *round* is: a leader has a good view, then it breaks, and the scheduler cuts the break leg short.  `SevenLooseBreak` leaves open whether an open run can have
rounds without end.  **This file does not settle that.**  It bounds the rounds between two calls of followers, and the calls while in each half one follower waits.

All theorems are for **every even team of at least six robots with at least two colours**, `n = 6` included.  `κ` is the number of colours, `ρ = δ / α` the least move.

## Results

* `rank_exists`, **the quantity**: for fixed heights of the followers of a half there is a rank in `ℕ` of the places of its leader, with a bound that does not depend on
  the heights, that falls with every move in a good view (`Ride`) and with every break that is cut short (`Fall`).
* `Opn.rest_end`: while all followers rest and both leaders are inside, an open run has less than `2 (2 rounds + 1) + N + 3` epochs.
* `over_or_call`: within `span` epochs the start is over, or a leader is on its base column or outside, or some follower gets a new target.
* `over_or_all_called`: within `(calls + 1) span + 1` epochs the start is over, or a leader is on its base column or outside, or in one of the two halves **every**
  follower got a new target.  For `n = 6` a half has two followers, so both were called.
* `exact_break`: after a break of a leader exactly `2/5` outside, within `N + 2` epochs the start is over or the places are a homecoming at some time.

`rounds`, `calls` and `span` depend only on `n`, `κ`, `ρ`, `N` and `H`, the height of the leaders above the followers in the frame.

## Why

1. **One outward ray** (`Fan.one_out`).  A leader goes out only for a follower `q` on `Ξ` while all others of its half are on `Ξ` or on their rows, and rows are at least `3/2`
   below `Ξ`.  So resting followers allow at most one pair `(q, Ξ)`.
2. **The side of that ray.**  A break goes down or towards the base, so it leads from above the ray to it or below, and from the ray to strictly below.  Below there is no
   good view that moves the leader; on the ray the leader only goes out; a move inwards is possible only strictly above.
3. **On each side something falls.**  With `C = 3 n / 2` the number `height + C * (distance inside)` falls by at least `ρ` with each break and each move inwards, because
   a signal point is at least `2 / (3 n)` inside.  On the ray, the way to the signal point falls.
4. **Calls.**  If a follower at `Y` waits, all calls in its half are under `Y` or `Y` plus the depth of its row.  So each call sends a follower down by `ρ`, or to one of
   `2 κ` rows (`left`).

## The search

Asked for first by the task; done with a program outside the library, so it is evidence and no proof.  Beam search, only `n = 6` and two colours, exact arithmetic modulo
a prime with floating-point comparisons (none closer than `1e-12`), a scheduler that may cut every leg.
* 4 runs of 150 s, about 1.7e8 steps, aimed at many rounds or many epochs: the longest open run had **2 rounds**.
* 4 runs of 60 s, about 5e7 steps, legs at least 1/200 (leaders) or 1/20 (followers) or complete, aimed at calls and at low followers: at most **3 rounds**, and the
  highest follower came down by one service (`3/2`) and never by more.

No state came back.  Beam search is not exhaustive: longer runs are not excluded.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| `rank_exists` (`F : Fan` the geometry of a half, `hε`, `hC1`, `hC` the slope `C`) | PROVED here |
| `fan_of`, `sig_num` (`h : Team`, `hodd` even, `hn : 6 ≤ n`, `hb`, `h0` a base off the middle): the signal points of a half are a `Fan` | PROVED here |
| `ride_of` (`h₀`, `h : Team`, `hodd`, `hl`, `h0`, `hε`, `hT` one *Look*, `hS` a good view, `hin`, `hP` leaders inside, `hz` the target changes, `hy` the heights) | PROVED here, for our revised program |
| `call_of` (`h : Team`, `hodd`, `hε`, `hin` leaders strictly inside, `hi` a follower, `hT` one *Look*, `hz`, `hc` a new target on its column) | PROVED here |
| `Opn.rest_end` (`O : Opn`, `hn`, `hB0`, `hR` the heights, `W : Within`, `R : Rest`, `hN` the size of `N`, `hE`) | PROVED here |
| `over_or_call`, `over_or_all_called` (`D : Duo`, `hn : 6 ≤ n`, `hF : IsFrame`, `hH : Low`, `hN`, `hE` the epochs) | PROVED here |
| `exact_break` (`D`, `hF`, `hH`, `hN`, `hb` it breaks, `h25` exactly `2/5` outside, `hE`) | PROVED here |
| A bound for all rounds of a run, so that the team is over in time from the hypotheses of `SevenLooseBreak.idle_over_or_cut`, also for `n = 6` | OPEN |
| An admitted fair run with rounds without end | OPEN: none found, none excluded |
| A dive exactly on the base column (`SevenLooseBreak.Plumb`); the exception `Rows` of `SevenLooseOver` | OPEN |
| Leaders on their base columns or outside | NOT PROVED here, except `exact_break` |
| Theorem 2 of the paper | NOT STATED here |

`Duo` is: an admitted run, even `n ≥ 5`, two colours, the two leaders.  `Opn` adds that the start is a frame and is not over up to `T`.  A size `N` exists by
`SevenLooseBreak.count_exists`.

## What still separates this from a bound for `n = 6`

By hand: if a **resting** leader calls the far follower of a half, the signal points of the near one are farther inside than the leader ever is again, and no
later leg dives, so the near one is not called again.  That would bound the calls.  It fails if the far follower obeys while its leader only passes the signal point on a dive
that began when all followers were high.  Then a whole half may come down by a row and begin again.  Whether both halves can do this again and again is open.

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

namespace SevenLooseCut

open Settle (Cells le_mix mix_le)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenCalledBack (lead_offs)
open SevenSeenService (On Seen1 halfOf sigA sigD below far mem_half same_half on_iff)
open SevenLooseBreak (Opn Low Rel Finished Plumb Cut Deep deep_iff)
open Service (need_mono need_drop)

section half

variable {N : ℕ} {H : Finset (Fin N)} {A d ρ κ y : Fin N → ℝ} {C ε lo hi X P v P' v' : ℝ}

/-- **The half of one leader, counted inwards**: the signal point for `g ∈ H` under `Ξ` is `(A g, Ξ - d g)`, with `A g > 0`; the row of `g` is `ρ g` below `Ξ`; `κ g` is the
distance of its column.  Farther columns have lower signal points. -/
structure Fan (H : Finset (Fin N)) (A d ρ κ : Fin N → ℝ) : Prop where
  pos : ∀ g ∈ H, 0 < A g ∧ 0 < d g
  norm : ∀ g ∈ H, A g ^ 2 + d g ^ 2 = 1 / 9
  row : ∀ g ∈ H, 3 / 2 ≤ ρ g
  key : ∀ g ∈ H, ∀ g' ∈ H, κ g = κ g' → g = g'
  turn : ∀ g ∈ H, ∀ g' ∈ H, κ g < κ g' → d g < d g'

/-- **A move of a leader in a good view** from `(P, v)` to `(P', v')`, `0 < P`, while the followers have the heights `y`: under one reading `X`, on the ray for one `g`; outwards if `g` is
not on its row, inwards if it is; to the end of the ray or at least `ε` far. -/
def Ride (H : Finset (Fin N)) (A d ρ κ y : Fin N → ℝ) (ε P v P' v' : ℝ) : Prop :=
  ∃ X, ∃ g ∈ H, ∃ s s' : ℝ, 0 < s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ On (A g) (d g) X s P v ∧ On (A g) (d g) X s' P' v' ∧
    (∀ g' ∈ H, Seen1 (A g') (d g') (ρ g') X (y g') P v) ∧ (∀ g' ∈ H, κ g' < κ g → y g' = X - ρ g') ∧
    ((s < s' ∧ y g ≠ X - ρ g ∧ (s' = 1 ∨ s + 3 * ε ≤ s')) ∨ (s' < s ∧ y g = X - ρ g ∧ (s' = 0 ∨ s' + 3 * ε ≤ s)))

/-- **A break that is cut short**: down or towards the base, at least `ε`. -/
def Fall (ε P v P' v' : ℝ) : Prop := P' ≤ P ∧ v' ≤ v ∧ (v' + ε ≤ v ∨ P' + ε ≤ P)

/-- The leader can go out for `q`, under `X`. -/
def Outs (H : Finset (Fin N)) (ρ κ y : Fin N → ℝ) (X : ℝ) (q : Fin N) : Prop :=
  y q = X ∧ (∀ g ∈ H, κ g < κ q → y g = X - ρ g) ∧ ∀ g ∈ H, y g = X ∨ y g = X - ρ g

theorem Fan.ray (F : Fan H A d ρ κ) {g g' : Fin N} (hg : g ∈ H) (hg' : g' ∈ H) {s s' : ℝ} (h0 : 0 < s) (h0' : 0 < s')
    (h1 : On (A g) (d g) X s P v) (h2 : On (A g') (d g') X s' P v) : s = s' ∧ g = g' := by
  have e1 : s * A g = s' * A g' := h1.1.symm.trans h2.1
  have e2 : s * d g = s' * d g' := by linarith [h1.2, h2.2]
  have es : s = s' := by
    have : (s - s') * (s + s') = 0 := by
      linear_combination 9 * (s * A g + s' * A g') * e1 + 9 * (s * d g + s' * d g') * e2 - 9 * s ^ 2 * F.norm g hg + 9 * s' ^ 2 * F.norm g' hg'
    rcases mul_eq_zero.1 this with k | k <;> linarith
  subst es
  have e3 := mul_left_cancel₀ h0.ne' e2
  refine ⟨rfl, F.key g hg g' hg' (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))⟩
  · exact (F.turn g' hg' g hg h).ne e3.symm
  · exact (F.turn g hg g' hg' h).ne e3

/-- **There is at most one outward ray while the followers rest.** -/
theorem Fan.one_out (F : Fan H A d ρ κ) {q g : Fin N} {X X' : ℝ} (hq : q ∈ H) (hg : g ∈ H) (h : Outs H ρ κ y X q) (h' : Outs H ρ κ y X' g) :
    X' = X ∧ g = q := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have r1 := F.row q hq
  have r2 := F.row g hg
  have e : X' = X := by rcases a3 g hg with h | h <;> rcases b3 q hq with h' | h' <;> linarith
  subst e
  refine ⟨rfl, F.key g hg q hq (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))⟩
  · linarith [b2 q hq h]
  · linarith [a2 g hg h]

/-- A move outwards in a good view is for `Outs`. -/
theorem Fan.outs (F : Fan H A d ρ κ) {g : Fin N} (hg : g ∈ H) {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (h1 : On (A g) (d g) X s P v)
    (hs : ∀ g' ∈ H, Seen1 (A g') (d g') (ρ g') X (y g') P v) (hc : ∀ g' ∈ H, κ g' < κ g → y g' = X - ρ g') (hy : y g ≠ X - ρ g) : Outs H ρ κ y X g := by
  have key : ∀ g' ∈ H, y g' = X ∨ y g' = X - ρ g' := fun g' hg' => by
    rcases hs g' hg' with h | h | ⟨-, -, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (F.ray hg hg' s0 one_pos h1 h).1 s1.ne
  exact ⟨(key g hg).resolve_right hy, hc, key⟩

/-- **Rounds are bounded while the followers rest.**  For fixed heights `y` of the followers of a half there is a rank in `ℕ` of the places of the leader, bounded by a number that does not depend
on `y`, that falls with every move in a good view and with every break that is cut short, as long as the leader stays inside and above `lo`. -/
theorem rank_exists (F : Fan H A d ρ κ) (y : Fin N → ℝ) (hε : 0 < ε) (hC1 : 1 ≤ C) (hC : ∀ g ∈ H, 1 ≤ C * A g) :
    ∃ Φ : ℝ → ℝ → ℕ, (∀ P v, 0 < P → P ≤ 1 / 3 → v ≤ hi → Φ P v ≤ 2 * Service.need ε (hi - lo + C) + Service.need (3 * ε) 1 + 2) ∧
      ∀ P v P' v', 0 < P → P ≤ 1 / 3 → v ≤ hi → 0 < P' → lo ≤ v' → (Ride H A d ρ κ y ε P v P' v' ∨ Fall ε P v P' v') → Φ P' v' < Φ P v := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ → ℕ, m = fun P v => Service.need ε (v + C * P - lo) := ⟨_, rfl⟩
  have m_le : ∀ P v, P ≤ 1 / 3 → v ≤ hi → m P v ≤ Service.need ε (hi - lo + C) := fun P v h1 h2 => by
    rw [hm]; exact need_mono hε (by nlinarith)
  have drop : ∀ P v P' v', 0 < P' → lo ≤ v' → v' + C * P' + ε ≤ v + C * P → m P' v' + 1 ≤ m P v := fun P v P' v' h1 h2 h3 => by
    rw [hm]
    have : 0 < C * P' := by positivity
    exact need_drop hε (by linarith) (.inr (by linarith))
  have fall : ∀ P v P' v', 0 < P' → lo ≤ v' → Fall ε P v P' v' → m P' v' + 1 ≤ m P v := fun P v P' v' h1 h2 ⟨h3, h4, h5⟩ => by
    refine drop P v P' v' h1 h2 ?_
    rcases h5 with h5 | h5 <;> nlinarith
  have home : ∀ g ∈ H, ∀ X s s' P v P' v', 0 < P' → lo ≤ v' → On (A g) (d g) X s P v → On (A g) (d g) X s' P' v' → s' < s → (s' = 0 ∨ s' + 3 * ε ≤ s) →
      m P' v' + 1 ≤ m P v := fun g hg X s s' P v P' v' h1 h2 h3 h4 h5 h6 => by
    refine drop P v P' v' h1 h2 ?_
    have h7 : s' + 3 * ε ≤ s := h6.resolve_left fun h => by rw [h4.1, h, zero_mul] at h1; exact h1.false
    have hd : d g ≤ 1 / 3 := by nlinarith [F.norm g hg, sq_nonneg (A g), (F.pos g hg).2]
    rw [h3.1, h3.2, h4.1, h4.2]
    nlinarith [mul_nonneg (sub_pos.2 h5).le (by linarith [hC g hg] : 0 ≤ C * A g - d g - 2 / 3)]
  by_cases hq : ∃ X, ∃ q ∈ H, Outs H ρ κ y X q
  swap
  · refine ⟨m, fun P v _ h1 h2 => by have := m_le P v h1 h2; omega, fun P v P' v' p0 p1 v1 p0' v0 h => ?_⟩
    rcases h with ⟨X, g, hg, s, s', s0, s1, s0', s1', e1, e2, hs, hc, ⟨h1, h2, -⟩ | ⟨h1, -, h3⟩⟩ | h
    · exact absurd ⟨X, g, hg, F.outs hg s0 (by linarith) e1 hs hc h2⟩ hq
    · exact home g hg X s s' P v P' v' p0' v0 e1 e2 h1 h3
    · exact fall P v P' v' p0' v0 h
  obtain ⟨X, q, hq, ho⟩ := hq
  obtain ⟨A0, d0⟩ := F.pos q hq
  have m1_le : ∀ P, 0 < P → Service.need (3 * ε) (1 - P / A q) ≤ Service.need (3 * ε) 1 := fun P h => need_mono (by linarith) (by
    have : 0 < P / A q := by positivity
    linarith)
  refine ⟨fun P v => if (X - v) * A q < P * d q then Service.need ε (hi - lo + C) + Service.need (3 * ε) 1 + 2 + m P v else
    if (X - v) * A q = P * d q then Service.need ε (hi - lo + C) + 1 + Service.need (3 * ε) (1 - P / A q) else m P v, fun P v h0 h1 h2 => ?_,
    fun P v P' v' p0 p1 v1 p0' v0 h => ?_⟩
  · have := m_le P v h1 h2
    have := m1_le P h0
    dsimp only
    split_ifs <;> omega
  have b1 := m_le P v p1 v1
  have b2 := m1_le P' p0'
  dsimp only
  rcases h with ⟨X', g, hg, s, s', s0, s1, s0', s1', e1, e2, hs, hc, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ | h
  · -- outwards: on the one outward ray
    obtain ⟨rfl, rfl⟩ := F.one_out hq hg ho (F.outs hg s0 (by linarith) e1 hs hc h2)
    have k1 : (X' - v) * A g = P * d g := by rw [e1.1, e1.2]; ring
    have k2 : (X' - v') * A g = P' * d g := by rw [e2.1, e2.2]; ring
    rw [ite_eq_right k2.not_lt, ite_eq_left k2, ite_eq_right k1.not_lt, ite_eq_left k1]
    have e3 : P / A g = s := by rw [e1.1]; field_simp
    have e4 : P' / A g = s' := by rw [e2.1]; field_simp
    rw [e3, e4]
    have := need_drop (q := 3 * ε) (d := 1 - s) (d' := 1 - s') (by linarith) (by linarith) (h3.imp (fun h => by linarith) fun h => by linarith)
    omega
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
        nlinarith [mul_pos p0 d0, mul_pos_of_neg_of_neg this (neg_neg_of_pos A0)]
    rw [ite_eq_left k1]
    split_ifs <;> omega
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
    split_ifs <;> first | omega | (exfalso; linarith)

end half

/-! ## One *Look* of a leader, counted inwards -/

section grid

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ε Ξ X ρ s v : ℝ} {l i g : Fin n} {z : ℝ × ℝ}

/-- How far the signal point for `g` is inside. -/
def inA (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : ℝ := -(Real.sign b * sigA col x b g)

/-- The numbers of one signal point. -/
theorem sig_num (h : Team x col e) (hodd : ¬ Odd n) (hb : Base n b) (h0 : b ≠ 0) (hg : g ∈ halfOf x b) :
    (0 < inA col x b g ∧ 0 < sigD col x b g ∧ inA col x b g ^ 2 + sigD col x b g ^ 2 = 1 / 9 ∧ 1 ≤ 3 * (n : ℝ) / 2 * inA col x b g) ∧
      ∃ j : ℕ, 1 ≤ j ∧ far x b g = j ∧ 0 < theta n (palette col).card j (rk (palette col) (col g)) ∧
        theta n (palette col).card j (rk (palette col) (col g)) < Real.pi / 2 ∧
        sigD col x b g = Real.sin (theta n (palette col).card j (rk (palette col) (col g))) / 3 := by
  obtain ⟨hf, ho⟩ := mem_half.1 hg
  obtain ⟨j, s, j1, j2, hs, hu⟩ := col_offset hb (h.onCol hf) ho hf
  have k1 := rk_pos (mem_palette col g)
  have k2 := rk_le (palette col) (col g)
  obtain ⟨t0, t1⟩ := theta_mem j1 j2 k1 k2
  obtain ⟨s', a, d, hs', ha, hd, had, hsg, hS⟩ := h.signal_form (col := col) hb hf ho
  have hsig : signalFor col x b 0 g = (b + s * (Real.cos (theta n (palette col).card j (rk (palette col) (col g))) / 3),
      0 - Real.sin (theta n (palette col).card j (rk (palette col) (col g))) / 3) := by
    unfold signalFor; rw [hu]; exact sig_eval n _ b 0 _ j1 hs
  have e1 := (hS 0).symm.trans hsig
  have e2 : s' * a = s * (Real.cos (theta n (palette col).card j (rk (palette col) (col g))) / 3) := by
    have := congrArg Prod.fst e1; simp only at this; linarith
  have e3 : d = Real.sin (theta n (palette col).card j (rk (palette col) (col g))) / 3 := by
    have := congrArg Prod.snd e1; simp only at this; linarith
  have hA : inA col x b g = a := by
    unfold inA sigA; rw [hS 0, hsg h0]; simp only
    rcases hs' with rfl | rfl <;> ring
  have hD : sigD col x b g = d := by unfold sigD; rw [hS 0]; simp only; ring
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have hac : a = Real.cos (theta n (palette col).card j (rk (palette col) (col g))) / 3 := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hκ0 : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
  have hπ := Real.pi_pos
  have hlow : 2 / (n : ℝ) ≤ Real.cos (theta n (palette col).card j (rk (palette col) (col g))) := by
    have j3 : 2 * (j : ℝ) + 2 ≤ n := by
      have : 2 * j + 2 ≤ n := by rcases Nat.not_odd_iff_even.1 hodd with ⟨q, hq⟩; omega
      exact_mod_cast this
    have k2' : (rk (palette col) (col g) : ℝ) ≤ (palette col).card := by exact_mod_cast k2
    have h1 : theta n (palette col).card j (rk (palette col) (col g)) ≤ Real.pi / 2 - Real.pi / n := by
      unfold theta
      calc _ ≤ ((n : ℝ) / 2 - 1) * (palette col).card * (Real.pi / (n * (palette col).card)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by field_simp
    have h2 : Real.pi / n ≤ Real.pi / 2 := div_le_div_of_nonneg_left hπ.le (by norm_num) (by
      have : (1 : ℝ) ≤ j := by exact_mod_cast j1
      linarith)
    have h3 := Real.mul_le_sin (x := Real.pi / n) (by positivity) h2
    rw [← Real.cos_pi_div_two_sub] at h3
    have h4 := Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith [div_pos hπ hn0]) h1
    calc 2 / (n : ℝ) = 2 / Real.pi * (Real.pi / n) := by field_simp
      _ ≤ _ := h3.trans h4
  refine ⟨⟨by rw [hA]; exact ha, by rw [hD]; exact hd, by rw [hA, hD]; exact had, ?_⟩, j, j1, ?_, t0, t1, by rw [hD, e3]⟩
  · rw [hA, hac]
    have := (div_le_iff₀ hn0).1 hlow
    linarith
  · unfold far; rw [hu]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rcases hs with rfl | rfl
    · rw [show b + 1 * (j : ℝ) - b = j by ring, abs_of_nonneg this]
    · rw [show b + -1 * (j : ℝ) - b = -j by ring, abs_neg, abs_of_nonneg this]

theorem fan_of (h : Team x col e) (hodd : ¬ Odd n) (hn : 6 ≤ n) (hb : Base n b) (h0 : b ≠ 0) :
    Fan (halfOf x b) (inA col x b) (sigD col x b) (below col) (far x b) := by
  have G := SevenSeenService.geo_of (col := col) h hodd hn hb
  refine ⟨fun g hg => ?_, fun g hg => ?_, G.row, G.key, fun g hg g' hg' hlt => ?_⟩
  · obtain ⟨⟨h1, h2, -⟩, -⟩ := sig_num h hodd hb h0 hg; exact ⟨h1, h2⟩
  · exact (sig_num h hodd hb h0 hg).1.2.2.1
  obtain ⟨-, j, j1, j2, t0, t1, e1⟩ := sig_num h hodd hb h0 hg
  obtain ⟨-, j', j1', j2', t0', t1', e1'⟩ := sig_num h hodd hb h0 hg'
  rw [e1, e1']
  have hπ := Real.pi_pos
  have hκ : (rk (palette col) (col g) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  have hk : (1 : ℝ) ≤ rk (palette col) (col g') := by exact_mod_cast rk_pos (mem_palette col g')
  have hjj : (j : ℝ) + 1 ≤ j' := by
    rw [j2, j2'] at hlt
    exact_mod_cast hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hκ0 : (0 : ℝ) < (palette col).card := by
    exact_mod_cast lt_of_lt_of_le (rk_pos (mem_palette col g)) (rk_le _ _)
  have : theta n (palette col).card j (rk (palette col) (col g)) < theta n (palette col).card j' (rk (palette col) (col g')) := by
    unfold theta
    exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) t1'.le this
  linarith

theorem on_in (h0 : b ≠ 0) (h : On (sigA col x b g) (sigD col x b g) X s (z.1 - b) z.2) : On (inA col x b g) (sigD col x b g) X s (-offs b z.1) z.2 := by
  refine ⟨?_, h.2⟩
  rw [offs_end h0, h.1]; unfold inA; ring

/-- **One *Look* of a leader inside, in a good view, that changes its target, is a `Ride`.** -/
theorem ride_of (h₀ : Team x₀ col e) (h : Team x col e) (hodd : ¬ Odd n) (hl : Leads x b l) (h0 : b ≠ 0) (hε : 0 < ε) (hT : Turn col x l ε z) (hS : Snd col x l)
    (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0) (hP : offs b (x l).1 < 0) (hz : z ≠ x l) {y : Fin n → ℝ} (hy : ∀ g ∈ halfOf x₀ b, y g = (x g).2) :
    Ride (halfOf x₀ b) (inA col x₀ b) (sigD col x₀ b) (below col) (far x₀ b) y ε (-offs b (x l).1) (x l).2 (-offs b z.1) z.2 := by
  have hx : (x l).1 ≠ b := fun e' => by rw [e', SevenOver.offs_self] at hP; exact hP.false
  have hW : ¬ ∃ H, WaitX x H := SevenLooseOver.no_wait hl hin
  have hH : ¬ ∃ H, HomeX x H := SevenLooseOver.no_home hin hodd h.n5
  have hout : ∀ β p, Leads x β p → ¬ Outside β (x p).1 := fun β p hp ho => by
    have hβ := SevenRowGroups.ne_zero h.n5 hodd hp.1
    unfold Outside at ho
    rw [ite_eq_right hβ, ← offs_end hβ] at ho
    linarith [hin β p hp]
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ l := fun hf e' => h.not_foll hl (e' ▸ hf)
  -- the view and the destination
  obtain ⟨Ξ, f, hf, ho, s, s0, s1, ex, seen, clr, β, b0, b1, hd, hgo⟩ : ∃ Ξ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      x l = onWay b Ξ (signalFor col x b Ξ f) s ∧
      (∀ g ∈ halfOf x₀ b, Seen1 (sigA col x₀ b g) (sigD col x₀ b g) (below col g) Ξ (x g).2 ((x l).1 - b) (x l).2) ∧
      (∀ g, Foll n (x g).1 → Own b (x g).1 → |(x g).1 - b| < |(x f).1 - b| → (x g).2 = rowOf col Ξ g) ∧
      ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ (β = 1 ∨ ε ^ 2 ≤ Service.sqDist (x l) z) ∧
        ((z = partWay (x l) (signalFor col x b Ξ f) β ∧ (x f).2 ≠ rowOf col Ξ f) ∨ (z = partWay (x l) (b, Ξ) β ∧ (x f).2 = rowOf col Ξ f)) := by
    by_cases hF : ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (SevenSeenInside.seenBy col x l a) Ξ
    · obtain ⟨a, ha, Ξ, hI⟩ := hF
      obtain ⟨h3, f, hf, hfo, s, s0, s1, e1⟩ := SevenSeenOver.off_ray hI (fun f hf => fne hf) hl hx
      obtain ⟨zt, β, b0, b1, hz, hd, hc⟩ := SevenSeenOver.lead_go h hodd hl hT hH hW hout ha hI ⟨f, hf, h3 f hf⟩
      have hzt : zt = (b, Ξ) := by
        rcases hc with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 hx
      have rows : ∀ g, Foll n (x g).1 → (x g).2 = rowOf col Ξ g := fun g hg => by
        have := h3 g hg
        unfold gap at this; linarith
      refine ⟨Ξ, f, hf, hfo, s, s0, s1, e1, fun g hg => .inr (.inl ?_), fun g hg _ _ => rows g hg, β, b0, b1, hd, .inr ⟨by rw [← hzt]; exact hz, rows f hf⟩⟩
      rw [rows g ((same_half h₀ h).1 hg).1, SevenSeenService.row_at]
    · obtain ⟨a, ha, -, Ξ, hI⟩ := hS
      have hI : InService n (palette col) (SevenSeenInside.seenBy col x l a) Ξ := hI.resolve_right fun h => hF ⟨a, ha, Ξ, h⟩
      obtain ⟨S, O⟩ := SevenSeenService.serve_of h hl hI
      have V := SevenSeenService.view_of h₀ h hl S O fun _ _ => rfl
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
      have hs0 : 0 < s := lt_of_le_of_ne s0 fun e' => hx (by rw [ex, ← e', onWay_zero])
      refine ⟨Ξ, f, hf, ho, s, s0, s1, ex, V.1, (O b l hl).1 f hf ho s hs0 s1 ex, β, b0, b1, hd, ?_⟩
      rcases hgo with ⟨e1, ⟨-, e2⟩, -⟩ | ⟨e1, -, e2⟩
      · exact .inl ⟨by rw [hz', e1], e2⟩
      · exact .inr ⟨by rw [hz', e1], e2⟩
  have hs0 : 0 < s := lt_of_le_of_ne s0 fun e' => hx (by rw [ex, ← e', onWay_zero])
  have hm : f ∈ halfOf x₀ b := (same_half h₀ h).2 ⟨hf, ho⟩
  have sg : signalFor col x₀ b Ξ f = signalFor col x b Ξ f := (h₀.same_signal h (mem_half.1 hm).1).symm
  have eb : ((b, Ξ) : ℝ × ℝ) = onWay b Ξ (signalFor col x b Ξ f) 0 := (onWay_zero _ _ _).symm
  have es : signalFor col x b Ξ f = onWay b Ξ (signalFor col x b Ξ f) 1 := (onWay_one _ _ _).symm
  have row' : ∀ g, rowOf col Ξ g = Ξ - below col g := fun g => rfl
  have close : ∀ g ∈ halfOf x₀ b, far x₀ b g < far x₀ b f → y g = Ξ - below col g := fun g hg hlt => by
    obtain ⟨gf, go⟩ := (same_half h₀ h).1 hg
    rw [hy g hg, clr g gf go ?_, row']
    unfold far at hlt
    rwa [← h₀.same_abs h (mem_half.1 hg).1, ← h₀.same_abs h (mem_half.1 hm).1] at hlt
  have seen' : ∀ g ∈ halfOf x₀ b, Seen1 (inA col x₀ b g) (sigD col x₀ b g) (below col g) Ξ (y g) (-offs b (x l).1) (x l).2 := fun g hg => by
    rw [hy g hg]
    rcases seen g hg with h1 | h1 | ⟨h1, h2, h3⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨h1, h2, on_in h0 h3⟩)
  have len : ∀ s' : ℝ, z = onWay b Ξ (signalFor col x b Ξ f) s' → ε ^ 2 ≤ Service.sqDist (x l) z → ε ^ 2 ≤ ((s' - s) / 3) ^ 2 := fun s' e1 h1 => by
    rw [e1] at h1; nth_rewrite 1 [ex] at h1
    rwa [Service.sqDist_way h hl.1 hf ho] at h1
  rcases hgo with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have e3 : z = onWay b Ξ (signalFor col x b Ξ f) (s + β * (1 - s)) := by
      rw [e1]; nth_rewrite 1 [ex]; nth_rewrite 2 [es]; exact mix_onWay _ _ _ _ _ _
    have p1 := mul_nonneg b0 (sub_nonneg.2 s1)
    have hlt : s < s + β * (1 - s) := lt_of_le_of_ne (by linarith) fun e' => hz (by rw [e3, ← e', ← ex])
    refine ⟨Ξ, f, hm, s, s + β * (1 - s), hs0, s1, by linarith, by nlinarith, on_in h0 (on_iff.2 (by rw [sg]; exact ex)), on_in h0 (on_iff.2 (by rw [sg]; exact e3)),
      seen', close, .inl ⟨hlt, by rw [hy f hm, ← row']; exact e2, ?_⟩⟩
    rcases hd with rfl | hd
    · left; ring
    · right
      have := SevenCalledBack.root hε (by linarith : 0 ≤ (s + β * (1 - s) - s) / 3) (len _ e3 hd)
      linarith
  · have e3 : z = onWay b Ξ (signalFor col x b Ξ f) (s + β * (0 - s)) := by
      rw [e1]; nth_rewrite 1 [ex]; rw [eb]; exact mix_onWay _ _ _ _ _ _
    have p1 := mul_nonneg b0 s0
    have p2 := mul_nonneg (sub_nonneg.2 b1) s0
    have hlt : s + β * (0 - s) < s := lt_of_le_of_ne (by linarith) fun e' => hz (by rw [e3, e', ← ex])
    refine ⟨Ξ, f, hm, s, s + β * (0 - s), hs0, s1, by linarith, by linarith, on_in h0 (on_iff.2 (by rw [sg]; exact ex)), on_in h0 (on_iff.2 (by rw [sg]; exact e3)),
      seen', close, .inr ⟨hlt, by rw [hy f hm, ← row']; exact e2, ?_⟩⟩
    rcases hd with rfl | hd
    · left; ring
    · right
      have := SevenCalledBack.root hε (by linarith : 0 ≤ -((s + β * (0 - s) - s) / 3)) (by rw [neg_sq]; exact len _ e3 hd)
      linarith

/-- **One *Look* of a follower that is sent by a leader off its base column**: it goes to a row under a reading `Ξ` that all other followers of its half fit, or at least `ε` down. -/
theorem call_of (h : Team x col e) (hodd : ¬ Odd n) (hε : 0 < ε) (hin : ∀ β p, Leads x β p → offs β (x p).1 < 0) (hi : Foll n (x i).1) (hT : Turn col x i ε z)
    (hz : z ≠ x i) (hc : z.1 = (x i).1) : ∃ b l, Leads x b l ∧ Own b (x i).1 ∧ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧
      (∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) ∧ (x i).2 ≤ Ξ ∧ row Ξ k ≤ z.2 ∧ z.2 < (x i).2 ∧
      (z.2 = row Ξ k ∨ z.2 + ε ≤ (x i).2) := by
  have hin' : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0 := fun β p hp => (hin β p hp).le
  obtain ⟨b₁, hb₁⟩ : ∃ b, Base n b := ⟨_, (base_even hodd).2 (.inl rfl)⟩
  obtain ⟨l₁, hl₁⟩ := h.lead_ex hb₁
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz', hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ (SevenLooseOver.no_home hin' hodd h.n5)
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ (SevenLooseOver.no_wait hl₁ hin')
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
  · have hne : (x l₁).1 ≠ b₁ := fun e' => by
      have := hin b₁ l₁ hl₁
      rw [e', SevenOver.offs_self] at this
      exact this.false
    exact absurd ⟨b₁, hl₁.1, _, hQ.mem fun e' => hu b₁ hl₁.1 (e' ▸ hl₁.2), hl₁.2, hne⟩ hno

end grid

/-! ## How often a follower can be sent while another one of its half waits -/

section count

/-- The rows under the two readings that a waiting follower at `Y`, with its row `a` below, allows. -/
def rowsAt (κ : ℕ) (Y a : ℝ) : Finset ℝ := (Finset.Icc 1 κ).image (row Y) ∪ (Finset.Icc 1 κ).image (row (Y + a))

/-- What is left of the way of a follower at the height `h`: least moves down, and rows below it. -/
def left (κ : ℕ) (ρ Y a h : ℝ) : ℕ :=
  if h ≤ Y + κ + 1 / 2 then Service.need ρ (h - (Y - κ - 1 / 2)) + ((rowsAt κ Y a).filter (· < h)).card else 0

theorem left_le {κ : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (Y a h : ℝ) : left κ ρ Y a h ≤ Service.need ρ (2 * κ + 1) + 2 * κ := by
  unfold left
  split_ifs with h1
  · have h2 : Service.need ρ (h - (Y - κ - 1 / 2)) ≤ Service.need ρ (2 * κ + 1) := need_mono hρ (by linarith)
    have h3 : ((rowsAt κ Y a).filter (· < h)).card ≤ κ + κ := by
      refine (Finset.card_filter_le _ _).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
      · exact Finset.card_image_le.trans (by simp)
      · exact Finset.card_image_le.trans (by simp)
    omega
  · omega

theorem left_lt {κ k : ℕ} {ρ Y a X h h' : ℝ} (hρ : 0 < ρ) (ha : 0 ≤ a ∧ a ≤ κ + 1 / 2) (hX : Y = X ∨ Y = X - a) (k1 : 1 ≤ k) (k2 : k ≤ κ)
    (h1 : h ≤ X) (h2 : row X k ≤ h') (h3 : h' < h) (h4 : h' = row X k ∨ h' + ρ ≤ h) : left κ ρ Y a h' < left κ ρ Y a h := by
  have hk : (k : ℝ) ≤ κ := by exact_mod_cast k2
  have h5 : Y ≤ X ∧ X ≤ Y + κ + 1 / 2 := by rcases hX with h | h <;> constructor <;> linarith [ha.1, ha.2, (Nat.cast_nonneg κ : (0 : ℝ) ≤ κ)]
  have h6 : Y - κ - 1 / 2 ≤ h' := by unfold row at h2; linarith
  unfold left
  rw [ite_eq_left (by linarith : h' ≤ Y + κ + 1 / 2), ite_eq_left (by linarith : h ≤ Y + κ + 1 / 2)]
  have hsub : (rowsAt κ Y a).filter (· < h') ⊆ (rowsAt κ Y a).filter (· < h) := fun q hq => by
    rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.trans h3⟩
  rcases h4 with h4 | h4
  · have h7 : h' ∈ rowsAt κ Y a := by
      unfold rowsAt
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image, h4]
      rcases hX with h | h
      · exact .inl ⟨k, Finset.mem_Icc.2 ⟨k1, k2⟩, by rw [h]⟩
      · exact .inr ⟨k, Finset.mem_Icc.2 ⟨k1, k2⟩, by rw [h, sub_add_cancel]⟩
    have h8 : Service.need ρ (h' - (Y - κ - 1 / 2)) ≤ Service.need ρ (h - (Y - κ - 1 / 2)) := need_mono hρ (by linarith)
    have h9 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun e' => by
      have : h' ∈ (rowsAt κ Y a).filter (· < h) := Finset.mem_filter.2 ⟨h7, h3⟩
      rw [← e', Finset.mem_filter] at this
      exact this.2.false⟩)
    omega
  · have := need_drop hρ (by linarith : 0 < h - (Y - κ - 1 / 2)) (.inr (by linarith : h' - (Y - κ - 1 / 2) ≤ h - (Y - κ - 1 / 2) - ρ))
    have := Finset.card_le_card hsub
    omega

end count

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g f : Fin w.1.n}
  {s t u v T T₁ N : ℕ} {B H : ℝ}

/-- Both leaders are strictly inside from `s` to `T`. -/
def Within (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t ≤ T → offs b (plc r α c t l).1 < 0 ∧ offs b' (plc r α c t l').1 < 0

/-- From `s` to `T` all followers rest. -/
def Rest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 → tgt r α c t g = plc r α c t g ∧ plc r α c t g = plc r α c s g

/-- The follower `g` gets a new target at `t`. -/
def Called (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  Inner w.1.n (plc r α c t g).1 ∧ r.Looks t g ∧ tgt r α c (t + 1) g ≠ plc r α c t g

theorem Within.symm (W : Within r α c b b' l l' s T) : Within r α c b' b l' l s T := fun t h1 h2 => (W t h1 h2).symm

theorem Within.mono (W : Within r α c b b' l l' s T) (h : s ≤ u) (h' : v ≤ T) : Within r α c b b' l l' u v := fun t h1 h2 => W t (by omega) (by omega)

theorem Within.all (D : Duo r α c e b b' l l') (W : Within r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 < 0 := by
  intro β p hp
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (W t h1 h2).1
  · exact (W t h1 h2).2

theorem Within.near (D : Duo r α c e b b' l l') (W : Within r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) : ∀ β p, Leads (plc r α c t) β p → Near (plc r α c t p).1 β := by
  intro β p hp
  have h3 := W.all D h1 h2 β p hp
  have h4 := (lead_offs hp (SevenRowGroups.ne_zero D.n5 D.even hp.1)).1
  unfold Near
  rw [← SevenOver.offs_abs]
  exact abs_lt.2 ⟨h4, by linarith⟩

theorem Within.team (D : Duo r α c e b b' l l') (W : Within r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e :=
  team_of (p := r.posAt t) D.n5 D.two w.2.2.2 (fun i => ((D.stay t).2 i).1) (W.near D h1 h2)

/-- **The next *Look*** of a robot finds it at its target. -/
theorem next_look (D : Duo r α c e b b' l l') (E : r.Epoch t u) (i : Fin w.1.n) : ∃ v, t ≤ v ∧ v < u ∧ r.Looks v i ∧ plc r α c v i = tgt r α c t i ∧
    tgt r α c v i = tgt r α c t i := by
  obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E i
  have hex : ∃ v, t ≤ v ∧ r.Looks v i := ⟨q, q1, q3⟩
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨q1, q3⟩
  have key : ∀ τ, t ≤ τ → τ ≤ Nat.find hex → tgt r α c τ i = tgt r α c t i := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ τ hτ ih =>
      intro h1
      rcases D.one τ i with ⟨β, -, -, -, e2⟩ | ⟨h, -⟩
      · rw [e2, ih (by omega)]
      · exact absurd ⟨hτ, h⟩ (Nat.find_min hex (by omega))
  exact ⟨_, g1, by omega, g2, (D.look g2).1.symm.trans (key _ g1 le_rfl), key _ g1 le_rfl⟩

/-- A robot that rests and gets no new target goes on resting. -/
theorem rest_on (D : Duo r α c e b b' l l') {i : Fin w.1.n} (h : tgt r α c s i = plc r α c s i)
    (hk : ∀ t, s ≤ t → t < T → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i) : ∀ t, s ≤ t → t ≤ T → tgt r α c t i = plc r α c t i ∧ plc r α c t i = plc r α c s i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨h, rfl⟩
  | succ t ht ih =>
    intro h1
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases D.one t i with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · have e3 : plc r α c (t + 1) i = plc r α c t i := by rw [e1, i1]; exact mix_self _ _
      exact ⟨by rw [e2, i1, e3], e3.trans i2⟩
    · rw [e2]; exact ⟨hk t ht (by omega) hl, i2⟩

/-- **Every break inside is cut short**, while `N + 3` epochs are left in an open run. -/
theorem Opn.cut (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (hP : offs b' (plc r α c t l').1 < 0)
    (hb : SevenLooseOver.Breaks r α c t l') (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) (t + 1) T) :
    Fall (δ / α) (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 ∧ tgt r α c (t + 1) l' ≠ plc r α c t l' := by
  have hρ := O.duo.step_pos
  have := epochs_le hE
  rcases O.break_leg (by omega) hb (by linarith) with h | h | h
  · exact (O.finished_end hB0 hR hb.1 hb.2.2.1 hb.2.1 h hN hE).elim
  · linarith [h.1]
  · rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨⟨by rw [h1], by linarith, .inl (by linarith)⟩, fun h => by rw [h] at h2; linarith⟩
    · exact ⟨⟨by linarith, h1.le, .inr (by linarith)⟩, fun h => by rw [h] at h2; linarith⟩

/-- The bound for the number of new targets of one leader while the followers rest. -/
def rounds (n κ : ℕ) (ρ B : ℝ) : ℕ := 2 * Service.need ρ (B + κ + 1 + 3 * n / 2) + Service.need (3 * ρ) 1 + 2

/-- **The rank of the leader `l'` in a run** while the followers rest: it is at most `rounds`, never rises, and falls with every new target. -/
theorem Opn.rank (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T)
    (R : Rest r α c s T) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hs : s ≤ T₁) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) :
    ∃ Φ : ℕ → ℕ, (∀ t, s ≤ t → t ≤ T₁ → Φ t ≤ rounds w.1.n (palette w.1.col).card (δ / α) B) ∧
      ∀ t, s ≤ t → t < T₁ → (tgt r α c (t + 1) l' = tgt r α c t l' ∧ Φ (t + 1) = Φ t) ∨ Φ (t + 1) < Φ t := by
  have D := O.duo
  have hρ := D.step_pos
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hT := epochs_le hE
  have h₀ := W.team D le_rfl (by omega)
  have hb := (D.lead' s).1
  have F := fan_of h₀ D.even hn hb D.b0'
  obtain ⟨g₀, hg₀⟩ := SevenSpan.inner_ex D.n5 (D.cells s)
  obtain ⟨Φ, hΦ1, hΦ2⟩ := rank_exists F (fun g => (plc r α c s g).2) (C := 3 * (w.1.n : ℝ) / 2) (lo := (plc r α c s g₀).2 - (palette w.1.col).card - 1)
    (hi := (plc r α c s g₀).2 + B) hρ (by have : (6 : ℝ) ≤ w.1.n := by exact_mod_cast hn
                                          linarith) (fun g hg => (sig_num h₀ D.even hb D.b0' hg).1.2.2.2)
  -- a pending target is a later place
  have good : ∀ t, s ≤ t → t ≤ T₁ → 0 < -offs b' (tgt r α c t l').1 ∧ -offs b' (tgt r α c t l').1 ≤ 1 / 3 ∧ (tgt r α c t l').2 ≤ (plc r α c s g₀).2 + B ∧
      (plc r α c s g₀).2 - (palette w.1.col).card - 1 ≤ (tgt r α c t l').2 := by
    intro t h1 h2
    obtain ⟨u, E, hE'⟩ := epochs_earlier h2 hE
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := next_look D E l'
    have h3 := epochs_le hE'
    obtain ⟨r1, r2⟩ := R v (by omega) (by omega) g₀ (D.inner v hg₀)
    rw [← v4]
    refine ⟨by linarith [(W v (by omega) (by omega)).2], by linarith [(lead_offs (D.lead' v) D.b0').1], ?_, not_lt.1 fun h => ?_⟩
    · rw [← r2]; exact ((hR v (by omega)).2 g₀ (D.inner v hg₀)).1.1
    · refine (O.lost_end hB0 hR (D.inner 0 hg₀) (s := v) (.inr (deep_iff.2 ?_)) hN (epochs_earlier v2.le hE')).elim
      rw [v5, ← v4, r1, r2]
      exact ⟨⟨h.le, h.le⟩, h.le, h.le⟩
  refine ⟨fun t => Φ (-offs b' (tgt r α c t l').1) (tgt r α c t l').2, fun t h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · obtain ⟨a1, a2, a3, -⟩ := good t h1 h2
    refine (hΦ1 _ _ a1 a2 a3).trans (le_of_eq ?_)
    unfold rounds
    rw [show (plc r α c s g₀).2 + B - ((plc r α c s g₀).2 - (palette w.1.col).card - 1) + 3 * (w.1.n : ℝ) / 2 = B + (palette w.1.col).card + 1 + 3 * w.1.n / 2 by ring]
  rcases D.one t l' with ⟨β, -, -, -, e2⟩ | ⟨hl, e1, -, hT'⟩
  · exact .inl ⟨e2, by simp only [e2]⟩
  by_cases hz : tgt r α c (t + 1) l' = plc r α c t l'
  · have e2 := hz.trans e1.symm
    exact .inl ⟨e2, by simp only [e2]⟩
  right
  obtain ⟨a1, a2, a3, -⟩ := good t h1 h2.le
  obtain ⟨c1, -, -, c4⟩ := good (t + 1) (by omega) h2
  have hin := W.all D h1 (by omega : t ≤ T)
  refine hΦ2 _ _ _ _ a1 a2 a3 c1 c4 ?_
  rw [e1]
  by_cases hS : Snd w.1.col (plc r α c t) l'
  · exact .inl (ride_of h₀ (W.team D h1 (by omega)) D.even (D.lead' t) D.b0' hρ hT' hS (fun β p hp => (hin β p hp).le) (W t h1 (by omega)).2 hz fun g hg => by
      have hg' : Inner w.1.n (plc r α c s g).1 := fun β hβ hw => h₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1
      exact congrArg Prod.snd (R t h1 (by omega) g (D.inner t hg')).2.symm)
  · have hb' : SevenLooseOver.Breaks r α c t l' := ⟨hl, hS, SevenLooseOver.no_home (fun β p hp => (hin β p hp).le) D.even D.n5, O.no_wait (by omega)⟩
    exact .inr (Opn.cut O hB0 hR (W t h1 (by omega)).2 hb' hN (epochs_earlier (by omega) hE)).1

/-- **In two epochs a leader gets a new target**, if both are inside and the followers rest. -/
theorem Opn.moves (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T)
    (R : Rest r α c s T) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (E₁ : r.Epoch s u) (E₂ : r.Epoch u v)
    (hE : r.EpochsBetween (N + 2 + 1) v T) : ∃ t, s ≤ t ∧ t < v ∧ (tgt r α c (t + 1) l ≠ tgt r α c t l ∨ tgt r α c (t + 1) l' ≠ tgt r α c t l') := by
  have D := O.duo
  by_contra hno
  push Not at hno
  have h1 := E₁.1
  have h2 := E₂.1
  have h3 := epochs_le hE
  have stop : ∀ p, (∀ t, s ≤ t → t < v → tgt r α c (t + 1) p = tgt r α c t p) → tgt r α c u p = plc r α c u p := fun p hp => by
    obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E₁ p
    exact (rest_on D (T := u) (D.look q3).1 (fun t t1 t2 hl => by rw [hp t (by omega) (by omega), (D.look hl).1]) u q2.le le_rfl).1
  have hrest : tgt r α c u = plc r α c u := funext fun j => by
    rcases Settle.inner_or D.n5 (D.cells u) j with hj | ⟨β, hj⟩
    · exact (R u h1 (by omega) j hj).1
    · rcases D.third hj with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact stop _ fun t t1 t2 => (hno t t1 t2).1
      · exact stop _ fun t t1 t2 => (hno t t1 t2).2
  have hI : SevenLooseOver.Inside r α c b l u := ⟨fun β q hq => ⟨W.near D h1 (by omega) β q hq, (W.all D h1 (by omega) β q hq).le⟩, fun h => by
    have := (W u h1 (by omega)).1
    rw [h, SevenOver.offs_self] at this
    exact this.false⟩
  obtain ⟨t, t1, t2, -, h4 | ⟨β, q, hq, h4⟩ | h4⟩ := SevenLooseOver.over_or_breaks D hn hrest hI E₂
  · exact O.opn t (by omega) h4
  · have E' := epochs_earlier (s' := t + 1) (by omega) hE
    have hlk := (D.look h4.1).1
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (Opn.cut O.symm hB0 (fun t ht => (hR t ht).symm) (W t (by omega) (by omega)).1 h4 hN E').2 (((hno t (by omega) t2).1).trans hlk)
    · exact (Opn.cut O hB0 hR (W t (by omega) (by omega)).2 h4 hN E').2 (((hno t (by omega) t2).2).trans hlk)
  · have := (W u h1 (by omega)).2
    rw [h4.1, SevenOver.offs_self] at this
    exact this.false

/-- **Resting followers do not keep a start open**: with both leaders inside, an open run has less than `2 (2 rounds + 1) + N + 3` epochs. -/
theorem Opn.rest_end (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T)
    (R : Rest r α c s T) (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (2 * (2 * rounds w.1.n (palette w.1.col).card (δ / α) B + 1) + (N + 2 + 1)) s T) : False := by
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  have hs := epochs_le E₁
  have hT := epochs_le E₂
  obtain ⟨Φ', a1, a2⟩ := Opn.rank O hn hB0 hR W R hN hs E₂
  obtain ⟨Φ, c1, c2⟩ := Opn.rank O.symm hn hB0 (fun t ht => (hR t ht).symm) W.symm R hN hs E₂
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
      obtain ⟨t, t1, t2, h2⟩ := Opn.moves O hn hB0 hR (W.mono ha le_rfl) (fun t h1 h2 g hg => by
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
      obtain ⟨t, t1, t2, h2⟩ := Opn.moves O hn hB0 hR (W.mono ha le_rfl) (fun t h1 h2 g hg => by
        obtain ⟨q1, q2⟩ := R t (by omega) h2 g hg
        exact ⟨q1, q2.trans (R a ha (by omega) g (O.duo.inner a hg)).2.symm⟩) hN E E' (epochs_earlier hv' E₂)
      have h3 := mono a ha t t1 (by omega)
      refine ih (t + 1) (by omega) ?_ (epochs_earlier (by omega) hv)
      rcases a2 t (by omega) (by omega) with ⟨h4, h6⟩ | h4 <;> rcases c2 t (by omega) (by omega) with ⟨h5, h7⟩ | h5
      · exact (h2.elim (fun h => h h5) fun h => h h4).elim
      all_goals omega
  exact key _ s le_rfl (by have := a1 s le_rfl hs; have := c1 s le_rfl hs; omega) E₁

/-- The number of epochs in which a follower is called. -/
def span (n κ : ℕ) (ρ H : ℝ) (N : ℕ) : ℕ := 2 * (2 * rounds n κ ρ (H + 4 * κ + 5) + 1) + (N + 2 + 1) + 1

/-- **Rounds without calls are bounded.**  Every even team of at least six robots, from any time `s` of a run from a frame: within `span` epochs the start is over, or a leader is on its base
column or outside, or some follower gets a new target. -/
theorem over_or_call (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (span w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ (0 ≤ offs b (plc r α c t l).1 ∨ 0 ≤ offs b' (plc r α c t l').1)) ∨
      ∃ t g, s ≤ t ∧ t < T ∧ Called r α c t g := by
  by_contra hno
  obtain ⟨hO, hno⟩ := not_or.1 hno
  obtain ⟨hx, hc⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have W : Within r α c b b' l l' s T := fun t h1 h2 => ⟨not_le.1 fun h => hx ⟨t, h1, h2, .inl h⟩, not_le.1 fun h => hx ⟨t, h1, h2, .inr h⟩⟩
  obtain ⟨u, E, hE⟩ := hE
  have h1 := E.1
  have h2 := epochs_le hE
  have still : ∀ t g, s ≤ t → t < T → Inner w.1.n (plc r α c t g).1 → r.Looks t g → tgt r α c (t + 1) g = plc r α c t g := fun t g t1 t2 hg hl => by
    by_contra h; exact hc ⟨t, g, t1, t2, hg, hl, h⟩
  refine Opn.rest_end O hn hB0 hR (W.mono h1 le_rfl) (fun t t1 t2 g hg => ?_) (by linarith) hE
  obtain ⟨q, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E g
  have key := rest_on D (T := T) (D.look q3).1 fun t t1 t2 hl => still t g (by omega) t2 (D.inner t hg) hl
  exact ⟨(key t (by omega) t2).1, (key t (by omega) t2).2.trans (key u q2.le (by omega)).2.symm⟩

/-- The number of calls while one follower of each half waits. -/
def calls (n κ : ℕ) (ρ : ℝ) : ℕ := n * (Service.need ρ (2 * κ + 1) + 2 * κ)

/-- **An open run with both leaders inside calls every follower of some half.**  Every even team of at least six robots, from any time `s` of a run from a frame: within
`(calls + 1) span + 1` epochs the start is over, or a leader is on its base column or outside, or in the half of one of the two leaders **every** follower got a new target. -/
theorem over_or_all_called (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween ((calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1) s T) :
    (∃ u ≤ T, Over r α c u) ∨ (∃ t, s ≤ t ∧ t ≤ T ∧ (0 ≤ offs b (plc r α c t l).1 ∨ 0 ≤ offs b' (plc r α c t l').1)) ∨
      ∃ β, (β = b ∨ β = b') ∧ ∀ g, Inner w.1.n (plc r α c s g).1 → Own β (plc r α c s g).1 → ∃ t, s ≤ t ∧ t < T ∧ Called r α c t g := by
  by_contra hno
  obtain ⟨hO, hno⟩ := not_or.1 hno
  obtain ⟨hx, hc⟩ := not_or.1 hno
  push Not at hc
  obtain ⟨f, hf, of, cf⟩ := hc b (.inl rfl)
  obtain ⟨f', hf', of', cf'⟩ := hc b' (.inr rfl)
  have hρ := D.step_pos
  have W : Within r α c b b' l l' s T := fun t h1 h2 => ⟨not_le.1 fun h => hx ⟨t, h1, h2, .inl h⟩, not_le.1 fun h => hx ⟨t, h1, h2, .inr h⟩⟩
  obtain ⟨u, E, hE⟩ := hE
  have h1 := E.1
  have h2 := epochs_le hE
  -- the two waiting followers rest from `u` on
  have wait : ∀ q, Inner w.1.n (plc r α c s q).1 → (∀ t, s ≤ t → t < T → ¬ Called r α c t q) → ∀ t, u ≤ t → t ≤ T → plc r α c t q = plc r α c u q := fun q hq hk => by
    obtain ⟨τ, q1, q2, q3⟩ := SevenSeenService.Sys.look_in E q
    have key := rest_on D (T := T) (D.look q3).1 fun t t1 t2 hl => by
      by_contra h; exact hk t (by omega) t2 ⟨D.inner t hq, hl, h⟩
    exact fun t t1 t2 => (key t (by omega) t2).2.trans (key u q2.le h2).2.symm
  have wf := wait f hf cf
  have wf' := wait f' hf' cf'
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℕ → Fin w.1.n → ℕ, Λ = fun t g => if Own b (plc r α c s g).1 then
      left (palette w.1.col).card (δ / α) (plc r α c u f).2 (below w.1.col f) (tgt r α c t g).2 else
      left (palette w.1.col).card (δ / α) (plc r α c u f').2 (below w.1.col f') (tgt r α c t g).2 := ⟨_, rfl⟩
  have hbel : ∀ q, 0 ≤ below w.1.col q ∧ below w.1.col q ≤ (palette w.1.col).card + 1 / 2 := fun q => by
    have : (rk (palette w.1.col) (w.1.col q) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    have : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := Nat.cast_nonneg _
    unfold SevenSeenService.below; constructor <;> linarith
  -- one event
  have ev : ∀ t, u ≤ t → t < T → ∀ g, Inner w.1.n (plc r α c s g).1 → Λ (t + 1) g ≤ Λ t g ∧ (Called r α c t g → Λ (t + 1) g < Λ t g) := by
    intro t t1 t2 g hg
    have hgt := D.inner t hg
    rcases D.one t g with ⟨β, -, -, -, e2⟩ | ⟨hl, e1, -, hT⟩
    · have : Λ (t + 1) g = Λ t g := by rw [hΛ]; simp only [e2]
      refine ⟨this.le, fun h => absurd ?_ h.2.2⟩
      rw [e2]; exact (D.look h.2.1).1
    by_cases hz : tgt r α c (t + 1) g = plc r α c t g
    · have : Λ (t + 1) g = Λ t g := by rw [hΛ]; simp only [hz, e1]
      exact ⟨this.le, fun h => absurd hz h.2.2⟩
    have tm := W.team D (by omega : s ≤ t) t2.le
    have ff : ∀ {q}, Inner w.1.n (plc r α c t q).1 → Foll w.1.n (plc r α c t q).1 := fun hq => hq.foll
    have hcol : (tgt r α c (t + 1) g).1 = (plc r α c t g).1 := by
      have k1 := Settle.inner_at D.n5 (D.cells t) hgt
      have hcy : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
      rw [Settle.inner_at D.n5 hcy (Settle.same_inner D.n5 (D.cells t) hcy hgt), k1]
    obtain ⟨β, p, hp, hown, X, k, k1, k2, hoth, m1, m2, m3, m4⟩ := call_of tm D.even hρ (W.all D (by omega) t2.le) (ff hgt) hT hz hcol
    have hcal : Called r α c t g := ⟨hgt, hl, hz⟩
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
        exact left_lt hρ (hbel f) h3 k1 k2 m1 m2 m3 m4
      · have o1 := (own_s _ g hg).1 hown
        have o2 : ¬ Own b (plc r α c s g).1 := fun h => D.ne (own_unique (D.lead s).1 (D.lead' s).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells s) hg⟩ h o1)
        rw [ite_eq_right o2, ite_eq_right o2, e1]
        have hfg : f' ≠ g := fun h => cf' t (by omega) t2 (h ▸ hcal)
        have h3 := hoth f' (ff (D.inner t hf')) ((own_s _ f' hf').2 of') hfg
        rw [wf' t t1 t2.le] at h3
        exact left_lt hρ (hbel f') h3 k1 k2 m1 m2 m3 m4
    exact ⟨hlt.le, fun _ => hlt⟩
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin w.1.n), I = Finset.univ.filter fun g => Inner w.1.n (plc r α c s g).1 := ⟨_, rfl⟩
  have mI : ∀ {g}, g ∈ I ↔ Inner w.1.n (plc r α c s g).1 := by rw [hI]; simp
  have mono : ∀ a, u ≤ a → ∀ t, a ≤ t → t ≤ T → ∑ g ∈ I, Λ t g ≤ ∑ g ∈ I, Λ a g := by
    intro a ha t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ t ht ih => exact fun h3 => (Finset.sum_le_sum fun g hg => (ev t (by omega) (by omega) g (mI.1 hg)).1).trans (ih (by omega))
  have key : ∀ k a, u ≤ a → ∑ g ∈ I, Λ a g ≤ k → r.EpochsBetween ((k + 1) * span w.1.n (palette w.1.col).card (δ / α) H N) a T → False := by
    have step : ∀ a T', u ≤ a → T' ≤ T → r.EpochsBetween (span w.1.n (palette w.1.col).card (δ / α) H N) a T' → ∃ t, a ≤ t ∧ t < T' ∧ ∑ g ∈ I, Λ (t + 1) g < ∑ g ∈ I, Λ a g := by
      intro a T' ha hT' hE'
      rcases over_or_call D hn hF hH hN hE' with ⟨τ, h3, h4⟩ | ⟨τ, h3, h4, h5⟩ | ⟨t, g, t1, t2, hcal⟩
      · exact absurd ⟨τ, by omega, h4⟩ hO
      · exact absurd ⟨τ, by omega, by omega, h5⟩ hx
      · have hg := D.inner s hcal.1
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
      rw [show (k + 1 + 1) * span w.1.n (palette w.1.col).card (δ / α) H N = span w.1.n (palette w.1.col).card (δ / α) H N +
        (k + 1) * span w.1.n (palette w.1.col).card (δ / α) H N by ring] at hE'
      obtain ⟨T', F₁, F₂⟩ := epochs_add _ hE'
      obtain ⟨t, t1, t2, h4⟩ := step a T' ha (epochs_le F₂) F₁
      exact ih (t + 1) (by omega) (by omega) (epochs_earlier (by omega) F₂)
  refine key _ u le_rfl ?_ hE
  calc ∑ g ∈ I, Λ u g ≤ ∑ _g ∈ I, (Service.need (δ / α) (2 * (palette w.1.col).card + 1) + 2 * (palette w.1.col).card) := Finset.sum_le_sum fun g _ => by
        rw [hΛ]; simp only; split_ifs <;> exact left_le hρ _ _ _
    _ ≤ _ := by
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ I).trans (by simp))

/-- **A break of a leader exactly `2/5` outside**: within `N + 2` epochs after it the start is over, or the places are a homecoming at some time. -/
theorem exact_break (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hb : SevenLooseOver.Breaks r α c t l') (h25 : offs b' (plc r α c t l').1 = 2 / 5)
    (hE : r.EpochsBetween (N + 2) (t + 1) T) : (∃ u ≤ T, Over r α c u) ∨ ∃ v, t + 1 ≤ v ∧ v ≤ T ∧ ∃ H, HomeX (plc r α c v) H := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  have := epochs_le hE
  obtain ⟨W, -, -, o₁, h₁, β, b0, b1, hA, e3, -, -⟩ := O.bad_look (by omega) hb.1 hb.2.2.1 hb.2.1
  have ho : 2 / 5 ≤ o₁ := by
    rcases hA with ⟨-, k, -⟩ | ⟨-, -, k, -⟩ | ⟨-, k, -⟩ | ⟨k, -⟩
    · rw [k, h25]
    · rw [k]; norm_num
    · rw [k]
    · exact absurd h25 k
  refine SevenLooseBreak.over_or_home D hF hH hN ⟨by rw [(D.look hb.1).2.1, h25]; norm_num, ?_⟩ hE
  rw [e3, h25]
  nlinarith [mul_nonneg b0 (sub_nonneg.2 ho)]

end runs

end SevenLooseCut

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
