module

public import MobilityMatters.Survey.Separation.Async.SevenLooseCut

@[expose] public section

/-!
# Loose even teams: a half does not lose a row twice

Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH).
Even teams of at least six robots, any number of colours, with both leaders strictly inside of their base columns.  `SevenLooseCut` shows that an open run calls **every** follower of some
half in a bounded number of epochs, and asks whether the halves can come down by a row again and again.

**Answer: no, from any time at which all robots rest**, so in particular from the start of a run.  In each half the near follower `ν` is never called after another one of the half has been
called (`near_first`).  A half is therefore fully called at most once, and the start is over, or a leader is on its base column or outside, within `bound` epochs (`over_or_out`).
This holds for `n = 6` and for every larger even `n`.

## The idea

* The signal points for `ν` are at least `a` inside, for every rank; those of the other followers of the half are less than `a` inside (`near_num`).
* A follower obeys only if all closer ones are on their rows (`rows_of_call`).  So when the first other follower is called, `ν` is on its row and the leader is less than `a` inside.
* If the leader rests, this is final (`rest_call`, item 1): above the low `ν` it does not dive, and it does not go out on the ray for `ν` again (`Kept`).
* If the leader only **passes** the signal point on a pending leg, that leg must be known.  A dive begins only if no follower is more than `3/4` lower (`break_in`).
  From this, `Fit` keeps four facts while only `ν` is called; `Fit.mark` says that a leader less than `a` inside and above a low `ν` has no target `a` or more inside, nor one
  too low (item 2).

## Status

| Statement (with its hypotheses) | Status |
|---|---|
| `Fit.look`, `Fit.move`, `Fit.fall`, `Fit.call`, `Kept.look`, `Kept.move`: one half in numbers (`F : Fan`, `ν` nearest, `a` between the signals, `Leg` for a new target) | PROVED here |
| `sig_at`, `near_num`: the signal points of a half (`h : Team`, even `n`, `hb : Base`, `ν` nearest) | PROVED here |
| `break_in`, `leg_of`: one *Look* of a leader inside (`hl : Leads`, `hT : Turn`, `hP` inside, for `break_in` only less than `2/5` outside; `leg_of` also: no leader outside) | PROVED here |
| `rows_of_call`: the closer followers are on their rows (`h : Team`, `6 ≤ n` even, `H : SevenPoor.Called`, `hT : Turn`, `hz` a new target) | PROVED here |
| `half_at`, `call_in`, `down`, `far_call`, `kept_on`, `fit_step`: the steps of a half (`W : Beside`: its own leader inside, the other one inside or on its base column) | PROVED here |
| Item 1, `rest_call` (`O : Opn`, `hn : 6 ≤ n`, `hB0`, `hR` the heights, `W : Within`, `hN` the size of `N`, `hE` `N + 3` epochs are left, `hν`, `hmin` `ν` is the nearest follower of the half, `hq`, `hne` `q` is another one, `hC` the call of `q`, `hrest` the leader rests, `hz` the near follower has no target above its place) | PROVED here |
| Items 1 and 2, `near_first` (as `rest_call`, but instead of `hC`, `hrest`, `hz`: `h0` all robots rest at `s`, `hs : s ≤ T₁`; the statement gives some `ν` of the half, that it is the nearest one is in the proof only) | PROVED here |
| Item 3, `over_or_out` (`D : Duo`, `hn : 6 ≤ n`, `hF : IsFrame`, `hH : Low`, `hN`, `h0` all robots rest at `s`, `hE : bound` epochs) | PROVED here |
| `start_over_or_out`: the same from time 0 (`D`, `hn`, `hF`, `hH`, `hN`, `hE`; the rest is proved) | PROVED here |
| The same bound from a time `s` with **pending moves** | OPEN, see below |
| Item 4: a dive exactly on the base column (`SevenLooseBreak.Plumb`); leaders on their base columns or outside | OPEN |
| Odd teams | NOT TREATED here |
| Theorem 2 of the paper | NOT STATED here |

`Duo` is: an admitted run, even `n ≥ 5`, two colours, the two leaders.  `Opn` adds that the start is a frame and is not over up to `T`.  A size `N` exists by
`SevenLooseBreak.count_exists`.  The second alternative of `over_or_out` is not a contradiction and nothing is proved here about what comes after it.

**Pending moves matter.**  A scripted simulation (not in Lean; the rules of the program, equations checked modulo a prime, inequalities in floating point) has, for six robots and three
colours, a state with pending moves from which both halves come down in turn, checked for six half-cycles of a pattern that repeats after a shift by `7/2`.  It is not shown that
a run from a frame reaches this state, so it refutes nothing.  By `near_first` a run that stayed inside since a rest does not reach it.  It only says why `h0` is there: the places
and targets of one moment do not give the bound.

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

namespace SevenLooseHalves

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenReturns (offs_mix offs_end)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenRowGroups (Fol colOf at_col on_col foll_far fol_iff sig_shift sig_point ne_zero)
open SevenRowsNear (foll_of rowOf_eq)
open SevenSeenService (On Seen1 halfOf sigA sigD below far mem_half same_half)
open SevenLooseBreak (Opn Low Rel Finished Least)
open SevenLooseCut (Fan Ride Outs inA sig_num fan_of ride_of Within calls span over_or_all_called)

/-! ## One half in numbers -/

section half

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ y y' : Fin N → ℝ} {ν q : Fin N} {τ a P v P' v' X β z z' ε R h : ℝ}

/-- **The nearest follower is low**: its height `h` is under the leader, at place and target, as if it were on its row (`R` below the reading), and the leader does not go to a place
as far inside as `a`. -/
def Lie (R a P v P' v' h : ℝ) : Prop := h + R ≤ v + 1 / 3 ∧ h + R ≤ v' + 1 / 3 ∧ (P < a → P' < a)

/-- Some follower is more than `3/4` below `v`: from there a break does not dive. -/
def Under (I : Finset (Fin N)) (y : Fin N → ℝ) (v : ℝ) : Prop := ∃ g ∈ I, y g + 3 / 4 < v

/-- **One new target of the leader**, at rest at `(P, v)`: none; a move in a good view; a level break, only above a follower that is more than `3/4` lower; a dive, only if no
follower is more than `3/4` lower. -/
def Leg (H I : Finset (Fin N)) (A d ρ κ y : Fin N → ℝ) (ε P v P' v' : ℝ) : Prop :=
  (P' = P ∧ v' = v) ∨ Ride H A d ρ κ y ε P v P' v' ∨ (v' = v ∧ P' ≤ P ∧ Under I y v) ∨ (P' = P ∧ v' ≤ v ∧ ∀ g ∈ I, v - 3 / 4 ≤ y g)

/-- **What a half keeps while only its nearest follower `ν` is called.**  The leader is at `(P, v)` with the target `(P', v')`, the followers at the heights `y`, and `z` is the target of
`ν`.  `leg`: what the way of the leader looks like; `mark`: if the leader is less than `a` inside and `ν` is low for its place, `ν` is low; `others`: a low other follower stays
low; `pend`: a pending call of `ν` was under a reading `X` that the others still fit, and the leader is not above the ray for `ν` under `X`. -/
structure Fit (H I : Finset (Fin N)) (ρ y : Fin N → ℝ) (ν : Fin N) (τ a P v P' v' z : ℝ) : Prop where
  leg : Lie (ρ ν) a P v P' v' (y ν) ∨ (v' ≤ v ∧ v' + P' * τ ≤ v + P * τ ∧ (P' < P → v' = v ∧ Under I y v))
  mark : P < a → y ν + ρ ν ≤ v + 1 / 3 → Lie (ρ ν) a P v P' v' (y ν)
  others : ∀ q ∈ H, q ≠ ν → y q + 3 / 4 < v → y q + 3 / 4 < v'
  pend : z < y ν → Lie (ρ ν) a P v P' v' (y ν) ∨ ∃ X, (∀ q ∈ H, q ≠ ν → y q = X ∨ (y q = X - ρ q ∧ y q + 3 / 4 < v)) ∧ y ν ≤ X ∧ v ≤ X ∧
    (X - ρ ν + 1 ≤ z ∨ (v + P * τ ≤ X ∧ (P < a → v' = v ∧ v + P * τ < X ∧ P' < a ∧ Under I y v)))

/-- **`ν` stays low for ever**: it is low, and the leader and its target are less than `a` inside. -/
def Kept (R a P v P' v' h : ℝ) : Prop := h + R ≤ v + 1 / 3 ∧ h + R ≤ v' + 1 / 3 ∧ P < a ∧ P' < a

theorem mix_lt (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : P < a) (h' : P' < a) : P + β * (P' - P) < a := by
  rcases b0.eq_or_lt with rfl | b0
  · linarith
  · nlinarith [mul_pos b0 (sub_pos.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 h).le]

theorem lt_mix (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a < v) (h' : a < v') : a < v + β * (v' - v) := by
  have := mix_lt (P := -v) (P' := -v') (a := -a) b0 b1 (by linarith) (by linarith)
  linarith

theorem le_mix' (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : a ≤ v) (h' : a ≤ v') : a ≤ v + β * (v' - v) := by
  nlinarith [mul_nonneg b0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)]

/-- **A move in a good view.**  Either `ν` is on its row, or the leader goes out on the ray for `ν` while no follower is between `X` and its row. -/
theorem ride_cases (F : Fan H A d ρ κ) (hν : ν ∈ H) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (ha : ∀ g ∈ H, g ≠ ν → A g < a) (hd : ∀ g ∈ H, d g ≤ 1 / 3)
    (hR : Ride H A d ρ κ y ε P v P' v') : (∀ q ∈ H, y q + 3 / 4 < v → y q + 3 / 4 < v') ∧ ∃ X, v ≤ X ∧ X - 1 / 3 ≤ v ∧ X - 1 / 3 ≤ v' ∧
      ((y ν = X - ρ ν ∧ (P < a → P' < a)) ∨
        (y ν = X ∧ v + P * (d ν / A ν) = X ∧ v' + P' * (d ν / A ν) = X ∧ P ≤ P' ∧ v' ≤ v ∧ ∀ q ∈ H, y q = X ∨ y q = X - ρ q)) := by
  obtain ⟨X, g, hg, s, s', s0, s1, s0', s1', h1, h2, hs, hc, hgo⟩ := hR
  obtain ⟨p1, p2⟩ := F.pos g hg
  have d3 := hd g hg
  have e1 : P = s * A g := h1.1
  have e2 : v = X - s * d g := h1.2
  have e3 : P' = s' * A g := h2.1
  have e4 : v' = X - s' * d g := h2.2
  have v1 : v ≤ X := by rw [e2]; nlinarith
  have v2 : X - 1 / 3 ≤ v := by rw [e2]; nlinarith
  have v3 : X - 1 / 3 ≤ v' := by rw [e4]; nlinarith
  rcases hgo with ⟨hlt, hy, -⟩ | ⟨hlt, hy, -⟩
  · obtain ⟨o1, o2, o3⟩ := F.outs hg s0 (lt_of_lt_of_le hlt s1') h1 hs hc hy
    refine ⟨fun q hq h => ?_, X, v1, v2, v3, ?_⟩
    · rcases o3 q hq with h' | h'
      · linarith
      · linarith [F.row q hq]
    by_cases e : g = ν
    · subst e
      refine .inr ⟨o1, ?_, ?_, by rw [e1, e3]; nlinarith, by rw [e2, e4]; nlinarith, o3⟩
      · rw [e1, e2]; field_simp; ring
      · rw [e3, e4]; field_simp; ring
    · refine .inl ⟨hc ν hν (hmin g hg e), fun _ => ?_⟩
      have := ha g hg e
      rw [e3]; nlinarith
  · refine ⟨fun q _ h => ?_, X, v1, v2, v3, .inl ⟨?_, fun h => ?_⟩⟩
    · have : v < v' := by rw [e2, e4]; nlinarith
      linarith
    · by_cases e : g = ν
      · subst e; exact hy
      · exact hc ν hν (hmin g hg e)
    · have : P' < P := by rw [e1, e3]; nlinarith
      linarith

/-- A pending call of `ν` is seen on the reading of the call: the leader cannot go out for `ν` again from less than `a` inside. -/
theorem Fit.ride (T : Fit H I ρ y ν τ a P v P v z) (F : Fan H A d ρ κ) (hν : ν ∈ H) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (hq : q ∈ H ∧ q ≠ ν)
    (ha : ∀ g ∈ H, g ≠ ν → A g < a) (hd : ∀ g ∈ H, d g ≤ 1 / 3) (hτ : τ = d ν / A ν) (hR : Ride H A d ρ κ y ε P v P' v') :
    Fit H I ρ y ν τ a P v P' v' z := by
  obtain ⟨ho, X, v1, v2, v3, ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5, h6⟩⟩ := ride_cases F hν hmin ha hd hR
  · have hL : Lie (ρ ν) a P v P' v' (y ν) := ⟨by linarith, by linarith, h2⟩
    exact ⟨.inl hL, fun _ _ => hL, fun q hq _ => ho q hq, fun _ => .inl hL⟩
  · rw [← hτ] at h2 h3
    have hr := F.row ν hν
    refine ⟨.inr ⟨h5, by linarith, fun h => absurd h (not_lt.2 h4)⟩, fun _ h => by linarith, fun q hq _ => ho q hq, fun hz => .inr ?_⟩
    rcases T.pend hz with h | ⟨X₁, k1, k2, k3, k4⟩
    · linarith [h.1]
    refine ⟨X₁, k1, k2, k3, k4.imp_right fun ⟨m1, m2⟩ => ⟨m1, fun hP => ?_⟩⟩
    have e : X₁ = X := by
      have r := F.row q hq.1
      rcases k1 q hq.1 hq.2 with h | ⟨h, h'⟩ <;> rcases h6 q hq.1 with h'' | h'' <;> linarith
    have := (m2 hP).2.1
    linarith

/-- **One new target of the leader** keeps `Fit`. -/
theorem Fit.look (T : Fit H I ρ y ν τ a P v P v z) (F : Fan H A d ρ κ) (hν : ν ∈ H) (hI : H ⊆ I) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (hq : q ∈ H ∧ q ≠ ν)
    (ha : ∀ g ∈ H, g ≠ ν → A g < a) (hd : ∀ g ∈ H, d g ≤ 1 / 3) (hτ : τ = d ν / A ν) (hR : Leg H I A d ρ κ y ε P v P' v') :
    Fit H I ρ y ν τ a P v P' v' z := by
  have hτ0 : 0 < τ := by rw [hτ]; exact div_pos (F.pos ν hν).2 (F.pos ν hν).1
  have hr := F.row ν hν
  rcases hR with ⟨rfl, rfl⟩ | hR | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact T
  · exact T.ride F hν hmin hq ha hd hτ hR
  · have hL : y ν + ρ ν ≤ v' + 1 / 3 → Lie (ρ ν) a P v' P' v' (y ν) := fun h => ⟨h, h, fun h => lt_of_le_of_lt h1 h⟩
    refine ⟨.inr ⟨le_rfl, by nlinarith, fun _ => ⟨rfl, h2⟩⟩, fun _ => hL, fun q hq hq' h => h, fun hz => ?_⟩
    rcases T.pend hz with h | ⟨X₁, k1, k2, k3, k4⟩
    · exact .inl (hL h.1)
    · exact .inr ⟨X₁, k1, k2, k3, k4.imp_right fun ⟨m1, m2⟩ => ⟨m1, fun hP => ⟨rfl, (m2 hP).2.1, lt_of_le_of_lt h1 hP, h2⟩⟩⟩
  · have hh := h2 ν (hI hν)
    refine ⟨.inr ⟨h1, by linarith, fun h => absurd h (lt_irrefl _)⟩, fun _ h => by linarith, fun q hq _ h => by linarith [h2 q (hI hq)], fun hz => .inr ?_⟩
    rcases T.pend hz with h | ⟨X₁, k1, k2, k3, k4⟩
    · linarith [h.1]
    refine ⟨X₁, k1, k2, k3, k4.imp_right fun ⟨m1, m2⟩ => ⟨m1, fun hP => ?_⟩⟩
    obtain ⟨g, hg, h⟩ := (m2 hP).2.2.2
    linarith [h2 g hg]

/-- **The leader goes on** to its target. -/
theorem Fit.move (T : Fit H I ρ y ν τ a P v P' v' z) (hτ : 0 < τ) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Fit H I ρ y ν τ a (P + β * (P' - P)) (v + β * (v' - v)) P' v' z := by
  have back : P + β * (P' - P) < a → a ≤ P → P' < P := fun h h' => by
    by_contra hc
    nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 hc))]
  have lie : Lie (ρ ν) a P v P' v' (y ν) → Lie (ρ ν) a (P + β * (P' - P)) (v + β * (v' - v)) P' v' (y ν) := fun ⟨h1, h2, h3⟩ => by
    refine ⟨?_, h2, fun h => ?_⟩
    · have := le_mix' (v := v) (v' := v') (a := y ν + ρ ν - 1 / 3) b0 b1 (by linarith) (by linarith : y ν + ρ ν - 1 / 3 ≤ v'); linarith
    · by_cases hP : P < a
      · exact h3 hP
      · linarith [back h (not_lt.1 hP), not_lt.1 hP, (by nlinarith [back h (not_lt.1 hP)] : P' ≤ P + β * (P' - P))]
  refine ⟨?_, fun hP h => ?_, fun q hq hq' h => ?_, fun hz => ?_⟩
  · rcases T.leg with h | ⟨h1, h2, h3⟩
    · exact .inl (lie h)
    refine .inr ⟨by nlinarith, by nlinarith, fun h => ?_⟩
    have hlt : P' < P := by by_contra hc; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 hc))]
    obtain ⟨e, h4⟩ := h3 hlt
    rw [e, sub_self, mul_zero, add_zero]; exact ⟨rfl, h4⟩
  · rcases T.leg with h' | ⟨h1, h2, h3⟩
    · exact lie h'
    by_cases hPa : P < a
    · exact lie (T.mark hPa (by nlinarith))
    · have hlt := back hP (not_lt.1 hPa)
      obtain ⟨e, -⟩ := h3 hlt
      rw [e, sub_self, mul_zero, add_zero] at h ⊢
      exact ⟨h, h, fun h => by nlinarith⟩
  · by_cases h1 : y q + 3 / 4 < v
    · exact T.others q hq hq' h1
    · by_contra h2
      nlinarith [mul_nonneg b0 (sub_nonneg.2 (not_lt.1 h2)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 (not_lt.1 h1))]
  · rcases T.leg with h' | ⟨h1, h2, h3⟩
    · exact .inl (lie h')
    rcases T.pend hz with h | ⟨X, k1, k2, k3, k4⟩
    · exact .inl (lie h)
    refine .inr ⟨X, fun q hq hq' => (k1 q hq hq').imp_right fun ⟨m1, m2⟩ => ⟨m1, lt_mix b0 b1 m2 (T.others q hq hq' m2)⟩, k2, by nlinarith,
      k4.imp_right fun ⟨m1, m2⟩ => ⟨by nlinarith, fun hP => ?_⟩⟩
    by_cases hPa : P < a
    · obtain ⟨e, n1, n2, n3⟩ := m2 hPa
      rw [e, sub_self, mul_zero, add_zero]
      exact ⟨rfl, by rw [e] at h2; nlinarith, n2, n3⟩
    · have hlt := back hP (not_lt.1 hPa)
      obtain ⟨e, h4⟩ := h3 hlt
      rw [e, sub_self, mul_zero, add_zero]
      exact ⟨rfl, by nlinarith [not_lt.1 hPa], by nlinarith, h4⟩

/-- **The followers go on**: `ν` not below its target, the other ones of the half rest. -/
theorem Fit.fall (T : Fit H I ρ y ν τ a P v P' v' z) (hν : ν ∈ I) (h1 : ∀ g ∈ I, y' g ≤ y g) (h2 : z ≤ y' ν) (h3 : ∀ q ∈ H, q ≠ ν → y' q = y q) :
    Fit H I ρ y' ν τ a P v P' v' z := by
  have hy := h1 ν hν
  have lie : Lie (ρ ν) a P v P' v' (y ν) → Lie (ρ ν) a P v P' v' (y' ν) := fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, h3⟩
  have low : Under I y v → Under I y' v := fun ⟨g, hg, h⟩ => ⟨g, hg, by linarith [h1 g hg]⟩
  refine ⟨T.leg.imp lie fun ⟨a1, a2, a3⟩ => ⟨a1, a2, fun h => (a3 h).imp_right low⟩, fun hP h => ?_, fun q hq hq' => by rw [h3 q hq hq']; exact T.others q hq hq',
    fun hz => (T.pend (by linarith)).imp lie fun ⟨X, k1, k2, k3, k4⟩ => ⟨X, fun q hq hq' => by rw [h3 q hq hq']; exact k1 q hq hq', by linarith, k3,
      k4.imp_right fun ⟨m1, m2⟩ => ⟨m1, fun hP => ⟨(m2 hP).1, (m2 hP).2.1, (m2 hP).2.2.1, low (m2 hP).2.2.2⟩⟩⟩⟩
  rcases hy.eq_or_lt with e | hlt
  · rw [e] at h ⊢; exact T.mark hP h
  rcases T.pend (by linarith) with h' | ⟨X, k1, k2, k3, k4 | ⟨m1, m2⟩⟩
  · exact lie h'
  · linarith
  · obtain ⟨e, -, n2, -⟩ := m2 hP
    exact ⟨h, by rw [e]; exact h, fun _ => n2⟩

/-- **A new target of `ν`**: none, or a call from the signal point `(P, v)`, at least `a` inside, under `X`. -/
theorem Fit.call (T : Fit H I ρ y ν τ a P v P' v' z) (hr : ∀ q ∈ H, 3 / 2 ≤ ρ q) (h : y ν ≤ z' ∨ (a ≤ P ∧ ∃ X, (∀ q ∈ H, q ≠ ν → y q = X ∨ y q = X - ρ q) ∧
      y ν ≤ X ∧ v ≤ X ∧ X - 1 / 3 ≤ v ∧ (X - ρ ν + 1 ≤ z' ∨ v + P * τ ≤ X))) : Fit H I ρ y ν τ a P v P' v' z' := by
  refine ⟨T.leg, T.mark, T.others, fun hz => ?_⟩
  rcases h with h | ⟨hP, X, k1, k2, k3, k4, k5⟩
  · exact absurd hz (not_lt.2 h)
  · exact .inr ⟨X, fun q hq hq' => (k1 q hq hq').imp_right fun e => ⟨e, by linarith [hr q hq]⟩, k2, k3, k5.imp_right fun m => ⟨m, fun h => absurd h (not_lt.2 hP)⟩⟩

/-- `Kept` lasts while the leader goes on and `ν` falls. -/
theorem Kept.move (T : Kept R a P v P' v' h) (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z ≤ h) : Kept R a (P + β * (P' - P)) (v + β * (v' - v)) P' v' z := by
  obtain ⟨h1, h2, h3, h4⟩ := T
  have := le_mix' (v := v) (v' := v') (a := h + R - 1 / 3) b0 b1 (by linarith) (by linarith : h + R - 1 / 3 ≤ v')
  exact ⟨by linarith, by linarith, mix_lt b0 b1 h3 h4, h4⟩

/-- `Kept` lasts at a new target of the leader: above a low follower it does not dive, and on the ray for `ν` it does not go out. -/
theorem Kept.look (T : Kept (ρ ν) a P v P v (y ν)) (F : Fan H A d ρ κ) (hν : ν ∈ H) (hI : H ⊆ I) (hmin : ∀ g ∈ H, g ≠ ν → κ ν < κ g)
    (ha : ∀ g ∈ H, g ≠ ν → A g < a) (hd : ∀ g ∈ H, d g ≤ 1 / 3) (hR : Leg H I A d ρ κ y ε P v P' v') : Kept (ρ ν) a P v P' v' (y ν) := by
  obtain ⟨h1, -, h3, -⟩ := T
  have hr := F.row ν hν
  rcases hR with ⟨rfl, rfl⟩ | hR | ⟨rfl, k1, -⟩ | ⟨-, -, k2⟩
  · exact ⟨h1, h1, h3, h3⟩
  · obtain ⟨-, X, v1, v2, v3, ⟨m1, m2⟩ | ⟨m1, -⟩⟩ := ride_cases F hν hmin ha hd hR
    · exact ⟨h1, by linarith, h3, m2 h3⟩
    · linarith
  · exact ⟨h1, h1, h3, lt_of_le_of_lt k1 h3⟩
  · linarith [k2 ν (hI hν)]

end half

/-! ## Signal points, the break rule, and the rows of the closer followers -/

section grid

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b ε X u ρ : ℝ} {l i ν : Fin n} {k : ℕ} {z : ℝ × ℝ} {I : Finset (Fin n)}

/-- The signal points for one column, for every rank `k`: the distance inside is `cos θ / 3`, the depth is `sin θ / 3`. -/
theorem sig_at (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (ho : Own b u) (hf : Foll n u) : ∃ j : ℕ, 1 ≤ j ∧ |u - b| = j ∧
    ∀ (κ k : ℕ) (X : ℝ), 1 ≤ k → k ≤ κ → 0 < theta n κ j k ∧ theta n κ j k < Real.pi / 2 ∧
      -offs b (sig n κ b X u k).1 = Real.cos (theta n κ j k) / 3 ∧ (sig n κ b X u k).2 = X - Real.sin (theta n κ j k) / 3 := by
  have hb0 := ne_zero hn hodd hb
  obtain ⟨j, s, j1, j2, hs, hv⟩ := col_offset hb hu ho hf
  refine ⟨j, j1, ?_, fun κ k X k1 k2 => ?_⟩
  · have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rw [hv]
    rcases hs with rfl | rfl
    · rw [show b + 1 * (j : ℝ) - b = j by ring, abs_of_nonneg this]
    · rw [show b + -1 * (j : ℝ) - b = -j by ring, abs_neg, abs_of_nonneg this]
  obtain ⟨t0, t1⟩ := theta_mem j1 j2 k1 k2
  have hneg := (sig_point (Ξ := X) hn hodd hb hu ho hf k1 k2).1
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  rw [hv, sig_eval n κ b X k j1 hs, offs_end hb0] at hneg
  refine ⟨t0, t1, ?_, by rw [hv, sig_eval n κ b X k j1 hs]⟩
  rw [hv, sig_eval n κ b X k j1 hs, offs_end hb0]
  simp only at hneg ⊢
  rcases sign_cases hb0 with h | h <;> rw [h] at hneg ⊢ <;> rcases hs with rfl | rfl <;> linarith

theorem theta_le {κ j k k' : ℕ} (h : k ≤ k') : theta n κ j k ≤ theta n κ j k' := by
  unfold theta
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem theta_lt {κ j j' k k' : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (h : k ≤ κ) (h' : 1 ≤ k') (hj : j < j') : theta n κ j k < theta n κ j' k' := by
  unfold theta
  have h1 : (k : ℝ) ≤ κ := by exact_mod_cast h
  have h2 : (1 : ℝ) ≤ k' := by exact_mod_cast h'
  have h3 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hj
  have h4 : (0 : ℝ) < κ := by exact_mod_cast (by omega : 0 < κ)
  have h5 : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_lt_mul_of_pos_right (by nlinarith) (by positivity)

/-- **The nearest follower `ν` of a half has its signal points farther inside** than every other one, for all ranks: `a` separates them.  And a signal of rank at least that of `ν` is not above
the ray for `ν` with its own rank. -/
theorem near_num (h : Team x col e) (hodd : ¬ Odd n) (hb : Base n b) (hν : ν ∈ halfOf x b) (hmin : ∀ g ∈ halfOf x b, g ≠ ν → far x b ν < far x b g) :
    ∃ a : ℝ, (∀ (k : ℕ) (X : ℝ), 1 ≤ k → k ≤ (palette col).card → a ≤ -offs b (sig n (palette col).card b X (x ν).1 k).1 ∧
      X - 1 / 3 ≤ (sig n (palette col).card b X (x ν).1 k).2 ∧ (sig n (palette col).card b X (x ν).1 k).2 ≤ X ∧ (k < rk (palette col) (col ν) ∨
        (sig n (palette col).card b X (x ν).1 k).2 + -offs b (sig n (palette col).card b X (x ν).1 k).1 * (sigD col x b ν / inA col x b ν) ≤ X)) ∧
      ∀ g ∈ halfOf x b, g ≠ ν → ∀ (k : ℕ) (X : ℝ), 1 ≤ k → k ≤ (palette col).card → -offs b (sig n (palette col).card b X (x g).1 k).1 < a := by
  have hn := h.n5
  have hb0 := ne_zero hn hodd hb
  obtain ⟨hf, ho⟩ := mem_half.1 hν
  obtain ⟨j, j1, j2, hj⟩ := sig_at hn hodd hb (h.onCol hf) ho hf
  have k1 := rk_pos (mem_palette col ν)
  have k2 := rk_le (palette col) (col ν)
  obtain ⟨t0, t1, e1, e2⟩ := hj _ _ 0 k1 k2
  have hA : inA col x b ν = Real.cos (theta n (palette col).card j (rk (palette col) (col ν))) / 3 := by
    rw [← e1, offs_end hb0]; rfl
  have hD : sigD col x b ν = Real.sin (theta n (palette col).card j (rk (palette col) (col ν))) / 3 := by
    have : sigD col x b ν = -(sig n (palette col).card b 0 (x ν).1 (rk (palette col) (col ν))).2 := rfl
    rw [this, e2]; ring
  obtain ⟨s0, s1, -, -⟩ := hj _ _ 0 (k1.trans k2) le_rfl
  refine ⟨Real.cos (theta n (palette col).card j (palette col).card) / 3, fun k X h1 h2 => ?_, fun g hg hne k X h1 h2 => ?_⟩
  · obtain ⟨r0, r1, e3, e4⟩ := hj _ _ X h1 h2
    rw [e3, e4, hA, hD]
    have c1 := Real.cos_le_cos_of_nonneg_of_le_pi r0.le (by linarith [Real.pi_pos]) (theta_le (n := n) (j := j) h2)
    have c2 := Real.sin_nonneg_of_nonneg_of_le_pi r0.le (by linarith [Real.pi_pos])
    have c3 := Real.sin_le_one (theta n (palette col).card j k)
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases lt_or_ge k (rk (palette col) (col ν)) with h3 | h3
    · exact .inl h3
    right
    have q0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
    have c4 := Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by linarith [Real.pi_pos]) (theta_le (n := n) (κ := (palette col).card) (j := j) h3)
    have c5 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) r1.le (theta_le (n := n) (κ := (palette col).card) (j := j) h3)
    have c6 := Real.sin_nonneg_of_nonneg_of_le_pi t0.le (by linarith [Real.pi_pos])
    have : Real.cos (theta n (palette col).card j k) / 3 * (Real.sin (theta n (palette col).card j (rk (palette col) (col ν))) / 3 /
        (Real.cos (theta n (palette col).card j (rk (palette col) (col ν))) / 3)) ≤ Real.sin (theta n (palette col).card j k) / 3 := by
      rw [div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0), ← mul_div_assoc, div_le_iff₀ q0]
      nlinarith
    linarith
  · obtain ⟨gf, go⟩ := mem_half.1 hg
    obtain ⟨j', -, j2', hj'⟩ := sig_at hn hodd hb (h.onCol gf) go gf
    obtain ⟨r0, r1, e3, -⟩ := hj' _ _ X h1 h2
    rw [e3]
    have hlt : j < j' := by
      have := hmin g hg hne
      unfold far at this
      rw [j2, j2'] at this
      exact_mod_cast this
    have := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two s0.le r1.le (theta_lt (by omega) (k1.trans k2) le_rfl h1 hlt)
    linarith

/-- **One *Look* of a leader inside, or less than `2/5` outside, in a view that is not good**, `W` the least height of a follower: `2 κ + 2` or more below all followers; or level and outwards, above a follower that is more
than `3/4` lower; or straight down, and then **no follower is more than `3/4` lower**. -/
theorem break_in (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hT : Turn col x i ρ z) (hP : offs b (x i).1 < 2 / 5) (hH : ¬ ∃ H, HomeX x H)
    (hW : ¬ ∃ h, WaitX x h) (hS : ¬ Snd col x i) : ∃ W, ((∃ g, Inner n (x g).1 ∧ (x g).2 = W) ∧ ∀ g, Inner n (x g).1 → W ≤ (x g).2) ∧
      ((x i).2 ≤ W - 2 * (palette col).card - 2 ∨ (z.2 = (x i).2 ∧ offs b (x i).1 ≤ offs b z.1 ∧ W + 3 / 4 < (x i).2) ∨
        (z.1 = (x i).1 ∧ z.2 ≤ (x i).2 ∧ (x i).2 - 3 / 4 ≤ W)) := by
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
  refine ⟨w + (x i).2, ⟨?_, fun g hg => ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := tidy_inner hn hq hqf
    obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
    exact ⟨j, h2, by rw [← hqw]; show (x j).2 = (x j).2 - (x i).2 + (x i).2; ring⟩
  · have hgi : g ≠ i := fun h => hg b' hb' (h ▸ hw')
    have := hlow _ (inner_tidy (hQ.mem hgi) hg) hg.foll
    change w ≤ (x g).2 - (x i).2 at this
    linarith
  have half : offs b' (b' + outward σ b' (x i).1 / 2) = 1 / 2 := SevenReturns.offs_half hb
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h5, -⟩ | ⟨h5, ⟨h6, rfl⟩ | ⟨h6, rfl⟩⟩⟩
  · rw [h] at hP; norm_num at hP
  · exact .inl (by linarith)
  · refine .inr (.inl ⟨by rw [hz]; unfold partWay; simp, ?_, by linarith [h6.2]⟩)
    rw [hz]; unfold partWay; simp only
    rw [offs_mix hb, half]; nlinarith
  · refine .inr (.inr ⟨by rw [hz]; unfold partWay; simp, ?_, ?_⟩)
    · rw [hz]; unfold partWay; simp only
      nlinarith [not_le.1 h5]
    · by_contra h7
      exact h6 ⟨by linarith, by linarith⟩

/-- **One *Look* of a leader inside** is a `Leg`, or the leader is `2 κ + 2` or more below all followers and breaks. -/
theorem leg_of (h₀ : Team x₀ col e) (h : Team x col e) (hodd : ¬ Odd n) (hl : Leads x b l) (h0 : b ≠ 0) (hε : 0 < ε) (hT : Turn col x l ε z)
    (hin : ∀ β p, Leads x β p → offs β (x p).1 ≤ 0) (hP : offs b (x l).1 < 0) (hI : ∀ g, g ∈ I ↔ Inner n (x g).1) :
    (¬ Snd col x l ∧ ∃ W, ((∃ g, Inner n (x g).1 ∧ (x g).2 = W) ∧ ∀ g, Inner n (x g).1 → W ≤ (x g).2) ∧ (x l).2 ≤ W - 2 * (palette col).card - 2) ∨
      Leg (halfOf x₀ b) I (inA col x₀ b) (sigD col x₀ b) (below col) (far x₀ b) (fun g => (x g).2) ε (-offs b (x l).1) (x l).2 (-offs b z.1) z.2 := by
  by_cases hz : z = x l
  · exact .inr (.inl ⟨by rw [hz], by rw [hz]⟩)
  by_cases hS : Snd col x l
  · exact .inr (.inr (.inl (ride_of h₀ h hodd hl h0 hε hT hS hin hP hz fun _ _ => rfl)))
  obtain ⟨W, ⟨⟨g, hg, hgW⟩, hW⟩, h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := break_in h.n5 hl h0 hT (by linarith) (SevenLooseOver.no_home hin hodd h.n5) (SevenLooseOver.no_wait hl hin) hS
  · exact .inl ⟨hS, W, ⟨⟨g, hg, hgW⟩, hW⟩, h1⟩
  · exact .inr (.inr (.inr (.inl ⟨h1, by linarith, g, (hI g).2 hg, by simp only [hgW]; exact h3⟩)))
  · exact .inr (.inr (.inr (.inr ⟨by rw [h1], h2, fun g hg => h3.trans (hW g ((hI g).1 hg))⟩)))

/-- **When a follower obeys, all followers of its half that are nearer to the base are on their rows.** -/
theorem rows_of_call (h : Team x col e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (H : SevenPoor.Called e col x b i X k) (hT : Turn col x i ρ z) (hz : z ≠ x i)
    (hν : SevenPoor.In e b ν) (hlt : |colOf e ν - b| < |colOf e i - b|) : (x ν).2 = rowOf col X ν := by
  have h5 : 5 ≤ n := by omega
  have hb0 := ne_zero h5 hodd H.base
  obtain ⟨S, Y, hV, hP, hX⟩ := SevenLooseOver.gate_of_move h5 hodd hc H hT hz
  obtain rfl := SevenPoor.one_height hn hodd hc H hV hP hX
  obtain ⟨l, hl, hlx⟩ := H.lead
  have h0 := SevenLooseOver.called_neg h5 hodd H hlx
  have hR := SevenLooseOver.view_reach hb0 hl h0 hV hX
  obtain ⟨-, -, -, hnorm⟩ := sig_point (Ξ := X) h5 hodd H.base (on_col i) H.mem.2 (foll_far H.mem.1 H.base) H.pos H.le
  rw [← hlx] at hnorm
  rcases hR with h | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, e1, e2⟩, hcl⟩
  · have : (x l).1 = b := congrArg Prod.fst h
    rw [this, SevenRowGroups.offs_base hb0] at h0
    exact (lt_irrefl _ h0).elim
  simp only at e1 e2
  -- the leader is at the end of the ray
  have hdisc : (offs b (sigOf n (palette col) b (X - (x i).2) q).1) ^ 2 + ((sigOf n (palette col) b (X - (x i).2) q).2 - (X - (x i).2)) ^ 2 ≤ 1 / 9 := SevenLooseOver.sig_disc hb0 ..
  have e3 : offs b (x l).1 = s * offs b (sigOf n (palette col) b (X - (x i).2) q).1 := by rw [offs_end hb0, offs_end hb0, e1]; ring
  have hs : s = 1 := by
    have e4 : s ^ 2 * ((offs b (sigOf n (palette col) b (X - (x i).2) q).1) ^ 2 + ((sigOf n (palette col) b (X - (x i).2) q).2 - (X - (x i).2)) ^ 2) = 1 / 9 := by
      rw [← hnorm, e3]
      have : X - (x l).2 = -(s * ((sigOf n (palette col) b (X - (x i).2) q).2 - (X - (x i).2))) := by rw [← e2]; ring
      rw [this]; ring
    have : 1 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    nlinarith
  subst hs
  obtain ⟨j, hj, -⟩ := hV.back q hq
  have hq1 : q.1.1 = (x j).1 := by rw [hj]
  have hj' : Fol e j := (fol_iff h5 hc).2 fun β hβ hw => h.not_foll ⟨hβ, hw⟩ (by rw [← hq1]; exact hqf)
  have hq2 : q.1.1 = colOf e j := hq1.trans (at_col h5 hc hj')
  have hjb : SevenPoor.In e b j := ⟨hj', by rw [← hq2]; exact hqo⟩
  have hsig : sig n (palette col).card b (X - (x i).2) (colOf e i) k = sig n (palette col).card b (X - (x i).2) (colOf e j) (rk (palette col) q.2) := by
    rw [sig_shift, ← hlx, ← hq2]
    refine Prod.ext ?_ ?_
    · have : (x l).1 - b = (sigOf n (palette col) b (X - (x i).2) q).1 - b := by rw [e1]; ring
      show (x l).1 = _
      unfold sigOf at this; linarith
    · have : (x l).2 - (x i).2 - (X - (x i).2) = (sigOf n (palette col) b (X - (x i).2) q).2 - (X - (x i).2) := by rw [e2]; ring
      show (x l).2 - (x i).2 = _
      unfold sigOf at this; linarith
  obtain ⟨-, rfl, -⟩ := SevenPoor.sig_eq H.base H.mem hjb ⟨H.pos, H.le⟩ ⟨rk_pos (hP q hq), rk_le _ _⟩ hsig
  obtain ⟨c, hcS, hcc⟩ := hV.all ν
  have hne : ν ≠ i := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  obtain rfl := hcc ((fol_iff h5 hc).1 hν.1) hne
  have hcol := at_col h5 hc hν.1
  have := hcl _ hcS (by rw [hcol]; exact foll_far hν.1 H.base) (by rw [hcol]; exact hν.2) (by rw [hcol, hq2]; exact hlt)
  have this : (x ν).2 - (x i).2 = row (X - (x i).2) _ := this
  unfold row at this
  unfold rowOf row; linarith

end grid

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g q ν : Fin w.1.n}
  {s t u T T₁ N : ℕ} {a B H : ℝ}

/-- All followers. -/
def folls {n : ℕ} (x : Fin n → ℝ × ℝ) : Finset (Fin n) := Finset.univ.filter fun g => Inner n (x g).1

theorem mem_folls {n : ℕ} {x : Fin n → ℝ × ℝ} {g : Fin n} : g ∈ folls x ↔ Inner n (x g).1 := by simp [folls]

/-- `ν` is **the near follower** of the half of `b`, and `a` separates its signal points from those of the others. -/
structure Nearest {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) (ν : Fin n) (a : ℝ) : Prop where
  mem : ν ∈ halfOf x b
  min : ∀ g ∈ halfOf x b, g ≠ ν → far x b ν < far x b g
  own : ∀ (k : ℕ) (X : ℝ), 1 ≤ k → k ≤ (palette col).card → a ≤ -offs b (sig n (palette col).card b X (x ν).1 k).1 ∧
    X - 1 / 3 ≤ (sig n (palette col).card b X (x ν).1 k).2 ∧ (sig n (palette col).card b X (x ν).1 k).2 ≤ X ∧ (k < rk (palette col) (col ν) ∨
      (sig n (palette col).card b X (x ν).1 k).2 + -offs b (sig n (palette col).card b X (x ν).1 k).1 * (sigD col x b ν / inA col x b ν) ≤ X)
  oth : ∀ g ∈ halfOf x b, g ≠ ν → ∀ (k : ℕ) (X : ℝ), 1 ≤ k → k ≤ (palette col).card → -offs b (sig n (palette col).card b X (x g).1 k).1 < a

/-- Every half of an even team of at least six robots has a near follower and another one. -/
theorem nearest_ex {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} (h : Team x col e) (hc : Cells x e) (hn : 6 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) :
    ∃ ν a, Nearest x col b ν a ∧ ∃ q ∈ halfOf x b, q ≠ ν := by
  have h5 := h.n5
  have mem : ∀ {g}, SevenPoor.In e b g → g ∈ halfOf x b := fun hg => mem_half.2 ⟨foll_of h5 hc hg.1, by rw [at_col h5 hc hg.1]; exact hg.2⟩
  obtain ⟨g, -, hg⟩ := SevenPoor.other_foll (e := e) hn hodd hb ⟨0, by omega⟩
  obtain ⟨ν, hν, hmin⟩ := Finset.exists_min_image (halfOf x b) (far x b) ⟨g, mem hg⟩
  have hmin' : ∀ g ∈ halfOf x b, g ≠ ν → far x b ν < far x b g := fun g hg hne =>
    lt_of_le_of_ne (hmin g hg) fun h' => hne ((fan_of h hodd hn hb (ne_zero h5 hodd hb)).key g hg ν hν h'.symm)
  obtain ⟨a, h1, h2⟩ := near_num h hodd hb hν hmin'
  obtain ⟨q, hq, hq'⟩ := SevenPoor.other_foll (e := e) hn hodd hb ν
  exact ⟨ν, a, ⟨hν, hmin', h1, h2⟩, q, mem hq', hq⟩

/-- `Fit` at time `t` of a run, for the half of `l'`. -/
def FitAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (s : ℕ) (ν : Fin w.1.n) (a : ℝ) (t : ℕ) : Prop :=
  Fit (halfOf (plc r α c s) b') (folls (plc r α c s)) (below w.1.col) (fun g => (plc r α c t g).2) ν (sigD w.1.col (plc r α c s) b' ν / inA w.1.col (plc r α c s) b' ν) a
    (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c t l').1) (tgt r α c t l').2 (tgt r α c t ν).2

/-- `Kept` at time `t` of a run. -/
def KeptAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' ν : Fin w.1.n) (a : ℝ) (t : ℕ) : Prop :=
  Kept (below w.1.col ν) a (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c t l').1) (tgt r α c t l').2 (plc r α c t ν).2

/-- **Beside**: from `s` to `T` the leader `l'` is strictly inside, and the other leader `l` is inside or on its base column. -/
def Beside (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∀ t, s ≤ t → t ≤ T → offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 < 0

theorem beside_of_within (W : Within r α c b b' l l' s T) : Beside r α c b b' l l' s T := fun t h1 h2 => ⟨(W t h1 h2).1.le, (W t h1 h2).2⟩

theorem Beside.mono (W : Beside r α c b b' l l' s T) (h : s ≤ u) (h' : t ≤ T) : Beside r α c b b' l l' u t := fun v h1 h2 => W v (by omega) (by omega)

theorem Beside.all (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) :
    ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := by
  intro β p hp
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (W t h1 h2).1
  · exact (W t h1 h2).2.le

theorem Beside.team (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine team_of (p := r.posAt t) D.n5 D.two w.2.2.2 (fun i => ((D.stay t).2 i).1) fun β p hp => ?_
  have h3 := W.all D h1 h2 β p hp
  have h4 := (SevenCalledBack.lead_offs hp (SevenRowGroups.ne_zero D.n5 D.even hp.1)).1
  show Near (plc r α c t p).1 β
  unfold Near
  rw [← SevenOver.offs_abs]
  exact abs_lt.2 ⟨h4, by linarith⟩

theorem half_at (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) (hg : g ∈ halfOf (plc r α c s) b') :
    Inner w.1.n (plc r α c t g).1 ∧ Own b' (plc r α c t g).1 ∧ SevenPoor.In e b' g ∧ (plc r α c t g).1 = (plc r α c s g).1 := by
  obtain ⟨hf, ho⟩ := mem_half.1 hg
  have hi : Inner w.1.n (plc r α c s g).1 := fun β hβ hw => (W.team D le_rfl (h1.trans h2)).not_foll ⟨hβ, hw⟩ hf
  have hF := (fol_iff D.n5 (D.cells s)).2 hi
  exact ⟨D.inner t hi, by rw [D.column t hi]; exact ho, ⟨hF, by rw [← at_col D.n5 (D.cells s) hF]; exact ho⟩, D.column t hi⟩

/-- **One new target of a follower** of the half of `l'`, with `l'` inside and `l` inside or on its base column: none, or `l'` stands on a signal point for it. -/
theorem call_in (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) (hl : r.Looks t g) (hg : g ∈ halfOf (plc r α c s) b') :
    tgt r α c (t + 1) g = plc r α c t g ∨ ∃ X k, SevenPoor.Called e w.1.col (plc r α c t) b' g X k ∧
      plc r α c t l' = sig w.1.n (palette w.1.col).card b' X (plc r α c s g).1 k ∧ (plc r α c t g).2 ≤ X ∧ row X k ≤ (tgt r α c (t + 1) g).2 ∧
        (tgt r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
  obtain ⟨hi, ho, hIn, hcol⟩ := half_at D W h1 h2 hg
  have hin' := W.all D h1 h2
  rcases SevenSeenService.foll_look (W.team D h1 h2) (SevenLooseOver.no_wait (D.lead' t) hin') (SevenLooseOver.no_home hin' D.even D.n5) hi.foll (D.look hl).2.2 with
    h | h | ⟨β, p, hp, hown, X, k, k1, k2, hs, hoth, m1, m2, m3⟩
  · exact .inl h
  · have := (W t h1 h2).2
    rw [h b' l' (D.lead' t), SevenRowGroups.offs_base D.b0'] at this
    exact (lt_irrefl _ this).elim
  obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hi⟩ hown ho
  obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
  refine .inr ⟨X, k, ⟨hp.1, hIn, k1, k2, ⟨p, hp, by rw [hs, at_col D.n5 (D.cells t) hIn.1]⟩, fun j hj hjb => ?_⟩, by rw [hs, hcol], m1, m2, m3⟩
  exact hoth j (foll_of D.n5 (D.cells t) hjb.1) (by rw [at_col D.n5 (D.cells t) hjb.1]; exact hjb.2) hj

/-- **Followers only go down** while one leader is inside and the other one is inside or on its base column. -/
theorem down (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (h1 : s ≤ t) (h2 : t ≤ T) (hg : Inner w.1.n (plc r α c t g).1)
    (hz : (tgt r α c t g).2 ≤ (plc r α c t g).2) : (tgt r α c (t + 1) g).2 ≤ (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 ≤ (plc r α c t g).2 ∧
      (tgt r α c t g).2 ≤ (plc r α c (t + 1) g).2 := by
  rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, hT⟩
  · have e3 : (plc r α c (t + 1) g).2 = (plc r α c t g).2 + β * ((tgt r α c t g).2 - (plc r α c t g).2) := by rw [e1]; rfl
    rw [e2, e3]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rw [e2, e1]
    refine ⟨?_, le_rfl, le_rfl⟩
    have hin' := W.all D h1 h2
    rcases SevenSeenService.foll_look (W.team D h1 h2) (SevenLooseOver.no_wait (D.lead' t) hin') (SevenLooseOver.no_home hin' D.even D.n5) hg.foll hT with
      h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, m3⟩
    · rw [h]
    · have := (W t h1 h2).2
      rw [h b' l' (D.lead' t), SevenRowGroups.offs_base D.b0'] at this
      exact (lt_irrefl _ this).elim
    · exact m3

theorem down_all (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (hg : Inner w.1.n (plc r α c s g).1) (hz : (tgt r α c s g).2 ≤ (plc r α c s g).2) :
    ∀ t, s ≤ t → t ≤ T → (tgt r α c t g).2 ≤ (plc r α c t g).2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hz
  | succ t ht ih => exact fun h => (down D W ht (by omega) (D.inner t hg) (ih (by omega))).1

/-- **What a call of another follower than the near one shows**: the near one is on its row under the reading, and the leader is less than `a` inside. -/
theorem far_call (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (W : Beside r α c b b' l l' s T) (V : Nearest (plc r α c s) w.1.col b' ν a) (h1 : s ≤ t) (h2 : t ≤ T)
    (hq : q ∈ halfOf (plc r α c s) b') (hne : q ≠ ν) (hC : SevenLooseCut.Called r α c t q) :
    (plc r α c t ν).2 + below w.1.col ν ≤ (plc r α c t l').2 + 1 / 3 ∧ -offs b' (plc r α c t l').1 < a := by
  obtain ⟨-, hl, hz⟩ := hC
  rcases call_in D W h1 h2 hl hq with h | ⟨X, k, hK, hs, -, -, -⟩
  · exact absurd h hz
  obtain ⟨-, -, hIn, -⟩ := half_at D W h1 h2 hq
  obtain ⟨-, -, hInν, -⟩ := half_at D W h1 h2 V.mem
  have hlt := V.min q hq hne
  unfold far at hlt
  rw [at_col D.n5 (D.cells s) hInν.1, at_col D.n5 (D.cells s) hIn.1] at hlt
  have hrow := rows_of_call (W.team D h1 h2) hn D.even (D.cells t) hK (D.look hl).2.2 hz hInν hlt
  rw [SevenSeenService.row_at] at hrow
  obtain ⟨-, -, a3, -⟩ := sig_point (Ξ := X) D.n5 D.even hK.base (on_col q) hIn.2 (foll_far hIn.1 hK.base) hK.pos hK.le
  rw [← at_col D.n5 (D.cells s) hIn.1, ← hs] at a3
  exact ⟨by linarith, by rw [hs]; exact V.oth q hq hne k X hK.pos hK.le⟩

/-- `Kept` excludes a call of the near follower. -/
theorem kept_no_call (D : Duo r α c e b b' l l') (W : Beside r α c b b' l l' s T) (V : Nearest (plc r α c s) w.1.col b' ν a) (h1 : s ≤ t) (h2 : t ≤ T)
    (K : KeptAt r α c b' l' ν a t) : ¬ SevenLooseCut.Called r α c t ν := by
  rintro ⟨-, hl, hz⟩
  rcases call_in D W h1 h2 hl V.mem with h | ⟨X, k, hK, hs, -, -, -⟩
  · exact hz h
  · have h3 := (V.own k X hK.pos hK.le).1
    rw [← hs] at h3
    exact absurd K.2.2.1 (not_lt.2 h3)

/-- The numbers of the half of `l'` at `s`. -/
theorem nums (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (W : Beside r α c b b' l l' s T) (hs : s ≤ T) (V : Nearest (plc r α c s) w.1.col b' ν a) :
    Fan (halfOf (plc r α c s) b') (inA w.1.col (plc r α c s) b') (sigD w.1.col (plc r α c s) b') (below w.1.col) (far (plc r α c s) b') ∧
      halfOf (plc r α c s) b' ⊆ folls (plc r α c s) ∧ (∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → inA w.1.col (plc r α c s) b' g < a) ∧
      ∀ g ∈ halfOf (plc r α c s) b', sigD w.1.col (plc r α c s) b' g ≤ 1 / 3 := by
  have h₀ := W.team D le_rfl hs
  have hb := (D.lead' s).1
  have F := fan_of h₀ D.even hn hb D.b0'
  refine ⟨F, fun g hg => mem_folls.2 (half_at D W le_rfl hs hg).1, fun g hg hne => ?_, fun g hg => ?_⟩
  · have h3 := V.oth g hg hne _ 0 (rk_pos (mem_palette w.1.col g)) (rk_le _ _)
    rw [offs_end D.b0'] at h3
    exact h3
  · obtain ⟨p1, p2⟩ := F.pos g hg
    nlinarith [F.norm g hg]

/-- One *Look* of the leader `l'` inside, while `N + 3` epochs are left. -/
theorem leg_ev (O : Opn r α c e b b' l l' T) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Beside r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (h1 : s ≤ t) (h2 : t < T₁) (hl : r.Looks t l') :
    Leg (halfOf (plc r α c s) b') (folls (plc r α c s)) (inA w.1.col (plc r α c s) b') (sigD w.1.col (plc r α c s) b') (below w.1.col) (far (plc r α c s) b')
      (fun g => (plc r α c t g).2) (δ / α) (-offs b' (plc r α c t l').1) (plc r α c t l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 := by
  have D := O.duo
  have hT := epochs_le hE
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := W.all D h1 (by omega)
  rcases leg_of (I := folls (plc r α c s)) (W.team D le_rfl (by omega)) (W.team D h1 (by omega)) D.even (D.lead' t) D.b0' D.step_pos (D.look hl).2.2 hin (W t h1 (by omega)).2
    (fun g => mem_folls.trans ⟨fun h => D.inner t h, fun h => D.inner s h⟩) with ⟨hS, Z, hZ, h3⟩ | h3
  · exact (O.finished_end hB0 hR hl (SevenLooseOver.no_home hin D.even D.n5) hS (.inr ⟨Z, hZ, .inl h3⟩) hN (epochs_earlier (by omega) hE)).elim
  · exact h3

theorem offs_way (hb : b ≠ 0) (p z : ℝ × ℝ) (β : ℝ) : -offs b (partWay p z β).1 = -offs b p.1 + β * (-offs b z.1 - -offs b p.1) := by
  unfold partWay; simp only; rw [offs_mix hb]; ring

/-- **`Kept` lasts.** -/
theorem kept_step (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Beside r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (V : Nearest (plc r α c s) w.1.col b' ν a)
    (h1 : s ≤ t) (h2 : t < T₁) (hz : (tgt r α c t ν).2 ≤ (plc r α c t ν).2) (K : KeptAt r α c b' l' ν a t) : KeptAt r α c b' l' ν a (t + 1) := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨F, hI, ha, hd⟩ := nums D hn W (by omega) V
  obtain ⟨-, d2, -⟩ := down D W h1 (by omega) (half_at D W h1 (by omega) V.mem).1 hz
  unfold KeptAt at K ⊢
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
  · rw [e2, e1, offs_way D.b0']
    exact K.move b0 b1 d2
  · rw [e1] at K
    rw [e2]
    exact Kept.look (y := fun g => (plc r α c t g).2) K F V.mem hI V.min ha hd (leg_ev O hB0 hR W hN hE h1 h2 hl)

theorem kept_on (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Beside r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (V : Nearest (plc r α c s) w.1.col b' ν a)
    (h1 : s ≤ u) (hz : (tgt r α c s ν).2 ≤ (plc r α c s ν).2) (K : KeptAt r α c b' l' ν a u) : ∀ t, u ≤ t → t < T₁ → KeptAt r α c b' l' ν a t := by
  have D := O.duo
  have hT := epochs_le hE
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => K
  | succ t ht ih =>
    exact fun h => kept_step O hn hB0 hR W hN hE V (by omega) (by omega) (down_all D W (half_at D W le_rfl (by omega) V.mem).1 hz t (by omega) (by omega)) (ih (by omega))

/-- **Item 1.  After a resting leader calls another follower of its half than the near one `ν`, it does not call `ν` again**, up to the last `N + 3` epochs of an open run with both
leaders inside.  The near follower may have a pending move, but not upwards. -/
theorem rest_call (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T)
    (hν : ν ∈ halfOf (plc r α c s) b') (hmin : ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → far (plc r α c s) b' ν < far (plc r α c s) b' g)
    (hq : q ∈ halfOf (plc r α c s) b') (hne : q ≠ ν) (hC : SevenLooseCut.Called r α c s q) (hrest : tgt r α c s l' = plc r α c s l') (hz : (tgt r α c s ν).2 ≤ (plc r α c s ν).2)
    (h1 : s ≤ t) (h2 : t < T₁) : ¬ SevenLooseCut.Called r α c t ν := by
  have D := O.duo
  have hT := epochs_le hE
  have W' := beside_of_within (W.mono le_rfl hT)
  obtain ⟨a, v1, v2⟩ := near_num (W.team D le_rfl (by omega)) D.even (D.lead' s).1 hν hmin
  have V : Nearest (plc r α c s) w.1.col b' ν a := ⟨hν, hmin, v1, v2⟩
  obtain ⟨k1, k2⟩ := far_call D hn W' V le_rfl (by omega) hq hne hC
  have K : KeptAt r α c b' l' ν a s := by unfold KeptAt; rw [hrest]; exact ⟨k1, k1, k2, k2⟩
  exact kept_no_call D W' V h1 (by omega) (kept_on O hn hB0 hR W' hN hE V le_rfl hz K t h1 h2)

/-- **`Fit` lasts while only the near follower of the half is called.** -/
theorem fit_step (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Beside r α c b b' l l' s T₁)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (V : Nearest (plc r α c s) w.1.col b' ν a)
    (hq : q ∈ halfOf (plc r α c s) b' ∧ q ≠ ν) (h1 : s ≤ t) (h2 : t < T₁) (hz : ∀ g, Inner w.1.n (plc r α c t g).1 → (tgt r α c t g).2 ≤ (plc r α c t g).2)
    (hw : ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → tgt r α c t g = plc r α c t g) (hno : ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → ¬ SevenLooseCut.Called r α c t g)
    (K : FitAt r α c b' l' s ν a t) : FitAt r α c b' l' s ν a (t + 1) ∧ ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → tgt r α c (t + 1) g = plc r α c (t + 1) g := by
  have D := O.duo
  have hT := epochs_le hE
  obtain ⟨F, hI, ha, hd⟩ := nums D hn W (by omega) V
  have hτ : 0 < sigD w.1.col (plc r α c s) b' ν / inA w.1.col (plc r α c s) b' ν := div_pos (F.pos ν V.mem).2 (F.pos ν V.mem).1
  have inn : ∀ {g}, g ∈ halfOf (plc r α c s) b' → Inner w.1.n (plc r α c t g).1 := fun hg => (half_at D W h1 (by omega) hg).1
  -- the others of the half rest
  have rest : ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → tgt r α c (t + 1) g = plc r α c (t + 1) g ∧ plc r α c (t + 1) g = plc r α c t g := fun g hg hne => by
    rcases D.one t g with ⟨β, -, -, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · have e3 : plc r α c (t + 1) g = plc r α c t g := by rw [e1, hw g hg hne]; exact mix_self _ _
      exact ⟨by rw [e2, e3, hw g hg hne], e3⟩
    · rw [e1]
      refine ⟨?_, rfl⟩
      by_contra h; exact hno g hg hne ⟨inn hg, hl, h⟩
  refine ⟨?_, fun g hg hne => (rest g hg hne).1⟩
  unfold FitAt at K ⊢
  -- the leader
  have S1 : Fit (halfOf (plc r α c s) b') (folls (plc r α c s)) (below w.1.col) (fun g => (plc r α c t g).2) ν (sigD w.1.col (plc r α c s) b' ν / inA w.1.col (plc r α c s) b' ν) a
      (-offs b' (plc r α c (t + 1) l').1) (plc r α c (t + 1) l').2 (-offs b' (tgt r α c (t + 1) l').1) (tgt r α c (t + 1) l').2 (tgt r α c t ν).2 := by
    rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e1, e2, -⟩
    · rw [e2, e1, offs_way D.b0']
      exact K.move hτ b0 b1
    · rw [e1] at K
      rw [e2]
      exact K.look F V.mem hI V.min hq ha hd rfl (leg_ev O hB0 hR W hN hE h1 h2 hl)
  -- the followers go on
  have S2 := S1.fall (y' := fun g => (plc r α c (t + 1) g).2) (hI V.mem) (fun g hg => (down D W h1 (by omega) (D.inner t (mem_folls.1 hg)) (hz g (D.inner t (mem_folls.1 hg)))).2.1)
    (down D W h1 (by omega) (inn V.mem) (hz ν (inn V.mem))).2.2 fun g hg hne => by simp only [(rest g hg hne).2]
  -- a call of `ν`
  rcases D.one t ν with ⟨-, -, -, -, e2⟩ | ⟨hl, -, e1, -⟩
  · rw [e2]; exact S2
  refine S2.call F.row ?_
  rcases call_in D W h1 (by omega) hl V.mem with h | ⟨X, k, hK, hs, m1, m2, -⟩
  · left; rw [h, e1]
  obtain ⟨o1, o2, o3, o4⟩ := V.own k X hK.pos hK.le
  rw [← hs] at o1 o2 o3 o4
  refine .inr ⟨by rw [e1]; exact o1, X, fun g hg hne => ?_, by simp only [e1]; exact m1, by rw [e1]; exact o3, by rw [e1]; exact o2, ?_⟩
  · simp only [e1]; exact hK.rest g hne (half_at D W h1 (by omega) hg).2.2.1
  · rw [e1]
    refine o4.imp_left fun h => ?_
    have h3 : (k : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col ν) := by exact_mod_cast h
    unfold row at m2
    unfold SevenSeenService.below; linarith

/-- **Items 1 and 2, from a rest.  In the half of `l'` the near follower is never called after another one**: from a time `s` at which all robots rest, up to the last `N + 3` epochs of an
open run with both leaders inside.  Whether the leader rests or passes the signal point when the other one obeys does not matter. -/
theorem near_first (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t) (W : Within r α c b b' l l' s T)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) T₁ T) (h0 : tgt r α c s = plc r α c s) (hs : s ≤ T₁) :
    ∃ ν ∈ halfOf (plc r α c s) b', ∃ q ∈ halfOf (plc r α c s) b', q ≠ ν ∧
      ∀ u g t, s ≤ u → g ∈ halfOf (plc r α c s) b' → g ≠ ν → SevenLooseCut.Called r α c u g → u ≤ t → t < T₁ → ¬ SevenLooseCut.Called r α c t ν := by
  have D := O.duo
  have hT := epochs_le hE
  have W' := beside_of_within (W.mono le_rfl hT)
  obtain ⟨ν, a, V, q, hq, hqν⟩ := nearest_ex (W.team D le_rfl (by omega)) (D.cells s) hn D.even (D.lead' s).1
  refine ⟨ν, V.mem, q, hq, hqν, fun u g t h1 hg hne hC h2 h3 => ?_⟩
  have hex : ∃ u, s ≤ u ∧ ∃ g ∈ halfOf (plc r α c s) b', g ≠ ν ∧ SevenLooseCut.Called r α c u g := ⟨u, h1, g, hg, hne, hC⟩
  obtain ⟨p1, g', hg', hne', hC'⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ u := Nat.find_min' hex ⟨h1, g, hg, hne, hC⟩
  have key : ∀ t, s ≤ t → t ≤ Nat.find hex → FitAt r α c b' l' s ν a t ∧ ∀ g ∈ halfOf (plc r α c s) b', g ≠ ν → tgt r α c t g = plc r α c t g := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine fun _ => ⟨?_, fun g _ _ => by rw [h0]⟩
      unfold FitAt
      rw [h0]
      exact ⟨.inr ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun _ h => ⟨h, h, id⟩, fun _ _ _ h => h, fun h => absurd h (lt_irrefl _)⟩
    | succ t ht ih =>
      intro h
      obtain ⟨K, hw⟩ := ih (by omega)
      exact fit_step O hn hB0 hR W' hN hE V ⟨hq, hqν⟩ ht (by omega) (fun j hj => down_all D W' (D.inner s hj) (by rw [h0]) t ht (by omega)) hw
        (fun j hj hjν hc => Nat.find_min hex (by omega : t < Nat.find hex) ⟨ht, j, hj, hjν, hc⟩) K
  obtain ⟨K, -⟩ := key _ p1 le_rfl
  obtain ⟨k1, k2⟩ := far_call D hn W' V p1 (by omega) hg' hne' hC'
  obtain ⟨-, k3, k4⟩ := K.mark k2 k1
  exact kept_no_call D W' V (by omega) (by omega) (kept_on O hn hB0 hR W' hN hE V p1 (by rw [h0]) ⟨k1, k3, k2, k4 k2⟩ t (by omega) h3)

/-- The number of epochs in the bound: three blocks in each of which a half is fully called, and `N + 3` epochs more. -/
def bound (n κ : ℕ) (ρ H : ℝ) (N : ℕ) : ℕ := 3 * ((calls n κ ρ + 1) * span n κ ρ H N + 1) + (N + 2 + 1)

/-- **Item 3, a bound for the whole run with both leaders inside.**  Every even team of at least six robots, from any time `s` at which all robots rest: within `bound` epochs the start is
over, or a leader is on its base column or outside. -/
theorem over_or_out (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (h0 : tgt r α c s = plc r α c s)
    (hE : r.EpochsBetween (bound w.1.n (palette w.1.col).card (δ / α) H N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ (0 ≤ offs b (plc r α c t l).1 ∨ 0 ≤ offs b' (plc r α c t l').1) := by
  by_contra hno
  obtain ⟨hO, hx⟩ := not_or.1 hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun t ht h => hO ⟨t, ht, h⟩⟩
  obtain ⟨hB0, hR⟩ := O.rels hH
  have W : Within r α c b b' l l' s T := fun t h1 h2 => ⟨not_le.1 fun h => hx ⟨t, h1, h2, .inl h⟩, not_le.1 fun h => hx ⟨t, h1, h2, .inr h⟩⟩
  have hN' : H + 4 * (palette w.1.col).card + 5 + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  unfold bound at hE
  obtain ⟨T₁, E₁, E₂⟩ := epochs_add _ hE
  rw [show 3 * ((calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1) =
    ((calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1) +
      (((calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1) +
        ((calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1)) by ring] at E₁
  obtain ⟨u₁, F₁, E₁⟩ := epochs_add _ E₁
  obtain ⟨u₂, F₂, F₃⟩ := epochs_add _ E₁
  have g1 := epochs_le F₁
  have g2 := epochs_le F₂
  have g3 := epochs_le F₃
  have g4 := epochs_le E₂
  obtain ⟨ν', hν', q', hq', hne', hk'⟩ := near_first O hn hB0 hR W hN' E₂ h0 (by omega)
  obtain ⟨ν, hν, q, hq, hne, hk⟩ := near_first O.symm hn hB0 (fun t ht => (hR t ht).symm) W.symm hN' E₂ h0 (by omega)
  -- in each block one half is fully called
  have block : ∀ a z, s ≤ a → a ≤ z → z ≤ T₁ → r.EpochsBetween ((calls w.1.n (palette w.1.col).card (δ / α) + 1) * span w.1.n (palette w.1.col).card (δ / α) H N + 1) a z →
      (∀ g ∈ halfOf (plc r α c s) b, ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g) ∨ ∀ g ∈ halfOf (plc r α c s) b', ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g := by
    intro a z h1 h2 h3 hE'
    rcases over_or_all_called D hn hF hH hN hE' with ⟨t, h4, h5⟩ | ⟨t, h4, h5, h6⟩ | ⟨β, rfl | rfl, h⟩
    · exact absurd ⟨t, by omega, h5⟩ hO
    · exact absurd ⟨t, by omega, by omega, h6⟩ hx
    · refine .inl fun g hg => ?_
      obtain ⟨i1, i2, -⟩ := half_at D.symm (beside_of_within W.symm) h1 (by omega) hg
      exact h g i1 i2
    · refine .inr fun g hg => ?_
      obtain ⟨i1, i2, -⟩ := half_at D (beside_of_within W) h1 (by omega) hg
      exact h g i1 i2
  -- the same half cannot be fully called twice
  have one : ∀ a z a' z', s ≤ a → z ≤ a' → z' ≤ T₁ → (∀ g ∈ halfOf (plc r α c s) b, ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g) →
      (∀ g ∈ halfOf (plc r α c s) b, ∃ t, a' ≤ t ∧ t < z' ∧ SevenLooseCut.Called r α c t g) → False := fun a z a' z' h1 h2 h3 h4 h5 => by
    obtain ⟨t, t1, t2, t3⟩ := h4 q hq
    obtain ⟨t', t1', t2', t3'⟩ := h5 ν hν
    exact hk t q t' (by omega) hq hne t3 (by omega) (by omega) t3'
  have one' : ∀ a z a' z', s ≤ a → z ≤ a' → z' ≤ T₁ → (∀ g ∈ halfOf (plc r α c s) b', ∃ t, a ≤ t ∧ t < z ∧ SevenLooseCut.Called r α c t g) →
      (∀ g ∈ halfOf (plc r α c s) b', ∃ t, a' ≤ t ∧ t < z' ∧ SevenLooseCut.Called r α c t g) → False := fun a z a' z' h1 h2 h3 h4 h5 => by
    obtain ⟨t, t1, t2, t3⟩ := h4 q' hq'
    obtain ⟨t', t1', t2', t3'⟩ := h5 ν' hν'
    exact hk' t q' t' (by omega) hq' hne' t3 (by omega) (by omega) t3'
  rcases block s u₁ le_rfl g1 (by omega) F₁ with h1 | h1 <;> rcases block u₁ u₂ g1 g2 (by omega) F₂ with h2 | h2 <;>
    rcases block u₂ T₁ (by omega) g3 le_rfl F₃ with h3 | h3 <;> first
      | exact one _ _ _ _ le_rfl le_rfl (by omega) h1 h2
      | exact one' _ _ _ _ le_rfl le_rfl (by omega) h1 h2
      | exact one _ _ _ _ g1 le_rfl le_rfl h2 h3
      | exact one' _ _ _ _ g1 le_rfl le_rfl h2 h3
      | exact one _ _ _ _ le_rfl g2 le_rfl h1 h3
      | exact one' _ _ _ _ le_rfl g2 le_rfl h1 h3

/-- **The bound from the start of a run**, where all robots rest. -/
theorem start_over_or_out (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (bound w.1.n (palette w.1.col).card (δ / α) H N) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t ≤ T, 0 ≤ offs b (plc r α c t l).1 ∨ 0 ≤ offs b' (plc r α c t l').1 := by
  have h0 : tgt r α c 0 = plc r α c 0 := by
    unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]
  exact (over_or_out D hn hF hH hN h0 hE).imp_right fun ⟨t, _, h1, h2⟩ => ⟨t, h1, h2⟩

end runs

end SevenLooseHalves

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
