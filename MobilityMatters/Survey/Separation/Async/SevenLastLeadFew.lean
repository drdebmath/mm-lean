module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadThin

@[expose] public section


/-!
# Even teams, `n ≥ 8`, two colours: after case (3) with rank `2` of a last step of a leader the start is over in time

Hub task 7882, after 7870 (`SevenLastLeadThin.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: case (3) of `LeadFew` with rank `2` is closed; case (3) with rank `1` and case (1) are
open, and `WithinBad` is not treated.**

`SevenLastLeadThin.LeadFew` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, and a leader `p` makes the last step from a final view of the level `X`.  Its cases
(`LeadFew.cases`): (1) leaders of different colours; (3) both leaders have one colour `a`, all followers of the other colour are on their rows, and `Few` holds.

## Results

1. **Case (3) with rank `2` ends the start in time** (`Two.ends`), two colours, every even `n ≥ 8`: `1 + darkEpochs J N` epochs after `t` the start is over.  It is not claimed that this case occurs, and not that it does not occur.
2. **The smaller residual** `LeadOne`: `LeadFew`, and if both leaders have one colour, this colour has rank `1`.  `LeadOne.cases`; reductions `over_or_leadOne`, `over_or_bareOne`, `start_or_bareOne`.

## Why

The colour `a` has row `X - 5/2`, the other colour has row `X - 3/2`.  A follower of the colour `a` is pending with a target under `X - 11/4` (`Two`).
* **It is the nearest one of its half, and no other one of its half was called** (`Two.data`).  So the others rest on `X - 3/2` since `s₀`.
* **It was called at the level `X - 3/2`**, and its leader, at home again, is strictly between `X - 2` and `X - 3/2` (`Two.called`, from `lone_low`; a call at the level `X` gives a higher leader, `hold`, and a higher target).
* **Both halves have such a follower** (`Two.both`).  If only one has it, this height of its leader fits the final view only if this follower is at `X - 11/4` (`lead_spot`).  In the other half all are on `X - 3/2` and one is pending, so
  `stop_apart` and the final view put its leader on `X - 5/2`; but its nearest follower alone was called, and by `Two.called` its leader is higher than `X - 2`.
* **From there the start ends** (`Sag`).  While no follower of the colour `a` has reached its target, a good view of a leader is the final view of `X`, and the leader stays at home and does not go up; a follower at its target reads
  nothing, and the others stay.  Once one of the two is at its target, under `X - 11/4`, no leader has a good view again: the final view of `X` does not allow this follower, a service would need the leaders exactly on
  `X - 3/2` or `X`, and they are lower.  Then `SevenLastManyPlaces.dark_ends` applies.

A level break of a leader may stop exactly on its base column, since a robot may be stopped on its way; so "a break takes the leader outside" is not a reason to exclude this case.

## Status table

*Scene* is `SevenLastLeadThin.Scene`: the run is open up to `T`, `8 ≤ n`, two colours, both `Side`s from the rest `s₀` to `t`, leaders `Indoors`.  *Duo*: a pair of bases with their leaders in a frame, `n` even.  *Bounds*: `hF` (frame),
`hH : Low`, `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Two colours*: `card`.  *Stop*: `S : Stop`, `t` is the first last step after the rest at `s₀`.  *Home*: both leaders are on their base columns with their
targets.  *Present*: the colour of each leader occurs among the followers.  *Final*: `hp`, `hd`, `hI`, a leader has at `t` a final view of the level `X`.

| Statement | Hypotheses | Status |
|---|---|---|
| `lone_low` | `Flow` from `s₀` to `t`, `s₀ ≤ x ≤ t`, `oth`, `hq` (another follower), `rν : 3/2 ≤ ρ ν`, `low` (floor `Y₀ - 5/4`), `anti`, `px`, `vx`, `p0` | PROVED, numbers |
| `hold` | `Flow`, `s₀ ≤ x`, `q` of rank `1` rests at `R`, `vx : R + 7/6 ≤ v x` | PROVED, numbers |
| `Sag.no_home`, `Sag.good`, `Sag.next` | `Sag`, `O : Op`; `good`: `q` a leader with `Snd`; `next`: `t ≤ T` | PROVED |
| **`Sag.ends`** | `Sag` at `s`, `O : Op`, `hH`, `hN`, `hJ`, `1 + darkEpochs J N` epochs from `s` to `T` | PROVED, over time |
| `Two.data` | *Scene*, `Two`, `g` a follower of the colour `a` in the half | PROVED |
| `Two.floor` | *Scene*, `Two`, `s₀ ≤ v ≤ t`, `g` a follower | PROVED |
| `Two.called` | *Scene*, `Two`, `data` (the others of the half rest on `X - 3/2`, not called), `old` (the nearest one is pending), `home` | PROVED |
| `Two.both` | *Scene*, `Two`, `apart` (the conclusion of `stop_apart` at `X - 3/2`), `TwoPending`, *Home*, `ra` (`a` has rank `2`), *Final*, `g` of the colour `a` in the other half | PROVED |
| **`Two.ends`** | *Scene*, `Two`, `hH`, `hN`, `hJ`, *Stop*, `TwoPending`, *Home*, `hld` (both leaders have the colour `a`), `ra`, `some` (a follower has the colour `a`), *Final*, `1 + darkEpochs J N` epochs from `t` to `T` | PROVED, over time |
| `two_of_few` | *Two colours*, `tm : Team`, `sink`, `hp`, `hI`, `am`, `ra`, `Few` | PROVED, one state |
| `LeadOne.cases` | `LeadOne` | PROVED, one state |
| **`over_or_leadOne`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*, *Stop*, `TwoPending`, *Home*, `L : LeadFew`, *Present*, `twoEpochs` epochs from `t` to `T` | PROVED, over time; `LeadOne` is OPEN |
| `BareOne.few` | `BareOne` | PROVED: it is part of `BareFew` |
| **`over_or_bareOne`**, **`start_or_bareOne`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); `oneEpochs` epochs | PROVED, over time; `BareOne` is OPEN |
| `Sag`, `Two`, `LeadOne`, `BareOne`, `twoEpochs`, `oneEpochs` | | DEFINED |

All of this is proof; no computer search was used.  `lone_low` is the proof of `SevenLastTrueLeft.lone_home` with another floor.

**Not covered here.**

* **`LeadOne`**, two colours: case (1), leaders of different colours; and case (3) with `Few` for the rank `1` (at most two followers of the leaders' colour in each half).  Whether these occur at a first last step after a rest is not
  known, and nothing new is proved about them.
* Whether case (3) with rank `2` occurs.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* `OutFar` and `InLess` (in `HomeSmall`, part of `BareOne`), as `SevenLastBareJoin.lean` leaves them.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are sums, not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; what comes after the start is over (`Over` is not separation).
* So the correctness of the program for even teams stays open, and so does the headline row for Theorem 2.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastLeadFew

/-! ## 1. A leader after a call, in numbers -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyAfter (mix_up' mix_up)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {R Y₀ : ℝ}

/-- `SevenLastTrueLeft.lone_home` with a lower floor of the followers, `Y₀ - 5/4`, and for each rank of the nearest follower. -/
theorem lone_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (h1 : x ≤ t) (oth : ∀ w, s₀ ≤ w → w ≤ t → ∀ q ∈ H, q ≠ ν → ρ q = 3 / 2 ∧ y w q = Y₀) (hq : q ∈ H ∧ q ≠ ν) (rν : 3 / 2 ≤ ρ ν)
    (low : ∀ w, s₀ ≤ w → w ≤ t → ∀ g ∈ I, Y₀ - 5 / 4 ≤ y w g) (anti : ∀ g ∈ I, ∀ w w', s₀ ≤ w → w ≤ w' → w' ≤ t → y w' g ≤ y w g) (px : 0 < P x) (vx : v x < Y₀) (p0 : P t = 0) : Y₀ - 1 / 2 < v t ∧ v t < Y₀ := by
  -- a leg on a ray under `Y₀` goes inwards, and its reading is `Y₀`
  have ray : ∀ {w X' : ℝ} {w₀ : ℕ} {g : Fin N} {s s' : ℝ}, s₀ ≤ w₀ → w₀ ≤ t → g ∈ H → 0 ≤ s → s ≤ 1 → w = X' - s * d g → w < Y₀ → (∀ q ∈ H, y w₀ q = X' ∨ y w₀ q = X' - ρ q) →
      ((s < s' ∧ y w₀ g = X') ∨ (s' < s ∧ y w₀ g = X' - ρ g)) → X' = Y₀ ∧ s < s' := by
    intro w X' w₀ g s s' w1 w2 hg a0 a1 e hw all io
    obtain ⟨-, d0, d1, -⟩ := F.sg.nums hg
    have h5 : s * d g ≤ 1 / 3 := by nlinarith
    obtain ⟨r1, r2⟩ := oth w₀ w1 w2 q hq.1 hq.2
    have eX : X' = Y₀ := by
      rcases all q hq.1 with h6 | h6
      · linarith
      · rw [r1] at h6; linarith
    subst eX
    refine ⟨rfl, ?_⟩
    rcases io with ⟨h6, -⟩ | ⟨-, h6⟩
    · exact h6
    · exfalso
      by_cases gν : g = ν
      · rw [gν] at h6
        linarith [low w₀ w1 w2 ν (F.sub F.mem)]
      · obtain ⟨r3, r4⟩ := oth w₀ w1 w2 g hg gν
        rw [r3, r4] at h6; linarith
  have inv : ∀ w, x ≤ w → w ≤ t → v w < Y₀ ∧ v' w ≤ v w ∧ ((0 < P w ∧ 0 < P' w) ∨ (v' w = v w ∧ ∃ g ∈ I, y w g + 3 / 4 < v w)) := by
    intro w hw
    induction w, hw using Nat.le_induction with
    | base =>
      intro _
      refine ⟨vx, ?_⟩
      rcases F.leg h0 h1 with ⟨⟨e1, e2⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
      · exact ⟨e2.le, .inl ⟨px, by rw [e1]; exact px⟩⟩
      obtain ⟨γ, g0, g1, e1, e2, -⟩ := way x w2.le le_rfl
      rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, io⟩ | ⟨h2, -, g, hg, h3⟩ | ⟨h2, h3, -⟩
      · rw [h2] at e1 ⊢; rw [h3] at e2 ⊢
        have e1 : P x = P w₀ := by linarith
        exact ⟨by linarith, .inl ⟨px, by rw [← e1]; exact px⟩⟩
      · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
        have t0 : 0 ≤ s + γ * (s' - s) := by nlinarith [mul_nonneg g0 a0', mul_nonneg (sub_nonneg.2 g1) a0]
        have t1 : s + γ * (s' - s) ≤ 1 := by nlinarith [mul_nonneg g0 (sub_nonneg.2 a1'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1)]
        obtain ⟨-, lt⟩ := ray (s := s + γ * (s' - s)) (s' := if s < s' then 2 else -1) w1 (w2.le.trans h1) hj t0 t1 (w := v x) (by rw [e2, b2, b4]; ring) vx all (by
          rcases io with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · left; rw [ite_eq_left h4]; exact ⟨by linarith, h5⟩
          · right; rw [ite_eq_right (not_lt.2 h4.le)]; exact ⟨by linarith, h5⟩)
        have hs : s < s' := by by_contra h; rw [ite_eq_right h] at lt; linarith
        have s0 : 0 < s' := lt_of_le_of_lt a0 hs
        refine ⟨?_, .inl ⟨px, by rw [b3]; exact mul_pos s0 A0⟩⟩
        rw [e2, b4, b2]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 hs.le)) d0.le]
      · rw [h2] at e2 ⊢
        have e2 : v x = v w₀ := by linarith
        exact ⟨e2.ge, .inr ⟨e2.symm, g, hg, by rw [e2]; linarith [anti g hg w₀ x w1 w2.le h1]⟩⟩
      · rw [h2] at e1 ⊢
        have e1 : P x = P w₀ := by linarith
        exact ⟨by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h3)], .inl ⟨px, by rw [← e1]; exact px⟩⟩
    | succ w hw ih =>
      intro w1
      obtain ⟨i1, i2, i3⟩ := ih (by omega)
      rcases F.lead w (by omega) w1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, ⟨e3, e4⟩, m⟩
      · rw [e1, e2, e3, e4]
        refine ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 i2)], by nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i2)], ?_⟩
        rcases i3 with ⟨h2, h3⟩ | ⟨h2, g, hg, h3⟩
        · exact .inl ⟨mix_up' b0 b1 h2 h3, h3⟩
        · exact .inr ⟨by rw [h2]; ring, g, hg, by rw [h2, sub_self, mul_zero, add_zero]; linarith [anti g hg w (w + 1) (by omega) (by omega) w1]⟩
      · rw [e1, e2]
        refine ⟨i1, ?_⟩
        rcases m with ⟨h2, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -, io⟩ | ⟨h2, -, g, hg, h3⟩ | ⟨h2, h3, h4⟩
        · rw [h2, h3]
          refine ⟨le_rfl, i3.imp (fun h => ⟨h.1, h.1⟩) fun ⟨_, g, hg, h⟩ => ⟨rfl, g, hg, ?_⟩⟩
          linarith [anti g hg w (w + 1) (by omega) (by omega) w1]
        · obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
          obtain ⟨rfl, hs⟩ := ray (by omega) (by omega) hj a0 a1 b2 i1 all io
          have s0 : 0 < s := lt_of_le_of_ne a0 fun h => by rw [← h] at b2; linarith
          refine ⟨by rw [b2, b4]; nlinarith, .inl ⟨by rw [b1]; exact mul_pos s0 A0, by rw [b3]; exact mul_pos (s0.trans hs) A0⟩⟩
        · exact ⟨h2.le, .inr ⟨h2, g, hg, by linarith [anti g hg w (w + 1) (by omega) (by omega) w1]⟩⟩
        · refine ⟨h3, ?_⟩
          rcases i3 with ⟨h5, h6⟩ | ⟨-, g, hg, h5⟩
          · exact .inl ⟨h5, by rw [h2]; exact h5⟩
          · linarith [h4 g hg]
  obtain ⟨i1, -, i3⟩ := inv t h1 le_rfl
  rcases i3 with ⟨h2, -⟩ | ⟨-, g, hg, h2⟩
  · rw [p0] at h2; exact absurd h2 (lt_irrefl _)
  · exact ⟨by linarith [low t (h0.trans h1) le_rfl g hg], i1⟩

/-- **A leader high over a resting follower stays high**: `q` of rank `1` rests at `R`, and at `x` the leader is at `R + 7/6` or higher. -/
theorem hold (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (hq : q ∈ H) (rq : ρ q = 3 / 2) (oth : ∀ w, s₀ ≤ w → w ≤ t → y w q = R) (vx : R + 7 / 6 ≤ v x) :
    ∀ w, x ≤ w → w ≤ t → R + 7 / 6 ≤ v w ∧ R + 7 / 6 ≤ v' w := by
  have ray : ∀ {w₀ : ℕ} {X' s s' w : ℝ} {g : Fin N}, s₀ ≤ w₀ → w₀ ≤ t → g ∈ H → 0 ≤ s → w = X' - s * d g → R + 7 / 6 ≤ w → s' ≤ 1 → (∀ q ∈ H, y w₀ q = X' ∨ y w₀ q = X' - ρ q) → R + 7 / 6 ≤ X' - s' * d g := by
    intro w₀ X' s s' w g w1 w2 hg a0 e hw a1' all
    obtain ⟨-, d0, d1, -⟩ := F.sg.nums hg
    have h1 := mul_nonneg a0 d0.le
    have h2 : s' * d g ≤ 1 / 3 := by nlinarith
    have h3 := all q hq
    rw [oth w₀ w1 w2, rq] at h3
    rcases h3 with h | h <;> linarith
  intro w hw
  induction w, hw using Nat.le_induction with
  | base =>
    intro h1
    refine ⟨vx, ?_⟩
    rcases F.leg h0 h1 with ⟨⟨-, e2⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
    · rw [e2]; exact vx
    obtain ⟨γ, g0, g1, -, e2, -⟩ := way x w2.le le_rfl
    rcases m with ⟨-, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨h2, -⟩ | ⟨-, h3, h4⟩
    · rw [h3] at e2 ⊢; linarith
    · rw [b4]
      exact ray (s := s + γ * (s' - s)) w1 (w2.le.trans h1) hj (by nlinarith [mul_nonneg g0 a0', mul_nonneg (sub_nonneg.2 g1) a0]) (by rw [e2, b2, b4]; ring) vx a1' all
    · rw [h2] at e2 ⊢; linarith
    · exfalso
      have h5 := h4 q (F.sub hq)
      rw [oth w₀ w1 (w2.le.trans h1)] at h5
      have := mul_nonneg g0 (sub_nonneg.2 h3)
      linarith
  | succ w hw ih =>
    intro w1
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w (by omega) w1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, -, m⟩
    · rw [e2, e4]; exact ⟨mix_up b0 b1 i1 i2, i2⟩
    · rw [e2]
      refine ⟨i1, ?_⟩
      rcases m with ⟨-, h3⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨h2, -⟩ | ⟨-, h3, h4⟩
      · rw [h3]; exact i1
      · rw [b4]; exact ray (by omega) (by omega) hj a0 b2 i1 a1' all
      · rw [h2]; exact i1
      · exfalso
        have h5 := h4 q (F.sub hq)
        rw [oth w (by omega) (by omega)] at h5
        linarith

end numbers

/-! ## 2. A state after which the start is over in time -/

section run

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseHalves (folls mem_folls)
open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLastPending (Present TwoHues)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastHomeInside (ptC ptS)
open SevenLastBadInside (gate)
open SevenLastManyStates (Side side_of called_level pending_call sees_of_gate)
open SevenLastManyLeader (Sent levels shut)
open SevenLastTrueLeft (unsent home_down)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastStepLeft (Mono)
open SevenLastLeadBad (Shut Wait leadEpochs lead_spot)
open SevenLastLeadLess (LeadThin bases_sum)
open SevenLastLeadRest (stop_apart)
open SevenLastLeadThin (Dips Few LeadFew BareFew fewEpochs over_or_bareFew)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd)
open SevenLastManyPlaces (Cast On Op ox oy at_base final_gap final_far final_step svc_all dark_ends side side_base own_side lead_side cast_ex)
open SevenRowGroups (Fol fol_iff at_col)
open SevenLastAloneAfter (Dark darkEpochs)
open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k m m' j' p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {H X L : ℝ} {a : Fin w.1.m}


/-- **A state with one sinking follower of the leaders' colour in each half**, places and targets, for a level `X`; `C` is the team: both leaders have the colour of rank `2`.  `mu`: the followers of the other colour rest on their row
`X - 3/2`.  `la`: the two others go down, or have gone down, to targets more than `1/4` under their row `X - 5/2`.  `ld`: the leaders are at home, or on the way outwards, or outside; they do not go up, and they are under `X - 3/2`. -/
structure Sag (C : Cast w.1.col) (X : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop where
  mu : ∀ j, C.Pd j → (plc r α c t j).2 = X - 3 / 2 ∧ (tgt r α c t j).2 = X - 3 / 2
  la : ∀ k, C.Kd k → X - 4 ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 < X - 11 / 4 ∧ (tgt r α c t k).2 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ X - 9 / 4
  ld : ∀ p, C.Ld p → SevenLastManyPlaces.Lead C (X - 3 / 2) r α c p t ∧ (plc r α c t p).2 < X - 3 / 2

namespace Sag

variable {C : Cast w.1.col}

theorem no_home (S : Sag C X r α c t) (O : Op C r α c e b b' l l' T) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  obtain ⟨g, hg, -, -⟩ := C.pd_other l
  have h1 := h g (O.inn t hg.1)
  have h2 := h _ (O.inn t (C.third_kd l).1)
  have h3 := (S.la _ (C.third_kd l)).2.2.2
  rw [(S.mu g hg).1] at h1; linarith

/-- **A good view of a leader is the final view of the level `X`**, and then no follower is more than `1/4` under its row. -/
theorem good (S : Sag C X r α c t) (O : Op C r α c e b b' l l' T) (hq : C.Ld q) (hS : Snd w.1.col (plc r α c t) q) :
    (∀ p, C.Ld p → ox C r α c t p = 0) ∧ Team (plc r α c t) w.1.col e ∧ (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) q a) X) ∧ ∀ k, C.Kd k → X - 11 / 4 ≤ (plc r α c t k).2 := by
  obtain ⟨h1, tm⟩ := O.snd_team hS
  have h0 : ∀ p, C.Ld p → ox C r α c t p = 0 := fun p hp => le_antisymm (h1 p hp) (S.ld p hp).1.out
  have hx := O.on t
  obtain ⟨a, ha, -, Y, hI | hI⟩ := hS
  · exfalso
    obtain ⟨s1, -, s3⟩ := svc_all hx tm hq (O.home_of h0) hI
    obtain ⟨g, hg, -, -⟩ := C.pd_other l
    have h2 := s1 g hg
    have h3 := (S.ld q hq).2
    rw [s3 q hq] at h3
    rw [(S.mu g hg).1] at h2
    have h3 : Y < X - 3 / 2 := h3
    rcases h2 with h | h <;> linarith
  · obtain ⟨u, hu, -, h2⟩ := final_far hx hq hI hq
    rw [(S.mu u hu).1] at h2
    obtain rfl : Y = X := by linarith
    refine ⟨h0, tm, ⟨a, ha, hI⟩, fun k hk => ?_⟩
    have h3 := (abs_le.1 ((final_gap hx hq hI).2.2 k hk.1)).1
    rw [C.gap1 hk.2] at h3; linarith

theorem next (S : Sag C X r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) : Sag C X r α c (t + 1) ∧ ∀ k, C.Kd k → (tgt r α c (t + 1) k).2 = (tgt r α c t k).2 := by
  have ev := fun i (hi : C.Fo i) => O.foll_ev ht hi fun p hp => (S.ld p hp).1.out
  have rd : ∀ {i v}, SevenLastManyPlaces.Reads C (plc r α c t) i v → X - 11 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 5 / 2 := by
    rintro i v ⟨Y, h1, h2, -⟩
    obtain ⟨g, hg, hgi, -⟩ := C.pd_other i
    have h3 := h1 g hg hgi
    rw [(S.mu g hg).1] at h3
    obtain ⟨h4, h5⟩ := h2 i (.inr rfl)
    constructor <;> linarith
  have la : ∀ k, C.Kd k → (tgt r α c (t + 1) k).2 = (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ (plc r α c (t + 1) k).2 ∧ (plc r α c (t + 1) k).2 ≤ (plc r α c t k).2 := fun k hk => by
    obtain ⟨-, h2, h3, -⟩ := S.la k hk
    rcases ev k hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e0, e1, h | ⟨h, -⟩⟩
    · rw [e1, e2]; exact ⟨rfl, mix_up b0 b1 h3 le_rfl, mix_dn b0 b1 le_rfl h3⟩
    · rw [h, e1, e0]; exact ⟨rfl, le_rfl, le_rfl⟩
    · linarith [(rd h).1]
  refine ⟨⟨fun j hj => ?_, fun k hk => ?_, fun p hp => ?_⟩, fun k hk => (la k hk).1⟩
  · obtain ⟨h1, h2⟩ := S.mu j hj
    rcases ev j hj.1 with ⟨β, -, -, e1, e2⟩ | ⟨-, e1, h | ⟨h, -⟩⟩
    · rw [e1, e2, h1, h2]; exact ⟨by ring, rfl⟩
    · rw [h, e1]; exact ⟨h1, h1⟩
    · linarith [(rd h).2]
  · obtain ⟨h1, h2, h3, h4⟩ := S.la k hk
    obtain ⟨e1, e2, e3⟩ := la k hk
    rw [e1]; exact ⟨h1, h2, e2, e3.trans h4⟩
  · obtain ⟨L, top⟩ := S.ld p hp
    rcases O.lead_ev t hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨-, -, e1, e2, hT, bad⟩
    · have h1 : (plc r α c (t + 1) p).2 ≤ (plc r α c t p).2 := by rw [e2]; exact mix_dn b0 b1 le_rfl L.down
      refine ⟨⟨?_, ?_, ?_, h1.trans L.top⟩, h1.trans_lt top⟩
      · rw [e1]; exact mix_up b0 b1 L.out L.out'
      · rw [e3, e1]
        rcases le_or_gt (2 / 5) (oy C r α c t p) with h | h
        · exact (min_le_left _ _).trans h
        · have h5 : ox C r α c t p ≤ oy C r α c t p := (min_le_iff.1 L.aim).resolve_left (not_le.2 h)
          exact (min_le_right _ _).trans (mix_dn b0 b1 h5 le_rfl)
      · rw [e4, e2]; exact mix_up b0 b1 L.down le_rfl
    · have key : min (2 / 5) (ox C r α c t p) ≤ oy C r α c (t + 1) p ∧ (tgt r α c (t + 1) p).2 ≤ (plc r α c t p).2 := by
        by_cases hS : Snd w.1.col (plc r α c t) p
        · obtain ⟨h0, tm, ⟨a, ha, hI⟩, -⟩ := S.good O hp hS
          obtain ⟨z1, z2, -⟩ := final_step (A := X) (O.on t) tm hp hT (O.home_of h0) (O.opn.no_wait ht) ha hI
          refine ⟨?_, z2⟩
          have y0 : oy C r α c (t + 1) p = 0 := by unfold oy; rw [z1]; exact offs_base (C.bs_ne p)
          rw [y0, h0 p hp]; exact min_le_right _ _
        · exact bad (S.no_home O) hS
      exact ⟨⟨by rw [e1]; exact L.out, by rw [e1]; exact key.1, by rw [e2]; exact key.2, by rw [e2]; exact L.top⟩, by rw [e2]; exact top⟩

/-- **From this state the start is over in time**: in one epoch a sinking follower gets to its target, and from then on no leader has a good view. -/
theorem ends (S : Sag C X r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (1 + darkEpochs J N) s T) : False := by
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : s₁ ≤ u := h1
  have uT := epochs_le E₂
  have hk := C.third_kd l
  obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.opn.duo E (C.third l)
  have all : ∀ τ, s ≤ τ → τ ≤ T → Sag C X r α c τ ∧ (tgt r α c τ (C.third l)).2 = (tgt r α c s (C.third l)).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨S, rfl⟩
    | succ τ hτ ih =>
        intro h
        obtain ⟨a1, a2⟩ := ih (by omega)
        obtain ⟨a3, a4⟩ := a1.next O (by omega)
        exact ⟨a3, (a4 _ hk).trans a2⟩
  have dn : ∀ τ, v ≤ τ → τ ≤ T → (plc r α c τ (C.third l)).2 < X - 11 / 4 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => by rw [v3]; exact (S.la _ hk).2.1
    | succ τ hτ ih =>
        intro h
        have a1 := (all τ (by omega) (by omega)).1
        rcases O.foll_ev (by omega : τ ≤ T) hk.1 fun p hp => (a1.ld p hp).1.out with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1]; exact mix_dn' b0 b1 (ih (by omega)) (a1.la _ hk).2.1
        · rw [e1]; exact ih (by omega)
  obtain ⟨g, hg, -, -⟩ := C.pd_other l
  have hl : C.Ld (C.chief l) := C.chief_ld l
  have a0 := all u (by omega) uT
  have L := a0.1.ld _ hl
  refine dark_ends (F := X - 4) (y := X - 3 / 2) O hH hN hJ hl hg.1 ⟨fun τ h1 h2 => (all τ (by omega) h2).1.no_home O, fun τ h1 h2 hS => ?_, fun τ h1 h2 i hi => ?_, fun τ h1 h2 => (all τ (by omega) h2).1.mu g hg⟩ le_rfl ?_ E₂
  · exact absurd (((all τ (by omega) h2).1.good O hl hS).2.2.2 _ hk) (not_le.2 (dn τ (by omega) h2))
  · have a1 := (all τ (by omega) h2).1
    rcases C.fo_or ((O.on τ).inner.1 hi) with h | h
    · rw [(a1.mu i h).1]; linarith
    · exact (a1.la i h).1.trans (a1.la i h).2.2.1
  · have := hH.1
    constructor <;> linarith [L.1.down, L.2]

end Sag

/-! ## 3. Case (3), rank `2` -/

/-- **What is known at `t` in case (3) if the leaders' colour `a` has rank `2`**, one configuration, for the level `X`: the followers of the other colour have rank `1` and are on their row; those of the colour `a` are at most `1/4` off
their row, and their targets are more than `1/4` under it. -/
structure Two (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  mu : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → below w.1.col i = 3 / 2 ∧ (plc r α c t i).2 = X - 3 / 2
  la : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → below w.1.col i = 5 / 2 ∧ X - 11 / 4 ≤ (plc r α c t i).2 ∧ (plc r α c t i).2 ≤ X - 9 / 4 ∧ (tgt r α c t i).2 < X - 11 / 4

/-- **A half with a follower of the colour `a`**: it is the nearest one, and all others were never called. -/
theorem Two.data (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) :
    g = ν' ∧ ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ ν' → ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2 ∧ below w.1.col k = 3 / 2 := by
  have F := Z.side'.flow
  obtain ⟨q₀, lv, rs⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  have h6 : X - 1 / 4 ≤ (plc r α c t ν').2 + below w.1.col ν' := by
    by_cases h : w.1.col ν' = a
    · obtain ⟨h1, h2, -⟩ := S.la ν' (Z.inner F.mem t) h; rw [h1]; linarith
    · obtain ⟨h1, h2⟩ := S.mu ν' (Z.inner F.mem t) h; rw [h1, h2]; linarith
  have key : ∀ k ∈ halfOf (plc r α c s₀) b', w.1.col k = a → k = ν' := fun k hk hc => by_contra fun h1 => by
    obtain ⟨-, h2, -, h3⟩ := S.la k (Z.inner hk t) hc
    have hs : Sent r α c s₀ t k := by_contra fun hs => by rw [rs k hk hs] at h3; linarith
    obtain ⟨Y, V⟩ := lv k hk hs
    have h4 := V.tgt
    have h5 := V.near ν' F.mem (F.min k hk h1)
    linarith
  obtain rfl := key g hg hc
  refine ⟨rfl, fun k hk h => ?_⟩
  have hs : ¬ Sent r α c s₀ t k := fun hs => by
    obtain ⟨Y, V⟩ := lv k hk hs
    have h4 := V.top h
    have h5 := V.near g F.mem (F.min k hk h)
    have h3 := (S.la g (Z.inner hg t) hc).2.2.2
    linarith
  obtain ⟨h1, h2⟩ := S.mu k (Z.inner hk t) fun h' => h (key k hk h')
  exact ⟨hs, rs k hk hs, h2, h1⟩

theorem Two.floor (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t) {v : ℕ} (h1 : s₀ ≤ v) (h2 : v ≤ t) (hg : g ∈ folls (plc r α c s₀)) : X - 11 / 4 ≤ (plc r α c v g).2 := by
  have hi : Inner w.1.n (plc r α c t g).1 := Z.opn.duo.inner t (mem_folls.1 hg)
  have h3 : (plc r α c t g).2 ≤ (plc r α c v g).2 := (Z.split hi).elim (fun h => Z.side.flow.anti h h1 h2 le_rfl) fun h => Z.side'.flow.anti h h1 h2 le_rfl
  by_cases h : w.1.col g = a
  · exact (S.la g hi h).2.1.trans h3
  · have := (S.mu g hi h).2; linarith

/-- **A half whose nearest follower alone was called, at the level `X - 3/2`**: its leader, at home, is between `X - 2` and `X - 3/2`; or the leader is at `X - 1/3` or higher and the target of the nearest follower at `X - 5/2` or higher (a call at the level `X`). -/
theorem Two.called (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t) (data : ∀ k ∈ halfOf (plc r α c s₀) b', k ≠ ν' → ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2 ∧ below w.1.col k = 3 / 2)
    (old : tgt r α c t ν' ≠ plc r α c t ν') (home : (plc r α c t l').1 = b') : (X - 2 < (plc r α c t l').2 ∧ (plc r α c t l').2 < X - 3 / 2) ∨ (X - 1 / 3 ≤ (plc r α c t l').2 ∧ X - 5 / 2 ≤ (tgt r α c t ν').2) := by
  have F := Z.side'.flow
  have hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1 := fun v _ _ q hq => Z.inner hq v
  obtain ⟨x, x1, x2, x3, x4⟩ := pending_call Z.opn.duo Z.late Z.still (Z.inner F.mem t) old
  obtain ⟨Y, k, ⟨k1, k2⟩, ⟨p1, p2⟩, oth, -, land, -⟩ := Z.call_cross x1 x2 F.mem x3
  obtain ⟨q, hq, qν⟩ := Z.side'.ex
  have flat : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' → below w.1.col q = 3 / 2 ∧ (plc r α c v q).2 = X - 3 / 2 := fun v h1 h2 q hq h => by
    obtain ⟨d1, d2, d3, d4⟩ := data q hq h
    exact ⟨d4, (unsent Z.opn.duo Z.side' Z.still hin hq d1 d2 h1 h2).trans d3⟩
  obtain ⟨c0, c1, c2⟩ := F.sg.pos ν' F.mem k k1 k2
  obtain ⟨f1, f2⟩ := flat x x1 x2.le q hq qν
  rw [x4] at land
  have h1 := oth q hq qν
  rw [f1, f2] at h1
  rcases h1 with h1 | h1
  · left
    have anti : ∀ g ∈ folls (plc r α c s₀), ∀ v v', s₀ ≤ v → v ≤ v' → v' ≤ t → (plc r α c v' g).2 ≤ (plc r α c v g).2 := fun g hg v v' h1 h2 h3 =>
      (Z.split (Z.opn.duo.inner t (mem_folls.1 hg))).elim (fun h => Z.side.flow.anti h h1 h2 h3) fun h => F.anti h h1 h2 h3
    have rν : 3 / 2 ≤ below w.1.col ν' := (F.sg.nums F.mem).2.2.2
    have := lone_low (Y₀ := X - 3 / 2) F x1 x2.le flat ⟨hq, qν⟩ rν (fun v h1 h2 g hg => by linarith [S.floor Z h1 h2 hg]) anti (by rw [p1]; exact c0)
      (by rw [p2, ← h1]; linarith) (by rw [home, offs_base Z.opn.duo.b0', neg_zero])
    exact ⟨by linarith [this.1], this.2⟩
  · right
    have c3 := F.sg.third F.mem k1 k2
    have := (hold (R := X - 3 / 2) F x1 hq f1 (fun w h1 h2 => (flat w h1 h2 q hq qν).2) (by rw [p2]; linarith) t x2.le le_rfl).1
    exact ⟨by linarith, by linarith⟩

/-- **If one half has a follower of the colour `a`, the other one has one too.**  Else all followers of the other half are on `X - 3/2` and one of them is pending; then its leader is at `X - 5/2`, and no call of that follower leads
there. -/
theorem Two.both (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t)
    (apart : ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = X - 3 / 2 → (plc r α c t p).2 < X - 3 / 2 ∨ X - 3 / 2 + 3 / 4 < (plc r α c t p).2)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (ra : rk (palette w.1.col) a = 2) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hg : g ∈ halfOf (plc r α c s₀) b') (hc : w.1.col g = a) : ∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k = a := by
  by_contra hno
  push Not at hno
  have D := Z.opn.duo
  have F := Z.side'.flow
  have G := Z.side.flow
  have tm := Z.team Z.late le_rfl
  obtain ⟨rfl, data⟩ := S.data Z hg hc
  have hi := Z.inner hg t
  obtain ⟨g1, g2, -, g3⟩ := S.la g hi hc
  have old : tgt r α c t g ≠ plc r α c t g := fun h => by rw [h] at g3; linarith
  have la' : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → i = g := fun i hi h => (Z.split hi).elim (fun h' => absurd h (hno i h')) fun h' => (S.data Z h' h).1
  have mu : ∀ k ∈ halfOf (plc r α c s₀) b, below w.1.col k = 3 / 2 ∧ (plc r α c t k).2 = X - 3 / 2 := fun k hk => S.mu k (Z.inner hk t) (hno k hk)
  have gp : ∀ i, gap w.1.col (plc r α c t) X i = (plc r α c t i).2 + below w.1.col i - X := fun i => by unfold gap rowOf row below; ring
  have hl' := D.lead' t
  have hl := D.lead t
  have all : ∀ d ∈ palette w.1.col, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = d := fun d hd => by
    by_cases h : d = a
    · exact ⟨g, hi.foll, hc.trans h.symm⟩
    · refine ⟨ν, (Z.inner G.mem t).foll, by_contra fun h' => ?_⟩
      have h1 : ({a, w.1.col ν, d} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [hc ▸ mem_palette _ _, mem_palette _ _, hd]
      have h2 := Finset.card_le_card h1
      rw [Z.card, Finset.card_eq_three.2 ⟨a, w.1.col ν, d, (hno ν G.mem).symm, fun e => h e.symm, h', rfl⟩] at h2
      omega
  have r1 : row X (rk (palette w.1.col) a) = X - 5 / 2 := by rw [ra]; unfold row; norm_num
  have r0 : ∀ d ∈ palette w.1.col, d ≠ a → row X (rk (palette w.1.col) d) = X - 3 / 2 ∧ ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f = d → gap w.1.col (plc r α c t) X f = 0 := fun d hd h => by
    have key : ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f = d → below w.1.col f = 3 / 2 ∧ (plc r α c t f).2 = X - 3 / 2 := fun f hf hfd => S.mu f (inner_of tm hf) (by rw [hfd]; exact h)
    obtain ⟨f, hf, hfd⟩ := all d hd
    refine ⟨?_, fun f hf hfd => by rw [gp, (key f hf hfd).1, (key f hf hfd).2]; ring⟩
    have := (key f hf hfd).1
    unfold below at this; rw [hfd] at this; unfold row; linarith
  -- the leader of the half of `g`
  obtain ⟨v1, v2⟩ := (S.called Z data old (home _ _ hl').1).resolve_right fun h => by linarith [h.2]
  have yg : (plc r α c t g).2 = X - 11 / 4 := by
    obtain ⟨d, hd, h | h | ⟨-, -, f, hf, hfd, h1, h2, -⟩⟩ := lead_spot tm hp hd hI all hl' (home _ _ hl').1
    · exfalso
      by_cases hda : d = a
      · rw [hda, r1] at h; linarith
      · rw [(r0 d hd hda).1] at h; linarith
    · linarith
    · by_cases hda : d = a
      · obtain rfl := la' f (inner_of tm hf) (hfd.trans hda)
        have := h1 (Z.own hg)
        rw [gp, g1] at this; linarith
      · have h0 := (r0 d hd hda).2 f hf hfd
        by_cases ho : Own b' (plc r α c t f).1
        · linarith [h1 ho]
        · linarith [h2 ho]
  -- the leader of the other half is not above `X - 3/2`
  obtain ⟨q, hq, qg⟩ := Z.side'.ex
  obtain ⟨q₁, lv', -⟩ := levels Z.opn Z.eight Z.card Z.le Z.late Z.side Z.side' Z.ins Z.still
  obtain ⟨q₂, lv, rs⟩ := levels Z.symm.opn Z.eight Z.card Z.le Z.late Z.side' Z.side Z.symm.ins Z.still
  have top : (plc r α c t l).2 ≤ X - 3 / 2 := by
    obtain ⟨x, x1, x2, x3, x4⟩ := pending_call D Z.late Z.still hi old
    obtain ⟨Y, V⟩ := lv' g hg ⟨x, x1, x2, x3, by rw [x4]⟩
    obtain ⟨d1, -, d3, d4⟩ := data q hq qg
    have h1 := (V.oth q hq qg).resolve_left d1
    rw [d3, d4] at h1
    have h2 := V.tgt
    have eY : Y = X - 3 / 2 := by rcases h1 with h | h <;> linarith
    rcases V.lead with h | ⟨-, h, -⟩
    · linarith
    · rw [(mu ν G.mem).2] at h; linarith
  -- a pending follower of the other half
  obtain ⟨j, hj, jo⟩ : ∃ j ∈ halfOf (plc r α c s₀) b, tgt r α c t j ≠ plc r α c t j := by
    obtain ⟨i, j, ij, hi, hj, oi, oj⟩ := two
    have h1 : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → i ≠ g → i ∈ halfOf (plc r α c s₀) b := fun i hi oi h => (Z.split hi).resolve_right fun h' => oi (data i h' h).2.1
    by_cases h : i = g
    · exact ⟨j, h1 j hj oj fun h' => ij (h.trans h'.symm), oj⟩
    · exact ⟨i, h1 i hi oi h, oi⟩
  obtain ⟨k, hk, kj⟩ : ∃ k ∈ halfOf (plc r α c s₀) b, k ≠ j := by
    obtain ⟨q, hq, h⟩ := Z.side.ex
    by_cases h' : ν = j
    · exact ⟨q, hq, h' ▸ h⟩
    · exact ⟨ν, G.mem, h'⟩
  have sh : ∀ {k}, k ∈ halfOf (plc r α c s₀) b → k ∈ halfOf (plc r α c t) b := fun h => mem_half.2 ((same_half (Z.team le_rfl Z.late) tm).1 h)
  have lt : (plc r α c t l).2 < X - 3 / 2 := by
    exact (apart _ _ _ _ hl (sh hj) jo (sh hk) kj (mu k hk).2).resolve_right fun h => by linarith
  have eq : (plc r α c t l).2 = X - 5 / 2 := by
    obtain ⟨d, hd, h | h | ⟨-, -, f, hf, hfd, h1, h2, -⟩⟩ := lead_spot tm hp hd hI all hl (home _ _ hl).1
    · by_cases hda : d = a
      · rw [hda, r1] at h; exact h
      · rw [(r0 d hd hda).1] at h; linarith
    · linarith
    · exfalso
      by_cases hda : d = a
      · obtain rfl := la' f (inner_of tm hf) (hfd.trans hda)
        have := h2 fun ho => hno _ (Z.mem hi ho) hc
        rw [gp, g1] at this; linarith
      · have h0 := (r0 d hd hda).2 f hf hfd
        by_cases ho : Own b (plc r α c t f).1
        · linarith [h1 ho]
        · linarith [h2 ho]
  have un : ∀ k ∈ halfOf (plc r α c s₀) b, k ≠ ν → ¬ Sent r α c s₀ t k := fun k hk h hs => by
    obtain ⟨Y, V⟩ := lv k hk hs
    have := V.low h
    rw [(mu ν G.mem).1, (mu ν G.mem).2] at this; linarith
  obtain rfl : j = ν := by_contra fun h => jo (rs j hj (un j hj h))
  rcases S.called Z.symm (fun k hk h => ⟨un k hk h, rs k hk (un k hk h), (mu k hk).2, (mu k hk).1⟩) jo (home _ _ hl).1 with h | h <;> linarith [h.1]

/-- **Case (3) with rank `2`: the start is over in time.** -/
theorem Two.ends (Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T) (S : Two r α c X a t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (St : Stop r α c b b' l l' s₀ s t) (two : TwoPending r α c t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (ra : rk (palette w.1.col) a = 2)
    (some : ∃ g, Inner w.1.n (plc r α c t g).1 ∧ w.1.col g = a) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m} (hd : d ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (hE : r.EpochsBetween (1 + darkEpochs J N) t T) : False := by
  have D := Z.opn.duo
  have F := Z.side'.flow
  have G := Z.side.flow
  have tm := Z.team Z.late le_rfl
  have ap : ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = X - 3 / 2 →
      (plc r α c t p).2 < X - 3 / 2 ∨ X - 3 / 2 + 3 / 4 < (plc r α c t p).2 := fun β p f k hp hf hfo hk hkf h0 =>
    stop_apart (R := X - 3 / 2) Z.opn Z.le St (St.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]) (fun i hi => by
      by_cases h : w.1.col i = a
      · obtain ⟨h1, h2, -⟩ := S.la i hi h; rw [h1]; linarith
      · obtain ⟨h1, h2⟩ := S.mu i hi h; rw [h1, h2]; linarith) hp hf hfo hk hkf h0
  -- each half has one follower of the colour `a`
  obtain ⟨⟨k, hk, kc⟩, k', hk', kc'⟩ : (∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k = a) ∧ ∃ k ∈ halfOf (plc r α c s₀) b', w.1.col k = a := by
    obtain ⟨g, hg, gc⟩ := some
    rcases Z.split hg with h | h
    · exact ⟨⟨g, h, gc⟩, S.both Z.symm ap two home ra hp hd hI h gc⟩
    · exact ⟨S.both Z ap two home ra hp hd hI h gc, ⟨g, h, gc⟩⟩
  obtain ⟨rfl, data⟩ := S.data Z.symm hk kc
  obtain ⟨rfl, data'⟩ := S.data Z hk' kc'
  have pend : ∀ g, Inner w.1.n (plc r α c t g).1 → w.1.col g = a → tgt r α c t g ≠ plc r α c t g := fun g hg gc h => by
    obtain ⟨-, h1, -, h2⟩ := S.la g hg gc
    rw [h] at h2; linarith
  have v := (S.called Z.symm data (pend k (Z.inner hk t) kc) (home _ _ (D.lead t)).1).resolve_right fun h => by linarith [h.2, (S.la k (Z.inner hk t) kc).2.2.2]
  have v' := (S.called Z data' (pend k' (Z.inner hk' t) kc') (home _ _ (D.lead' t)).1).resolve_right fun h => by linarith [h.2, (S.la k' (Z.inner hk' t) kc').2.2.2]
  -- the targets of the leaders
  have dn' : (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
    rcases home_down F Z.late (by rw [(home _ _ (D.lead' t)).1, offs_base D.b0', neg_zero]) (by rw [(home _ _ (D.lead' t)).2, offs_base D.b0', neg_zero]) with h | h
    exacts [h.le, h.1]
  have dn : (tgt r α c t l).2 ≤ (plc r α c t l).2 := by
    rcases home_down G Z.late (by rw [(home _ _ (D.lead t)).1, offs_base Z.symm.opn.duo.b0', neg_zero]) (by rw [(home _ _ (D.lead t)).2, offs_base Z.symm.opn.duo.b0', neg_zero]) with h | h
    exacts [h.le, h.1]
  -- the targets of the followers
  have low : ∀ g, Inner w.1.n (plc r α c t g).1 → w.1.col g = a → X - 4 ≤ (tgt r α c t g).2 ∧ (tgt r α c t g).2 ≤ (plc r α c t g).2 := fun g hg gc => by
    refine ⟨?_, St.loose.sink g hg⟩
    rcases Z.split hg with h | h
    · obtain rfl := (S.data Z.symm h gc).1
      obtain ⟨x, x1, x2, x3, x4⟩ := pending_call D Z.late Z.still hg (pend _ hg gc)
      obtain ⟨Y, -, -, -, oth, -, land, -⟩ := Z.symm.call_cross x1 x2 hk x3
      obtain ⟨q, hq, qk⟩ := Z.side.ex
      obtain ⟨d1, d2, d3, d4⟩ := data q hq qk
      have h1 := oth q hq qk
      rw [unsent D.symm Z.side Z.still (fun v _ _ q hq => Z.inner hq v) hq d1 d2 x1 x2.le, d3, d4] at h1
      rw [x4] at land
      rcases h1 with h | h <;> linarith
    · obtain rfl := (S.data Z h gc).1
      obtain ⟨x, x1, x2, x3, x4⟩ := pending_call D Z.late Z.still hg (pend _ hg gc)
      obtain ⟨Y, -, -, -, oth, -, land, -⟩ := Z.call_cross x1 x2 hk' x3
      obtain ⟨q, hq, qk⟩ := Z.side'.ex
      obtain ⟨d1, d2, d3, d4⟩ := data' q hq qk
      have h1 := oth q hq qk
      rw [unsent D Z.side' Z.still (fun v _ _ q hq => Z.inner hq v) hq d1 d2 x1 x2.le, d3, d4] at h1
      rw [x4] at land
      rcases h1 with h | h <;> linarith
  -- the team
  obtain ⟨q, hq, qk⟩ := Z.side.ex
  have qc : w.1.col q ≠ a := fun h => qk (S.data Z.symm hq h).1
  have am : a ∈ palette w.1.col := kc ▸ mem_palette _ _
  have mem : ∀ d ∈ palette w.1.col, d = w.1.col q ∨ d = a := fun d hd => by
    have h1 : ({w.1.col q, a} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact mem_palette _ _
      · rw [Finset.mem_singleton.1 hd]; exact am
    rw [← Finset.eq_of_subset_of_card_le h1 (by rw [Z.card, Finset.card_pair qc])] at hd
    simpa using hd
  have rq : rk (palette w.1.col) (w.1.col q) = 1 := by
    have h1 := rk_pos (mem_palette w.1.col q)
    have h2 := rk_le (palette w.1.col) (w.1.col q)
    have h3 : rk (palette w.1.col) (w.1.col q) ≠ 2 := fun h => qc (rk_eq_of_mem (mem_palette _ _) am (h.trans ra.symm))
    have := Z.card
    omega
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  have own : ∀ {i j}, Fol e i → (Own (side e j) (plc r α c t i).1 ↔ side e j = side e i) := fun {i j} hi => by rw [at_col hn hc hi]; exact own_side hn ho (side_base ho j) i
  have hb : ∀ j, side e j = b ∨ side e j = b' := fun j => by_contra fun h => by
    obtain ⟨h1, h2⟩ := not_or.1 h
    have s1 := SevenLastHomeWide.bases D.even (side_base ho j) (D.lead t).1 h1
    have s2 := SevenLastHomeWide.bases D.even (side_base ho j) (D.lead' t).1 h2
    exact D.ne (by linarith)
  obtain ⟨C, cm, cla, hon⟩ := cast_ex Z.eight ho tm hc Z.card rq ra mem (fun j hj => hld _ _ ((lead_side hn ho hc).2 ⟨hj, rfl⟩)) (fun j => by
      rcases hb j with h | h
      · have hf := (fol_iff hn hc).2 (Z.inner hk t)
        exact ⟨k, ⟨hf, kc⟩, ((own hf).1 (by rw [h]; exact Z.symm.own hk)).symm⟩
      · have hf := (fol_iff hn hc).2 (Z.inner hk' t)
        exact ⟨k', ⟨hf, kc'⟩, ((own hf).1 (by rw [h]; exact Z.own hk')).symm⟩) fun i j hi hj hic hjc hs => by
    have h1 := (own (j := i) hi).2 rfl
    have h2 := (own (j := i) hj).2 hs
    have hi' := (fol_iff hn hc).1 hi
    have hj' := (fol_iff hn hc).1 hj
    rcases hb i with h | h <;> rw [h] at h1 h2
    · exact (S.data Z.symm (Z.mem hi' h1) hic).1.trans (S.data Z.symm (Z.mem hj' h2) hjc).1.symm
    · exact (S.data Z (Z.mem hi' h1) hic).1.trans (S.data Z (Z.mem hj' h2) hjc).1.symm
  have O : Op C r α c e b b' l l' T := ⟨Z.opn, fun t => hon _ (D.cells t)⟩
  have hx := O.on t
  refine Sag.ends (X := X) (C := C) ⟨fun j hj => ?_, fun g hg => ?_, fun p hp => ?_⟩ O hH hN hJ hE
  · have hi := hx.inner.2 hj.1
    have hjc : w.1.col j ≠ a := by rw [hj.2, cm]; exact qc
    have h1 := (S.mu j hi hjc).2
    refine ⟨h1, ?_⟩
    rcases Z.split hi with h | h
    · rw [(data j h fun h' => hjc (h' ▸ kc)).2.1]; exact h1
    · rw [(data' j h fun h' => hjc (h' ▸ kc')).2.1]; exact h1
  · have hi := hx.inner.2 hg.1
    obtain ⟨-, -, h1, h2⟩ := S.la g hi (hg.2.trans cla)
    obtain ⟨h3, h4⟩ := low g hi (hg.2.trans cla)
    exact ⟨h3, h2, h4, h1⟩
  · obtain ⟨h1, h2⟩ := home _ _ (O.lds t hp)
    have x0 : ox C r α c t p = 0 ∧ oy C r α c t p = 0 := by unfold ox oy; rw [h1, h2]; exact ⟨offs_base (C.bs_ne p), offs_base (C.bs_ne p)⟩
    have h3 : (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ (plc r α c t p).2 < X - 3 / 2 := by
      rcases O.side hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [⟨dn, v.2⟩, ⟨dn', v'.2⟩]
    exact ⟨⟨x0.1.ge, by rw [x0.1, x0.2]; exact min_le_right _ _, h3.1, h3.2.le⟩, h3.2⟩

/-! ## 4. The smaller residual -/

/-- `Few` of a final view of the level `X` gives `Two`, if `a` has rank `2`. -/
theorem two_of_few (card : (palette w.1.col).card = 2) (tm : Team (plc r α c t) w.1.col e) (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) {d : Fin w.1.m}
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p d) X) (am : a ∈ palette w.1.col) (ra : rk (palette w.1.col) a = 2) (h : Few r α c X a t) : Two r α c X a t := by
  have eg : ∀ i, rowOf w.1.col X i = X - below w.1.col i := fun i => by unfold rowOf row below; ring
  refine ⟨fun i hi hc => ?_, fun i hi hc => ?_⟩
  · have b1 : below w.1.col i = 3 / 2 := by
      have h1 := rk_pos (mem_palette w.1.col i)
      have h2 := rk_le (palette w.1.col) (w.1.col i)
      have h3 : rk (palette w.1.col) (w.1.col i) ≠ 2 := fun h => hc (rk_eq_of_mem (mem_palette _ _) am (h.trans ra.symm))
      have h4 : rk (palette w.1.col) (w.1.col i) = 1 := by omega
      unfold below; rw [h4]; norm_num
    have h1 := h.on i hi hc
    unfold gap at h1
    rw [eg, b1] at h1
    exact ⟨b1, by linarith⟩
  · have b1 : below w.1.col i = 5 / 2 := by unfold below; rw [hc, ra]; norm_num
    have h1 := final_near hI hi (ne_of tm hi.foll hp)
    rw [SevenSeenOver.lev_gap] at h1
    have h1 : |(plc r α c t i).2 - rowOf w.1.col X i| ≤ 1 / 4 := h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := (mem_off.1 (h.off i hi hc)).2
    have h5 := sink i hi
    rw [eg, b1] at h2 h3 h4
    refine ⟨b1, by linarith, by linarith, ?_⟩
    rcases lt_abs.1 h4 with h | h <;> linarith

/-- **What is left of `LeadFew`**: the leaders have different colours, or their colour has rank `1` and `Few` holds. -/
def LeadOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  LeadFew r α c b b' l l' t ∧ (w.1.col l = w.1.col l' → rk (palette w.1.col) (w.1.col l) = 1)

/-- **`LeadOne` in two cases**: (1) the leaders have different colours; (3) they have one colour, it has rank `1`, all followers of the other colour are on their rows, and each half has at most two followers of the leaders' colour. -/
theorem LeadOne.cases (h : LeadOne r α c b b' l l' t) :
    ∃ X β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X ∧
      (w.1.col l ≠ w.1.col l' ∨ (w.1.col l = w.1.col l' ∧ rk (palette w.1.col) (w.1.col l) = 1 ∧ Few r α c X (w.1.col l) t)) := by
  obtain ⟨X, β, p, a, h1, h2, h3, h4⟩ := h.1.cases
  exact ⟨X, β, p, a, h1, h2, h3, h4.imp id fun ⟨h5, h6⟩ => ⟨h5, h.2 h5, h6⟩⟩

/-- The epochs that the state of case (3) with rank `2` needs. -/
def twoEpochs (J N : ℕ) : ℕ := 1 + darkEpochs J N

/-- **`LeadFew` with two colours**: the start is over in time, or `LeadOne` holds. -/
theorem over_or_leadOne (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : LeadFew r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (twoEpochs J N) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadOne r α c b b' l l' t := by
  by_cases hno : ∃ u ≤ T, Over r α c u
  · exact .inl hno
  refine .inr ⟨L, fun hc => ?_⟩
  by_contra rank
  have lm := mem_palette w.1.col l
  have ra : rk (palette w.1.col) (w.1.col l) = 2 := by
    have h1 := rk_pos lm
    have h2 := rk_le (palette w.1.col) (w.1.col l)
    omega
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hno ⟨u, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have E₁ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold twoEpochs darkEpochs; omega)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN E₁ st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN E₁ st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  have Z : SevenLastLeadThin.Scene r α c e b b' l l' ν ν' s₀ t T := ⟨O, n8, card, epochs_le hE, st, S₁, S', fun v h1 h2 => (JK v h1 h2).1, S.rest⟩
  obtain ⟨-, X, ⟨β, p, d, hp, hd, hI⟩, -, -, -, -, -, few⟩ := L
  have hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col l := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
  exact (two_of_few card (Z.team st le_rfl) S.loose.sink hp hI lm ra (few hc)).ends Z hH hN hJ S two home hld ra ⟨g, D.inner t hg, hgc⟩ hp hd hI hE

/-- **What is left with two colours**: `SevenLastLeadThin.BareFew` with `LeadOne` in the place of `LeadFew`. -/
def BareOne (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadOne r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareOne` is part of `BareFew`. -/
theorem BareOne.few (h : BareOne r α c b b' l l' s T) : BareFew r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.1, pres⟩⟩]

/-- The epochs of the reductions. -/
def oneEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := fewEpochs n κ d H J N S + twoEpochs J N

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareOne` at the first last step. -/
theorem over_or_bareOne (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (oneEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareOne r α c b b' l l' s T := by
  have left := fun T' => over_or_bareFew (T := T') D n8 hF hH hN hJ card K
  unfold oneEpochs at hE
  generalize fewEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (over_or_leadOne D n8 hF hH hN hJ card S two home L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareOne (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (oneEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareOne r α c b b' l l' 0 T := by
  have left := over_or_bareOne D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize oneEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end run

end SevenLastLeadFew
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
