module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightTwoWear
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightWearers

/-!
# Even teams, eight robots, C1 with three or more colours: the pending targets of `HomeState`, and a run that reaches its second case

Hub task 7909, after 7893 (`SevenLastManyEightTwoWear.lean`, where `HomeState` is defined).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in
the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, item (1) of the task: a floor for the pending targets, with one exception, and a
run which shows that the second case of `HomeState` occurs.  Items (2), what follows `HomeState`, and (3), the colours outside `HomeLed`, stay OPEN; nothing is proved about them.**

`HomeState` is the state at C1 in the class `HomeLed`: eight robots, each half has a follower of the colour of its own leader, all leaders are on their base columns, and `g` is called and reads the colour `a` and the level `X`.  In its first
case `g` reads its own colour, in its second case another one, `3/4` or more off its row.  `κ` is the number of colours.

## Item (1): the heights of the pending targets

**`Floors`**: a pending follower has its target lower than its place, but not lower than `X - κ - 17/12`.  Proved for all pending followers of the half without `g`; for all pending followers in the first case; and in the second case for those
followers `q` of the half of `g` for which some `j ≠ g` is nearer to the base than `q` and than `g`.  There is no exact height: the scheduler may stop every move, and the target seen after a look is where the move ends.

*Proof* (`pending_floor`, for one half in numbers; `ν` is its nearest follower).  A call at the level `Y` has a target not lower than `Y - κ - 1/2`.  If the called one is not `ν`, then `ν` is on its row for `Y` at the call, and it never rises.
If it is `ν`, another follower `f` was called too.  If that was before, `ν` is at most `1/3` over the leader since then (`low_on` of task 7783).  If it was after, `under_call` applies: after a call at `Y` the leader stays under `Y + 1/3`, or all
followers of the half are at most on their rows for one level `X' ≤ Y + 2/3` and the leader stays under `X'`; for a ray under a level over `Y` needs all of them on their rows.  So `ν` is on its row for at most `Y + 2/3`.  In `HomeState` the
nearest follower of the half is within `1/4` of its row for `X`, but for the exception below.  If it is pending, another one of its half is: at most two followers beside `g` rest (`two_rest`).

**The exception** (second case, half of `g`): `g` is the nearest one, or the nearest one is pending.  Then only `half_floor` is left, a floor relative to the height of the nearest follower; for a pending
nearest follower it needs another pending follower in the same half, and without one no floor is proved.

## Item (1): the second case occurs

**`second_reached`**: colours `2 0 1 2 | 2 1 0 2` from the left base to the right one (robots `0` to `7`, leaders `0` and `7`), ranks `3 1 2 3 | 3 2 1 3`; every least move `0 < δ ≤ 1/50`.  From rest, in a frame, the right leader calls `6` and `5`
for rank `3` on its way, which is wrong for both, then `4` for rank `3`, which is right, and goes home.  The left leader does the same with `1`, `2` and `3`.  The scheduler stops `6`, `5` and `1` on their true rows `-3/2`, `-5/2`, `-3/2`, with
the target `-7/2`.  Follower `2` ends its move at `-7/2`, one under its true row, on the row of the colour of the leaders.  Then `2` looks and takes the colour of the leaders for its own: all followers are on their rows for the level `0`, and
`2` gives a last signal to the left leader.  This is the first last step; C1 and `HomeState` hold, with `a` of rank `3` and `g = 2` of rank `2`.

So the simulation of task 7893, which never met the second case, missed it, and the second case cannot be left out.  In this run the rank of `a` is greater than the rank of `g`.  By hand, not in Lean: the other order of the ranks seems
impossible, but the argument needs that the leader of the half of `g` is at the height `X` at `t`, which is not proved for three colours.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.  *Low* is
`hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`.  *Rest* is `st : s₀ ≤ t` and `still` (all robots rest at `s₀`).  *Way* is `JK`
(`Indoors` and `LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *Teams* is `tm₀ : Team` at `s₀` and `tm : Team` at `t`.  *Flow* is `F : Flow`, one half of a run in numbers from `s₀` to `t`.  *Side* is
`S : Side`, one half of the leader `l`.  *Cells* is `hc` (each robot in its cell).  *Small* is `0 < δ ≤ 1/50`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`second_reached`** | Small | PROVED here: one run and one time `t`, with everything said above |
| **`over_or_floors`** | Duo, `n = 8`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : HomeLed`, `huesEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, or `HomeFloorsLeft`; the last two are OPEN |
| **`state_with_floors`** | Open, `n = 8`, Low, `hN`, Rest, Way, `home` (leaders on their base columns at `t`), `call`, `V : Views`, `K : HomeLed`, `N + 3` epochs from `t`, `c1 : C1` | PROVED here: `HomeState` with `Floors` |
| **`HomeState.floors`** | Duo, Teams, `8 ≤ n`, `st`, `sink` (no target over its place at `t`), `S₁`, `S₂` (both halves from `s₀` to `t`, `SevenLastManyStates.Side`), `S : HomeState` | PROVED here: `Floors` |
| `half_floor` | Duo, one half `S` (`SevenLastManyStates.Side`), Teams, `st`, `sink` | PROVED here, one half |
| `two_rest` | Duo, `tm : Team`, `S : HomeState`, three different followers beside `g` that rest (`hi`, `hj`, `hk`), `hs` (every follower is in a half) | PROVED here: impossible |
| `pending_floor` | Flow, `st`, `hq`, `old` (`q` is pending at `t`), `h` (`q ≠ ν`, or another follower is pending) | PROVED here, one half in numbers |
| `under_call` | Flow, `h0`, `hv`, `hy` (at `x` the leader and all followers are at most at `Y`), `x ≤ w ≤ t` | PROVED here, one half in numbers |
| `rise_third` | Flow, `s₀ ≤ x ≤ t` | PROVED here, one half in numbers |
| `late_stateₕ`, `late_C1ₕ`, `late_firstₕ`, `late_offₕ` | the places and targets at `t` are `lateₕ`, `lateₕ'`; `late_firstₕ` also `k = 3 ∨ k = 4`; `late_offₕ` also `j` a follower outside `offRows` | PROVED here, one state |
| `to_lastₕ`, `half_oneₕ`, `half_twoₕ` | Small | PROVED here, a finite run |
| `Comesₕ.zero`, `Comesₕ.move`, `Comesₕ.look` | the state before is reached, the places or the target after the event, and the states are `Nowₕ` | PROVED here, one event |
| `look_lastₕ`, `late_stepₕ` | none; `late_stepₕ` has `hQ` (the view of `2`) | PROVED here, one look |
| `g1` to `g31` | none | PROVED here, one look each |
| `look_callₕ`, `look_rayₕ`, `look_returnₕ`, `look_finalₕ`, `look_breakₕ` | Side, `T : Post` (a service at `X`; `look_breakₕ`: Cells, `near`, and `blind`, no sound view, instead), and the places that are named | PROVED here, one look |
| `dest_turnₕ` | Cells | PROVED here, one look |
| `now_openₕ`, `no_lastₕ` | a run, `h : Nowₕ` at `t`; `no_lastₕ` also `h' : Nowₕ` at `t + 1` and `hr` (a look moves nobody and is made by an idle robot) | PROVED here, one state |
| `blind_farₕ`, `blind_lowₕ`, `ray_pointₕ`, `seen_ofₕ`, `lead_thirdₕ` | Leads, `hV` (the view), the places that are named; `blind_*`, `ray_pointₕ` and `seen_ofₕ` also Side and Cells | PROVED here, one view |
| `now_*`, `not_cleanₕ`, `low_cleanₕ`, `late_*`, `fit_*`, `parkedₕ`, `doneₕ`, `post_mkₕ`, `Servedₕ.lead`, `read_ofₕ`, and the lemmas on colours, rows and numbers | places, colours and numbers for eight robots | PROVED here |
| `Floors`, `HomeFloorsLeft`; `hueₕ`, `hueₐ`, `lateₕ`, `lateₕ'`, `firstₕ`, `Nowₕ`, `Servedₕ`, `Destₕ`, `Comesₕ`, `c₅`, `s₅` | | DEFINED |
| The floor for the exception named above | | OPEN |
| The second case with `a` of lower rank than the colour of `g` | | OPEN |
| From `HomeState` the start is over in time, or `Bunch`, or `Cast` with `Sides` and `Sinks` (item 2) | | OPEN |
| Two or more wearers outside `HomeLed` (item 3) | | OPEN |

Many lemmas of the run are those of `SevenLastManyEightWearers.lean` and `SevenLastManyRoot.lean` for other colours; what does not depend on the colours is used from there.  No simulation was made for this file.

## Not covered here

* **What follows `HomeState`** (item 2), in this run or in any other: neither that the start is over from it in time, nor that it leads to `Bunch`, or to `Cast` with `Sides` and `Sinks`.  The run after `t` is only some fair continuation.
* **Two or more wearers outside `HomeLed`** (item 3): no state with places and targets.
* **The floor in the second case for some followers of the half of `g`**: for all pending ones if `g` is the nearest follower, and for the nearest one if it is pending.  Only the relative floor of `half_floor` is proved, and for a pending nearest
  follower only if another one of its half is pending.
* **The second case with `a` of lower rank than the colour of `g`**: neither excluded nor reached.
* That the floor `X - κ - 17/12` is sharp: in the run the pending targets are at `X - κ - 1/2`.  Exact heights of the targets.
* Whether a follower of the other half lower than its row occurs in `HomeState`.
* The run for other teams: `n ≥ 10`, other colourings or starts, more than three colours, `δ > 1/50`.
* `LeaderLeft`, `FarLeft`; `OldCall`, `OldMove`, `OldLoose` and `PartedLeft` (other tasks); colours that are not `Graded`; starts that are not `RestRooted`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightHomeState

/-! ## 1. One half of a run, in numbers: the nearest follower at a call of a pending one -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (low_on)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {X Y : ℝ}

/-- The target of a leader is at most `1/3` over its place. -/
theorem rise_third (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (h1 : x ≤ t) : v' x ≤ v x + 1 / 3 := by
  rcases F.leg h0 h1 with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · linarith
  obtain ⟨γ, g0, g1, -, e2, -⟩ := way x w2.le le_rfl
  rcases m with ⟨-, h⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [h] at e2 ⊢; linarith
  · obtain ⟨-, d0, d3, -⟩ := F.sg.nums hj
    have h2 : 0 ≤ s' * d j := mul_nonneg a0' d0.le
    have h3 : s * d j ≤ 1 / 3 := by nlinarith
    have h5 : (1 - γ) * (s * d j) ≤ (1 - γ) * (1 / 3) := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : 0 ≤ (1 - γ) * (s' * d j) := mul_nonneg (by linarith) h2
    have e : v x = v' x + (1 - γ) * (s' * d j) - (1 - γ) * (s * d j) := by rw [e2, b2, b4]; ring
    linarith
  · rw [h] at e2 ⊢; linarith
  · nlinarith

/-- **After a call at the level `Y` the leader stays under `Y + 1/3`**, or all followers of the half are as low as their rows for one level `X' ≤ Y + 2/3`, and the leader stays under this level.  A ray under a level over `Y`
needs all followers on their rows. -/
theorem under_call (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (hv : v x ≤ Y) (hy : ∀ q ∈ H, y x q ≤ Y) {w : ℕ} (h : x ≤ w) : w ≤ t →
    (v w ≤ Y + 1 / 3 ∧ v' w ≤ Y + 1 / 3) ∨ ∃ X', X' ≤ Y + 2 / 3 ∧ (∀ q ∈ H, y w q ≤ X' - ρ q) ∧ v w ≤ X' ∧ v' w ≤ X' := by
  induction w, h using Nat.le_induction with
  | base => exact fun h1 => .inl ⟨by linarith, by linarith [rise_third F h0 h1]⟩
  | succ w h ih =>
    intro h1
    have fall : ∀ q ∈ H, y (w + 1) q ≤ y w q := fun q hq => (F.fall w (by omega) h1 q hq).1
    have IH := ih (by omega)
    rcases F.lead w (by omega) h1 with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, ⟨-, e4⟩, mv⟩
    · have mix : ∀ Z, v w ≤ Z → v' w ≤ Z → v (w + 1) ≤ Z := fun Z a1 a2 => by
        rw [e4]; nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1), mul_nonneg b0 (sub_nonneg.2 a2)]
      rcases IH with ⟨a1, a2⟩ | ⟨X', a0, a1, a2, a3⟩
      · exact .inl ⟨mix _ a1 a2, by rw [e2]; exact a2⟩
      · exact .inr ⟨X', a0, fun q hq => (fall q hq).trans (a1 q hq), mix _ a2 a3, by rw [e2]; exact a3⟩
    · -- a new target: only a ray can go up
      have down : v' (w + 1) ≤ v w → (v (w + 1) ≤ Y + 1 / 3 ∧ v' (w + 1) ≤ Y + 1 / 3) ∨ ∃ X', X' ≤ Y + 2 / 3 ∧ (∀ q ∈ H, y (w + 1) q ≤ X' - ρ q) ∧ v (w + 1) ≤ X' ∧ v' (w + 1) ≤ X' := fun hd => by
        rcases IH with ⟨a1, -⟩ | ⟨X', a0, a1, a2, -⟩
        · exact .inl ⟨by rw [e2]; exact a1, hd.trans a1⟩
        · exact .inr ⟨X', a0, fun q hq => (fall q hq).trans (a1 q hq), by rw [e2]; exact a2, hd.trans a2⟩
      rcases mv with ⟨-, h2⟩ | ⟨X₁, g, hg, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨h2, -⟩ | ⟨-, h2, -⟩
      · exact down h2.le
      · obtain ⟨-, d0, d3, -⟩ := F.sg.nums hg
        have h3 : v' (w + 1) ≤ X₁ := by rw [b4]; linarith [mul_nonneg a0' d0.le]
        have h4 : v w ≤ X₁ := by rw [b2]; linarith [mul_nonneg a0 d0.le]
        have h5 : X₁ ≤ v w + 1 / 3 := by
          have : s * d g ≤ 1 / 3 := by nlinarith
          rw [b2]; linarith
        rcases IH with ⟨a1, -⟩ | ⟨X', a0, a1, a2, -⟩
        · by_cases hX : X₁ ≤ Y + 1 / 3
          · exact .inl ⟨by rw [e2]; exact a1, h3.trans hX⟩
          · have hX := not_le.1 hX
            refine .inr ⟨X₁, by linarith, fun q hq => (fall q hq).trans ?_, by rw [e2]; exact h4, h3⟩
            rcases all q hq with h6 | h6
            · have := (F.anti hq h0 h (by omega)).trans (hy q hq)
              linarith
            · exact h6.le
        · have hX : X₁ ≤ X' := by
            have h7 := a1 ν F.mem
            have rν := (F.sg.nums F.mem).2.2.2
            rcases all ν F.mem with h6 | h6 <;> rw [h6] at h7 <;> linarith
          exact .inr ⟨X', a0, fun q hq => (fall q hq).trans (a1 q hq), by rw [e2]; exact a2, h3.trans hX⟩
      · exact down h2.le
      · exact down h2

/-- **A floor for the target of a pending follower `q`**: at most `M + 1/2 + 2/3` under the level for which the nearest follower `ν` is on its row at `t`.  If `q` is `ν` itself, another follower was called. -/
theorem pending_floor (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hq : q ∈ H) (old : z t q < y t q) (h : q ≠ ν ∨ ∃ f ∈ H, f ≠ ν ∧ z t f < y t f) :
    y t ν + ρ ν ≤ z t q + (M + 1 / 2) + 2 / 3 := by
  obtain ⟨x, h0, h1, hc, h4⟩ := F.last hq st le_rfl old
  have e := h4 (x + 1) (by omega) (by omega)
  obtain ⟨Y, k, k1, k2, e1, e2, oth, near, yq, zq⟩ := id hc
  rw [← e] at zq
  have kM : (k : ℝ) ≤ M := by exact_mod_cast k2
  have fν := F.anti F.mem h0 h1.le le_rfl
  by_cases qν : q = ν
  swap
  · have := near ν F.mem (F.min q hq qν)
    linarith
  obtain ⟨f, hf, fν', oldf⟩ := h.resolve_left fun h => h qν
  subst qν
  suffices y t q + ρ q ≤ Y + 2 / 3 by linarith
  have S0 := (F.sg.pos q hq k k1 k2).2.1
  obtain ⟨x₁, i0, i1, hc₁, -⟩ := F.last hf st le_rfl oldf
  rcases Nat.lt_or_ge x x₁ with hx | hx
  · obtain ⟨Y₁, k', k1', k2', -, e2', -, near', -⟩ := id hc₁
    have h3 := near' q F.mem (F.min f hf fν')
    have h5 := F.anti F.mem i0 i1.le le_rfl
    have h6 := F.sg.third hf k1' k2'
    have ys : ∀ j ∈ H, y x j ≤ Y := fun j hj => by
      by_cases hjq : j = q
      · rw [hjq]; exact yq
      · have := (F.sg.nums hj).2.2.2
        rcases oth j hj hjq with h | h <;> linarith
    rcases under_call F h0 (by linarith) ys hx.le i1.le with ⟨h7, -⟩ | ⟨X', h7, h8, -⟩
    · linarith
    · linarith [h8 q F.mem]
  · have := (low_on F hf fν' i0 hc₁ hx h1.le).1
    linarith

end numbers

/-! ## 2. The heights of the targets in `HomeState` -/

section heights

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views)
open SevenRowGroups (ne_zero offs_base)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLastManyEightTwoWear (HomeLed HomeState same three_in apart in_half state_of_home)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β β' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g p p' : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ} {H X : ℝ}

/-- **One half at `t`, any level `X`**: `ν` is its nearest follower, and the target of a pending follower `q` is at most `κ + 1/2 + 2/3` under the level for which `ν` is on its row, if `q ≠ ν` or another follower is pending. -/
theorem half_floor (D : Duo r α c e b b' l l') (S : Side r α c β p g s₀ t) (tm₀ : Team (plc r α c s₀) w.1.col e) (tm : Team (plc r α c t) w.1.col e) (st : s₀ ≤ t)
    (sink : SevenLoosePending.AllSink r α c t) (X : ℝ) : g ∈ halfOf (plc r α c t) β ∧ (∀ k ∈ halfOf (plc r α c t) β, k ≠ g → far (plc r α c t) β g < far (plc r α c t) β k) ∧
      ∀ q ∈ halfOf (plc r α c t) β, tgt r α c t q ≠ plc r α c t q → (q ≠ g ∨ ∃ f ∈ halfOf (plc r α c t) β, f ≠ g ∧ tgt r α c t f ≠ plc r α c t f) →
        X + gap w.1.col (plc r α c t) X g ≤ (tgt r α c t q).2 + ((palette w.1.col).card + 1 / 2) + 2 / 3 := by
  have F := S.flow
  have hh : ∀ {q}, q ∈ halfOf (plc r α c t) β ↔ q ∈ halfOf (plc r α c s₀) β := fun {q} => by rw [same_half tm₀ tm, mem_half]
  have fr : ∀ {q}, q ∈ halfOf (plc r α c t) β → far (plc r α c t) β q = far (plc r α c s₀) β q := fun {q} hq => by
    unfold far
    rw [D.column t fun γ hγ hw => tm₀.not_foll ⟨hγ, hw⟩ (mem_half.1 (hh.1 hq)).1]
  have lo : ∀ {q}, q ∈ halfOf (plc r α c t) β → tgt r α c t q ≠ plc r α c t q → (tgt r α c t q).2 < (plc r α c t q).2 := fun {q} hq old => by
    have hi := SevenLooseHalt.inner_of tm (mem_half.1 hq).1
    exact lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi old)
  have hg := hh.2 F.mem
  refine ⟨hg, fun k hk kg => ?_, fun q hq old h => ?_⟩
  · rw [fr hg, fr hk]; exact F.min k (hh.1 hk) kg
  · have h1 : (plc r α c t g).2 + below w.1.col g ≤ (tgt r α c t q).2 + ((palette w.1.col).card + 1 / 2) + 2 / 3 :=
      pending_floor F st (hh.1 hq) (lo hq old) (h.imp_right fun ⟨f, hf, h2, h3⟩ => ⟨f, hh.1 hf, h2, lo hf h3⟩)
    have h2 : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - below w.1.col g) := rfl
    rw [h2]; linarith

/-- **In `HomeState` at most two followers beside `g` rest**: each of them is the closest one of its colour, outside `offRows`, to a leader of this colour. -/
theorem two_rest (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : HomeState r α c β β' p p' g a X t) {i j k : Fin w.1.n}
    (hi : Foll w.1.n (plc r α c t i).1 ∧ i ≠ g ∧ tgt r α c t i = plc r α c t i) (hj : Foll w.1.n (plc r α c t j).1 ∧ j ≠ g ∧ tgt r α c t j = plc r α c t j)
    (hk : Foll w.1.n (plc r α c t k).1 ∧ k ≠ g ∧ tgt r α c t k = plc r α c t k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hs : ∀ q, Foll w.1.n (plc r α c t q).1 → q ∈ halfOf (plc r α c t) β ∨ q ∈ halfOf (plc r α c t) β') : False := by
  have on : ∀ {q}, Foll w.1.n (plc r α c t q).1 ∧ q ≠ g ∧ tgt r α c t q = plc r α c t q → q ∉ offRows r α c X t := fun {q} ⟨h1, h2, h3⟩ h => by
    have h4 := (mem_off.1 h).2
    rw [h3] at h4
    have h5 : |(plc r α c t q).2 - rowOf w.1.col X q| ≤ 1 / 4 := by
      rw [abs_le]
      rcases hs q h1 with h | h
      · rw [S.rows q h h2, sub_self]; norm_num
      · rcases S.rows' q h with h | ⟨⟨h, h'⟩, -⟩
        · rw [h, sub_self]; norm_num
        · constructor <;> linarith
    linarith
  have key : ∀ {q q'}, Foll w.1.n (plc r α c t q).1 ∧ q ≠ g ∧ tgt r α c t q = plc r α c t q → Foll w.1.n (plc r α c t q').1 ∧ q' ≠ g ∧ tgt r α c t q' = plc r α c t q' → q ≠ q' →
      ∀ {γ o o'}, Leads (plc r α c t) γ o → Leads (plc r α c t) γ o' → w.1.col o = w.1.col q → w.1.col o' = w.1.col q' →
      (∀ n, n ∉ offRows r α c X t → Foll w.1.n (plc r α c t n).1 → w.1.col n = w.1.col q → |(plc r α c t q).1 - γ| ≤ |(plc r α c t n).1 - γ|) →
      (∀ n, n ∉ offRows r α c X t → Foll w.1.n (plc r α c t n).1 → w.1.col n = w.1.col q' → |(plc r α c t q').1 - γ| ≤ |(plc r α c t n).1 - γ|) → False := by
    intro q q' h h' ne γ o o' ho ho' e1 e2 m m'
    have eo : o = o' := by
      rcases D.third ho with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> rcases D.third ho' with ⟨e5, e6⟩ | ⟨e5, e6⟩ <;>
        first
          | exact e4.trans e6.symm
          | exact absurd (e3.symm.trans e5) D.ne
          | exact absurd (e5.symm.trans e3) D.ne
    subst eo
    have ec := e1.symm.trans e2
    exact ne (same D tm ho.1 h.1 h'.1 (m q' (on h') h'.1 ec.symm) (m' q (on h) h.1 ec))
  obtain ⟨γ₁, o₁, a1, a2, a3⟩ := S.rest i hi.2.1 hi.1 hi.2.2
  obtain ⟨γ₂, o₂, b1, b2, b3⟩ := S.rest j hj.2.1 hj.1 hj.2.2
  obtain ⟨γ₃, o₃, c1, c2, c3⟩ := S.rest k hk.2.1 hk.1 hk.2.2
  have pick : γ₁ = γ₂ ∨ γ₁ = γ₃ ∨ γ₂ = γ₃ := by
    rcases D.third a1 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rcases D.third b1 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rcases D.third c1 with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
      first
        | exact .inl (h1.trans h2.symm)
        | exact .inr (.inl (h1.trans h3.symm))
        | exact .inr (.inr (h2.trans h3.symm))
  rcases pick with rfl | rfl | rfl
  · exact key hi hj ij a1 b1 a2 b2 a3 b3
  · exact key hi hk ik a1 c1 a2 c2 a3 c3
  · exact key hj hk jk b1 c1 b2 c2 b3 c3

/-- **The heights of the pending targets**, `κ` the number of colours: lower than the place, and at most `κ + 17/12` under `X`.  This is said of all pending followers of the other half; of all pending followers if `g` reads its own
colour; and else of those pending ones `q` of the half of `g` for which some `j ≠ g` is nearer than `q` and than `g`. -/
def Floors (r : SepERun (axesAt δ) program w.1 w.junk) (α c β β' : ℝ) (g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  ∀ q, q ≠ g → Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q →
    (q ∈ halfOf (plc r α c t) β' ∨ a = w.1.col g ∨ ∃ j ∈ halfOf (plc r α c t) β, j ≠ g ∧ far (plc r α c t) β j < far (plc r α c t) β q ∧ far (plc r α c t) β j < far (plc r α c t) β g) →
    X - ((palette w.1.col).card + 17 / 12) ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 < (plc r α c t q).2

/-- **The heights of the pending targets in `HomeState`**, from the two halves of the run. -/
theorem HomeState.floors (D : Duo r α c e b b' l l') (tm₀ : Team (plc r α c s₀) w.1.col e) (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (st : s₀ ≤ t) (sink : SevenLoosePending.AllSink r α c t)
    {ν ν' : Fin w.1.n} (S₁ : Side r α c b l ν s₀ t) (S₂ : Side r α c b' l' ν' s₀ t) (S : HomeState r α c b b' p p' g a X t) : Floors r α c b b' g a X t := by
  obtain ⟨n1, m1, f1⟩ := half_floor D S₁ tm₀ tm st sink X
  obtain ⟨n2, m2, f2⟩ := half_floor D S₂ tm₀ tm st sink X
  have fo : ∀ {γ q}, q ∈ halfOf (plc r α c t) γ → Foll w.1.n (plc r α c t q).1 := fun h => (mem_half.1 h).1
  have ng' : ∀ {q}, q ∈ halfOf (plc r α c t) b' → q ≠ g := fun h h' => apart D tm S.half h h'.symm
  have gap0 : ∀ k ∈ halfOf (plc r α c t) b, k ≠ g → gap w.1.col (plc r α c t) X k = 0 := fun k hk h => by unfold gap; rw [S.rows k hk h, sub_self]
  have gap1 : ∀ k ∈ halfOf (plc r α c t) b', -(1 / 4) ≤ gap w.1.col (plc r α c t) X k := fun k hk => by
    unfold gap
    rcases S.rows' k hk with h | ⟨⟨h, -⟩, -⟩
    · rw [h, sub_self]; norm_num
    · linarith
  -- two others of a half beside a follower `q`
  have others : ∀ {γ}, Base w.1.n γ → ∀ q, ∃ i j, (i ∈ halfOf (plc r α c t) γ ∧ j ∈ halfOf (plc r α c t) γ) ∧ i ≠ j ∧ i ≠ q ∧ j ≠ q := fun {γ} hγ q => by
    obtain ⟨f₁, f₂, f₃, ⟨h1, h2, h3⟩, d1, d2⟩ := three_in D tm n8 hγ
    have e12 : f₁ ≠ f₂ := fun h => by rw [h] at d1; exact lt_irrefl _ d1
    have e23 : f₂ ≠ f₃ := fun h => by rw [h] at d2; exact lt_irrefl _ d2
    have e13 : f₁ ≠ f₃ := fun h => by rw [h] at d1; exact lt_asymm d1 d2
    by_cases a1 : f₁ = q
    · exact ⟨f₂, f₃, ⟨h2, h3⟩, e23, fun h => e12 (a1.trans h.symm), fun h => e13 (a1.trans h.symm)⟩
    by_cases a2 : f₂ = q
    · exact ⟨f₁, f₃, ⟨h1, h3⟩, e13, a1, fun h => e23 (a2.trans h.symm)⟩
    · exact ⟨f₁, f₂, ⟨h1, h2⟩, e12, a1, a2⟩
  intro q qg hq old h
  refine ⟨?_, S.olds q qg hq old⟩
  rcases in_half D hq with hq1 | hq2
  · by_cases qν : q = ν
    · -- the nearest one is pending
      subst qν
      have ha : a = w.1.col g := by
        rcases h with h | h | ⟨j, hj, -, h2, -⟩
        · exact absurd rfl (apart D tm hq1 h)
        · exact h
        · by_cases h3 : j = q
          · rw [h3] at h2; exact absurd h2 (lt_irrefl _)
          · exact absurd h2 (lt_asymm (m1 j hj h3))
      obtain ⟨-, -, -, f, hf, -, -, all⟩ := S.cases.resolve_right fun h => h.1 ha
      obtain ⟨i, j, ⟨hi, hj⟩, ij, iq, jq⟩ := others (D.lead t).1 q
      have : ∃ m ∈ halfOf (plc r α c t) b, m ≠ q ∧ m ≠ g := by
        by_cases h : i = g
        · exact ⟨j, hj, jq, fun h' => ij (h.trans h'.symm)⟩
        · exact ⟨i, hi, iq, h⟩
      obtain ⟨m, hm, mq, mg⟩ := this
      have := f1 q hq1 old (.inr ⟨m, hm, mq, all m mg (apart D tm hm hf) (fo hm)⟩)
      rw [gap0 q hq1 qg] at this
      linarith
    · have h3 := f1 q hq1 old (.inl qν)
      have h4 : gap w.1.col (plc r α c t) X ν = 0 := by
        by_cases νg : ν = g
        · rcases h with h | h | ⟨j, hj, jg, -, h2⟩
          · exact absurd rfl (apart D tm hq1 h)
          · obtain ⟨-, h5, -⟩ := S.cases.resolve_right fun h' => h'.1 h
            unfold gap; rw [νg, h5, sub_self]
          · subst νg
            exact absurd h2 (lt_asymm (m1 j hj jg))
        · exact gap0 ν n1 νg
      rw [h4] at h3; linarith
  · have h3 := f2 q hq2 old (by
      by_cases qν : q = ν'
      swap
      · exact .inl qν
      right
      obtain ⟨i, j, ⟨hi, hj⟩, ij, iq, jq⟩ := others (D.lead' t).1 q
      by_contra no
      push Not at no
      have ri := no i hi (fun h => iq (h.trans qν.symm))
      have rj := no j hj (fun h => jq (h.trans qν.symm))
      rcases S.cases with ⟨-, -, -, f, hf, -, -, all⟩ | ⟨-, -, k, hk, kg, rk⟩
      · by_cases h : i = f
        · exact all j (ng' hj) (fun h' => ij (h.trans h'.symm)) (fo hj) rj
        · exact all i (ng' hi) h (fo hi) ri
      · exact two_rest D tm S ⟨fo hi, ng' hi, ri⟩ ⟨fo hj, ng' hj, rj⟩ ⟨fo hk, kg, rk⟩ ij (fun h => apart D tm hk hi h.symm) (fun h => apart D tm hk hj h.symm) fun q h => in_half D h)
    linarith [gap1 ν' n2]

/-- **C1 at the first last step `t` after a rest, in the class `HomeLed`, eight robots**: `HomeState`, with the heights of the pending targets. -/
theorem state_with_floors (O : Opn r α c e b b' l l' T) (n8 : w.1.n = 8) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X)
    (K : HomeLed r α c b b' l l') (hE : r.EpochsBetween (N + 2 + 1) t T) (c1 : C1 r α c X t) :
    (HomeState r α c b b' l l' g a X t ∧ Floors r α c b b' g a X t) ∨ (HomeState r α c b' b l' l g a X t ∧ Floors r α c b' b g a X t) := by
  have D := O.duo
  obtain ⟨ν', S'⟩ := side_of O n8.ge hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8.ge hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  rcases state_of_home O n8 hH hN st still JK first home call V K hE c1 with h | h
  · exact .inl ⟨h, HomeState.floors D tm₀ tm n8.ge st sink S S' h⟩
  · exact .inr ⟨h, HomeState.floors D.symm tm₀ tm n8.ge st sink S' S h⟩

/-- **What is left of `EightLeft` in the class `HomeLed`**, with the heights of the pending targets.  This is `HomeLedLeft` with `Floors`. -/
def HomeFloorsLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
    ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ C1 r α c X t ∧
      ((HomeState r α c b b' l l' g a X t ∧ Floors r α c b b' g a X t) ∨ (HomeState r α c b' b l' l g a X t ∧ Floors r α c b' b g a X t))

/-- **From a rest, eight robots, the class `HomeLed`: the start is over in time, or `LeaderLeft`, or C1 in the state `HomeState` with the heights of the pending targets.** -/
theorem over_or_floors (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ HomeFloorsLeft r α c b b' l l' s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8.ge hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  unfold huesEpochs at hE
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  have first' : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, Q, -, -, ⟨c1, three, -⟩ | ⟨rfl, c2⟩⟩
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inl h⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inl h)⟩)
  · exact .inr (.inr ⟨t, st, tT.trans T1, hL, first', home, g, a, X, call, V, c1, state_with_floors O n8 hH hN t0 still (fun v h5 h6 => JK v (s1.trans h5) h6) (fun v h5 h6 => first v (s1.trans h5) h6)
      (fun β p hp => (home β p hp).1) call V W (epochs_earlier tT hE₂) c1⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩)

end heights

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenMixed (Turn Duo)
open SevenRowGroups (ne_zero offs_base Fol colOf Shows fol_iff at_col shows_lead sig_point)
open SevenRowsNear (foll_of shown)
open SevenPoor (In view_half desc_sig called_step)
open SevenNotRich (points framed_points)
open SevenLooseInner (LastStep)
open SevenLooseRun (Run Norm vis init look_ext move_ext fair_run even_run part_one)
open SevenSeenInside (seenBy)
open SevenLastHomeOld (five8 odd8 base8 baseL s₁ c₁ nums cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half far)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyEightTwoWear (HomeLed HomeState HomeLedLeft)
open SevenLastManyRoot (Post serve_go Side sideR sideL offs_pt cols q₀ in_of near_pt st upd st_ends st_foll cells_st lead_or InL InR ends_of pt_R pt_L inL_pt inR_pt part_zero dists no_fol0 at_f
  way_f endL endR cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 near_st o₁ stops wv wh wv' wh' full full' near_L near_R near_BR in_c more BL BR inR_BR ends_B ends_BR no_ray)
open SevenLastManyEightWearers (c₂ s₂ more₃ sig_at₃ sg₁₃ sg₂₃ sg₃₃ pt_inj row_3 way_at way_down dep₂ dep₂_lt P₂ from0 low0 near_c)

export SevenLastManyRoot (pt)

/-! ## 3. The colours and the signal points -/

/-- The colours, from the left base to the right one: the leaders and the followers farthest from them have colour `2`, the nearest followers colour `0`, the middle ones colour `1`. -/
def hueₕ : Fin 8 → Fin 3 := ![2, 0, 1, 2, 2, 1, 0, 2]

theorem hues_threeₕ : ∃ i j : Fin 8, hueₕ i ≠ hueₕ j := by decide
theorem each_twiceₕ : ∀ i : Fin 8, ∃ j, j ≠ i ∧ hueₕ j = hueₕ i := by decide
theorem palₕ : palette hueₕ = Finset.univ := by unfold palette; decide
theorem cardₕ : (palette hueₕ).card = 3 := by rw [palₕ]; rfl
theorem rank0ₕ : rk (palette hueₕ) 0 = 1 := by rw [palₕ]; unfold rk; decide
theorem rank1ₕ : rk (palette hueₕ) 1 = 2 := by rw [palₕ]; unfold rk; decide
theorem rank2ₕ : rk (palette hueₕ) 2 = 3 := by rw [palₕ]; unfold rk; decide
theorem memₕ (a : Fin 3) : a ∈ palette hueₕ := by rw [palₕ]; exact Finset.mem_univ a

variable {b X Y u v y : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ}

theorem side_huesₕ (S : Side b l f₁ f₂ f₃) : hueₕ l = 2 ∧ hueₕ f₁ = 0 ∧ hueₕ f₂ = 1 ∧ hueₕ f₃ = 2 := by
  rcases S with ⟨-, rfl, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl, rfl⟩ <;> decide

/-- `cos (5π/24) / 3` and `sin (5π/24) / 3`. -/
def c₅ : ℝ := Real.cos (5 * (Real.pi / 24)) / 3
@[inherit_doc c₅] def s₅ : ℝ := Real.sin (5 * (Real.pi / 24)) / 3

theorem moreₕ : (0 < c₅ ∧ c₅ < c₁) ∧ 0 < s₅ ∧ c₅ ^ 2 + s₅ ^ 2 = 1 / 9 := by
  have p := Real.pi_pos
  have a1 : Real.cos (5 * (Real.pi / 24)) < Real.cos (Real.pi / 8) := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have a2 : 0 < Real.cos (5 * (Real.pi / 24)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a3 : 0 < Real.sin (5 * (Real.pi / 24)) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have e0 := Real.sin_sq_add_cos_sq (5 * (Real.pi / 24))
  unfold c₅ s₅ c₁
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linear_combination e0 / 9⟩

/-- The true signal point of the second follower. -/
theorem sg₂ₕ (S : Side b l f₁ f₂ f₃) : sig 8 3 b X (colOf (Equiv.refl _) f₂) 2 = pt b c₅ (X - s₅) := by
  have h1 := sig_at₃ (X := X) S 1 2
  rw [show ((1 : ℕ) : ℝ) + 1 = 2 by push_cast; ring] at h1
  rw [show (3 * ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ)) * (Real.pi / 24) = 5 * (Real.pi / 24) by push_cast; ring] at h1
  rw [(cols S).2.1]
  exact h1

/-! ## 4. The places that are not sound -/

/-- In a service the leader is at most `1/3` from the height. -/
theorem lead_thirdₕ {Y : ℝ} {j : Fin 8} {S : GridView 3} (hl : Leads x b l) (hV : Shows hueₕ x j v S) (hX : InService 8 (palette hueₕ) S Y) : |(x l).2 - v - Y| ≤ 1 / 3 := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ hcS hl.2 with h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩
  · have h : (x l).2 - v = Y := congrArg Prod.snd h
    rw [h, sub_self, abs_zero]; norm_num
  · have e2 : (x l).2 - v - Y = s * ((sigOf 8 (palette hueₕ) b Y q).2 - Y) := e2
    have e3 : (sigOf 8 (palette hueₕ) b Y q).2 - Y = -(Real.sin (ang 8 (palette hueₕ).card b q.1.1 (rk (palette hueₕ) q.2)) / 3) := by unfold sigOf sig; ring
    rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := Real.abs_sin_le_one (ang 8 (palette hueₕ).card b q.1.1 (rk (palette hueₕ) q.2))
    have h2 := abs_nonneg (Real.sin (ang 8 (palette hueₕ).card b q.1.1 (rk (palette hueₕ) q.2)))
    nlinarith

/-- **On a ray, not at the base**: in a service a leader strictly inside at `(u, y)` is a point of the segment to the signal point of a follower of its half. -/
theorem ray_pointₕ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u y) (u0 : 0 < u) (u1 : u < 1 / 3)
    {j : Fin 8} (nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j) {W : GridView 3} (hV : Shows hueₕ x j v W) (hR : Reach 8 (palette hueₕ) W b Y ((x l).1, (x l).2 - v)) :
    ∃ C D t : ℝ, ((C = c₂ ∧ D = s₂) ∨ (C = c₅ ∧ D = s₅) ∨ (C = s₁ ∧ D = c₁)) ∧ 0 ≤ t ∧ t ≤ 1 ∧ u = t * C ∧ Y + v - y = t * D := by
  obtain ⟨-, u2, u3, u4⟩ := side_huesₕ S
  have ab : (x l).1 = b - Real.sign b * u := by rw [h]; rfl
  have yy : (x l).2 = y := by rw [h]; rfl
  rcases hR with h4 | ⟨p, hp, hf, ho, ⟨t, t0, t1, h4, h5⟩, -⟩
  · have h4 : (x l).1 = b := congrArg Prod.fst h4
    rw [ab] at h4
    have : Real.sign b * u = 0 := by linarith
    have : u = 0 := by linear_combination Real.sign b * this - u * S.sign.2
    linarith
  obtain ⟨k, hk, hkc⟩ := hV.back p hp
  have hpi : p.1.1 = (x k).1 := by rw [hk]
  rw [hpi] at hf ho
  have hkf := in_of S hc hl (by rw [h]; exact near_pt S u0.le u1) hf ho
  have hp2 : p.2 = hueₕ k := hkc ((fol_iff five8 hc).1 hkf.1) (nj k hkf)
  have h4 : (x l).1 - b = t * ((sigOf 8 (palette hueₕ) b Y p).1 - b) := h4
  have h5 : (x l).2 - v - Y = t * ((sigOf 8 (palette hueₕ) b Y p).2 - Y) := h5
  have so : sigOf 8 (palette hueₕ) b Y p = sig 8 3 b Y (colOf (Equiv.refl _) k) (rk (palette hueₕ) (hueₕ k)) := by
    unfold sigOf; rw [hpi, hp2, at_col five8 hc hkf.1, cardₕ]
  have key : ∀ C D : ℝ, sigOf 8 (palette hueₕ) b Y p = pt b C (Y - D) → u = t * C ∧ Y + v - y = t * D := fun C D e => by
    rw [e] at h4 h5
    have h4 : (x l).1 - b = t * (b - Real.sign b * C - b) := h4
    have h5 : (x l).2 - v - Y = t * (Y - D - Y) := h5
    rw [ab] at h4; rw [yy] at h5
    exact ⟨by linear_combination (-Real.sign b) * h4 - (u - t * C) * S.sign.2, by linear_combination -h5⟩
  rcases S.mem.1 hkf with rfl | rfl | rfl
  · rw [u2, rank0ₕ, (sg₁₃ S).1] at so; exact ⟨_, _, t, .inl ⟨rfl, rfl⟩, t0, t1, key _ _ so⟩
  · rw [u3, rank1ₕ, sg₂ₕ S] at so; exact ⟨_, _, t, .inr (.inl ⟨rfl, rfl⟩), t0, t1, key _ _ so⟩
  · rw [u4, rank2ₕ, sg₃₃ S] at so; exact ⟨_, _, t, .inr (.inr ⟨rfl, rfl⟩), t0, t1, key _ _ so⟩

/-- What a sound view says of a follower `f` of the half of a leader strictly inside: it is at the level, or on its row, or the leader is at its signal point; or, in the final phase, it is on its row. -/
theorem seen_ofₕ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b u y) (u0 : 0 < u) {j : Fin 8} (hj : j = 0 ∨ j = 7)
    {W : GridView 3} (hV : Shows hueₕ x j v W) (hX : InService 8 (palette hueₕ) W Y ∨ InFinal 8 (palette hueₕ) W Y) :
    |y - v - Y| ≤ 1 / 3 ∧ ∀ f, In (Equiv.refl (Fin 8)) b f → ((x f).2 - v = Y ∨ (x f).2 - v = row Y (rk (palette hueₕ) (hueₕ f)) ∨
      pt b u (y - v) = sig 8 3 b Y (colOf (Equiv.refl _) f) (rk (palette hueₕ) (hueₕ f))) ∧
      (InFinal 8 (palette hueₕ) W Y → (x f).2 - v = row Y (rk (palette hueₕ) (hueₕ f))) := by
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  obtain ⟨h1, h2⟩ := view_half S.sign.1 hl neg hV hX
  have yy : (x l).2 = y := by rw [h]; rfl
  rw [yy] at h1
  refine ⟨h1, fun f hf => ⟨?_, fun hF => ?_⟩⟩
  · have mm := shown five8 hc hV hf.1 (nj _ hf)
    rcases h2 _ mm (foll_of five8 hc hf.1) with (h4 | h4) | h4
    · exact .inl h4
    · exact .inr (.inl h4)
    · have h5 := desc_sig five8 hc hl hf hV rfl h4
      rw [cardₕ, h] at h5
      exact .inr (.inr h5)
  · exact SevenRowsNear.sig_right S.sign.1 hV hF hl neg _ (shown five8 hc hV hf.1 (nj _ hf)) (foll_of five8 hc hf.1)

/-- **A leader inside at the distance `c₁`**, not on the ray of its nearest follower, while the third follower of its half is at height `0`: not sound for the true colours. -/
theorem blind_farₕ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h : x l = pt b c₁ y) (hy : y = 1 / 2 ∨ y = -s₁ ∨ y = -q₀) (h3 : (x f₃).2 = 0)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows hueₕ x j v W) : ¬ Sound 8 (palette hueₕ) W := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -, n1, -⟩ := more
  obtain ⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6⟩, p7, n2, n6⟩ := more₃
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := moreₕ
  obtain ⟨-, -, -, u4⟩ := side_huesₕ S
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have by1 : -(1 / 3) < y ∧ y ≤ 1 / 2 := by rcases hy with rfl | rfl | rfl <;> constructor <;> linarith
  rintro ⟨-, Y, hX⟩
  obtain ⟨h1, h2⟩ := seen_ofₕ S hc hl h (by linarith) hj hV hX
  obtain ⟨h2, h2'⟩ := h2 f₃ (S.mem.2 (.inr (.inr rfl)))
  rw [abs_le] at h1
  rw [u4, rank2ₕ, row_3, h3] at h2 h2'
  have eY : 0 - v = Y := by
    rcases h2 with h4 | h4 | h4
    · exact h4
    · linarith [h1.1, h1.2]
    · rw [sg₃₃ S] at h4
      linarith [(pt_inj S h4).1]
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all l
    obtain ⟨C, D, t, hCD, t0, t1, e1, e2⟩ := ray_pointₕ S hc hl h (by linarith) c1 nj hV (hX.2.2 b hl.1 _ hcS hl.2)
    have hD : 0 < D ∧ C ^ 2 + D ^ 2 = 1 / 9 ∧ C ≠ c₁ := by
      rcases hCD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p3, n2, p1.ne'⟩
      · exact ⟨q3, q4, q2.ne⟩
      · exact ⟨by linarith, by linarith, by linarith⟩
    exact SevenLastManyRoot.no_ray t0 t1 hD.1 hD.2.1 hD.2.2 e1 (by linear_combination e2 + eY) hy
  · linarith [h2' hX]

/-- **A nearest follower at `-3`**, with the next one at `-3` or higher and their leader at `-2/3` or higher: not sound. -/
theorem blind_lowₕ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (hl : Leads x b l) (h1 : (x f₁).2 = -3) (h2 : -3 ≤ (x f₂).2) (h : -(2 / 3) ≤ (x l).2)
    {j : Fin 8} (hj : j = 0 ∨ j = 7) {W : GridView 3} (hV : Shows hueₕ x j v W) : ¬ Sound 8 (palette hueₕ) W := by
  obtain ⟨u1, u2, u3, u4⟩ := side_huesₕ S
  have i1 : In (Equiv.refl (Fin 8)) b f₁ := S.mem.2 (.inl rfl)
  have i2 : In (Equiv.refl (Fin 8)) b f₂ := S.mem.2 (.inr (.inl rfl))
  have nj : ∀ f, In (Equiv.refl (Fin 8)) b f → f ≠ j := fun f hf e => by
    have := fol8.1 hf.1; rcases hj with rfl | rfl; exacts [this.1 e, this.2 e]
  have m1 := shown five8 hc hV i1.1 (nj _ i1)
  have m2 := shown five8 hc hV i2.1 (nj _ i2)
  rintro ⟨-, Y, hX | hX⟩
  · have h3 := abs_le.1 (lead_thirdₕ hl hV hX)
    rcases hX.2.1 _ m1 (foll_of five8 hc i1.1) with (h4 | h4) | ⟨-, -, -, ⟨h4, -⟩, -⟩
    · have h4 : (x f₁).2 - v = Y := h4; rw [h1] at h4; linarith [h3.1, h3.2]
    · have h4 : (x f₁).2 - v = row Y (rk (palette hueₕ) (hueₕ f₁)) := h4
      rw [u2, rank0ₕ, r1, h1] at h4; linarith [h3.1, h3.2]
    · have h4 : row Y (rk (palette hueₕ) (hueₕ f₁)) < (x f₁).2 - v := h4
      rw [u2, rank0ₕ, r1, h1] at h4; linarith [h3.1, h3.2]
  · have h3 := (hX.1 _ m1 (foll_of five8 hc i1.1)).1
    have h4 := (hX.1 _ m2 (foll_of five8 hc i2.1)).1
    have h3 : |(x f₁).2 - v - row Y (rk (palette hueₕ) (hueₕ f₁))| ≤ 1 / 4 := h3
    have h4 : |(x f₂).2 - v - row Y (rk (palette hueₕ) (hueₕ f₂))| ≤ 1 / 4 := h4
    rw [u2, rank0ₕ, r1, h1, abs_le] at h3
    rw [u3, rank1ₕ, r2, abs_le] at h4
    linarith [h3.1, h3.2, h4.1, h4.2]

/-! ## 5. The states of the run -/

variable {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ}

/-- **The places of the last step**, and the targets before it: follower `2` is `1` below its row, on the row of the colour of the leaders; `1`, `5` and `6` are on their rows and still have the target `-7/2`. -/
abbrev lateₕ : Fin 8 → ℝ × ℝ := st BL BR (-(3 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))
@[inherit_doc lateₕ] abbrev lateₕ' : Fin 8 → ℝ × ℝ := st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))

/-- **The states up to the last step**: (one) the right leader inside at the distance `c₁`, before the first call; (two) follower `6` has the target `-7/2`, and the left leader is strictly inside; (last) the state of
the last step. -/
inductive Nowₕ : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one {L L' R' : ℝ × ℝ} {y h₁ h₂ h₃ h₅ h₆ h₁' h₂' h₃' h₄' h₅' h₆' : ℝ} (hL : InL L) (hy : y = 1 / 2 ∨ y = -s₁) :
      Nowₕ (st L (pt (7 / 2) c₁ y) h₁ h₂ h₃ 0 h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' h₆')
  | two {L R L' R' : ℝ × ℝ} {h₁ h₂ h₃ h₄ h₅ h₆ h₁' h₂' h₃' h₄' h₅' : ℝ} (hL : InL L) (hR : InR R) (hb : R.1 = 7 / 2 → R' = R) (hr : -(2 / 3) ≤ R.2) (h5 : -3 ≤ h₅) (h6 : -2 ≤ h₆) :
      Nowₕ (st L R h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2)))
  | last : Nowₕ (lateₕ, lateₕ')

theorem now_sideₕ {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Nowₕ q) : Cells q.1 (Equiv.refl _) ∧ ((offs (-(7 / 2)) (q.1 0).1 < 0 ∧ offs (7 / 2) (q.1 7).1 ≤ 0) ∨ (q = (lateₕ, lateₕ'))) := by
  obtain ⟨-, c0, c1⟩ := nums
  rcases h with ⟨hL, hy⟩ | ⟨hL, hR, -, -, -, -⟩ | _
  · refine ⟨cells_st (ends_of hL (inR_pt (by linarith) c1)), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · show offs (7 / 2) (pt _ _ _).1 ≤ 0
      rw [offs_pt sideR]; linarith
  · refine ⟨cells_st (ends_of hL hR), .inl ⟨?_, ?_⟩⟩
    · rw [offs_l]; exact neg_lt_zero.2 (by have := hL.1; exact neg_lt_iff_pos_add.1 this)
    · rw [offs_r]; exact sub_nonpos.2 hR.2
  · exact ⟨cells_st ends_B, .inr rfl⟩

/-- What a last step says of a state. -/
theorem now_quietₕ {q : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ)} (h : Nowₕ q) : ((q.1 0).1 = -(7 / 2) → q = (lateₕ, lateₕ')) ∧
    ((q.1 0).1 = -(7 / 2) → q.2 0 = q.1 0) ∧ ((q.1 7).1 = 7 / 2 → q.2 7 = q.1 7) := by
  obtain ⟨-, c0, c1⟩ := nums
  rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb', -, -, -⟩ | _
  · refine ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => ?_⟩
    have h : (pt (7 / 2) c₁ _).1 = 7 / 2 := h
    rw [pt_R] at h
    have h : 7 / 2 - c₁ = 7 / 2 := h
    linarith
  · exact ⟨fun h => absurd h hL.1.ne', fun h => absurd h hL.1.ne', fun h => hb' h⟩
  · exact ⟨fun _ => rfl, fun _ => by show lateₕ' 0 = lateₕ 0; unfold lateₕ lateₕ'; rw [st_ends.1, st_ends.1], fun _ => by show lateₕ' 7 = lateₕ 7; unfold lateₕ lateₕ'; rw [st_ends.2, st_ends.2]⟩

section run

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ}

/-- A clean state is sound at every mixture of places and targets. -/
theorem not_cleanₕ {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y) (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 3), Shows hueₕ z 0 0 S → ¬ Sound 8 (palette hueₕ) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) hueₕ := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨hueₕ j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- With follower `6` on its way to `-7/2` the state is not clean. -/
theorem low_cleanₕ (hE : Ends L R) (hr : -(2 / 3) ≤ R.2) (h5 : -3 ≤ h₅) (h6 : -2 ≤ h₆)
    (ex : plc r 1 0 t = st L R h₁ h₂ h₃ h₄ h₅ h₆) (ey : tgt r 1 0 t = st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) : ¬ Clean 1 0 (r.posAt t) (aimAt r t) hueₕ := by
  have hc : Cells (st L R h₁ h₂ h₃ h₄ h₅ (-3)) (Equiv.refl _) := cells_st hE
  have p : 0 < h₆ + 7 / 2 := by linarith
  refine not_cleanₕ (z := st L R h₁ h₂ h₃ h₄ h₅ (-3)) ex ey (fun i => if i = 6 then (h₆ + 3) / (h₆ + 7 / 2) else 0) (fun i => ?_) (fun i => ?_)
    (fun S hV => blind_lowₕ sideR hc (sideR.leads hc) rfl h5 hr (.inl rfl) hV)
  · split_ifs
    · exact ⟨div_nonneg (by linarith) p.le, (div_le_one p).2 (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  by_cases hi : i = 6
  · subst hi
    rw [ite_eq_left rfl]
    show partWay (5 / 2, h₆) (5 / 2, -(7 / 2)) _ = (5 / 2, -3)
    rw [way_f]
    refine Prod.ext rfl ?_
    show h₆ + (h₆ + 3) / (h₆ + 7 / 2) * (-(7 / 2) - h₆) = -3
    have := div_mul_cancel₀ (h₆ + 3) p.ne'
    linear_combination -this
  · rw [ite_eq_right hi, part_zero, ← (upd (L := L) (R := R) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (h₄ := h₄) (h₅ := h₅) (h₆ := h₆) (0, 0) (-3)).2.2.2.2, Function.update_of_ne hi]

theorem now_openₕ (h : Nowₕ (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨hc, hs⟩ := now_sideₕ h
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := hc
  have l0 := sideL.leads hc
  have l7 := sideR.leads hc
  have o0 : offs (-(7 / 2)) (plc r 1 0 t 0).1 ≤ 0 := by
    rcases hs with h | h
    · exact h.1.le
    · have : plc r 1 0 t = lateₕ := congrArg Prod.fst h
      rw [this, offs_l]; show -((-(7 / 2) : ℝ) + 7 / 2) ≤ 0; norm_num
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with ⟨hL, hy⟩ | ⟨hL, hR, hb, hr, h5, h6⟩ | _
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      rw [show plc r 1 0 t = _ from ex] at hc l7
      exact not_cleanₕ ex ey (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_farₕ sideR hc l7 rfl (hy.imp_right .inl) rfl (.inl rfl) hV) hC
    · exact low_cleanₕ (ends_of hL hR) hr h5 h6 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
    · exact low_cleanₕ ends_B (by unfold BR; norm_num) (by norm_num) (by norm_num) (congrArg Prod.fst e) (congrArg Prod.snd e) hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    linarith
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hs with ⟨h1, -⟩ | h
    · exact absurd (hA.2.1 _ _ l0).1.1 (not_le.2 h1)
    · have ex : plc r 1 0 t = lateₕ := congrArg Prod.fst h
      obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne <;> exact hne rfl

/-- **There is no last step in these states.** -/
theorem no_lastₕ (hr : ∀ i, r.Looks t i → plc r 1 0 (t + 1) = plc r 1 0 t ∧ tgt r 1 0 t i = plc r 1 0 t i) (h : Nowₕ (plc r 1 0 t, tgt r 1 0 t))
    (h' : Nowₕ (plc r 1 0 (t + 1), tgt r 1 0 (t + 1))) : ¬ LastStep r 1 0 t := by
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := (now_sideₕ h).1
  have k := now_quietₕ h
  have k' := now_quietₕ h'
  rintro (⟨g, ⟨hg, hl, hne⟩, hall⟩ | ⟨β, p, hp, hb, hl, -, hne, ht⟩)
  · obtain ⟨a1, a2⟩ := hr g hl
    have h0 : (plc r 1 0 t 0).1 = -(7 / 2) := hall _ _ (sideL.leads hc)
    have e1 : tgt r 1 0 t = lateₕ' := congrArg Prod.snd (k.1 h0)
    have e2 : tgt r 1 0 (t + 1) = lateₕ' := congrArg Prod.snd (k'.1 (by rw [← h0]; exact congrArg (fun z => (z 0).1) a1))
    exact hne (by rw [e2, ← e1]; exact a2)
  · obtain ⟨a1, -⟩ := hr p hl
    have k2 := k'.2
    simp only at k2
    rw [a1] at k2
    rcases lead_or hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne (k2.2 hb)
    · exact hne (k2.1 hb)

end run

/-! ## 6. The looks of the run -/

/-- **One half of a service** under `X` for the colours `κ`: its leader is on the ray of `u`. -/
def Servedₕ (κ : Fin 8 → Fin 3) (X : ℝ) (x : Fin 8 → ℝ × ℝ) (b : ℝ) (l f₁ f₂ f₃ : Fin 8) : Prop :=
  ∃ u s, 0 ≤ s ∧ s ≤ 1 ∧ (u = f₁ ∨ u = f₂ ∨ u = f₃) ∧ x l = onWay b X (sig 8 3 b X (colOf (Equiv.refl _) u) (rk (palette hueₕ) (κ u))) s ∧
    (u ≠ f₁ → (x f₁).2 = row X (rk (palette hueₕ) (κ f₁))) ∧ (u = f₃ → (x f₂).2 = row X (rk (palette hueₕ) (κ f₂))) ∧
    ((x f₁).2 = X ∨ (x f₁).2 = row X (rk (palette hueₕ) (κ f₁))) ∧ ((x f₂).2 = X ∨ (x f₂).2 = row X (rk (palette hueₕ) (κ f₂))) ∧
    ((x f₃).2 = X ∨ (x f₃).2 = row X (rk (palette hueₕ) (κ f₃)))

theorem Servedₕ.lead {κ : Fin 8 → Fin 3} (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (H : Servedₕ κ X x b l f₁ f₂ f₃) : ∃ l u s, Leads x b l ∧ In (Equiv.refl _) b u ∧ 0 ≤ s ∧ s ≤ 1 ∧
    x l = onWay b X (sig 8 (palette hueₕ).card b X (colOf (Equiv.refl _) u) (rk (palette hueₕ) (κ u))) s ∧
    (∀ f, In (Equiv.refl _) b f → |colOf (Equiv.refl _) f - b| < |colOf (Equiv.refl _) u - b| → (x f).2 = row X (rk (palette hueₕ) (κ f))) ∧
    ∀ f, In (Equiv.refl _) b f → (x f).2 = X ∨ (x f).2 = row X (rk (palette hueₕ) (κ f)) := by
  obtain ⟨u, s, s0, s1, hu, h, n1, n2, g1, g2, g3⟩ := H
  obtain ⟨d1, d2, d3⟩ := dists S
  obtain ⟨⟨e1, e2, e3⟩, -⟩ := S.ne
  refine ⟨l, u, s, S.leads hc, S.mem.2 hu, s0, s1, by rw [cardₕ]; exact h, fun f hf hlt => ?_, fun f hf => ?_⟩
  · rcases S.mem.1 hf with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> simp only [d1, d2, d3] at hlt <;>
      first
        | exact n1 e1.symm
        | exact n1 e2.symm
        | exact n2 rfl
        | exact absurd hlt (by norm_num)
  · rcases S.mem.1 hf with rfl | rfl | rfl
    exacts [g1, g2, g3]

theorem post_mkₕ {κ : Fin 8 → Fin 3} (hc : Cells x (Equiv.refl _)) (two : ∃ f g : Fin 8, (f ≠ 0 ∧ f ≠ 7) ∧ (g ≠ 0 ∧ g ≠ 7) ∧ κ f ≠ κ g)
    (HL : Servedₕ κ X x (-(7 / 2)) 0 1 2 3) (HR : Servedₕ κ X x (7 / 2) 7 6 5 4) : Post (Equiv.refl _) hueₕ κ X x := by
  refine ⟨hc, fun j => memₕ _, ?_, fun b hb => ?_⟩
  · obtain ⟨f, g, hf, hg, h⟩ := two
    exact ⟨f, g, fol8.2 hf, fol8.2 hg, h⟩
  · rcases (base8 b).1 hb with rfl | rfl
    exacts [HR.lead sideR hc, HL.lead sideL hc]

section served

variable {κ : Fin 8 → Fin 3} (S : Side b l f₁ f₂ f₃)
include S

/-- The leader waits on the ray of its nearest follower. -/
theorem fit_rayₕ (k1 : κ f₁ = 0) (h : x l = pt b c₁ (X - c₁ / c₂ * s₂)) (h1 : (x f₁).2 = X) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Servedₕ κ X x b l f₁ f₂ f₃ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨⟨m1, m2, m3, -⟩, -⟩ := more₃
  have p : 0 < c₂ := by linarith
  refine ⟨f₁, c₁ / c₂, by positivity, (div_le_one p).2 m1.le, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rank0ₕ, (sg₁₃ S).1, way_at, h, div_mul_cancel₀ _ p.ne']

/-- The leader shows rank `3` to its nearest follower. -/
theorem fit_1ₕ (k1 : κ f₁ = 2) (h : x l = pt b c₁ (X - s₁)) (h1 : (x f₁).2 = X) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Servedₕ κ X x b l f₁ f₂ f₃ := by
  refine ⟨f₁, 1, zero_le_one, le_rfl, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [k1, rank2ₕ, (sg₁₃ S).2, way_at, h, one_mul, one_mul]

/-- The leader shows rank `3` to the second follower. -/
theorem fit_2ₕ (k1 : κ f₁ = 0) (k2 : κ f₂ = 2) (h : x l = pt b q₀ (X - q₀)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X) (h3 : (x f₃).2 = X) : Servedₕ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette hueₕ) (κ f₁)) := by rw [k1, rank0ₕ, r1, h1]
  refine ⟨f₂, 1, zero_le_one, le_rfl, .inr (.inl rfl), ?_, fun _ => e1, fun h => absurd h S.ne.1.2.2, .inr e1, .inl h2, .inl h3⟩
  rw [k2, rank2ₕ, (sg₂₃ S).2, way_at, h, one_mul]

/-- The leader is on the ray of the third follower. -/
theorem fit_farₕ {s : ℝ} (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (k3 : κ f₃ = 2) (s0 : 0 ≤ s) (s1 : s ≤ 1) (h : x l = pt b (s * s₁) (X - s * c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 5 / 2)
    (h3 : (x f₃).2 = X ∨ (x f₃).2 = X - 7 / 2) : Servedₕ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette hueₕ) (κ f₁)) := by rw [k1, rank0ₕ, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette hueₕ) (κ f₂)) := by rw [k2, rank1ₕ, r2, h2]
  refine ⟨f₃, s, s0, s1, .inr (.inr rfl), ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, h3.imp_right fun h3 => ?_⟩
  · rw [k3, rank2ₕ, sg₃₃ S, way_at, h]
  · rw [k3, rank2ₕ, row_3, h3]

omit S in
/-- The leader is at home. -/
theorem fit_homeₕ (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (h : x l = (b, X)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 5 / 2)
    (h3 : (x f₃).2 = X ∨ (x f₃).2 = row X (rk (palette hueₕ) (κ f₃))) : Servedₕ κ X x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row X (rk (palette hueₕ) (κ f₁)) := by rw [k1, rank0ₕ, r1, h1]
  have e2 : (x f₂).2 = row X (rk (palette hueₕ) (κ f₂)) := by rw [k2, rank1ₕ, r2, h2]
  refine ⟨f₁, 0, le_rfl, zero_le_one, .inl rfl, ?_, fun _ => e1, fun _ => e2, .inr e1, .inr e2, h3⟩
  rw [h]; unfold onWay; exact Prod.ext (by simp) (by simp)

/-- The leader waits on the ray of the third follower, at the height of the call of the second. -/
theorem fit_waitₕ (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (k3 : κ f₃ = 2) (h : x l = pt b o₁ (X - q₀)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 5 / 2)
    (h3 : (x f₃).2 = X) : Servedₕ κ X x b l f₁ f₂ f₃ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  exact fit_farₕ (s := q₀ / c₁) S k1 k2 k3 (div_nonneg (by linarith) (by linarith)) ((div_le_one (by linarith)).2 m7.le) (by rw [h, div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; rfl) h1 h2 (.inl h3)

/-- The leader is at the signal point of the third follower. -/
theorem fit_3ₕ (k1 : κ f₁ = 0) (k2 : κ f₂ = 1) (k3 : κ f₃ = 2) (h : x l = pt b s₁ (X - c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 5 / 2)
    (h3 : (x f₃).2 = X ∨ (x f₃).2 = X - 7 / 2) : Servedₕ κ X x b l f₁ f₂ f₃ :=
  fit_farₕ (s := 1) S k1 k2 k3 zero_le_one le_rfl (by rw [h, one_mul, one_mul]) h1 h2 h3

end served

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Destₕ (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) hueₕ i Q → GridStep 1 8 (palette hueₕ) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A follower to whom rank `3` is shown obeys**, whatever its own colour is: `i` takes the colour `κ i` for its own. -/
theorem look_callₕ (S : Side b l f₁ f₂ f₃) {κ : Fin 8 → Fin 3} (T : Post (Equiv.refl _) hueₕ κ X x) {i : Fin 8} (hκ : ∀ j, j ≠ i → κ j = hueₕ j)
    (hi : In (Equiv.refl _) b i) (hs : x l = sig 8 3 b X (colOf (Equiv.refl _) i) 3) (h0 : (x i).2 = X) : Destₕ x i ((x i).1, X - 7 / 2) := fun Q s hQ hG => by
  have hc := T.cells
  have H : SevenPoor.Called (Equiv.refl _) hueₕ x b i X 3 := by
    refine ⟨S.base, hi, by norm_num, by rw [cardₕ], ⟨l, S.leads hc, by rw [cardₕ]; exact hs⟩, fun g hg hb => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, h5⟩ := T.lead b S.base
    have := h5 g hb
    rw [hκ g hg] at this
    exact this
  rw [called_step five8 odd8 hc H (by rw [row_3, h0]; linarith) h0.le hQ (T.gate five8 odd8 hκ hQ) hG, row_3]
  exact Prod.ext rfl (by simp only; ring)

/-- A follower off its row in the half of `b`. -/
theorem off_inₕ (T : Post (Equiv.refl _) hueₕ hueₕ X x) (S : Side b l f₁ f₂ f₃) {g : Fin 8} (hg : Service.OffRow hueₕ x X g) (ho : Own b (x g).1) : g = f₁ ∨ g = f₂ ∨ g = f₃ :=
  S.mem.1 (in_of S T.cells (S.leads T.cells) (T.near five8 odd8 (S.leads T.cells)).1 hg.1 ho)

theorem sig_ofₕ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) : signalFor hueₕ x b X f₃ = pt b s₁ (X - c₁) := by
  unfold signalFor
  rw [at_col five8 hc (S.mem.2 (.inr (.inr rfl))).1, cardₕ, (side_huesₕ S).2.2.2, rank2ₕ, sg₃₃ S]

theorem rowsₕ (S : Side b l f₁ f₂ f₃) : rowOf hueₕ X f₁ = X - 3 / 2 ∧ rowOf hueₕ X f₂ = X - 5 / 2 ∧ rowOf hueₕ X f₃ = X - 7 / 2 := by
  obtain ⟨-, u2, u3, u4⟩ := side_huesₕ S
  refine ⟨?_, ?_, ?_⟩
  · show row X (rk (palette hueₕ) (hueₕ f₁)) = _; rw [u2, rank0ₕ, r1]
  · show row X (rk (palette hueₕ) (hueₕ f₂)) = _; rw [u3, rank1ₕ, r2]
  · show row X (rk (palette hueₕ) (hueₕ f₃)) = _; rw [u4, rank2ₕ, row_3]

/-- **The leader on the ray of the third follower goes to its signal point**, if the two others of its half are on their rows. -/
theorem look_rayₕ (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hueₕ hueₕ X x) {s : ℝ} (s0 : 0 < s) (h : x l = pt b (s * s₁) (X - s * c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 5 / 2)
    (h3 : (x f₃).2 = X) : Destₕ x l (pt b s₁ (X - c₁)) := fun Q s' hQ hG => by
  obtain ⟨⟨p0, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 hues_threeₕ each_twiceₕ
  obtain ⟨a1, a2, a3⟩ := rowsₕ (X := X) S
  have i3 := S.mem.2 (.inr (.inr rfl) : f₃ = f₁ ∨ f₃ = f₂ ∨ f₃ = f₃)
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith [mul_pos s0 p0]
  have o3 : Service.OffRow hueₕ x X f₃ := ⟨(at_f hc i3).1, by rw [a3, h3]; linarith⟩
  refine ((serve_go tm (T.serve five8 odd8 tm) ⟨f₃, o3⟩ hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).2 f₃ s o3 (at_f hc i3).2 s0 ?_ fun g hg ho => ?_).trans (sig_ofₕ S hc)
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rw [sig_ofₕ S hc, way_at, h]
  · rcases off_inₕ T S hg ho with rfl | rfl | rfl
    · exact absurd (h1.trans a1.symm) hg.2
    · exact absurd (h2.trans a2.symm) hg.2
    · rfl

/-- **The leader goes home** when its half is on its rows and the other one is not. -/
theorem look_returnₕ (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hueₕ hueₕ X x) (h : x l = pt b s₁ (X - c₁)) (h1 : (x f₁).2 = X - 3 / 2) (h2 : (x f₂).2 = X - 5 / 2)
    (h3 : (x f₃).2 = X - 7 / 2) (todo : ∃ f, Service.OffRow hueₕ x X f) : Destₕ x l (b, X) := fun Q s' hQ hG => by
  obtain ⟨⟨p0, -⟩, -⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 hues_threeₕ each_twiceₕ
  obtain ⟨a1, a2, a3⟩ := rowsₕ (X := X) S
  have neg : offs b (x l).1 < 0 := by rw [h, offs_pt S]; linarith
  refine (serve_go tm (T.serve five8 odd8 tm) todo hl (fun e => ?_) (T.unit five8 odd8 hl neg hQ hG)).1 fun g hg ho => ?_
  · rw [e, offs_base S.sign.1] at neg; exact lt_irrefl _ neg
  · rcases off_inₕ T S hg ho with rfl | rfl | rfl
    · exact hg.2 (h1.trans a1.symm)
    · exact hg.2 (h2.trans a2.symm)
    · exact hg.2 (h3.trans a3.symm)

/-- **A leader strictly inside whose view is not sound breaks**: straight down if all followers are at `0`, level outwards if one is more than `3/4` lower. -/
theorem look_breakₕ (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (near : ∀ b j, Leads x b j → Near (x j).1 b) (u0 : 0 < u) (h : x l = pt b u y)
    (blind : ∀ (v : ℝ) (W : GridView 3), Shows hueₕ x l v W → ¬ Sound 8 (palette hueₕ) W) :
    ((∀ j, Fol (Equiv.refl _) j → (x j).2 = 0) → -1 < y ∧ y ≤ 3 / 4 → Destₕ x l (pt b u (-8))) ∧
      ((∃ j, Fol (Equiv.refl _) j ∧ (x j).2 + 3 / 4 < y) → Destₕ x l (pt b (-(1 / 2)) y)) := by
  have hl := S.leads hc
  have on : offs b (x l).1 = -u := by rw [h, offs_pt S]
  have yy : (x l).2 = y := by rw [h]; rfl
  have nl := no_fol0 S.ne.2
  have κ2 : (((palette hueₕ).card : ℕ) : ℝ) = 3 := by rw [cardₕ]; norm_num
  have key : ∀ Q s, Sight (lower (x l).2 x) hueₕ l Q → GridStep 1 8 (palette hueₕ) Q (x l).1 s →
      ∃ w, (∃ j, Fol (Equiv.refl _) j ∧ w = (x j).2 - y) ∧ (∀ j, Fol (Equiv.refl _) j → w ≤ (x j).2 - y) ∧ BreakAt 1 8 (palette hueₕ).card Q b (x l).1 w s := fun Q s hQ hs => by
    have hv := view_pts hQ
    rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
    · have := (((homeAt_iff hv).1 h).2.1 _ _ hl).1.1
      rw [on] at this; linarith
    · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
      rw [on] at this; linarith
    · exact absurd hl.2 (h' _ hl.1)
    obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
    rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
    · exact absurd hS (blind _ _ (shows_lead hQ k))
    have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
      obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact near b' j ⟨hb', hw⟩
    rw [hT] at hq hw
    refine ⟨w, ?_, fun j hj => ?_, hB⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      have hqw : (x j).2 - (x l).2 = w := hqw
      refine ⟨j, fun hb => hqf _ hb (near _ j ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩)), by rw [← hqw, yy]⟩
    · have := hw _ (hQ.mem (j := j) fun e => nl (e ▸ hj)) (foll_of five8 hc hj)
      have this : w ≤ (x j).2 - (x l).2 := this
      rwa [yy] at this
  constructor
  · rintro flat ⟨hy0, hy⟩ Q s hQ hs
    obtain ⟨w, ⟨j, hj, e⟩, -, hB⟩ := key Q s hQ hs
    rw [flat j hj, zero_sub] at e
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · rw [e] at h2; linarith
    · exfalso; rw [e] at h2; linarith
    · rw [yy, h]
      refine Prod.ext rfl ?_
      show w - 2 * 3 - 2 + y = -8
      rw [e]; ring
  · rintro ⟨j, hj, e0⟩ Q s hQ hs
    obtain ⟨w, -, hw, hB⟩ := key Q s hQ hs
    have hw := hw j hj
    unfold BreakAt at hB
    rw [on, κ2] at hB
    rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h2, -⟩⟩⟩
    · linarith
    · linarith
    · unfold outward
      rw [ite_eq_right S.sign.1, yy]
      exact Prod.ext (by show b + Real.sign b / 2 = b - Real.sign b * -(1 / 2); ring) (zero_add _)
    · exact absurd ⟨by linarith, by linarith⟩ h2

/-- There is a unique destination, and the robot can turn to it. -/
theorem dest_turnₕ (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Destₕ x i d ∧ Turn hueₕ x i 1 d := by
  have hQ : Sight (lower (x i).2 x) hueₕ i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, hueₕ j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, ⟨_, 1, 1, s₀, .inl rfl, hQ, h₀, zero_le_one, le_rfl, (part_one _ _).symm, .inl rfl⟩⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

/-- **The leader goes home from the last signal point** when all followers are on their rows. -/
theorem look_finalₕ (S : Side b l f₁ f₂ f₃) (T : Post (Equiv.refl _) hueₕ hueₕ 0 x) (h : x l = pt b s₁ (-c₁)) (hr : ∀ f, Foll 8 (x f).1 → (x f).2 = rowOf hueₕ 0 f) :
    Destₕ x l (b, 0) := by
  obtain ⟨⟨p0, p1⟩, c0, c1⟩ := nums
  have hc := T.cells
  have hl := S.leads hc
  have tm := T.team five8 odd8 hues_threeₕ each_twiceₕ
  have on : offs b (x l).1 = -s₁ := by rw [h, offs_pt S]
  have hf₁ : Foll 8 (x f₁).1 := (at_f hc (S.mem.2 (.inl rfl))).1
  obtain ⟨d, h1, hT⟩ := dest_turnₕ hc l
  have hW : ¬ ∃ H, WaitX x H := fun ⟨H, h⟩ => by have := (h.1 _ _ hl).1; rw [on] at this; linarith
  have hH : ¬ ∃ H, HomeX x H := fun ⟨H, h⟩ => by have := (h.2.1 _ _ hl).1.1; rw [on] at this; linarith
  have nl := no_fol0 S.ne.2
  have hI : InService 8 (palette hueₕ) (seenBy hueₕ x l 1) 0 := T.service five8 odd8 (fun q hq => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, rfl, fun hj => ite_eq_right fun e : j = l => nl (e ▸ hj)⟩)
    fun j => ⟨_, Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩, fun hj => ite_eq_right fun e : j = l => nl (e ▸ hj)⟩
  have ne : (x l).1 ≠ b := fun e => by rw [e, offs_base S.sign.1] at on; linarith
  obtain ⟨zt, β, b0, b1, ez, hd, hzt⟩ := SevenSeenOver.lead_go tm odd8 hl hT hH hW (fun b l hl => (T.near five8 odd8 hl).2) (memₕ 1)
    (SevenServiceFirst.final_of_rows tm hl hI hr) ⟨f₁, hf₁, by unfold gap; rw [hr f₁ hf₁, sub_self]⟩
  have e : zt = (b, 0) := by
    rcases hzt with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h, absurd h ne]
  have eβ : β = 1 := by
    refine hd.resolve_right fun h' => ?_
    obtain ⟨-, -, -, -, n1, -⟩ := more
    rw [ez, e, h] at h'
    have h' : (1 : ℝ) ^ 2 ≤ (b - Real.sign b * s₁ + β * (b - (b - Real.sign b * s₁)) - (b - Real.sign b * s₁)) ^ 2 + (-c₁ + β * (0 - -c₁) - -c₁) ^ 2 := by
      unfold Service.sqDist partWay pt at h'
      exact h'
    have e2 : (b - Real.sign b * s₁ + β * (b - (b - Real.sign b * s₁)) - (b - Real.sign b * s₁)) ^ 2 + (-c₁ + β * (0 - -c₁) - -c₁) ^ 2 = β ^ 2 * (1 / 9) := by
      linear_combination (β ^ 2 * s₁ ^ 2) * S.sign.2 + β ^ 2 * n1
    rw [e2] at h'
    have : β ^ 2 ≤ 1 := pow_le_one₀ b0 b1
    linarith
  rw [ez, eβ, part_one, e] at h1
  exact h1

/-! ## 7. The look of the last step -/

/-- The colours, with the colour of the leaders on follower `2`: this is what it takes for its own colour. -/
def hueₐ : Fin 8 → Fin 3 := Function.update hueₕ 2 2

theorem hueₐ_ne {j : Fin 8} (h : j ≠ 2) : hueₐ j = hueₕ j := Function.update_of_ne h _ _

theorem late_cellsₕ : Cells lateₕ (Equiv.refl _) := cells_st ends_B

/-- One half at the last step. -/
theorem late_half {κ : Fin 8 → Fin 3} (k1 : κ f₁ = 0) (h : x l = (b, 0)) (h1 : (x f₁).2 = -(3 / 2)) (h2 : (x f₂).2 = row 0 (rk (palette hueₕ) (κ f₂)))
    (h3 : (x f₃).2 = row 0 (rk (palette hueₕ) (κ f₃))) : Servedₕ κ 0 x b l f₁ f₂ f₃ := by
  have e1 : (x f₁).2 = row 0 (rk (palette hueₕ) (κ f₁)) := by rw [k1, rank0ₕ, r1, h1]; norm_num
  refine ⟨f₁, 0, le_rfl, zero_le_one, .inl rfl, ?_, fun _ => e1, fun _ => h2, .inr e1, .inr h2, .inr h3⟩
  rw [h]; unfold onWay; exact Prod.ext (by simp) (by simp)

theorem late_postₕ : Post (Equiv.refl _) hueₕ hueₐ 0 lateₕ :=
  post_mkₕ late_cellsₕ ⟨1, 3, by decide, by decide, by decide⟩
    (late_half (by decide) rfl rfl (by rw [show hueₐ 2 = 2 by decide, rank2ₕ, row_3]; show (-(7 / 2) : ℝ) = _; norm_num) (by rw [show hueₐ 3 = 2 by decide, rank2ₕ, row_3]; show (-(7 / 2) : ℝ) = _; norm_num))
    (late_half (by decide) rfl rfl (by rw [show hueₐ 5 = 1 by decide, rank1ₕ, r2]; show (-(5 / 2) : ℝ) = _; norm_num) (by rw [show hueₐ 4 = 2 by decide, rank2ₕ, row_3]; show (-(7 / 2) : ℝ) = _; norm_num))

theorem late_leadₕ {β : ℝ} {p : Fin 8} (hp : Leads lateₕ β p) : lateₕ p = (β, 0) ∧ hueₕ p = 2 := by
  rcases lead_or late_cellsₕ hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, by decide⟩

theorem late_teamₕ : Team lateₕ hueₕ (Equiv.refl _) := by
  refine ⟨five8, fun j => ?_, hues_threeₕ, each_twiceₕ⟩
  rcases late_cellsₕ j with ⟨hb, hw⟩ | h
  · refine .inl ⟨hb, ?_⟩
    have h := (late_leadₕ (show Leads lateₕ _ j from ⟨hb, hw⟩)).1
    rw [h]; unfold Near; rw [sub_self, abs_zero]; norm_num
  · exact .inr h

theorem late_follₕ {j : Fin 8} : Foll 8 (lateₕ j).1 → j ≠ 0 ∧ j ≠ 7 := fun hf =>
  fol8.1 fun hb => late_teamₕ.not_foll ((Settle.lead_iff five8 late_cellsₕ).2 ⟨hb, rfl⟩) hf

theorem late_innerₕ {j : Fin 8} : Inner 8 (lateₕ j).1 ↔ j ≠ 0 ∧ j ≠ 7 := (fol_iff five8 late_cellsₕ).symm.trans fol8

/-- With the colour that `2` takes for its own, all followers are on their rows. -/
theorem late_rowsₕ (j : Fin 8) (hj : j ≠ 0 ∧ j ≠ 7) : (lateₕ j).2 = row 0 (rk (palette hueₕ) (hueₐ j)) := by
  have a0 : row 0 (rk (palette hueₕ) 0) = -(3 / 2) := by rw [rank0ₕ, r1]; norm_num
  have a1 : row 0 (rk (palette hueₕ) 1) = -(5 / 2) := by rw [rank1ₕ, r2]; norm_num
  have a2 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  fin_cases j
  · exact absurd rfl hj.1
  · exact a0.symm
  · exact a2.symm
  · exact a2.symm
  · exact a2.symm
  · exact a1.symm
  · exact a0.symm
  · exact absurd rfl hj.2

theorem of_two : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → hueₐ j = 2 → j = 2 ∨ j = 3 ∨ j = 4 := by decide

/-- Follower `2` is the closest one of `2`, `3`, `4` to the left base. -/
theorem two_closest {j : Fin 8} (h : j = 2 ∨ j = 3 ∨ j = 4) : |(lateₕ 2).1 - -(7 / 2)| ≤ |(lateₕ j).1 - -(7 / 2)| := by
  rcases h with rfl | rfl | rfl
  · exact le_rfl
  · show |(-(3 / 2) : ℝ) - -(7 / 2)| ≤ |(-(1 / 2) : ℝ) - -(7 / 2)|
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num
  · show |(-(3 / 2) : ℝ) - -(7 / 2)| ≤ |(1 / 2 : ℝ) - -(7 / 2)|
    rw [abs_of_pos (by norm_num), abs_of_pos (by norm_num)]; norm_num

/-- **What follower `2` reads at the last step**: the colour of the leaders, not its own, and the level `0`. -/
theorem late_viewsₕ : Views hueₕ lateₕ 2 2 0 := by
  have g : ∀ f, f ≠ 2 → Foll 8 (lateₕ f).1 → gap hueₕ lateₕ 0 f = 0 := fun f h3 hf => by
    unfold gap rowOf; rw [late_rowsₕ f (late_follₕ hf), hueₐ_ne h3, sub_self]
  have o : (lateₕ 2).2 - row 0 (rk (palette hueₕ) 2) = 0 := by rw [late_rowsₕ 2 (by decide), show hueₐ 2 = 2 by decide, sub_self]
  refine ⟨memₕ 2, fun f h3 hf => ?_, ?_⟩
  · rw [g f h3 hf, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩
  · rw [o, abs_zero]; exact ⟨by norm_num, fun h => absurd rfl h⟩

/-- If all followers are on their rows, that height is read, and it is legitimate.  This is `SevenLastManyRoot.read_of` for three colours. -/
theorem read_ofₕ {W : GridView 3} {Ξ : ℝ} (hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hueₕ) Ξ q = 0) (hne : ∃ q ∈ W, Foll 8 q.1.1) :
    Reading 8 (palette hueₕ) W Ξ ∧ Legit 8 (palette hueₕ) W Ξ := by
  have nc : ∀ q ∈ W, Foll 8 q.1.1 → ∀ b, ¬ Calls 8 (palette hueₕ) W Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [hr q hq hf] at h <;> exact lt_irrefl _ h
  have leg : Legit 8 (palette hueₕ) W Ξ := fun q hq hf b hc => absurd hc (nc q hq hf b)
  obtain ⟨q0, hq0, hf0⟩ := hne
  refine ⟨⟨⟨⟨⟨q0, hq0, hf0, sub_eq_zero.1 (hr q0 hq0 hf0)⟩, fun q hq hf => ⟨by rw [hr q hq hf, abs_zero]; norm_num, fun h => absurd (hr q hq hf) h⟩,
    fun q hq q' _ hf _ b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' _ hf _ h => absurd (hr q hq hf) h⟩, .inl leg, ?_⟩, leg⟩
  rintro Ξ' ⟨⟨⟨q, hq, hf, e⟩, -⟩, -⟩ -
  have e1 := hr q hq hf
  have e2 : off (palette hueₕ) Ξ' q = 0 := sub_eq_zero.2 e
  unfold off row at e1 e2
  linarith

/-- **The last signal of follower `2`**: `1/4` below the row of the colour of the leaders, by the rules. -/
theorem late_stepₕ {Q : GridView 3} (hQ : Sight (lower (lateₕ 2).2 lateₕ) hueₕ 2 Q) : GridStep 1 8 (palette hueₕ) Q (lateₕ 2).1 ((lateₕ 2).1, -(1 / 4)) := by
  have hc := late_cellsₕ
  have tm := late_teamₕ
  have h3 : (lateₕ 2).2 = -(7 / 2) := rfl
  have F3 : Fol (Equiv.refl (Fin 8)) 2 := fol8.2 (by decide)
  have hf3 : Foll 8 (lateₕ 2).1 := foll_of five8 hc F3
  have hv := view_pts hQ
  have o0 : ∀ {b j}, Leads lateₕ b j → offs b (lateₕ j).1 = 0 := fun hl => by rw [(late_leadₕ hl).1, offs_base (ne_zero five8 odd8 hl.1)]
  have c1 : ¬ ∃ H, HomeAt 8 (pts Q (lateₕ 2).1) H := fun ⟨H, h⟩ => by
    obtain ⟨b, l, hl, hne⟩ := ((homeAt_iff hv).1 h).2.2
    exact hne (by rw [(late_leadₕ hl).1])
  have c2 : ¬ ∃ h, WaitAt 8 (pts Q (lateₕ 2).1) h := fun ⟨H, h⟩ => by
    have := (((waitAt_iff hv).1 h).1 _ _ (sideR.leads hc)).1
    rw [o0 (sideR.leads hc)] at this; norm_num at this
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact tm.lead_near (show Leads lateₕ b' j from ⟨hb', hw⟩)
  obtain ⟨W, hW⟩ : ∃ W, W = insert (((lateₕ 2).1, (0 : ℝ)), (2 : Fin 3)) Q := ⟨_, rfl⟩
  have hI : ∀ q, q ∈ W ↔ ∃ j, q = (((lateₕ j).1, (lateₕ j).2 - (-(7 / 2))), hueₐ j) := fun q => by
    rw [hW, Finset.mem_insert, hQ q]
    have own : (((lateₕ 2).1, (0 : ℝ)), (2 : Fin 3)) = (((lateₕ 2).1, (lateₕ 2).2 - (-(7 / 2))), hueₐ 2) := Prod.ext (Prod.ext rfl (by rw [h3, sub_self])) (show hueₐ 2 = 2 by decide).symm
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨2, own⟩
      · exact ⟨j, by rw [hueₐ_ne hj]; rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = 2
      · subst hj; exact .inl own.symm
      · exact .inr ⟨j, hj, by rw [hueₐ_ne hj]; rfl⟩
  have m : ∀ j, (((lateₕ j).1, (lateₕ j).2 - (-(7 / 2))), hueₐ j) ∈ W := fun j => (hI _).2 ⟨j, rfl⟩
  have hr : ∀ q ∈ W, Foll 8 q.1.1 → off (palette hueₕ) (7 / 2) q = 0 := fun q hq hf => by
    obtain ⟨j, rfl⟩ := (hI q).1 hq
    have h := late_rowsₕ j (late_follₕ hf)
    unfold row at h
    unfold off row
    simp only
    rw [h]; ring
  have R := read_ofₕ hr ⟨_, m 2, hf3⟩
  have leads : ∀ {b l}, Base 8 b → l ∈ W → Near l.1.1 b → l.1 = (b, 7 / 2) ∧ l.2 = 2 := by
    intro b l hb hl hn
    obtain ⟨j, rfl⟩ := (hI l).1 hl
    have hl : Leads lateₕ b j := ⟨hb, wide_of_near hn⟩
    have h2 := late_leadₕ hl
    have j3 : j ≠ 2 := by rcases lead_or hc hl with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    exact ⟨by rw [h2.1]; exact Prod.ext rfl (by show (0 : ℝ) - -(7 / 2) = 7 / 2; ring), by show hueₐ j = 2; rw [hueₐ_ne j3]; exact h2.2⟩
  have need : Needs 8 (palette hueₕ) W (7 / 2) (lateₕ 2).1 2 (-(7 / 2)) := by
    refine ⟨baseL, fun q hq hf hcol => ?_, _, m 0, rfl, (show hueₐ 0 = 2 by decide), ?_⟩
    · obtain ⟨j, rfl⟩ := (hI q).1 hq
      exact two_closest (of_two (late_follₕ hf) hcol)
    · rw [rank2ₕ, row_3]; show (0 : ℝ) - -(7 / 2) ≠ (7 / 2 - 7 / 2 : ℝ); intro h; linarith
  have own : Own (-(7 / 2)) (lateₕ 2).1 := by show (0 : ℝ) ≤ -(3 / 2) * (-(7 / 2)); norm_num
  have rep : Reply 8 (palette hueₕ) W (lateₕ 2).1 2 (7 / 2) ((lateₕ 2).1, -(1 / 4)) := by
    refine .inr ⟨fun h => h.2 R.2, .inl ⟨⟨⟨_, need⟩, ?_⟩, .inl ⟨⟨fun b hb l hl hn => ?_, fun q hq hf _ => sub_eq_zero.1 (hr q hq hf)⟩,
      .inl ⟨⟨_, need, own⟩, ?_⟩⟩⟩⟩
    · rintro ⟨b, hb, l, hl, hn, hlt, -⟩
      rw [(leads hb hl hn).2] at hlt
      exact lt_irrefl _ hlt
    · rw [(leads hb hl hn).1]; exact ⟨rfl, .inl rfl⟩
    · rw [rank2ₕ, row_3]; norm_num
  refine .inr ⟨c1, .inr ⟨c2, .inl ⟨(fol_iff five8 hc).1 F3, .inl ⟨(late_postₕ).gate five8 odd8 (fun _ h => hueₐ_ne h) hQ, .inr ⟨?_, .inr ⟨?_, .inl ⟨?_, ?_⟩⟩⟩⟩⟩⟩⟩
  · rw [hT]
    rintro ⟨t', b, hb, l, hl, hn, Ξ, k, ⟨hs, k1, k2, ho, -⟩, -⟩
    rw [(leads hb (by rw [hW]; exact Finset.mem_insert_of_mem hl) hn).1] at hs
    have h1 := (sig_point (Ξ := Ξ) five8 odd8 hb (tm.onCol hf3) ho hf3 k1 k2).1
    have h2 := congrArg Prod.fst hs
    have h2 : b = (sig 8 (palette hueₕ).card b Ξ (lateₕ 2).1 k).1 := h2
    rw [← h2, offs_base (ne_zero five8 odd8 hb)] at h1
    exact lt_irrefl _ h1
  · rintro ⟨b, hb, l, hl, hw, hne⟩
    obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    exact hne (congrArg Prod.fst (late_leadₕ (show Leads lateₕ b j from ⟨hb, hw⟩)).1)
  · rw [hT]; exact ⟨2, memₕ 2, _, hW ▸ R.1⟩
  · rw [hT]; exact ⟨2, memₕ 2, 7 / 2, hW ▸ R.1, hW ▸ rep⟩

/-- **The look of the last step**: follower `2` gives a last signal with a colour that is not its own. -/
theorem look_lastₕ : Destₕ lateₕ 2 (-(3 / 2), -(15 / 4)) := by
  obtain ⟨d, h1, ⟨Q, -, -, -, -, hQ, -⟩⟩ := dest_turnₕ late_cellsₕ 2
  have h2 := h1 Q _ hQ (late_stepₕ hQ)
  have h3 : ((lateₕ 2).1, -(1 / 4) + (lateₕ 2).2) = ((-(3 / 2) : ℝ), (-(15 / 4) : ℝ)) := by
    show ((-(3 / 2) : ℝ), -(1 / 4) + (-(7 / 2) : ℝ)) = _
    norm_num
  rw [← h2, h3] at h1
  exact h1

/-! ## 8. The looks of the run, one by one -/

theorem low1 : (-(5 / 2) : ℝ) = 0 - 5 / 2 := by norm_num
theorem low2 : (-(7 / 2) : ℝ) = 0 - 7 / 2 := by norm_num

/-- With `κ` for the colours of the called follower, the parkedₕ left leader. -/
theorem parkedₕ {R : ℝ × ℝ} {h₄ h₅ h₆ : ℝ} {κ : Fin 8 → Fin 3} (k : κ 1 = 0) : Servedₕ κ 0 (st P₂ R 0 0 0 h₄ h₅ h₆) (-(7 / 2)) 0 1 2 3 := fit_rayₕ sideL k from0 rfl rfl rfl

theorem g1 : Destₕ (st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) 7 (pt (7 / 2) c₁ (-8)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_breakₕ sideR hc (near_st (near_L near_c.1) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_farₕ sideR hc (sideR.leads hc) rfl (.inl rfl) rfl (.inr rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by norm_num, by norm_num⟩

theorem g3 : Destₕ (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) 6 (5 / 2, -(7 / 2)) := by
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  have T := post_mkₕ (κ := Function.update hueₕ 6 2) hc ⟨1, 3, by decide, by decide, by decide⟩ (parkedₕ (by decide)) (fit_1ₕ sideR (by decide) from0 rfl rfl rfl)
  have h := look_callₕ sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₁₃ sideR).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem g5 : Destₕ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) 0 (pt (-(7 / 2)) c₁ (-8)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_breakₕ sideL hc (near_st (near_L near_c.1) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_farₕ sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).1 (fun j hj => by have := fol8.1 hj; fin_cases j <;> first | rfl | exact absurd rfl this.1 | exact absurd rfl this.2) ⟨by linarith [dep₂_lt.2], by linarith [dep₂_lt.1]⟩

theorem g7 : Destₕ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 7 (pt (7 / 2) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩
  exact (look_breakₕ sideR hc (near_st (near_L near_c.1) (near_R near_c.1) hc) (by linarith) rfl fun v W hV => blind_farₕ sideR hc (sideR.leads hc) rfl (.inr (.inr rfl)) rfl (.inr rfl) hV).2 ⟨6, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem g9 : Destₕ (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) 5 (3 / 2, -(7 / 2)) := by
  have hc : Cells (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.1⟩
  have T := post_mkₕ (κ := Function.update hueₕ 5 2) hc ⟨1, 3, by decide, by decide, by decide⟩ (parkedₕ (by decide)) (fit_2ₕ sideR (by decide) (by decide) from0 low0 rfl rfl)
  have h := look_callₕ sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) (from0.trans (sg₂₃ sideR).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem g12 : Destₕ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) 7 (pt (7 / 2) s₁ (-c₁)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (parkedₕ (by decide)) (fit_waitₕ sideR (by decide) (by decide) (by decide) from0 low0 low1 rfl)
  have h := look_rayₕ sideR T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; exact from0) low0 low1 rfl
  rw [zero_sub] at h
  exact h

theorem g14 : Destₕ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) 4 (1 / 2, -(7 / 2)) := by
  have hc : Cells (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (parkedₕ (by decide)) (fit_3ₕ sideR (by decide) (by decide) (by decide) from0 low0 low1 (.inl rfl))
  have h := look_callₕ sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) (from0.trans (sg₃₃ sideR).symm) rfl
  rw [zero_sub] at h
  exact h

theorem g16 : Destₕ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 7 BR := by
  have hc : Cells (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (parkedₕ (by decide)) (fit_3ₕ sideR (by decide) (by decide) (by decide) from0 low0 low1 (.inr low2))
  refine look_returnₕ sideR T from0 low0 low1 low2 ⟨1, foll_of five8 hc (fol8.2 (by decide)), ?_⟩
  rw [(rowsₕ sideL).1]; show (0 : ℝ) ≠ _; norm_num

/-- The right half when it is done. -/
theorem doneₕ {L : ℝ × ℝ} {h₁ h₂ h₃ : ℝ} {κ : Fin 8 → Fin 3} (k6 : κ 6 = 0) (k5 : κ 5 = 1) (k4 : κ 4 = 2) :
    Servedₕ κ 0 (st L BR h₁ h₂ h₃ (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (7 / 2) 7 6 5 4 := fit_homeₕ k6 k5 rfl low0 low1 (.inr (by rw [k4, rank2ₕ, row_3]; exact low2))

theorem g19 : Destₕ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 1 (-(5 / 2), -(7 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  have T := post_mkₕ (κ := Function.update hueₕ 1 2) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_1ₕ sideL (by decide) from0 rfl rfl rfl) (doneₕ (by decide) (by decide) (by decide))
  have h := look_callₕ sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) (from0.trans (sg₁₃ sideL).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem g22 : Destₕ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) (-(1 / 2)) (-q₀)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.1, ends_BR⟩
  exact (look_breakₕ sideL hc (near_st (near_L near_c.1) near_BR hc) (by linarith) rfl fun v W hV => blind_farₕ sideL hc (sideL.leads hc) rfl (.inr (.inr rfl)) rfl (.inl rfl) hV).2 ⟨1, fol8.2 (by decide), by show -(3 / 2) + 3 / 4 < -q₀; linarith⟩

theorem g24 : Destₕ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 2 (-(3 / 2), -(7 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.1, ends_BR⟩
  have T := post_mkₕ (κ := Function.update hueₕ 2 2) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_2ₕ sideL (by decide) (by decide) from0 low0 rfl rfl) (doneₕ (by decide) (by decide) (by decide))
  have h := look_callₕ sideL T (fun j hj => Function.update_of_ne hj _ _) (sideL.mem.2 (by decide)) (from0.trans (sg₂₃ sideL).2.symm) rfl
  rw [zero_sub] at h
  exact h

theorem g27 : Destₕ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 (pt (-(7 / 2)) s₁ (-c₁)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  have hc : Cells (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.2, ends_BR⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_waitₕ sideL (by decide) (by decide) (by decide) from0 low0 low1 rfl) (doneₕ (by decide) (by decide) (by decide))
  have h := look_rayₕ sideL T (s := q₀ / c₁) (div_pos (by linarith) (by linarith)) (by rw [div_mul_cancel₀ _ (by linarith : c₁ ≠ 0)]; exact from0) low0 low1 rfl
  rw [zero_sub] at h
  exact h

theorem g29 : Destₕ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 3 (-(1 / 2), -(7 / 2)) := by
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.1, ends_BR⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨3, 5, by decide, by decide, by decide⟩ (fit_3ₕ sideL (by decide) (by decide) (by decide) from0 low0 low1 (.inl rfl)) (doneₕ (by decide) (by decide) (by decide))
  have h := look_callₕ sideL T (fun _ _ => rfl) (sideL.mem.2 (by decide)) (from0.trans (sg₃₃ sideL).symm) rfl
  rw [zero_sub] at h
  exact h

theorem g31 : Destₕ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) 0 BL := by
  have hc : Cells (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨endL in_c.2.2.1, ends_BR⟩
  have T := post_mkₕ (κ := hueₕ) hc ⟨1, 3, by decide, by decide, by decide⟩ (fit_3ₕ sideL (by decide) (by decide) (by decide) from0 low0 low1 (.inr low2)) (doneₕ (by decide) (by decide) (by decide))
  refine look_finalₕ sideL T rfl fun f hf => ?_
  have hj := fol8.1 fun hb => (T.team five8 odd8 hues_threeₕ each_twiceₕ).not_foll ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩) hf
  obtain ⟨a1, a2, a3⟩ := rowsₕ (X := 0) sideL
  obtain ⟨b1, b2, b3⟩ := rowsₕ (X := 0) sideR
  fin_cases f
  · exact absurd rfl hj.1
  · exact low0.trans a1.symm
  · exact low1.trans a2.symm
  · exact low2.trans a3.symm
  · exact low2.trans b3.symm
  · exact low1.trans b2.symm
  · exact low0.trans b1.symm
  · exact absurd rfl hj.2

/-! ## 9. The run -/

/-- The start: all robots idle, the right leader above the followers. -/
abbrev firstₕ : Fin 8 → ℝ × ℝ := st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0

theorem first_cellsₕ : Cells firstₕ (Equiv.refl _) := cells_st ⟨endL in_c.1, endR in_c.1⟩

section run

variable {δ : ℝ} {x' y y' : Fin 8 → ℝ × ℝ} {z d : ℝ × ℝ}

/-- Some run from the start comes to the places `x` with the targets `y`, through states of `Nowₕ`. -/
def Comesₕ (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 each_twiceₕ δ firstₕ first_cellsₕ) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Nowₕ (vis (r.state s))) ∧ Norm hueₕ (r.state N) x y

theorem Comesₕ.move {y : Fin 8 → ℝ × ℝ} {p g : ℝ × ℝ} (a : Comesₕ δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Nowₕ (x', y)) : Comesₕ δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Nowₕ (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Nowₕ) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comesₕ.look {y y' : Fin 8 → ℝ × ℝ} {p : ℝ × ℝ} (a : Comesₕ δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Destₕ x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Nowₕ (x, y')) : Comesₕ δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Nowₕ (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Nowₕ) odd8 hues_threeₕ g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Comesₕ.zero (δ : ℝ) : Comesₕ δ firstₕ firstₕ := by
  obtain ⟨r, g, m⟩ := init five8 each_twiceₕ δ firstₕ first_cellsₕ
  obtain ⟨-, c0, c1⟩ := nums
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .one (inL_pt (by linarith) c1) (.inl rfl), m⟩

theorem now_inₕ (hL : InL L) (hu : 0 < u ∧ u < 1 / 3) (hv : -(2 / 3) ≤ v) (h5 : -3 ≤ h₅) (h6 : -2 ≤ h₆) :
    Nowₕ (st L (pt (7 / 2) u v) h₁ h₂ h₃ h₄ h₅ h₆, st L' R' h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) :=
  .two hL (inR_pt hu.1.le hu.2) (fun h => by rw [pt_R] at h; simp only at h; linarith [hu.1]) hv h5 h6

theorem now_onₕ (hL : InL L) (h5 : -3 ≤ h₅) (h6 : -2 ≤ h₆) : Nowₕ (st L BR h₁ h₂ h₃ h₄ h₅ h₆, st L' BR h₁' h₂' h₃' h₄' h₅' (-(7 / 2))) :=
  .two hL inR_BR (fun _ => rfl) (by unfold BR; norm_num) h5 h6

/-- **The right half**: the right leader calls `6` and `5` wrongly for rank `3` on its way, then `4` truly, and goes home. -/
theorem half_oneₕ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comesₕ δ (st P₂ BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t1⟩ := dep₂_lt
  have a0 := Comesₕ.zero δ
  have a1 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a0.look 7 st_ends.2 st_ends.2 g1 (cell_r (endR in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (.one (inL_pt (by linarith) (by linarith)) (.inl rfl))
  have a2 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a1.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (.one (inL_pt (by linarith) (by linarith)) (.inr rfl))
  have a3 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a2.look 6 st_foll.2.2.2 st_foll.2.2.2 g3 (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 g5 (cell_l (endL in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL in_c.1, endR in_c.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a7 : Comesₕ δ (st P₂ (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a6.look 7 st_ends.2 st_ends.2 g7 (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a8 : Comesₕ δ (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a7.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a9 : Comesₕ δ (st P₂ (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a8.look 5 st_foll.2.2.1 st_foll.2.2.1 g9 (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a10 : Comesₕ δ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a11 : Comesₕ δ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a10.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.2⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a12 : Comesₕ δ (st P₂ (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a11.look 7 st_ends.2 st_ends.2 g12 (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a13 : Comesₕ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a12.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a14 : Comesₕ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 4 st_foll.2.1 st_foll.2.1 g14 (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a15 : Comesₕ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a14.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL in_c.1, endR in_c.2.2.1⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a16 : Comesₕ δ (st P₂ (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a15.look 7 st_ends.2 st_ends.2 g16 (cell_r (ends_B.2)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_inₕ (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a17 : Comesₕ δ (st P₂ BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a16.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  exact a17

/-- **The left half**, in the same way; at the end follower `2` leaves its row and ends its move, while the left leader is on its way home. -/
theorem half_twoₕ (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Comesₕ δ (st BL BR (-(3 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t1⟩ := dep₂_lt
  have a0 := half_oneₕ hδ hδ'
  have a1 : Comesₕ δ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a2 : Comesₕ δ (st (pt (-(7 / 2)) c₁ (-s₁)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 g19 (cell_1 _) (full' δ _ _) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a3 : Comesₕ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a4 : Comesₕ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL in_c.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a5 : Comesₕ δ (st (pt (-(7 / 2)) c₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 g22 (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a6 : Comesₕ δ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a7 : Comesₕ δ (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 g24 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a8 : Comesₕ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a9 : Comesₕ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a10 : Comesₕ δ (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 g27 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a11 : Comesₕ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a12 : Comesₕ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 g29 (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a13 : Comesₕ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a12.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a14 : Comesₕ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 0 st_ends.1 st_ends.1 g31 (cell_l (ends_B.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a15 : Comesₕ δ (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a14.move 2 st_foll.1.2.1 st_foll.1.2.1 (full _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (now_onₕ (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a16 : Comesₕ δ (st BL BR (-(3 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st BL BR (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a15.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) .last
  exact a16

end run

/-! ## 10. The state of the last step -/

theorem row_ofₕ {j : Fin 8} : (hueₕ j = 0 → rowOf hueₕ 0 j = -(3 / 2)) ∧ (hueₕ j = 1 → rowOf hueₕ 0 j = -(5 / 2)) ∧ (hueₕ j = 2 → rowOf hueₕ 0 j = -(7 / 2)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> show row 0 (rk (palette hueₕ) (hueₕ j)) = _
  · rw [h, rank0ₕ, r1]; norm_num
  · rw [h, rank1ₕ, r2]; norm_num
  · rw [h, rank2ₕ, row_3]; norm_num

theorem late_tgtₕ {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : (lateₕ' j).2 = -(7 / 2) := by
  fin_cases j <;> first | rfl | exact absurd rfl hj.1 | exact absurd rfl hj.2

/-- The followers in the half of the left base are `1`, `2`, `3`. -/
theorem halfLₕ {j : Fin 8} (h : j ∈ halfOf lateₕ (-(7 / 2))) : j = 1 ∨ j = 2 ∨ j = 3 := by
  obtain ⟨h1, h2⟩ := mem_half.1 h
  exact sideL.mem.1 (in_of sideL late_cellsₕ (sideL.leads late_cellsₕ) (by show Near (-(7 / 2) : ℝ) _; unfold Near; norm_num) h1 h2)

theorem halfRₕ {j : Fin 8} (h : j ∈ halfOf lateₕ (7 / 2)) : j = 6 ∨ j = 5 ∨ j = 4 := by
  obtain ⟨h1, h2⟩ := mem_half.1 h
  exact sideR.mem.1 (in_of sideR late_cellsₕ (sideR.leads late_cellsₕ) (by show Near (7 / 2 : ℝ) _; unfold Near; norm_num) h1 h2)

theorem in_halfₕ (S : Side b l f₁ f₂ f₃) {j : Fin 8} (h : j = f₁ ∨ j = f₂ ∨ j = f₃) : j ∈ halfOf lateₕ b := mem_half.2 (at_f late_cellsₕ (S.mem.2 h))

/-- All followers but `2` are on the rows of their own colours. -/
theorem late_ownₕ {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h2 : j ≠ 2) : (lateₕ j).2 = rowOf hueₕ 0 j := by
  rw [late_rowsₕ j hj, hueₐ_ne h2]; rfl

theorem late_restₕ : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → j ≠ 3 → j ≠ 4 → hueₕ j = 0 ∨ hueₕ j = 1 := by decide

theorem still_three : lateₕ' 3 = lateₕ 3 := by unfold lateₕ lateₕ'; rw [st_foll.1.2.2, st_foll.1.2.2]
theorem still_four : lateₕ' 4 = lateₕ 4 := by unfold lateₕ lateₕ'; rw [st_foll.2.1, st_foll.2.1]
theorem still_two : lateₕ' 2 = lateₕ 2 := by unfold lateₕ lateₕ'; rw [st_foll.1.2.1, st_foll.1.2.1]

section reached

variable {δ : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ}

/-- The followers `1`, `2`, `5`, `6` have targets `1` or more off their rows. -/
theorem late_offₕ (ex : plc r 1 0 t = lateₕ) (ey : tgt r 1 0 t = lateₕ') {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (h : j ∉ offRows r 1 0 0 t) : j = 3 ∨ j = 4 := by
  by_contra hh
  push Not at hh
  refine h ((mem_off (w := (SevenNotRich.team five8 hueₕ each_twiceₕ x₀ h₀)) (i := j)).2 ⟨by rw [ex]; exact late_innerₕ.2 hj, ?_⟩)
  show 1 / 4 < |(tgt r 1 0 t j).2 - rowOf hueₕ 0 j|
  rw [ey, late_tgtₕ hj]
  rcases late_restₕ hj hh.1 hh.2 with e | e
  · rw [row_ofₕ.1 e]; norm_num [abs_of_neg]
  · rw [row_ofₕ.2.1 e]; norm_num [abs_of_neg]

/-- `3` and `4` are the closest ones of the colour `2` to the two bases, if `2` is left out. -/
theorem late_firstₕ (ex : plc r 1 0 t = lateₕ) (ey : tgt r 1 0 t = lateₕ') {k : Fin 8} (hk : k = 3 ∨ k = 4) : SevenLastPending.First (offRows r 1 0 0 t) hueₕ (plc r 1 0 t) k := by
  rw [ex]
  have d : (|(lateₕ 3).1 - -(7 / 2)| = 3 ∧ |(lateₕ 4).1 - -(7 / 2)| = 4) ∧ |(lateₕ 3).1 - 7 / 2| = 4 ∧ |(lateₕ 4).1 - 7 / 2| = 3 := by
    show (|(-(1 / 2) : ℝ) - -(7 / 2)| = 3 ∧ |(1 / 2 : ℝ) - -(7 / 2)| = 4) ∧ |(-(1 / 2) : ℝ) - 7 / 2| = 4 ∧ |(1 / 2 : ℝ) - 7 / 2| = 3
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [abs_of_pos (by norm_num)]; norm_num
    · rw [abs_of_pos (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num)]; norm_num
    · rw [abs_of_neg (by norm_num)]; norm_num
  rcases hk with rfl | rfl
  · refine ⟨-(7 / 2), 0, sideL.leads late_cellsₕ, (by decide : hueₕ 0 = hueₕ 3), fun j hj hf _ => ?_⟩
    rcases late_offₕ ex ey (late_follₕ hf) hj with rfl | rfl
    · exact le_rfl
    · rw [d.1.1, d.1.2]; norm_num
  · refine ⟨7 / 2, 7, sideR.leads late_cellsₕ, (by decide : hueₕ 7 = hueₕ 4), fun j hj hf _ => ?_⟩
    rcases late_offₕ ex ey (late_follₕ hf) hj with rfl | rfl
    · rw [d.2.1, d.2.2]; norm_num
    · exact le_rfl

theorem late_C1ₕ (ex : plc r 1 0 t = lateₕ) (ey : tgt r 1 0 t = lateₕ') : C1 r 1 0 0 t := by
  rintro ⟨k, j, h1, h2, -, h3, -⟩
  have h2 : Inner 8 (plc r 1 0 t k).1 := h2
  rw [ex] at h2
  exact h3 (late_firstₕ ex ey (late_offₕ ex ey (late_innerₕ.1 h2) h1))

/-- **The state is `HomeState`, in its second case.** -/
theorem late_stateₕ (ex : plc r 1 0 t = lateₕ) (ey : tgt r 1 0 t = lateₕ') : HomeState r 1 0 (-(7 / 2)) (7 / 2) (0 : Fin 8) (7 : Fin 8) (2 : Fin 8) (2 : Fin 3) 0 t := by
  have hd : ∀ {j : Fin 8}, Foll 8 (plc r 1 0 t j).1 → j ≠ 0 ∧ j ≠ 7 := fun h => late_follₕ (by rw [← ex]; exact h)
  have e34 : ∀ {k : Fin 8}, k ≠ 0 ∧ k ≠ 7 → k ≠ 2 → tgt r 1 0 t k = plc r 1 0 t k → k = 3 ∨ k = 4 := fun {k} hk k2 h => by
    rw [ex, ey] at h
    have h := congrArg Prod.snd h
    rw [late_tgtₕ hk, late_ownₕ hk k2] at h
    by_contra hh
    push Not at hh
    rcases late_restₕ hk hh.1 hh.2 with e | e
    · rw [row_ofₕ.1 e] at h; norm_num at h
    · rw [row_ofₕ.2.1 e] at h; norm_num at h
  refine ⟨?_, by show (2 : Fin 3) = hueₕ 0; decide, fun k k2 hf hc => ?_, ?_, fun k hk k2 => ?_, fun k hk => .inl ?_, fun k k2 hf h => late_firstₕ ex ey (e34 (hd hf) k2 h), fun k k2 hf h => ?_, ?_, .inr ⟨?_, ?_, ?_⟩⟩
  · rw [ex]; exact in_halfₕ sideL (.inr (.inl rfl))
  · rw [ex]
    have hc : hueₐ k = 2 := (hueₐ_ne k2).trans hc
    exact two_closest (of_two (hd hf) hc)
  · show -(1 / 4) ≤ (plc r 1 0 t 2).2 - row 0 (rk (palette hueₕ) 2) ∧ (plc r 1 0 t 2).2 ≤ row 0 (rk (palette hueₕ) 2)
    rw [ex, rank2ₕ, row_3]
    show -(1 / 4) ≤ (-(7 / 2) : ℝ) - (0 - 7 / 2) ∧ (-(7 / 2) : ℝ) ≤ 0 - 7 / 2
    norm_num
  · have hk := (mem_half.1 hk).1
    show (plc r 1 0 t k).2 = rowOf hueₕ 0 k
    have := late_ownₕ (hd hk) k2
    rw [ex]; exact this
  · have hj := hd (mem_half.1 hk).1
    rw [ex] at hk
    show (plc r 1 0 t k).2 = rowOf hueₕ 0 k
    rw [ex]
    exact late_ownₕ hj (by rcases halfRₕ hk with rfl | rfl | rfl <;> decide)
  · have hj := hd hf
    have ne : k ≠ 3 ∧ k ≠ 4 := ⟨fun e => h (by subst e; rw [ex, ey]; exact still_three), fun e => h (by subst e; rw [ex, ey]; exact still_four)⟩
    rw [ex, ey, late_tgtₕ hj, late_ownₕ hj k2]
    rcases late_restₕ hj ne.1 ne.2 with e | e
    · rw [row_ofₕ.1 e]; norm_num
    · rw [row_ofₕ.2.1 e]; norm_num
  · refine ⟨(4 : Fin 8), by rw [ex]; exact in_halfₕ sideR (.inr (.inr rfl)), by rw [ex, ey]; exact still_four, (6 : Fin 8), by rw [ex]; exact in_halfₕ sideR (.inl rfl), ?_⟩
    rw [ex]
    show |(5 / 2 : ℝ) - 7 / 2| < |(1 / 2 : ℝ) - 7 / 2|
    rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num
  · show (2 : Fin 3) ≠ hueₕ 2; decide
  · show 3 / 4 ≤ |(plc r 1 0 t 2).2 - rowOf hueₕ 0 2|
    rw [ex, row_ofₕ.2.1 (by decide)]
    show (3 / 4 : ℝ) ≤ |-(7 / 2) - -(5 / 2)|
    rw [abs_of_neg (by norm_num)]; norm_num
  · exact ⟨(3 : Fin 8), by rw [ex]; exact in_halfₕ sideL (.inr (.inr rfl)), (by decide : (3 : Fin 8) ≠ 2), by rw [ex, ey]; exact still_three⟩

/-! ## 11. The state is reached from rest -/

/-- The run up to the last look. -/
theorem to_lastₕ {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ firstₕ first_cellsₕ) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, Nowₕ (vis (r.state s))) ∧
    r.Looks t 2 ∧ vis (r.state t) = (lateₕ, lateₕ') ∧ (vis (r.state (t + 1))).2 2 = (-(3 / 2), -(15 / 4)) := by
  obtain ⟨r, N, g, ok, m⟩ := half_twoₕ hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 2) (d := (-(3 / 2), -(15 / 4))) odd8 hues_threeₕ g m still_two look_lastₕ
    (cell_2 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.1.2.1 (cells_st ends_B) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by
    rw [vt']
    exact (st_foll (L := BL) (R := BR) (h₁ := -(7 / 2)) (h₂ := -(15 / 4)) (h₃ := -(7 / 2)) (h₄ := -(7 / 2)) (h₅ := -(7 / 2)) (h₆ := -(7 / 2))).1.2.1⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact .last

/-- **The second case of `HomeState` occurs**: eight robots, three colours, every least move `0 < δ ≤ 1/50`.  There is an admitted run from idle robots in a frame, `RestRooted` at time `0`, in the class `HomeLed`,
and a time `t` with: the start is not over up to `t`; the first last step is at `t`; at `t` the leaders are on their base columns with their targets, follower `2` is called, and it reads the colour of the
leaders, which is not its own, and the level `0`; C1 and `HomeState` hold, and `HomeState` in its second case.  So `HomeLedLeft` holds from `0` to every `T ≥ t`. -/
theorem second_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ firstₕ first_cellsₕ) (t : ℕ),
    (EAdmitted (axesAt δ) (SevenNotRich.team five8 hueₕ each_twiceₕ firstₕ first_cellsₕ).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (points firstₕ)) ∧
      (plc r 1 0 0 = firstₕ ∧ tgt r 1 0 0 = firstₕ) ∧ SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    ((∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ LastStep r 1 0 s) ∧ LastStep r 1 0 t) ∧
    ((palette hueₕ).card = 3 ∧ HomeLed r 1 0 (7 / 2) (-(7 / 2)) 7 0) ∧ (plc r 1 0 t = lateₕ ∧ tgt r 1 0 t = lateₕ') ∧
    (SevenLooseCut.Called r 1 0 t 2 ∧ tgt r 1 0 (t + 1) 2 = (-(3 / 2), -(15 / 4)) ∧ Views hueₕ (plc r 1 0 t) 2 2 0) ∧
    (C1 r 1 0 0 t ∧ HomeState r 1 0 (-(7 / 2)) (7 / 2) 0 7 2 (2 : Fin 3) 0 t ∧ (2 : Fin 3) ≠ hueₕ 2) ∧ ∀ T, t ≤ T → HomeLedLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := to_lastₕ hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 hues_threeₕ hδ hr
  have hF := (framed_points five8 first_cellsₕ).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 2 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, Nowₕ (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = lateₕ := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = lateₕ' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 2 = (-(3 / 2), -(15 / 4)) := (congrArg (fun q => q.2 2) (V (t + 1) htN)).trans vt'
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads late_cellsₕ)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or late_cellsₕ h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => now_openₕ (nw s h)
  have e0 : plc r 1 0 0 = firstₕ := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = firstₕ := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => no_lastₕ (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show firstₕ 7 = _ from st_ends.2, offs_pt sideR]; linarith, by rw [show firstₕ 0 = _ from st_ends.1, offs_pt sideL]; linarith⟩
  have K := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  have home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases lead_or late_cellsₕ hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have C : SevenLooseCut.Called r 1 0 t 2 := by
    refine ⟨by rw [xt]; exact late_innerₕ.2 (by decide), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : (-(15 / 4) : ℝ) = -(7 / 2) := congrArg Prod.snd h
    norm_num at h
  have hL : LastStep r 1 0 t := .inl ⟨2, C, fun β p hp => (home β p hp).1⟩
  have inn : ∀ {f : Fin 8}, f ≠ 0 ∧ f ≠ 7 → SevenLastManyEightCast.IsFol r 1 0 f := fun {f} hf => by
    show Inner 8 (plc r 1 0 0 f).1
    rw [e0]; exact (fol_iff five8 first_cellsₕ).1 (fol8.2 hf)
  have led : HomeLed r 1 0 (7 / 2) (-(7 / 2)) 7 0 := by
    refine ⟨⟨(4 : Fin 8), inn (by decide), ?_, by show hueₕ 4 = hueₕ 7; decide⟩, (3 : Fin 8), inn (by decide), ?_, by show hueₕ 3 = hueₕ 0; decide⟩
    · rw [e0]; show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num
    · rw [e0]; show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num
  have vw : Views hueₕ (plc r 1 0 t) 2 2 0 := by rw [xt]; exact late_viewsₕ
  have hS := late_stateₕ xt yt
  exact ⟨r, t, ⟨hr, D, hF, ⟨e0, f0⟩, K⟩, ⟨no, nl, hL⟩, ⟨cardₕ, led⟩, ⟨xt, yt⟩, ⟨C, zt, vw⟩, ⟨late_C1ₕ xt yt, hS, by decide⟩,
    fun T hT => ⟨t, Nat.zero_le t, hT, hL, fun v _ h => nl v h, home, 2, 2, 0, C, vw, late_C1ₕ xt yt, .inr hS⟩⟩

end reached

end SevenLastManyEightHomeState

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
