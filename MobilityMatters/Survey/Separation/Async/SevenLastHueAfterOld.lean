module

public import MobilityMatters.Survey.Separation.Async.SevenLastHueAfter

@[expose] public section

/-!
# Even teams, exactly three colours: the residual `HueAfterLeft` does not occur

Hub task 7858, after 7846 (`SevenLastHueAfter.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **All three items of the task are proved.**

`t` is the first last step after a rest, a follower `g` is called at `t`, and both leaders are on their base columns with their targets.  `X` is the level that `g` reads, and `Y` is the row of `g` under `X`.  A target is *old* if it is not
the place of the robot.  A follower is *foreign* if it has another colour than `g`.

## Results

1. **`OwnOld` does not occur** (`no_ownOld`): no follower of the colour of `g` that is on its row has an old target under it.
2. **`LeadOld` does not occur** (`no_leadOld`), none of its three alternatives: no leader is on the row `Y`, none has a target under `Y + 1`, and none has a target above `X`.
3. So **`HueAfterLeft` does not occur** (`no_hueAfterLeft`), and `HueSame` is always `Loaded` (`loaded_of`), from which the start is over in time (`SevenLastHueAfter.over_of_loaded`).
4. **The three joins without `HueAfterLeft`**, every even `n ≥ 8`: `over_or_eight`, `over_or_crowdEight`, `over_or_huesEight`.  What is left of case C is `EightLeft`, which has `n = 8`.
5. **Ten robots or more**: with three or more colours, a follower called at `t` and both leaders home, the start is over in time (`over_of_ten`).  From a rest, any palette, it is over in time, or `SevenLastBareJoin.BareLeft` holds
   (`over_or_bareTen`), the same residual as with two colours.

`HueSame` itself does occur: `SevenLastHueAfter.same_over` has a run with it, for `n = 10`.  So `loaded_of` is not empty.

## Why

By `BothLast` each half has exactly two foreign followers, the nearest one `ν` of the half and another one `q`.  They are on their rows under `X`, which are at `Y + 1` or higher, and their old targets are between `Y` and `Y + 1/4`.

* *Own followers* (`own_half`).  In each half only one follower beside `ν`, say `q₀`, can have been called for a wrong row (`SevenLastManyHues.lower_of_nearer`): the old target of any other one is not under its row by more than `ν` is under
  its own.  The target of `q` is `3/4` or more under its row, and `ν` is on its row, so `q₀ = q`.  A follower of the colour of `g` is neither `ν` nor `q`, so its old target is not under `Y`.
* *Leaders, low* (`lead_half`).  `q` was called while `ν` was on its row under the level of that call.  Then the leader, place and target, was more than `3/4` above `ν` (`Flow.at_call`), and this lasts (`Flow.down_on`).  At `t` the follower
  `ν` is at `Y + 1` or higher, so the leader and its target are above `Y + 7/4`.
* *Leaders, high* (`column_sinks`, `lead_under`).  A leader that is on its column with its target rests, or has just arrived, or dives; so its target is not above its place.  And the look of `g` is a call to a leader which is not on `Y`, so
  every leader is at `X` or on a row under it (`SevenLastHueAfter.look_set`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot),
`hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, `κ` the number of colours.  *Rooted* is `K : RestRooted` at `s`.  *First* is `st : s ≤ t`, `St : LastStep` at `t` and `first` (no last step from `s` on before `t`).
*Home* is `home`: all leaders and their targets are on the base columns at `t`; *Placed* is the part of it for the leaders alone.  *Root* is `R : SevenLastHueLeft.Root`: an open run up to `T`, `8 ≤ n`, `t ≤ T`, a rest at `s₀ ≤ t`, the events
of both halves from `s₀` to `t` (`Side`), no leader outside, and no target of a follower above its place at `t`.  *Reads* is `call` (`g` is called at `t`) and `V : Views` with the colour of `g` and `X`; *One* is `one` (not two colours outside
`offRows`); *Both* is `B : SevenLastHueLast.BothLast`.  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.  `L` is `statesEpochs + SevenLastManyEightRest.restEpochs + afterEpochs`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`no_ownOld`** (item 1 of the task) | Root, Reads, One, Both | PROVED, one state |
| **`no_leadOld`** (item 2 of the task) | Root, Home, Reads, One, Both | PROVED, one state |
| **`no_hueAfterLeft`** | Root, Home | PROVED, one state |
| **`loaded_of`** | Root, Home, `h : HueSame` | PROVED, one state |
| **`over_or_eight`** (item 3 of the task) | Duo, `8 ≤ n`, Bounds, Rooted, First, `many` (three or more colours), Home, `call` (a follower is called at `t`), Epochs: `L` from `s` | PROVED, over time; `EightLeft` is OPEN |
| **`over_or_crowdEight`** (item 3) | the same with `two : TwoPending` (two followers have old targets) in place of `many` | PROVED, over time; `CrowdEight` is OPEN |
| **`over_or_huesEight`** (item 3) | Duo, `8 ≤ n`, Bounds, Rooted, Epochs: `SevenLastBareJoin.bareEpochs + afterEpochs` from `s` | PROVED, over time; `HuesEight` is OPEN |
| **`over_of_ten`** | as `over_or_eight`, with `10 ≤ n` | PROVED, over time |
| **`over_or_bareTen`** | as `over_or_huesEight`, with `10 ≤ n` | PROVED, over time; `BareLeft` is OPEN |
| `own_half` | Root, Reads, One, Both, `hi` (`i` is in the half of `b'`), `hc` (it has the colour of `g`), `old` (an old target) | PROVED, one state |
| `lead_half` | Root, Reads, One, Both | PROVED, one state |
| `lead_sinks` | Root, `home` for the leader `l'` | PROVED, one state |
| `lead_under` | Root, Placed, Reads, Both, `high` (every leader is above `Y`) | PROVED, one state |
| `row_above` | Both, `hc` (another colour than `g`) | PROVED, one state |
| `column_sinks` | `F : Flow` (the events of one half in numbers), `s₀ ≤ t`, `p0`, `p1` (place and target on the column at `t`) | PROVED: numbers |
| `CrowdEight.crowd`, `HuesEight.hues` | the residuals are parts of those of 7846 | PROVED |
| `CrowdEight`, `HuesEight` | | DEFINED |

There is no computation behind any statement: no search and no simulation was run for this file.

**Not covered here.**

* **`EightLeft`**, C1 with `n = 8` and three or more colours, when none of the four states of `SevenLastManyEightRest.Ready` occurs in time (another task).
* **`StopLeft`**, any palette, as in `SevenLastBareJoin.lean`: `OutFar` and `InLess` (both leaders home, the target of one off its column) and `StepLeft` (a last step of a leader with two or more old targets of followers) (another task).
  `BareLeft` in `over_or_bareTen` is `StopLeft` at the first last step.
* It is not shown here that `EightLeft` or `StopLeft` occurs, nor that they are disjoint.
* `HueAfterLeft` at a time that is not the first last step after a rest, or with a leader or its target off the base column.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* The numbers of epochs are not claimed to be sharp.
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

namespace SevenLastHueAfterOld

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half below far)
open SevenLastPending (TwoHues)
open SevenLastTwoOld (offRows)
open SevenLastHueLeft (Root foreign mem_foreign)
open SevenLastHueLast (BothLast HueSame)
open SevenLastHueAfter (Loaded LeadOld OwnOld HueAfterLeft CrowdAfter HuesAfter afterEpochs look_set)
open SevenLooseInner (LastStep)
open SevenLastJoined (TwoPending Stop)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastBareJoin (StopLeft BareLeft bareEpochs)

/-! ## 1. A leader at rest on its column, in numbers -/

section numbers

open SevenLastHomeInside (Signs Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **A leader that is on its base column with its target has no target above its place**: the only move on the column is a dive. -/
theorem column_sinks (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (p0 : P t = 0) (p1 : P' t = 0) : v' t ≤ v t := by
  rcases F.leg st le_rfl with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, mv, way⟩
  · exact h.le
  obtain ⟨γ, g0, g1, e1, e2, -⟩ := way t w2.le le_rfl
  rw [p1] at mv
  rw [p0, p1] at e1
  rcases mv with ⟨-, h⟩ | ⟨X, g, hg, s, s', a0, -, a0', -, ⟨b1, -⟩, ⟨b3, -⟩, -, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [e2, h]; simp
  · have A0 := (F.sg.nums hg).1
    obtain rfl : s' = 0 := (mul_eq_zero.1 b3.symm).resolve_right A0.ne'
    have hs : 0 < s := by
      rcases h with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h (not_lt.2 a0)
      · exact h
    have hP : 0 < P w₀ := by rw [b1]; exact mul_pos hs A0
    have h1 : (1 - γ) * P w₀ = 0 := by linarith
    have h2 : γ = 1 := by
      have := (mul_eq_zero.1 h1).resolve_right hP.ne'
      linarith
    rw [e2, h2]; linarith
  · rw [e2, h]; simp
  · rw [e2]; nlinarith

end numbers

/-! ## 2. The first last step after a rest -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g i ν ν' : Fin w.1.n} {s₀ s t T N J : ℕ} {X H : ℝ}

/-- The rows of the other colours are one or more above the row of `g`, which has the last colour. -/
theorem row_above (B : BothLast r α c g X t) (hc : w.1.col i ≠ w.1.col g) : rowOf w.1.col X g + 1 ≤ rowOf w.1.col X i := by
  have last : rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card := B.last.trans B.three.symm
  have h1 : rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) (w.1.col g) := lt_of_le_of_ne (last ▸ rk_le _ _) fun e' => hc (rk_eq_of_mem (mem_palette _ i) (mem_palette _ g) e')
  have : (rk (palette w.1.col) (w.1.col i) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h1
  unfold rowOf row; linarith

/-- **In the half of `b'` no follower of the colour of `g` has a target under its row**: the one follower that may be sent to a wrong row, beside the nearest one, is of another colour. -/
theorem own_half (R : Root r α c b b' e l l' ν ν' s₀ t T) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (B : BothLast r α c g X t) (hi : i ∈ halfOf (plc r α c t) b') (hc : w.1.col i = w.1.col g)
    (old : tgt r α c t i ≠ plc r α c t i) : rowOf w.1.col X g ≤ (tgt r α c t i).2 := by
  have D := R.opn.duo
  have F := R.side'.flow
  obtain ⟨hν, q, hq, hqh, qν, -⟩ := SevenLastHueLast.pair R call V one (B.pair b' (D.lead' t).1).ge
  obtain ⟨q₀, W⟩ := SevenLastManyHues.lower_of_nearer (X := X) D R.side' R.team₀ R.team R.late R.still R.sink
  have hν' := R.half.1 F.mem
  have near : ∀ {j}, j ∈ halfOf (plc r α c t) b' → j ≠ ν' → far (plc r α c t) b' ν' < far (plc r α c t) b' j := fun {j} hj hne => by
    rw [R.far_eq F.mem, R.far_eq (R.half.2 hj)]; exact F.min j (R.half.2 hj) hne
  have ν0 := B.rows ν' hν
  have e0 : q = q₀ := by
    by_contra h
    have h1 := (W q hqh h (B.low q hq).1 ν' hν' (near hqh qν)).2
    rw [ν0] at h1
    linarith [(B.low q hq).2, row_above B (mem_foreign.1 hq).2]
  have h1 := (W i hi (fun h => (mem_foreign.1 hq).2 (by rw [e0, ← h, hc])) old ν' hν' (near hi fun h => (mem_foreign.1 hν).2 (by rw [← h, hc]))).2
  rw [ν0] at h1
  have h2 : rowOf w.1.col X i = rowOf w.1.col X g := by unfold rowOf; rw [hc]
  linarith

/-- **The leader of the half of `b'` is high, place and target**, since a follower beside the nearest one is pending there. -/
theorem lead_half (R : Root r α c b b' e l l' ν ν' s₀ t T) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (B : BothLast r α c g X t) :
    rowOf w.1.col X g + 7 / 4 < (plc r α c t l').2 ∧ rowOf w.1.col X g + 7 / 4 < (tgt r α c t l').2 := by
  have D := R.opn.duo
  have F := R.side'.flow
  obtain ⟨hν, q, hq, hqh, qν, -⟩ := SevenLastHueLast.pair R call V one (B.pair b' (D.lead' t).1).ge
  have hq' := R.half.2 hqh
  have pend : (tgt r α c t q).2 < (plc r α c t q).2 := by
    have h1 := B.rows q hq
    unfold gap at h1
    linarith [(B.low q hq).2, row_above B (mem_foreign.1 hq).2]
  obtain ⟨x, x0, x1, ⟨Y, k, k1, k2, e1, e2, -, near, -⟩, -⟩ := F.last hq' R.late le_rfl pend
  have h := F.down_on F.mem x0 x1.le ((F.at_call hq' qν x0 x1.le k1 k2 e1 e2 near).2.2 ν' F.mem (near ν' F.mem (F.min q hq' qν))) le_rfl
  obtain ⟨h1, h2⟩ : (plc r α c t ν').2 + 3 / 4 < (plc r α c t l').2 ∧ (plc r α c t ν').2 + 3 / 4 < (tgt r α c t l').2 := h
  have h3 := B.rows ν' hν
  unfold gap at h3
  have h4 := row_above B (mem_foreign.1 hν).2
  constructor <;> linarith

/-- The target of the leader `l'` is not above its place, if both are on the base column. -/
theorem lead_sinks (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : (plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b') : (tgt r α c t l').2 ≤ (plc r α c t l').2 := by
  have h0 : offs b' b' = 0 := offs_base R.opn.duo.b0'
  exact column_sinks R.side'.flow R.late (by show -offs b' (plc r α c t l').1 = 0; rw [home.1, h0, neg_zero]) (by show -offs b' (tgt r α c t l').1 = 0; rw [home.2, h0, neg_zero])

/-- **No follower of the colour of `g` is `OwnOld`.** -/
theorem no_ownOld (R : Root r α c b b' e l l' ν ν' s₀ t T) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (B : BothLast r α c g X t) : ¬ OwnOld r α c g X t := by
  rintro ⟨i, hi, hc, -, h1, -, h2⟩
  have old : tgt r α c t i ≠ plc r α c t i := fun h => by rw [h, h1] at h2; exact lt_irrefl _ h2
  rcases R.halves hi.foll with h | h
  · exact absurd h2 (not_lt.2 (own_half R.symm call V one B h hc old))
  · exact absurd h2 (not_lt.2 (own_half R call V one B h hc old))

/-- **No leader is above the level `X` that `g` reads**, if no leader is on the row of `g`: the look of `g` is a call, and then each leader is at `X` or on a row. -/
theorem lead_under (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (B : BothLast r α c g X t) (high : ∀ β p, Leads (plc r α c t) β p → rowOf w.1.col X g < (plc r α c t p).2) :
    ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ X := by
  have D := R.opn.duo
  have tm := R.team
  have hg := call.1
  obtain ⟨-, -, hT⟩ := D.look call.2.1
  intro β p hp
  rcases look_set tm D.even hg.foll hT home with h | ⟨a', X', V', γ, σ, -, -, hz, hs⟩
  · exact absurd h call.2.2
  -- a follower of another colour is off its row for no leader, so the level is `X`
  obtain ⟨f, hf⟩ : (foreign r α c g t).Nonempty := Finset.card_pos.1 (by rw [B.four]; norm_num)
  obtain ⟨f1, f2⟩ := mem_foreign.1 hf
  have h0 : gap w.1.col (plc r α c t) X' f = 0 := by
    by_contra h0
    obtain ⟨β₁, p₁, hp₁, hc, -⟩ := (V'.others f (fun h => f2 (by rw [h])) f1.foll).2 h0
    exact f2 (hc.symm.trans (B.both β₁ p₁ hp₁))
  obtain rfl : X' = X := by
    have h1 := B.rows f hf
    unfold gap rowOf row at h0 h1; linarith
  obtain rfl : a' = w.1.col g := by
    refine SevenLastFalls.rk_close V'.mem (mem_palette _ g) ?_
    obtain ⟨u1, u2⟩ := abs_le.1 V'.own.1
    obtain ⟨u3, u4⟩ := abs_le.1 V.own.1
    unfold row at u1 u2 u3 u4
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rcases hs with ⟨-, -, hSt⟩ | ⟨-, β₁, p₁, hp₁, -, hO, hcl⟩ | ⟨rfl, hs⟩
  · rcases hSt β p hp with h1 | ⟨m, -, -, h1⟩
    · exact h1.le
    · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      rw [h1]; unfold row; linarith
  · -- a half has at least three followers, two of them of other colours
    exfalso
    have h3 := SevenLateSignals.half_three tm D.even R.eight hp₁.1
    obtain ⟨j, hj, hjn⟩ : ∃ j ∈ halfOf (plc r α c t) β₁, j ∉ foreign r α c g t := by
      by_contra hno
      push Not at hno
      have := Finset.card_le_card (s := halfOf (plc r α c t) β₁) (t := foreign r α c g t ∩ halfOf (plc r α c t) β₁) fun j hj => Finset.mem_inter.2 ⟨hno j hj, hj⟩
      rw [B.pair β₁ hp₁.1] at this
      omega
    obtain ⟨j1, j2⟩ := mem_half.1 hj
    have jc : w.1.col j = w.1.col g := by_contra fun h => hjn (mem_foreign.2 ⟨inner_of tm j1, h⟩)
    exact absurd (hcl j (fun h => hO (h ▸ j2)) j1 jc) (not_le.2 (own_closer hp₁.1 (tm.onCol j1) j2 hO))
  · exfalso
    by_cases h0 : (plc r α c t g).2 - row X' (rk (palette w.1.col) (w.1.col g)) = 0
    · have h1 : (tgt r α c (t + 1) g).2 = (plc r α c t g).2 := by rw [hz, ← sub_eq_zero.1 h0]; ring
      have cy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
      have h3 := Settle.inner_at D.n5 cy (Settle.same_inner D.n5 (D.cells t) cy hg)
      exact call.2.2 (Prod.ext (h3.trans (Settle.inner_at D.n5 (D.cells t) hg).symm) h1)
    · obtain ⟨β₁, p₁, hp₁, -, -, hcl⟩ := V'.own.2 h0
      rcases hs with ⟨β₂, q₂, hq₂, hlt, -⟩ | hs
      · exact absurd (B.both β₂ q₂ hq₂) hlt.ne
      · exact absurd (hs β₁ p₁ hp₁ (B.both β₁ p₁ hp₁) hcl) (high β₁ p₁ hp₁).ne'

/-- **No leader is `LeadOld`**, none of its three alternatives. -/
theorem no_leadOld (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (B : BothLast r α c g X t) :
    ¬ LeadOld r α c g X t := by
  have D := R.opn.duo
  have high : ∀ β p, Leads (plc r α c t) β p → rowOf w.1.col X g + 7 / 4 < (plc r α c t p).2 ∧ rowOf w.1.col X g + 7 / 4 < (tgt r α c t p).2 := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact lead_half R.symm call V one B
    · exact lead_half R call V one B
  have sinks : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 := fun β p hp => by
    have h := home β p hp
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lead_sinks R.symm h
    · exact lead_sinks R h
  have under := lead_under R (fun β p hp => (home β p hp).1) call V B fun β p hp => by linarith [(high β p hp).1]
  rintro ⟨β, p, hp, h | h | h⟩
  · linarith [(high β p hp).1]
  · linarith [(high β p hp).2]
  · linarith [sinks β p hp, under β p hp]

/-- **`HueAfterLeft` does not occur** at the first last step after a rest with both leaders on their base columns. -/
theorem no_hueAfterLeft (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) : ¬ HueAfterLeft r α c t := by
  rintro ⟨g, X, ⟨call, V, one, -, B⟩, h | h⟩
  · exact no_leadOld R home call V one B h
  · exact no_ownOld R call V one B h

/-- **`HueSame` is always `Loaded`** there. -/
theorem loaded_of (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (h : HueSame r α c t) :
    ∃ a X, Loaded r α c a X t := (SevenLastHueAfter.loaded_or R home h).resolve_right (no_hueAfterLeft R home)

/-! ## 3. The joins without `HueAfterLeft` -/

/-- **From a rest, every even `n ≥ 8`, three or more colours**, a follower called at the first last step with both leaders home: the start is over in time, or `EightLeft`. -/
theorem over_or_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (many : 3 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ EightLeft r α c l l' s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  rcases SevenLastHueAfter.over_or_hueAfter D n8 hF hH hN hJ K st St first many home call hE with h | h | h
  · exact .inl h
  · obtain ⟨ν, ν', s₀, R⟩ := SevenLastHueLast.root_at ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩ n8 hH hN hJ K st St first home call (epochs_fewer hE (Nat.le_add_right _ _))
    exact absurd h (no_hueAfterLeft R home)
  · exact .inr h

/-- **Ten robots or more, three or more colours: the start is over in time**, if a follower is called at the first last step after a rest and both leaders are home. -/
theorem over_of_ten (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (many : 3 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N + afterEpochs J N) s T) :
    ∃ u ≤ T, Over r α c u :=
  (over_or_eight D (by omega) hF hH hN hJ K st St first many home call hE).resolve_right fun h => absurd h.1 (by omega)

/-- `SevenLastHueAfter.CrowdAfter` without `HueAfterLeft`: only `EightLeft`, with `n = 8`, and none of the four states of `Ready` in time. -/
structure CrowdEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (J N s T t : ℕ) : Prop where
  many : 3 ≤ (palette w.1.col).card
  two : TwoPending r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  call : ∃ g, SevenLooseCut.Called r α c t g
  eight : EightLeft r α c l l' s T
  calm : ∀ τ, r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) τ T → ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ

/-- It is part of `CrowdAfter`. -/
theorem CrowdEight.crowd (h : CrowdEight r α c b b' l l' J N s T t) : CrowdAfter r α c b b' l l' J N s T t := ⟨h.many, h.two, h.home, h.call, .inr ⟨h.eight, h.calm⟩⟩

/-- **`SevenLastHueAfter.over_or_crowdAfter` without `HueAfterLeft`**: over in time, or `CrowdEight`. -/
theorem over_or_crowdEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (two : TwoPending r α c t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ CrowdEight r α c b b' l l' J N s T t := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have h := (SevenLastHueAfter.over_or_crowdAfter D n8 hF hH hN hJ K st St first two home call hE).resolve_left hO
  obtain ⟨ν, ν', s₀, R⟩ := SevenLastHueLast.root_at ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩ n8 hH hN hJ K st St first home call (epochs_fewer hE (Nat.le_add_right _ _))
  obtain ⟨h1, h2⟩ := h.kind.resolve_left (no_hueAfterLeft R home)
  exact .inr ⟨h.many, two, home, call, h1, h2⟩

/-- `SevenLastHueAfter.HuesAfter` with `CrowdEight` in place of `CrowdAfter`. -/
def HuesEight (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ (StopLeft r α c e b b' l l' s₀ t ∨ CrowdEight r α c b b' l l' J N s T t)

/-- It is part of `HuesAfter`. -/
theorem HuesEight.hues (h : HuesEight r α c e b b' l l' J N s T) : HuesAfter r α c e b b' l l' J N s T := by
  obtain ⟨s₀, t, tT, S, h⟩ := h
  exact ⟨s₀, t, tT, S, h.imp_right CrowdEight.crowd⟩

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesEight` at the first last step. -/
theorem over_or_huesEight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HuesEight r α c e b b' l l' J N s T := by
  rcases SevenLastHueAfter.over_or_huesAfter D n8 hF hH hN hJ K hE with h | ⟨s₀, t, tT, S, h | C⟩
  · exact .inl h
  · exact .inr ⟨s₀, t, tT, S, .inl h⟩
  have crowd := over_or_crowdEight (t := t) (T := T) D n8 hF hH hN hJ K S.late S.step (fun v h1 h2 => S.first v (S.root.trans h1) h2) C.two C.home C.call
  unfold bareEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastJoined.joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N = L₂ at hE crowd
  generalize SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE
  generalize afterEpochs J N = L₄ at hE crowd
  exact (crowd (epochs_fewer hE (by omega))).imp_right fun h => ⟨s₀, t, tT, S, .inr h⟩

/-- **Ten robots or more, any palette, from a rest**: over in time, or `SevenLastBareJoin.BareLeft`, which is all that is left with two colours too.  Case C is gone. -/
theorem over_or_bareTen (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + afterEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareLeft r α c e b b' l l' s T :=
  (over_or_huesEight D (by omega) hF hH hN hJ K hE).imp_right fun ⟨s₀, t, tT, S, h⟩ => ⟨s₀, t, tT, S, h.resolve_right fun h => absurd h.eight.1 (by omega)⟩

end run

end SevenLastHueAfterOld
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
