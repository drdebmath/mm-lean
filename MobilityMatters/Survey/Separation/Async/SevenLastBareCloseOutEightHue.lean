module

public import MobilityMatters.Survey.Separation.Async.SevenLastBareCloseOutEightOff

@[expose] public section

/-!
# Even teams: `BareCloseOutEightOffRest`, old targets, and a look that takes the other colour

Hub task 8151, after 8136 (`SevenLastBareCloseOutEightOff.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: a smaller residual, a condition on one state, and what it takes out does not occur at a first last step.  No item of the task is done in full: item (1), the
look that takes the other colour, is treated only for a follower of the half of `l`, and there up to the states of result 4; item (2), `n = 8` with the own colour, is reduced to `BareCloseOutEightOffAll`; no run is given (item 3); case (d) is not closed (item 4).

**The state.**  At the first last step `t` after a rest both leaders are exactly on their base columns `b` (of `l`) and `b'` (of `l'`), the target of `l'` is outside, and `X` is a level that is read at `t`.  The row of a colour is `X - 3/2` for the first and `X - 5/2` for
the second one.  The half of a leader is the set of the followers nearer to its base.  Robots do not know their colour, they conclude it from the view, so a robot can take the other one.

## Results

1. **Old targets in the half of `l'`** (`bareCloseOutEightHue_past`), any number of colours, any robot that looks, even `n ≥ 8`: `BareCloseOutEightHueStill`.  A follower rests if some nearer one is at most `1/4` under its row for `X`.  And if all of this half are, all rest;
   or all but the closest one `ν` rest at one height, and `l'` is not above it.
2. **The new residual** `BareCloseOutEightHueRest` is `BareCloseOutEightOffRest` with `BareCloseOutEightHueStill`, a condition on the places and targets at `t`.  At a first last step the two are the same (`bareCloseOutEightHue_of`).  So `BareCloseOutEightRest` and
   `BareClose` are over in time or in the new residual (`over_or_bareCloseOutEightHueRest`, `over_or_bareCloseOutEightHueClose`).
3. **The half of `l'` rests** (`BareCloseOutEightHueStill.rests`), two colours, even `n ≥ 8`, if the robot that looks takes its own colour, or is a follower of the half of `l`.
4. **So three kinds are left** (`BareCloseOutEightHueRest.kinds`), two colours, even `n ≥ 8`:
   * the robot that looks takes its own colour, and then `BareCloseOutEightOffAll`: `l'` and its half have the second colour, and `BareCloseOutLeftHeld`, or `n = 8`, `l` has the second colour, its half only the first, and `l'` is above `X - 7/4`;
   * a follower `i` of the half of `l` takes the other colour, and then the same, but for the colour of `i` in the last case (`BareCloseOutEightHueAll`);
   * `BareCloseOutEightHueStrange`: a follower of the half of `l'`, or a leader, takes the other colour.
   In the first two kinds no follower of the half of `l'` has an old target, so the first case of `BareCloseOutEightOffRest.free_eight`, and those of `.early` and `.late` with old targets, do not occur there.
5. **For `n ≥ 10`** (`BareCloseOutEightHueRest.ten`) the first two kinds have `BareCloseOutLeftHeld`.

**What is smaller.**  `BareCloseOutEightHueRest` is contained in `BareCloseOutEightOffRest` (`BareCloseOutEightHueRest.old`) and `BareCloseOutEightHueClose` in `BareCloseOutEightOffClose` (`BareCloseOutEightHueClose.old`).  What they take out does not occur at a first last
step, by 1.  No state in the difference is given.  Results 3 to 5 are necessary conditions for the residual, with the hypotheses of the table, not further residuals.

## Why

* **After a call of `f` the leader stays high over each nearer follower** (`bareCloseOutEightHue_far`).  At the call the nearer ones are at the level or on their rows, and so more than `3/4` under the leader at a row.  This lasts, and if such a
  one is at `t` at most `1/4` under its row for `R`, the leader is at `R - 7/12` or higher.  But `l'` is at `X - 3/4` or lower.  So only the closest one can have been called.
* **If `ν` was called** (`bareCloseOutEightHue_near`), the others were all at the level of that call, for on a row they would keep the leader high; and from then on the leader does not rise above this level.
* **Then the others of the half are not free** (`BareCloseOutEightHueStill.rests`): they are at one height, so of one colour, and a free one would be a pair with another, with `l'` more than `1/2` above it (`BareCloseOutEightRest.others`).  So they are two, the closest ones
  of the colours of the two leaders.  Both leaders have this colour, and `ν` and the half of `l` have the other one, exactly on their rows, which is the lowest row.  `OutLeft.few` excludes two such followers.

## Status table

*Flow* is `F : Flow` (the events of one half in numbers).  *Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Open* is `O : Opn … T` (*Duo*, a frame at the start, not over up to `T`), with *Now*
`ht : t ≤ T`.  *Eight* is `n8 : 8 ≤ n`.  *Two* is `card` (exactly two colours).  *Frame* is `hF`.  *Low* is `hH : Low` and `hN : H + 6 κ + 9 + 2 δ/α ≤ N δ/α`, `κ` the number of colours; *Bounds* is *Low* and `hJ : H + 8 κ + 10 ≤ J δ/α`.  *Home* is `home`, `home'` (both
leaders on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Sink* is `sink` (at `t` no target of a follower is above its place).  *Past* is `P : Past` (from the last rest to `t`).  *Team* is `tm : Team` at `t`.  *Late* is `hE` or `hE'`, the epochs
`SevenLooseReturn.outEpochs N` from `t` to `T`.  *Seen* is `S : BareCloseOutEightHueSeen` for `i`.  *Old* is `L : BareCloseOutEightOffRest`, *Rest* is `L : BareCloseOutEightHueRest`.

| Statement | Hypotheses | Status |
|---|---|---|
| `bareCloseOutEightHue_floor` | *Flow*, `hq` (`q` in the half), `h0`, `h1` (times), `dn : Down` (`q` and its leader at `x`), `hv`, `hv'` (the leader and its target at `R - 7/12` or higher at `x`), `last` (`q` at most `1/4` under its row at `t`) | PROVED, numbers |
| **`bareCloseOutEightHue_far`** | *Flow*, `hf`, `hq`, `hκ` (`q` nearer than `f`), `h0`, `h1`, `K : Cal` (`f` is called at `x`), `last` | PROVED, numbers |
| `bareCloseOutEightHue_still` | *Flow*, `hf`, `no` (`f` is never called), `h0`, `h1` | PROVED, numbers |
| **`bareCloseOutEightHue_near`** | *Flow*, `low` (the leader under `R - 7/12` at `t`), `rows` (each at most `1/4` under its row), `hq`, `qν` (`q` is not the closest one), `h0`, `h1`, `K : Cal` (`ν` is called at `x`) | PROVED, numbers |
| **`bareCloseOutEightHue_past`** | *Past*, *Open*, *Eight*, *Low*, *Late*, `low` (`l'` under `X - 7/12`) | PROVED, the state at `t`, any colours |
| `bareCloseOutEightHue_kinds` | *Duo*, *Two*, *Read* | PROVED, one state |
| `bareCloseOutEightHue_true` | `S : BareCloseOutEightOffTrue`, *Team*, *Two*, `hi` (`i` in the half of `l`) | PROVED, one state |
| `BareCloseOutEightHueSeen.exact` | *Seen*, *Duo*, `ji : j ≠ i`, `hj` (`j` is a follower), `h1`, `h2` (no leader has its colour) | PROVED, one state |
| **`BareCloseOutEightHueStill.rests`** | `K : BareCloseOutEightHueStill`, *Old*, *Duo*, *Team*, *Eight*, *Two*, *Seen*, *Sink* | PROVED, one state |
| **`BareCloseOutEightHueSeen.all`** | *Seen*, *Old*, *Open*, *Eight*, *Now*, *Two*, *Home*, *Read*, *Sink*, `rest` (the half of `l'` rests) | PROVED, the state at `t` |
| `BareCloseOutEightHueRest.old` | `h : BareCloseOutEightHueRest` | PROVED: `BareCloseOutEightOffRest` |
| **`bareCloseOutEightHue_of`** | *Old*, *Past*, *Open*, *Eight*, *Low*, *Late* | PROVED: `BareCloseOutEightHueRest`, any colours |
| **`BareCloseOutEightHueRest.kinds`** | *Rest*, *Open*, *Eight*, *Now*, *Two*, *Home*, *Read*, *Sink* | PROVED, the state at `t` |
| **`BareCloseOutEightHueRest.ten`** | the same, with `n10 : 10 ≤ n` for *Eight* | PROVED, the state at `t` |
| **`over_or_bareCloseOutEightHueRest`** | *Past*, *Duo*, *Eight*, *Frame*, *Bounds*, *Home*, `L : BareCloseOutEightRest`, `hE` (`SevenLastHomeOutBack.outEpochs`), *Late* | PROVED: over in time or `BareCloseOutEightHueRest`, any colours; `BareCloseOutEightHueRest` is OPEN |
| `BareCloseOutEightHueClose.old` | `h : BareCloseOutEightHueClose` | PROVED: `BareCloseOutEightOffClose` |
| **`over_or_bareCloseOutEightHueClose`** | *Duo*, *Eight*, *Frame*, *Bounds*, *Two*, `h : BareClose` up to `T₁`, `hE` (`bareCloseOutEpochs` and `SevenLooseReturn.outEpochs N`) from `T₁` to `T` | PROVED: over in time or `BareCloseOutEightHueClose`, which is OPEN |
| `BareCloseOutEightHueStill`, `BareCloseOutEightHueSeen`, `BareCloseOutEightHueStrange`, `BareCloseOutEightHueAll`, `BareCloseOutEightHueRest`, `BareCloseOutEightHueClose` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`n = 8` is not closed**, and no other `n` is.  Left are, in the residual:
  * **`BareCloseOutEightHueStrange`**: a follower of the half of `l'`, or a leader, takes the other colour.  Known are only `BareCloseOutEightHueStill`, `bareCloseOutEightOff_bound`, `BareCloseOutEightOffRest.first` and what 8121 says;
  * **`BareCloseOutLeftHeld`** with `l'` and its whole half of the second colour and at rest;
  * **`n = 8`, `l` and `l'` and the half of `l'` of the second colour, the half of `l` of the first one** (but perhaps the robot `i` that looks), `l'` above `X - 7/4`.
* **Whether an admitted run reaches the residual** (item 3), or that none does; and a state in `BareCloseOutEightRest` that is not in `BareCloseOutEightOffRest`.
* **Item (4), case (d), `BareCloseOutEightSecond`, `n ≥ 14`**: by result 5 `BareCloseOutLeftHeld` and `BareCloseOutEightHueStrange` are left.
* **The statement from a start** is not composed here.
* **Three or more colours**: results 3 to 5 and the statement on `BareClose` in 2 are for two colours.
* **Starts** that are not `RestRooted`, or with a leader outside.
* **The number of epochs** is not sharp.
* **`n = 4` and `n = 6`, odd teams, what comes after `Over`, and the headline row.**

## Source

[Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, Theorem 2 and its program, pp. 186-189: the bases p. 187; the rows, the signals and the last signals p. 188.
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

namespace SevenLastBareCloseOutEightHue

/-! ## 1. One half in numbers -/

section numbers

open SevenLooseHalves (Kept Under le_mix')
open SevenLastHomeInside (Flow Cal Move Signs)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f q : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {R z' : ℝ}

/-- **The leader stays high over a follower on its row**: `q` is more than `3/4` under the leader and its target at `x`, and at `t` it is at most `1/4` under its row for `R`.  Each level that the leader reads after `x` puts `q` on its row, so it is `R - 1/4` or
higher, and the leader is at `R - 7/12` or higher. -/
theorem bareCloseOutEightHue_floor (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (h0 : s₀ ≤ x) (dn : SevenLastHomeInside.Down y v v' q x) (hv : R - 7 / 12 ≤ v x) (hv' : R - 7 / 12 ≤ v' x) (last : R - ρ q - 1 / 4 ≤ y t q)
    {w : ℕ} (h1 : x ≤ w) : w ≤ t → SevenLastHomeInside.Down y v v' q w ∧ R - 7 / 12 ≤ v w ∧ R - 7 / 12 ≤ v' w := by
  induction w, h1 using Nat.le_induction with
  | base => exact fun _ => ⟨dn, hv, hv'⟩
  | succ w h1 ih =>
    intro h2
    obtain ⟨dn, a1, a2⟩ := ih (by omega)
    have dn' := F.down_next hq (by omega) (by omega) dn
    rcases F.lead w (by omega) (by omega) with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, m⟩
    · exact ⟨dn', by rw [e4]; exact le_mix' b0 b1 a1 a2, by rw [e2]; exact a2⟩
    refine ⟨dn', by rw [e2]; exact a1, ?_⟩
    rcases m with ⟨-, e⟩ | ⟨X, g, hg, s, s', s0, s1, s0', s1', ⟨-, a3⟩, ⟨-, a4⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
    · rw [e]; exact a1
    · obtain ⟨n1, -⟩ := F.ray_near hg (X := X) s0 s1
      obtain ⟨-, n4⟩ := F.ray_near hg (X := X) s0' s1'
      have an := F.anti hq (by omega : s₀ ≤ w) (by omega : w ≤ t) le_rfl
      rcases all q hq with h5 | h5
      · linarith [dn.1]
      · linarith
    · rw [e]; exact a1
    · linarith [e q (F.sub hq), dn.1]

/-- **After a call of `f` the leader stays high over each nearer follower**: if a nearer one `q` is at `t` at most `1/4` under its row for `R`, the leader is at `R - 7/12` or higher. -/
theorem bareCloseOutEightHue_far (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (hq : q ∈ H) (hκ : κ q < κ f) (h0 : s₀ ≤ x) (h1 : x ≤ t) (K : Cal H ρ κ M C S f (y x) (P x) (v x) z')
    (last : R - ρ q - 1 / 4 ≤ y t q) : R - 7 / 12 ≤ v t := by
  obtain ⟨X, k, k1, k2, e1, e2, -, near, -, -⟩ := K
  have fν : f ≠ ν := fun h => by
    subst h
    by_cases h : q = f
    · rw [h] at hκ; exact lt_irrefl _ hκ
    · exact lt_asymm hκ (F.min q hq h)
  obtain ⟨a1, a2, a3⟩ := F.at_call hf fν h0 h1 k1 k2 e1 e2 near
  have an := F.anti hq h0 h1 le_rfl
  have e3 := near q hq hκ
  exact (bareCloseOutEightHue_floor F hq h0 (a3 q hq e3) (by linarith) (by linarith) last h1 le_rfl).2.1

/-- A follower that is never called rests all the time. -/
theorem bareCloseOutEightHue_still (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (no : ∀ x z', s₀ ≤ x → x < t → ¬ Cal H ρ κ M C S f (y x) (P x) (v x) z') {w : ℕ} (h0 : s₀ ≤ w) (h1 : w ≤ t) :
    y w f = y s₀ f ∧ z w f = y s₀ f :=
  F.still hf le_rfl h0 (F.root.2 f hf) h1 fun x h2 h3 => (F.foll x h2 (by omega) f hf).resolve_right (no x _ h2 (by omega))

/-- **A half in which only the closest follower `ν` was called**: `v t` is under `R - 7/12`, and at `t` each follower is at most `1/4` under its row for `R`.  Then the others never moved; and if `ν` was called, they are all at one height, and the leader is not above it. -/
theorem bareCloseOutEightHue_near (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (low : v t < R - 7 / 12) (rows : ∀ g ∈ H, R - ρ g - 1 / 4 ≤ y t g) (hq : q ∈ H) (qν : q ≠ ν) (h0 : s₀ ≤ x) (h1 : x < t)
    (K : Cal H ρ κ M C S ν (y x) (P x) (v x) z') : ∃ X, v t ≤ X ∧ ∀ g ∈ H, g ≠ ν → y t g = X ∧ z t g = X := by
  have still : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ t → y w g = y s₀ g ∧ z w g = y s₀ g := fun g hg gν w h2 h3 =>
    bareCloseOutEightHue_still F hg (fun u z' h4 h5 C => absurd (bareCloseOutEightHue_far F hg F.mem (F.min g hg gν) h4 h5.le C (rows ν F.mem)) (not_le.2 low)) h2 h3
  obtain ⟨X, k, k1, k2, e1, e2, oth, -, -, -⟩ := K
  have S1 := F.sg.third F.mem k1 k2
  have S0 := (F.sg.pos ν F.mem k k1 k2).2.1
  -- where the leader goes at the call
  have way : (∀ g ∈ H, g ≠ ν → y x g = X → v' x ≤ X) ∧ ∀ g ∈ H, g ≠ ν → y x g = X - ρ g → X - 1 / 3 ≤ v' x := by
    rcases F.leg h0 h1.le with ⟨⟨-, h⟩, -, -⟩ | ⟨w₀, w1, w2, ⟨-, h3⟩, mv, wy⟩
    · exact ⟨fun _ _ _ _ => by rw [h]; linarith, fun _ _ _ _ => by rw [h]; linarith⟩
    obtain ⟨γ, g0, g1, -, h4, -⟩ := wy x w2.le le_rfl
    have same : ∀ g ∈ H, g ≠ ν → y w₀ g = y x g := fun g hg gν => (still g hg gν w₀ w1 (by omega)).1.trans (still g hg gν x h0 h1.le).1.symm
    rcases mv with ⟨-, e⟩ | ⟨X', g', hg', s, s', s0, s1, s0', s1', ⟨-, a3⟩, ⟨-, a4⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, e, un⟩
    · rw [e, sub_self, mul_zero, add_zero] at h4
      exact ⟨fun _ _ _ _ => by linarith, fun _ _ _ _ => by linarith⟩
    · obtain ⟨n1, n2⟩ := F.ray_near hg' (X := X') s0 s1
      obtain ⟨n3, n4⟩ := F.ray_near hg' (X := X') s0' s1'
      have up : v x ≤ X' := by rw [h4]; nlinarith [mul_nonneg g0 (by linarith : 0 ≤ X' - v' x), mul_nonneg (sub_nonneg.2 g1) (by linarith : 0 ≤ X' - v w₀)]
      have dn : X' - 1 / 3 ≤ v x := by rw [h4]; exact le_mix' g0 g1 (by linarith) (by linarith)
      refine ⟨fun g hg gν h5 => ?_, fun g hg gν h5 => ?_⟩
      · have r := (F.sg.nums hg).2.2.2
        rcases all g hg with h6 | h6 <;> rw [same g hg gν, h5] at h6 <;> linarith
      · have r := (F.sg.nums hg).2.2.2
        rcases all g hg with h6 | h6 <;> rw [same g hg gν, h5] at h6 <;> linarith
    · rw [e, sub_self, mul_zero, add_zero] at h4
      exact ⟨fun _ _ _ _ => by linarith, fun _ _ _ _ => by linarith⟩
    · have h5 : v' x ≤ v x := by rw [h4]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 e)]
      have h6 : v x ≤ v w₀ := by rw [h4]; nlinarith [mul_nonneg g0 (sub_nonneg.2 e)]
      refine ⟨fun _ _ _ _ => by linarith, fun g hg gν h7 => ?_⟩
      have r := (F.sg.nums hg).2.2.2
      have := un g (F.sub hg)
      rw [same g hg gν, h7] at this
      linarith
  by_cases on : ∃ g ∈ H, g ≠ ν ∧ y x g = X - ρ g
  · exfalso
    obtain ⟨g, hg, gν, h2⟩ := on
    have r := (F.sg.nums hg).2.2.2
    have h3 := way.2 g hg gν h2
    have an := F.anti hg h0 h1.le le_rfl
    have := rows g hg
    exact absurd (bareCloseOutEightHue_floor F hg h0 ⟨by linarith, by linarith⟩ (by linarith) (by linarith) this h1.le le_rfl).2.1 (not_le.2 low)
  have at' : ∀ g ∈ H, g ≠ ν → y x g = X := fun g hg gν => (oth g hg gν).resolve_right fun h => on ⟨g, hg, gν, h⟩
  have cst : ∀ g ∈ H, g ≠ ν → ∀ w, x ≤ w → w ≤ t → y w g = X ∧ z w g = X := fun g hg gν w h2 h3 => by
    have h4 := still g hg gν w (by omega) h3
    rw [← (still g hg gν x h0 h1.le).1, at' g hg gν] at h4
    exact h4
  have key : ∀ w, x ≤ w → w ≤ t → v w ≤ X ∧ v' w ≤ X := fun w h2 => by
    induction w, h2 using Nat.le_induction with
    | base => exact fun _ => ⟨by linarith, way.1 q hq qν (at' q hq qν)⟩
    | succ w h2 ih =>
      intro h3
      obtain ⟨a1, a2⟩ := ih (by omega)
      rcases F.lead w (by omega) (by omega) with ⟨⟨-, e3⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e3⟩, -, m⟩
      · refine ⟨?_, by rw [e3]; exact a2⟩
        rw [e4]; nlinarith [mul_nonneg b0 (sub_nonneg.2 a2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
      refine ⟨by rw [e3]; exact a1, ?_⟩
      rcases m with ⟨-, e⟩ | ⟨X', g', hg', s, s', s0, s1, s0', s1', ⟨-, a3⟩, ⟨-, a4⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · rw [e]; exact a1
      · obtain ⟨-, n2⟩ := F.ray_near hg' (X := X') s0 s1
        obtain ⟨n3, -⟩ := F.ray_near hg' (X := X') s0' s1'
        have r := (F.sg.nums hq).2.2.2
        rcases all q hq with h6 | h6 <;> rw [(cst q hq qν w h2 (by omega)).1] at h6 <;> linarith
      · rw [e]; exact a1
      · linarith
  exact ⟨X, (key t h1.le le_rfl).1, fun g hg gν => cst g hg gν t h1.le le_rfl⟩

end numbers

open SevenSpan (plc tgt)
open SevenSeenService (halfOf mem_half)
open SevenLastFalls (Views)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenRowGroups (offs_base)
open SevenLastHomeStrip (Reads Free)
open SevenLastHomeWide (Nearest)
open SevenLastHomeJoin (OnRow)
open SevenLastHomeInRest (Past)
open SevenLastJoined (Stop Astray)
open SevenLastOutsideOld (RestRooted)
open SevenLastBareAstray (BareClose)
open SevenLastManyLeader (closest_one)
open SevenLastBareCloseOut
open SevenLastBareCloseOutLeft
open SevenLastBareCloseOutEight
open SevenLastBareCloseJoin (bareCloseJoin_near)
open SevenLastBareCloseOutEightOff
open SevenSeenInside (seenBy)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k : Fin w.1.n} {s s₀ t T T₁ N J : ℕ} {H X : ℝ}

/-! ## 2. Old targets at a first last step -/

/-- **Old targets in the half of `l'`**, a condition on places and targets at one time.  `far`: a follower `f` of this half rests if some nearer one is at most `1/4` under its row for `X`.  `near`: if every follower of this half is at most `1/4` under its row, all of
them rest; or all but the closest one `ν` rest at one height, and `l'` is not above it. -/
structure BareCloseOutEightHueStill (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  far : ∀ f ∈ halfOf (plc r α c t) b', ∀ g ∈ halfOf (plc r α c t) b', |(plc r α c t g).1 - b'| < |(plc r α c t f).1 - b'| → rowOf w.1.col X g - 1 / 4 ≤ (plc r α c t g).2 → (tgt r α c t f).2 = (plc r α c t f).2
  near : (∀ g ∈ halfOf (plc r α c t) b', rowOf w.1.col X g - 1 / 4 ≤ (plc r α c t g).2) → (∀ f ∈ halfOf (plc r α c t) b', (tgt r α c t f).2 = (plc r α c t f).2) ∨
    ∃ ν ∈ halfOf (plc r α c t) b', (∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → |(plc r α c t ν).1 - b'| < |(plc r α c t g).1 - b'|) ∧
      ∃ Z, (plc r α c t l').2 ≤ Z ∧ ∀ g ∈ halfOf (plc r α c t) b', g ≠ ν → (plc r α c t g).2 = Z ∧ (tgt r α c t g).2 = Z

/-- **At a first last step the old targets are `BareCloseOutEightHueStill`**, any number of colours, even `n ≥ 8`, if `l'` is more than `7/12` under `X`.  Nothing is asked of the robot that looks at `t`. -/
theorem bareCloseOutEightHue_past (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (low : (plc r α c t l').2 < X - 7 / 12) : BareCloseOutEightHueStill r α c b' l' X t := by
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex (P.team D le_rfl P.le) (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have tm := P.team D P.le le_rfl
  have tm₀ := P.team D le_rfl P.le
  have col : ∀ {j}, Foll w.1.n (plc r α c t j).1 → (plc r α c t j).1 = (plc r α c s₀ j).1 := fun h => (D.column s₀ (inner_of tm h)).symm
  have half : ∀ {j}, j ∈ halfOf (plc r α c t) b' ↔ j ∈ halfOf (plc r α c s₀) b' := fun {j} => (SevenSeenService.same_half tm tm₀).trans mem_half.symm
  have far : ∀ {j}, j ∈ halfOf (plc r α c t) b' → SevenSeenService.far (plc r α c s₀) b' j = |(plc r α c t j).1 - b'| := fun {j} h => by
    show |(plc r α c s₀ j).1 - b'| = _; rw [col (mem_half.1 h).1]
  have row : ∀ j, X - SevenSeenService.below w.1.col j = rowOf w.1.col X j := fun j => rfl
  refine ⟨fun f hf g hg nr hr => ?_, fun rows => ?_⟩
  · have hf₀ := half.1 hf
    have h := bareCloseOutEightHue_still F hf₀ (fun u z' h4 h5 C => absurd (bareCloseOutEightHue_far (R := X) F hf₀ (half.1 hg) (by rw [far hf, far hg]; exact nr) h4 h5.le C (by rw [row]; exact hr)) (not_le.2 low)) P.le le_rfl
    exact h.2.trans h.1.symm
  · by_cases K : ∃ x z', s₀ ≤ x ∧ x < t ∧ SevenLastHomeInside.Cal (halfOf (plc r α c s₀) b') (SevenSeenService.below w.1.col) (SevenSeenService.far (plc r α c s₀) b') (palette w.1.col).card
        (SevenLastHomeInside.ptC (plc r α c s₀) w.1.col b') (SevenLastHomeInside.ptS (plc r α c s₀) w.1.col b') ν (fun g => (plc r α c x g).2) (-offs b' (plc r α c x l').1) (plc r α c x l').2 z'
    · right
      obtain ⟨x, z', h0, h1, K⟩ := K
      obtain ⟨Z, h2, h3⟩ := bareCloseOutEightHue_near (R := X) F low (fun g hg => by rw [row]; exact rows g (half.2 hg)) hq.1 hq.2 h0 h1 K
      refine ⟨ν, half.2 V.mem, fun g hg gν => ?_, Z, h2, fun g hg gν => h3 g (half.1 hg) gν⟩
      rw [← far hg, ← far (half.2 V.mem)]
      exact V.min g (half.1 hg) gν
    · left
      intro f hf
      have hf₀ := half.1 hf
      by_cases fν : f = ν
      · subst fν
        have h := bareCloseOutEightHue_still F hf₀ (fun u z' h4 h5 C => K ⟨u, z', h4, h5, C⟩) P.le le_rfl
        exact h.2.trans h.1.symm
      · have h := bareCloseOutEightHue_still F hf₀ (fun u z' h4 h5 C => absurd (bareCloseOutEightHue_far (R := X) F hf₀ V.mem (V.min f hf₀ fν) h4 h5.le C (by rw [row]; exact rows ν (half.2 V.mem))) (not_le.2 low)) P.le le_rfl
        exact h.2.trans h.1.symm

/-! ## 3. The state that a look shows -/

/-- **All followers but `i` are shown as in a final view**, a condition on one state: within `1/4` of their rows, and off them only as the closest one, among all but `i`, of the colour of a leader; `i` is in the half of `l`, at `X - 11/4` or higher,
and if it has the second colour and no leader has it, at `X - 5/2` or higher. -/
structure BareCloseOutEightHueSeen (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (X : ℝ) (t : ℕ) (i : Fin w.1.n) : Prop where
  mem : i ∈ halfOf (plc r α c t) b
  high : X - 11 / 4 ≤ (plc r α c t i).2
  self : rk (palette w.1.col) (w.1.col i) = 2 → X - 5 / 2 ≤ (plc r α c t i).2 ∨ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col i = w.1.col p
  near : ∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4
  off : ∀ j, j ≠ i → Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧ w.1.col j = w.1.col p ∧
    ∀ k, k ≠ i → Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col p → |(plc r α c t j).1 - β| ≤ |(plc r α c t k).1 - β|

/-- **The robot that looks at `t` takes the other colour, and is a follower of the half of `l'` or a leader.** -/
def BareCloseOutEightHueStrange (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (X : ℝ) (t : ℕ) : Prop :=
  (∃ i ∈ halfOf (plc r α c t) b', r.Looks t i ∧ ∃ a, a ≠ w.1.col i ∧ Views w.1.col (plc r α c t) i a X) ∨
    ∃ β p a, Leads (plc r α c t) β p ∧ r.Looks t p ∧ a ∈ palette w.1.col ∧ a ≠ w.1.col p ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X

/-- **Each look is one of three kinds**, two colours: the robot takes its own colour; or it is `BareCloseOutEightHueStrange`; or it is a follower of the half of `l` and takes the other colour, and then the state is `BareCloseOutEightHueSeen`. -/
theorem bareCloseOutEightHue_kinds (D : Duo r α c e b b' l l') (card : (palette w.1.col).card = 2) (R : Reads r α c t X) :
    BareCloseOutEightOffTrue r α c t X ∨ BareCloseOutEightHueStrange r α c b' X t ∨ ∃ i, r.Looks t i ∧ (∃ a, a ≠ w.1.col i ∧ Views w.1.col (plc r α c t) i a X) ∧ BareCloseOutEightHueSeen r α c b X t i := by
  rcases R with ⟨i, a, hi, V⟩ | ⟨β, p, a, hp, hl, ha, hF⟩
  · by_cases hc : a = w.1.col i
    · subst hc; exact .inl (.inl ⟨i, hi, V⟩)
    by_cases ow : Own b' (plc r α c t i).1
    · exact .inr (.inl (.inl ⟨i, mem_half.2 ⟨hi.1.foll, ow⟩, hi.2.1, a, hc, V⟩))
    refine .inr (.inr ⟨i, hi.2.1, ⟨a, hc, V⟩, mem_half.2 ⟨hi.1.foll, (SevenLastCaseOne.half_own D _).resolve_right ow⟩, ?_, fun i2 => .inl ?_, fun j ji hj => (V.others j ji hj.foll).1, fun j ji hj h0 => ?_⟩)
    · have h1 := (abs_le.1 V.own.1).1
      have a2 : (rk (palette w.1.col) a : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette w.1.col) a).trans card.le
      unfold row at h1
      linarith
    · have h1 := (abs_le.1 V.own.1).1
      have h2 := rk_pos V.mem
      have h3 := rk_le (palette w.1.col) a
      have a1 : rk (palette w.1.col) a = 1 := by
        by_contra h4
        exact hc (SevenLastFalls.rk_close V.mem (mem_palette _ _) (by rw [i2, show rk (palette w.1.col) a = 2 by omega]; simp))
      unfold row at h1
      rw [a1] at h1
      push_cast at h1
      linarith
    · obtain ⟨β, p, hp, hpc, -, cl, -⟩ := (V.others j ji hj.foll).2 h0
      exact ⟨β, p, hp, hpc.symm, fun k ki hk kc => cl k ki hk.foll (kc.trans hpc)⟩
  · by_cases hc : a = w.1.col p
    · subst hc; exact .inl (.inr ⟨β, p, hp, hl, hF⟩)
    · exact .inr (.inl (.inr ⟨β, p, a, hp, hl, ha, hc, hF⟩))

/-- With the own colour the state is `BareCloseOutEightHueSeen` for each follower of the half of `l`. -/
theorem bareCloseOutEightHue_true (S : BareCloseOutEightOffTrue r α c t X) (tm : Team (plc r α c t) w.1.col e) (card : (palette w.1.col).card = 2) (hi : i ∈ halfOf (plc r α c t) b) : BareCloseOutEightHueSeen r α c b X t i := by
  have ii := inner_of tm (mem_half.1 hi).1
  refine ⟨hi, ?_, fun i2 => ?_, fun j _ hj => (S.off hj).1, fun j _ hj h0 => ?_⟩
  · have h1 := (abs_le.1 (S.off ii).1).1
    have a2 : (rk (palette w.1.col) (w.1.col i) : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette w.1.col) (w.1.col i)).trans card.le
    unfold gap rowOf row at h1
    linarith
  · by_cases h0 : gap w.1.col (plc r α c t) X i = 0
    · left
      unfold gap rowOf row at h0
      rw [i2] at h0
      push_cast at h0
      linarith
    · obtain ⟨β, p, hp, hn, -⟩ := (S.off ii).2 h0
      exact .inr ⟨β, p, hp, hn.1⟩
  · obtain ⟨β, p, hp, hn, -⟩ := (S.off hj).2 h0
    exact ⟨β, p, hp, hn.1, fun k _ hk kc => hn.2 k hk kc⟩

/-- A follower whose colour no leader has is free, and in `BareCloseOutEightHueSeen` it is exactly on its row. -/
theorem BareCloseOutEightHueSeen.exact (S : BareCloseOutEightHueSeen r α c b X t i) (D : Duo r α c e b b' l l') (ji : j ≠ i) (hj : Inner w.1.n (plc r α c t j).1) (h1 : w.1.col j ≠ w.1.col l) (h2 : w.1.col j ≠ w.1.col l') :
    OnRow r α c b b' l l' X t j := by
  refine ⟨⟨hj, fun h => h1 h.1, fun h => h2 h.1⟩, ?_⟩
  by_contra h0
  obtain ⟨β, p, hp, hc, -⟩ := S.off j ji hj h0
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h1 hc, h2 hc]

/-! ## 4. The half of `l'` rests -/

/-- **No old target in the half of `l'`**, two colours, even `n ≥ 8`, a statement on one state: in `BareCloseOutEightOffRest` with `BareCloseOutEightHueStill` and `BareCloseOutEightHueSeen`, the whole half of `l'` rests. -/
theorem BareCloseOutEightHueStill.rests (K : BareCloseOutEightHueStill r α c b' l' X t) (L : BareCloseOutEightOffRest r α c b b' l l' X t) (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n)
    (card : (palette w.1.col).card = 2) (S : BareCloseOutEightHueSeen r α c b X t i) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) :
    ∀ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 = (plc r α c t j).2 := by
  have inn : ∀ {β j}, j ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t j).1 := fun hj => inner_of tm (mem_half.1 hj).1
  have apart : ∀ {j}, j ∈ halfOf (plc r α c t) b' → ¬ Own b (plc r α c t j).1 := fun {j} hj h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hj).1) h (mem_half.1 hj).2)
  have ni : ∀ {j}, j ∈ halfOf (plc r α c t) b' → j ≠ i := fun hj h => apart hj (h ▸ (mem_half.1 S.mem).2)
  have rank : ∀ j, rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := fun j => by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  have hue : ∀ {j k}, rk (palette w.1.col) (w.1.col j) = rk (palette w.1.col) (w.1.col k) → w.1.col j = w.1.col k := fun {j k} h =>
    SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [h]; simp)
  have floor : ∀ {j}, Inner w.1.n (plc r α c t j).1 → X - 11 / 4 ≤ (plc r α c t j).2 := fun {j} hj => by
    by_cases ji : j = i
    · rw [ji]; exact S.high
    have h1 := (abs_le.1 (S.near j ji hj)).1
    have h2 : (rk (palette w.1.col) (w.1.col j) : ℝ) ≤ 2 := by exact_mod_cast (rk_le (palette w.1.col) (w.1.col j)).trans card.le
    unfold gap rowOf row at h1
    linarith
  rcases K.near fun g hg => by have := (abs_le.1 (S.near g (ni hg) (inn hg))).1; unfold gap at this; linarith with h | ⟨ν, hν, cl, Z, hZ, all⟩
  · exact h
  exfalso
  have three : 3 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
  have three' : 3 ≤ (halfOf (plc r α c t) b).card := bareCloseOut_half tm D.even (by omega) (D.lead t).1
  obtain ⟨f, hf, g, hg, fg⟩ := Finset.one_lt_card.1 (by have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := ν); omega : 1 < ((halfOf (plc r α c t) b').erase ν).card)
  obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨gν, hg⟩ := Finset.mem_erase.1 hg
  have hc : w.1.col f = w.1.col g := by
    by_contra ne
    have h1 := abs_le.1 (S.near f (ni hf) (inn hf))
    have h2 := abs_le.1 (S.near g (ni hg) (inn hg))
    have h3 := SevenLastBareAstray.bare_rank_gap (mem_palette w.1.col f) (mem_palette w.1.col g) ne
    unfold gap rowOf row at h1 h2
    rw [(all f hf fν).1] at h1
    rw [(all g hg gν).1] at h2
    rcases le_abs.1 h3 with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- neither of them is free: they would be a pair, and `l'` is not above it
  have bound : ∀ {f g}, f ∈ halfOf (plc r α c t) b' → g ∈ halfOf (plc r α c t) b' → f ≠ ν → g ≠ ν → f ≠ g → w.1.col f = w.1.col g → Nearest (plc r α c t) w.1.col b l f ∨ Nearest (plc r α c t) w.1.col b' l' f := fun {f g} hf hg fν gν fg hc => by
    by_contra no
    push Not at no
    have h1 := (L.old.others sink (h := Z) (f := f) (g := g) ⟨fg, ⟨inn hf, no.1, no.2⟩, inn hg, (mem_half.1 hf).2, (mem_half.1 hg).2, hc, all f hf fν, by rw [(all g hg gν).1, (all g hg gν).2]; norm_num⟩).1
    linarith
  have both : ∃ x ∈ halfOf (plc r α c t) b', ∃ y ∈ halfOf (plc r α c t) b', y ≠ ν ∧ w.1.col x = w.1.col y ∧ (plc r α c t x).2 = Z ∧ Nearest (plc r α c t) w.1.col b l x ∧ Nearest (plc r α c t) w.1.col b' l' y := by
    have uni : ∀ {β p}, Base w.1.n β → Nearest (plc r α c t) w.1.col β p f → Nearest (plc r α c t) w.1.col β p g → False := fun hb h1 h2 =>
      fg (closest_one tm D.even hb (inn hf).foll (inn hg).foll (h1.2 g (inn hg) h2.1) (h2.2 f (inn hf) h1.1))
    rcases bound hf hg fν gν fg hc with h1 | h1 <;> rcases bound hg hf gν fν fg.symm hc.symm with h2 | h2
    · exact (uni (D.lead t).1 h1 h2).elim
    · exact ⟨f, hf, g, hg, gν, hc, (all f hf fν).1, h1, h2⟩
    · exact ⟨g, hg, f, hf, fν, hc.symm, (all g hg gν).1, h2, h1⟩
    · exact (uni (D.lead' t).1 h1 h2).elim
  obtain ⟨x, hx, y, hy, yν, xy, xZ, xn, yn⟩ := both
  have ll : w.1.col l = w.1.col l' := xn.1.symm.trans (xy.trans yn.1)
  -- so both leaders have the colour of these two, and `ν` and the half of `l` have the other one
  have νc : w.1.col ν ≠ w.1.col l' := fun h => absurd (yn.2 ν (inn hν) h) (not_le.2 (cl y hy yν))
  obtain ⟨k, hk, ki⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) b).card) i
  have kc : w.1.col k ≠ w.1.col l := fun h =>
    absurd (xn.2 k (inn hk) h) (not_le.2 (bareCloseJoin_near D.even (D.lead t).1 (tm.onCol (mem_half.1 hk).1) (mem_half.1 hk).2 (apart hx)))
  have x1 : rk (palette w.1.col) (w.1.col x) = 1 := (rank x).resolve_right fun h => by
    have h1 := (abs_le.1 (S.near x (ni hx) (inn hx))).2
    obtain ⟨g₀, i0, d0⟩ := L.old.left.1.1.old.old.deep
    have h2 := floor i0
    unfold gap rowOf row at h1
    rw [h, xZ] at h1
    push_cast at h1
    linarith
  have two : ∀ {j}, w.1.col j ≠ w.1.col l → rk (palette w.1.col) (w.1.col j) = 2 := fun {j} h => (rank j).resolve_left fun h1 => h ((hue (h1.trans x1.symm)).trans xn.1)
  have o1 := S.exact D (ni hν) (inn hν) (ll ▸ νc) νc
  have o2 := S.exact D ki (inn hk) kc (ll ▸ kc)
  -- the row of the second colour is not above any follower
  have low : ∀ j, w.1.col j ≠ w.1.col l → ∀ q, Inner w.1.n (plc r α c t q).1 → rowOf w.1.col X j ≤ (plc r α c t q).2 := fun j hj q hq => by
    have ej : rowOf w.1.col X j = X - 5 / 2 := by unfold rowOf row; rw [two hj]; push_cast; ring
    rw [ej]
    by_cases qi : q = i
    · rw [qi]
      have ic : w.1.col i ≠ w.1.col l := fun h =>
        absurd (xn.2 i (inn S.mem) h) (not_le.2 (bareCloseJoin_near D.even (D.lead t).1 (tm.onCol (mem_half.1 S.mem).1) (mem_half.1 S.mem).2 (apart hx)))
      rcases S.self (two ic) with h | ⟨β, p, hp, hpc⟩
      · exact h
      · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [absurd hpc ic, absurd hpc (ll ▸ ic)]
    by_cases qc : w.1.col q = w.1.col l
    · have h1 := (abs_le.1 (S.near q qi hq)).1
      unfold gap rowOf row at h1
      rw [qc, ← xn.1, x1] at h1
      push_cast at h1
      linarith
    · have h1 := sub_eq_zero.1 (S.exact D qi hq qc (ll ▸ qc)).2
      have h2 : rowOf w.1.col X q = X - 5 / 2 := by unfold rowOf row; rw [two qc]; push_cast; ring
      linarith
  refine L.old.left.1.1.old.old.few ⟨ν, k, fun h => apart hν (h ▸ (mem_half.1 hk).2), ?_⟩
  rintro q (rfl | rfl)
  · exact ⟨o1, .inl (low _ (ll ▸ νc))⟩
  · exact ⟨o2, .inl (low _ kc)⟩

/-- **What is left if the half of `l'` rests**, a condition on one state: `BareCloseOutEightOffAll`, but the robot `i` of the half of `l` is left out in the last case. -/
def BareCloseOutEightHueAll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∀ j ∈ halfOf (plc r α c t) b', rk (palette w.1.col) (w.1.col j) = 2) ∧ rk (palette w.1.col) (w.1.col l') = 2 ∧
    ((∃ f ∈ halfOf (plc r α c t) b', BareCloseOutLeftHeld r α c b' l l' f (X - 5 / 2) t) ∨
      (w.1.n = 8 ∧ rk (palette w.1.col) (w.1.col l) = 2 ∧ (∀ j ∈ halfOf (plc r α c t) b, j ≠ i → rk (palette w.1.col) (w.1.col j) = 1) ∧ X - 7 / 4 < (plc r α c t l').2))

/-- **The half of `l'` at rest**, two colours, even `n ≥ 8`, in the state `BareCloseOutEightHueSeen`: `BareCloseOutEightHueAll`.  This is `BareCloseOutEightOffRest.all` also for a robot of the half of `l` that takes the other colour. -/
theorem BareCloseOutEightHueSeen.all (S : BareCloseOutEightHueSeen r α c b X t i) (L : BareCloseOutEightOffRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (card : (palette w.1.col).card = 2)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2)
    (rest : ∀ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 = (plc r α c t j).2) : BareCloseOutEightHueAll r α c b b' l l' i X t := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  have inn : ∀ {β j}, j ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t j).1 := fun hj => inner_of tm (mem_half.1 hj).1
  have apart : ∀ {j}, j ∈ halfOf (plc r α c t) b' → ¬ Own b (plc r α c t j).1 := fun {j} hj h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hj).1) h (mem_half.1 hj).2)
  have ni : ∀ {j}, j ∈ halfOf (plc r α c t) b' → j ≠ i := fun hj h => apart hj (h ▸ (mem_half.1 S.mem).2)
  have rank : ∀ j, rk (palette w.1.col) (w.1.col j) = 1 ∨ rk (palette w.1.col) (w.1.col j) = 2 := fun j => by
    have h1 := rk_pos (mem_palette w.1.col j)
    have h2 := rk_le (palette w.1.col) (w.1.col j)
    omega
  have hue : ∀ {j k}, rk (palette w.1.col) (w.1.col j) = rk (palette w.1.col) (w.1.col k) → w.1.col j = w.1.col k := fun {j k} h =>
    SevenLastFalls.rk_close (mem_palette _ _) (mem_palette _ _) (by rw [h]; simp)
  have near : ∀ {j}, j ∈ halfOf (plc r α c t) b' → |(plc r α c t j).2 - (X - (rk (palette w.1.col) (w.1.col j) + 1 / 2))| ≤ 1 / 4 := fun hj => S.near _ (ni hj) (inn hj)
  -- the closest one to a base, among all but `i`, of the colour of a leader
  obtain ⟨C, hC⟩ : ∃ C : ℝ → Fin w.1.n → Fin w.1.n → Prop, C = fun β p j => w.1.col j = w.1.col p ∧ ∀ k, k ≠ i → Inner w.1.n (plc r α c t k).1 → w.1.col k = w.1.col p → |(plc r α c t j).1 - β| ≤ |(plc r α c t k).1 - β| := ⟨_, rfl⟩
  have good : ∀ j ∈ halfOf (plc r α c t) b', OnRow r α c b b' l l' X t j ∨ C b l j ∨ C b' l' j := fun j hj => by
    by_contra no
    push Not at no
    obtain ⟨n1, n2, n3⟩ := no
    rw [hC] at n2 n3
    refine n1 ⟨⟨inn hj, fun h => n2 ⟨h.1, fun k _ hk kc => h.2 k hk kc⟩, fun h => n3 ⟨h.1, fun k _ hk kc => h.2 k hk kc⟩⟩, ?_⟩
    by_contra h0
    obtain ⟨β, p, hp, hc, cl⟩ := S.off j (ni hj) (inn hj) h0
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [n2 ⟨hc, cl⟩, n3 ⟨hc, cl⟩]
  have one : ∀ {β p}, Base w.1.n β → ((halfOf (plc r α c t) b').filter (C β p)).card ≤ 1 := fun {β p} hb => Finset.card_le_one.2 fun x hx y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hy
    rw [hC] at h2 h4
    exact closest_one tm D.even hb (inn h1).foll (inn h3).foll (h2.2 y (ni h3) (inn h3) h4.1) (h4.2 x (ni h1) (inn h1) h2.1)
  have three : 3 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
  have c1 := one (p := l) (D.lead t).1
  have c2 := one (p := l') (D.lead' t).1
  have cnt : (halfOf (plc r α c t) b').card ≤ ((halfOf (plc r α c t) b').filter (OnRow r α c b b' l l' X t)).card + ((halfOf (plc r α c t) b').filter (C b l)).card + ((halfOf (plc r α c t) b').filter (C b' l')).card := by
    refine (Finset.card_le_card (t := (halfOf (plc r α c t) b').filter (OnRow r α c b b' l l' X t) ∪ (halfOf (plc r α c t) b').filter (C b l) ∪ (halfOf (plc r α c t) b').filter (C b' l')) fun j hj => ?_).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases good j hj with h | h | h
    exacts [.inl (.inl ⟨hj, h⟩), .inl (.inr ⟨hj, h⟩), .inr ⟨hj, h⟩]
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < ((halfOf (plc r α c t) b').filter (OnRow r α c b b' l l' X t)).card)
  obtain ⟨zA, F, z0⟩ := Finset.mem_filter.1 hz
  have ow := (mem_half.1 zA).2
  have ez : (plc r α c t z).2 = row X (rk (palette w.1.col) (w.1.col z)) := sub_eq_zero.1 z0
  obtain ⟨g, gA, gz⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) b').card) z
  have pair : w.1.col g = w.1.col z → BareCloseOutEightPair r α c b b' l l' z g (row X (rk (palette w.1.col) (w.1.col z))) t := fun hc => by
    have h1 : |(plc r α c t g).2 - row X (rk (palette w.1.col) (w.1.col g))| ≤ 1 / 4 := near gA
    rw [hc] at h1
    exact ⟨gz.symm, F, inn gA, ow, (mem_half.1 gA).2, hc.symm, ⟨ez, (rest z zA).trans ez⟩, h1, by rw [rest g gA]; exact h1⟩
  rcases rank z with rz | rz
  · exfalso
    have hc : w.1.col g = w.1.col z := by
      by_contra ne
      have h1 := (L.first sink F ow rz (rest z zA) (inn gA) (mem_half.1 gA).2).2 ne
      have h2 := (abs_le.1 (near gA)).2
      rw [(rank g).resolve_left fun h => ne (hue (h.trans rz.symm))] at h2
      rw [ez, rz] at h1
      unfold row at h1; push_cast at h1 h2; linarith
    have := L.old.second O n8 ht home home' R sink (pair hc) rfl
    omega
  have eh : row X (rk (palette w.1.col) (w.1.col z)) = X - 5 / 2 := by rw [rz]; unfold row; push_cast; ring
  have two : ∀ j ∈ halfOf (plc r α c t) b', rk (palette w.1.col) (w.1.col j) = 2 := fun j hj => (rank j).resolve_left fun h1 => by
    have h2 := (abs_le.1 (near hj)).1
    rw [h1] at h2
    push_cast at h2
    rw [eh] at ez
    refine L.old.left.1.2 ⟨z, j, F, ow, rest z zA, inn hj, fun h => by rw [h, rz] at h1; omega, .inr ⟨(mem_half.1 hj).2, by rw [ez]; linarith, by rw [ez, rest j hj]; linarith⟩⟩
  have B := L.old.held O n8 ht home home' R sink (pair (hue ((two g gA).trans rz.symm))) rfl
  rw [eh] at B
  rcases le_or_gt (plc r α c t l').2 (X - 5 / 2 + 3 / 4) with up | up
  · exact ⟨two, by rw [(B up).second]; exact rz, .inl ⟨z, zA, B up⟩⟩
  -- `l'` is high: at most one follower of the half is free and on its row
  have few : ((halfOf (plc r α c t) b').filter (OnRow r α c b b' l l' X t)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    by_contra xy
    refine L.old.left.1.1.old.old.few ⟨x, y, xy, ?_⟩
    have key : ∀ q ∈ (halfOf (plc r α c t) b').filter (OnRow r α c b b' l l' X t), OnRow r α c b b' l l' X t q ∧ rowOf w.1.col X q + 3 / 4 < (plc r α c t l').2 := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      refine ⟨h2, ?_⟩
      unfold rowOf row; rw [two q h1]; push_cast; linarith
    rintro q (rfl | rfl)
    · exact ⟨(key _ hx).1, .inr (key _ hx).2⟩
    · exact ⟨(key _ hy).1, .inr (key _ hy).2⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < ((halfOf (plc r α c t) b').filter (C b l)).card)
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < ((halfOf (plc r α c t) b').filter (C b' l')).card)
  obtain ⟨xA, xn⟩ := Finset.mem_filter.1 hx
  obtain ⟨yA, yn⟩ := Finset.mem_filter.1 hy
  rw [hC] at xn yn
  refine ⟨two, by rw [← yn.1]; exact two y yA, .inr ⟨?_, by rw [← xn.1]; exact two x xA, fun j hj ji => ?_, by linarith⟩⟩
  · by_contra n0
    have n10 : 10 ≤ w.1.n := by
      obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 D.even
      omega
    have : 4 ≤ (halfOf (plc r α c t) b').card := bareCloseOut_half tm D.even (by omega) (D.lead' t).1
    omega
  · refine (rank j).resolve_right fun h3 => ?_
    exact absurd (xn.2 j ji (inn hj) ((hue (h3.trans (two x xA).symm)).trans xn.1)) (not_le.2 (bareCloseJoin_near D.even (D.lead t).1 (tm.onCol (mem_half.1 hj).1) (mem_half.1 hj).2 (apart xA)))

/-! ## 5. The residual -/

/-- **The residual of this file, a condition on the state at `t` alone**: `BareCloseOutEightOffRest`, and the old targets of the half of `l'` are `BareCloseOutEightHueStill`. -/
def BareCloseOutEightHueRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  BareCloseOutEightOffRest r α c b b' l l' X t ∧ BareCloseOutEightHueStill r α c b' l' X t

/-- It is contained in `BareCloseOutEightOffRest`. -/
theorem BareCloseOutEightHueRest.old (h : BareCloseOutEightHueRest r α c b b' l l' X t) : BareCloseOutEightOffRest r α c b b' l l' X t := h.1

/-- **What it takes out does not occur**: at a first last step `BareCloseOutEightOffRest` is `BareCloseOutEightHueRest`, any number of colours, even `n ≥ 8`. -/
theorem bareCloseOutEightHue_of (L : BareCloseOutEightOffRest r α c b b' l l' X t) (P : Past r α c b b' l l' s₀ t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) : BareCloseOutEightHueRest r α c b b' l l' X t :=
  ⟨L, bareCloseOutEightHue_past P O n8 hH hN hE (by linarith [L.old.left.1.1.old.old.low])⟩

/-- **The residual at a first last step**, two colours, every even `n ≥ 8`.  The robot that looks takes its own colour, and then `BareCloseOutEightOffAll`; or it is a follower `i` of the half of `l` and takes the other colour, and then `BareCloseOutEightHueAll`;
or it is `BareCloseOutEightHueStrange`: it takes the other colour and is a follower of the half of `l'` or a leader.  In the first two cases the whole half of `l'` rests. -/
theorem BareCloseOutEightHueRest.kinds (L : BareCloseOutEightHueRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (ht : t ≤ T) (card : (palette w.1.col).card = 2) (home : (plc r α c t l).1 = b)
    (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) :
    BareCloseOutEightHueStrange r α c b' X t ∨ ((∀ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 = (plc r α c t j).2) ∧
      ((BareCloseOutEightOffTrue r α c t X ∧ BareCloseOutEightOffAll r α c b b' l l' X t) ∨
        ∃ i ∈ halfOf (plc r α c t) b, r.Looks t i ∧ (∃ a, a ≠ w.1.col i ∧ Views w.1.col (plc r α c t) i a X) ∧ BareCloseOutEightHueAll r α c b b' l l' i X t)) := by
  have D := O.duo
  have tm := SevenLastMono.team_in D (by rw [home, offs_base D.b0] : offs b (plc r α c t l).1 ≤ 0) (by rw [home', offs_base D.b0'] : offs b' (plc r α c t l').1 ≤ 0)
  rcases bareCloseOutEightHue_kinds D card R with S | h | ⟨i, hl, V, S⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by omega) (bareCloseOut_half (k := 3) tm D.even (by omega) (D.lead t).1))
    have rest := L.2.rests L.1 D tm n8 card (bareCloseOutEightHue_true S tm card hi) sink
    exact .inr ⟨rest, .inl ⟨S, L.1.all O n8 ht card home home' S sink rest⟩⟩
  · exact .inl h
  · have rest := L.2.rests L.1 D tm n8 card S sink
    exact .inr ⟨rest, .inr ⟨i, S.mem, hl, V, S.all L.1 O n8 ht card home home' R sink rest⟩⟩

/-- **With ten robots or more**, two colours, in the residual: `BareCloseOutEightHueStrange`; or the whole half of `l'` rests, it and `l'` have the second colour, and `BareCloseOutLeftHeld` holds for one of its followers at `X - 5/2`. -/
theorem BareCloseOutEightHueRest.ten (L : BareCloseOutEightHueRest r α c b b' l l' X t) (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (ht : t ≤ T) (card : (palette w.1.col).card = 2) (home : (plc r α c t l).1 = b)
    (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (sink : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 ≤ (plc r α c t j).2) :
    BareCloseOutEightHueStrange r α c b' X t ∨ ((∀ j ∈ halfOf (plc r α c t) b', (tgt r α c t j).2 = (plc r α c t j).2 ∧ rk (palette w.1.col) (w.1.col j) = 2) ∧ rk (palette w.1.col) (w.1.col l') = 2 ∧
      ∃ f ∈ halfOf (plc r α c t) b', BareCloseOutLeftHeld r α c b' l l' f (X - 5 / 2) t) := by
  refine (L.kinds O (by omega) ht card home home' R sink).imp id fun ⟨rest, h⟩ => ?_
  rcases h with ⟨-, h1, h2, h3⟩ | ⟨i, -, -, -, h1, h2, h3⟩
  · exact ⟨fun j hj => ⟨rest j hj, h1 j hj⟩, h2, h3.resolve_right fun h => by omega⟩
  · exact ⟨fun j hj => ⟨rest j hj, h1 j hj⟩, h2, h3.resolve_right fun h => by omega⟩

/-- **`BareCloseOutEightRest` at a first last step leads in time to the end of the start, or it is `BareCloseOutEightHueRest`**, any number of colours, even `n ≥ 8`. -/
theorem over_or_bareCloseOutEightHueRest (P : Past r α c b b' l l' s₀ t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (L : BareCloseOutEightRest r α c b b' l l' X t)
    (hE : r.EpochsBetween (SevenLastHomeOutBack.outEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) t T) (hE' : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutEightHueRest r α c b b' l l' X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  exact (over_or_bareCloseOutEightOffRest D n8 hF hH hN hJ home home' L hE).imp id fun h => bareCloseOutEightHue_of h P O n8 hH hN hE'

/-! ## 6. What is left of `BareClose` -/

/-- **The residual of `BareClose`**: `BareCloseOutEightHueRest` for one of the leaders at the first last step `t`. -/
def BareCloseOutEightHueClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T₁ : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T₁ ∧ Stop r α c b b' l l' s₀ s t ∧ Astray r α c s₀ t ∧ ∃ X, Reads r α c t X ∧ (BareCloseOutEightHueRest r α c b b' l l' X t ∨ BareCloseOutEightHueRest r α c b' b l' l X t)

/-- It is contained in `BareCloseOutEightOffClose`. -/
theorem BareCloseOutEightHueClose.old (h : BareCloseOutEightHueClose r α c b b' l l' s T₁) : BareCloseOutEightOffClose r α c b b' l l' s T₁ := by
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := h
  exact ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => h.1) fun h => h.1⟩

/-- **`BareClose` leads in time to the end of the start, or it is `BareCloseOutEightHueClose`**, two colours, even `n ≥ 8`. -/
theorem over_or_bareCloseOutEightHueClose (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (h : BareClose r α c b b' l l' s T₁) (hE : r.EpochsBetween (bareCloseOutEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLooseReturn.outEpochs N) T₁ T) :
    (∃ v ≤ T, Over r α c v) ∨ BareCloseOutEightHueClose r α c b b' l l' s T₁ := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  obtain ⟨s₀, t, tT, S, A, X, R, h⟩ := (over_or_bareCloseOutEightOffClose D n8 hF hH hN hJ card h (epochs_fewer hE (Nat.le_add_right _ _))).resolve_left hO
  have E := epochs_earlier tT (epochs_fewer hE (Nat.le_add_left _ _))
  have K : RestRooted r α c b b' l l' s₀ := ⟨s₀, le_rfl, S.begins, S.rest, fun v h1 h2 => absurd h2 (not_lt.2 h1)⟩
  obtain ⟨s₁, P⟩ := Past.of O hH hN K (S.root.trans S.late) S.first E
  exact .inr ⟨s₀, t, tT, S, A, X, R, h.imp (fun h => bareCloseOutEightHue_of h P O n8 hH hN E) fun h => bareCloseOutEightHue_of h P.symm O.symm n8 hH.symm hN E⟩

end SevenLastBareCloseOutEightHue
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
