module

public import MobilityMatters.Survey.Separation.Async.SevenLastHueLeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`, exactly three colours, C2 with the true colour of last rank: both leaders have the colour of `g`, so `n ≥ 10`

Hub task 7831, after 7826 (`SevenLastHueLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

`t` is the first last step after a time at which all robots rest.  Both leaders are on their base columns with their targets, and the follower `g` looks and is called; it reads its own colour, which has rank `3` of three, and the
level `X`.  Its row is `X - 7/2`.  A follower is *foreign* if it has another colour than `g`.  `SevenLastHueLeft.HueLast` says that each of the three or four foreign followers has an old target at most `1/4` above the row of `g`,
or lower.  It has two kinds: one leader has another colour than `g` (kind one, `n ≥ 8`), or both leaders have the colour of `g` (kind two, `n ≥ 10`).

## Results, every even `n ≥ 8`

1. **Kind one does not occur** (`no_other`, `both_last`) at the first last step after a rest.
2. **What is left of `HueLast`** is `HueSame`: kind two, with these facts (`BothLast`).  There are exactly four foreign followers, two in each half.  They are exactly on their rows under `X`, and their old targets are on the row of `g` or
   at most `1/4` above it.  It needs `n ≥ 10`.
3. **The joins** (`over_or_hueSame`, `over_or_crowdSame`, `over_or_huesSame`): over in time, or `HueSame`, or `EightLeft`.
4. **Eight robots**, three or more colours: only `EightLeft` is left of case C (`CrowdSame.eight`).  **Ten or more**: only `HueSame` (`CrowdSame.hue`).

## Why

*Two old targets in one half need a dive* (`two_low`).  Let the nearest follower `ν` of a half and another one, `q`, be foreign with targets near the row of `g`.  Their ranks are at most `2`, so the calls that gave these targets were for rank
`3`, a wrong rank, and both were under one level `L`: first the call of `ν`, then the one of `q` at `x₀`.  The leader was on two points of the circle of radius `1/3` about the level, for the wrong rank.  If it goes between them only by
rides on the rays and by level breaks, it stays over the lower point of the two or comes into the disc, and it does not reach the second one (`tour_low`).  So it dived before `x₀`, and at a dive every follower of **both** halves is higher than
`L - 3/2` (`Dived`).  Up to `x₀` only `ν` was called in this half, and after `x₀` the leader is not at a signal point of `ν` again (`tour_in`).

*`g` is on its row* (first part of `no_other`).  Let `l'`, the leader of the half of `b'`, have the colour of `g`, and `l` another one.  If `g` is off its row, it is in the half of `b'` and under its row, and all foreign followers are exactly on their rows,
since only one colour is off its rows in a view that is read (`one_hue`).  One half has two foreign followers, so there was a dive in it, and `g` was high then.  So `g` was called later, for a target under its row, which needs a call under
a level `Z < X`.  If the dive was in the half of `b'`, then `ν'` is on its row under `X`, and `Z ≥ X`.  If it was in the half of `b`, the call of `g` sees that half (`call_sees`): before `x₀` a third follower there is at `L ≥ X`; after `x₀`
the follower `ν` is at `Z`, so `Z ≤ L - 3/2`, and the other followers of the half of `b'` came down to `Z` by calls after which `g` cannot be called as the nearest one.

*Then `l` is on its row* (second part).  `g` moves from its row only for a last signal to `l'`, and then the leader `l`, of an earlier colour, is exactly on its row (`SevenLastDown.look_why`).  So it is low, and by `SevenLastManyStates.low_on`
no follower but `ν` was ever called in its half.  So the two foreign followers of one half are in the half of `b'`, and there was a dive; but a follower of the colour of `g` in the half of `b` has always been low.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H`
over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, `κ` the number of colours.  *Rooted* is `K : RestRooted` at `s`.  *First* is `st : s ≤ t`, `St : LastStep` at `t` and `first` (no last step from
`s` on before `t`).  *Home* is `home`: all leaders and their targets are on the base columns at `t`; *Placed* is the part of it for the leaders alone.  *Root* is `R : SevenLastHueLeft.Root`: an open run up to `T`, `8 ≤ n`, `t ≤ T`, a rest at
`s₀ ≤ t`, the events of both halves from `s₀` to `t` (`Side`), no leader outside, and no target of a follower above its place at `t`.  *Reads* is `call` (`g` is called at `t`) and `V : Views` with the colour of `g` and `X`; *One* is `one`
(not two colours outside `offRows`).  *Flow* is `F : Flow` (the events of one half in numbers).  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`no_other`** (item 1) | Root, Placed, Reads, One, `L : LastRank`, `hc'` (the leader of `b'` has the colour of `g`), `hc` (the one of `b` has not) | PROVED: a contradiction |
| **`both_last`** (items 1, 2) | Root, Placed, Reads, One, `L : LastRank` | PROVED: `BothLast` |
| `band_half` | Root, Reads, One, `L : LastRank`, `rows` (foreign followers on their rows), `h` (two of them in the half of `b'`), `hf`, `hfh` (`f` is one of them) | PROVED |
| **`over_or_hueSame`** (item 3) | Duo, `8 ≤ n`, Bounds, Rooted, First, `many` (three or more colours), Home, `call`, Epochs: `statesEpochs + SevenLastManyEightRest.restEpochs` from `s` | PROVED, over time; `HueSame` and `EightLeft` are OPEN |
| **`over_or_crowdSame`** (item 3) | Duo, `8 ≤ n`, Bounds, Rooted, First, `two` (two followers have old targets), Home, `call`, Epochs as before | PROVED, over time; `CrowdSame` is OPEN |
| **`over_or_huesSame`** (item 3) | Duo, `8 ≤ n`, Bounds, Rooted, Epochs: `SevenLastBareJoin.bareEpochs` from `s` | PROVED, over time; `HuesSame` is OPEN |
| `CrowdSame.eight`, `CrowdSame.hue` (item 4) | `h : CrowdSame`; `n < 10` for the first, `10 ≤ n` for the second | PROVED |
| `CrowdSame.crowd`, `HueSame.last`, `HueSame.size` | `h : CrowdSame`; `h : HueSame` | PROVED |
| `root_at` | `O : Opn`, `8 ≤ n`, `hH hN hJ`, Rooted, First, Home, `call`, Epochs as for `over_or_hueSame` | PROVED, over time |
| `pair` | Root, Reads, One, `h` (two foreign followers in the half of `b'`) | PROVED, one state |
| `one_hue` | `tm : Team` at `t`, Duo, `8 ≤ n`, Placed, Reads, two followers `f`, `k` off their rows under `X` | PROVED, one state |
| `call_sees` | `O : Opn`, `8 ≤ n`, `t ≤ T`, `S`, `S'` (both halves), `s₀ ≤ x < t`, `JK` (no leader outside from `s₀` to `t`), a call of `f` in the half of `b'` at `x` | PROVED |
| `kept_or_called` | Duo, `S : Side`, `f` a follower of its half, `m ≤ t`, `hZ` (each call of `f` before `m` is for a target not under `Z`) | PROVED |
| **`two_low`** | Flow, `three` (three followers in the half), `nn` (no target of the leader outside), `s₀ ≤ t`, `M = 3`, `q ≠ ν` of rank at most `2`, `ν` and `q` pending at `t` with targets at most `X - 13/4`, `ν` at most `1/4` under its row | PROVED, in numbers |
| `tour_on`, `tour_sunk`, `tour_low`, `tour_in`, `spots`, `spot_high`, `wrong_out` | Flow, and what each one names | PROVED, in numbers |
| `Tours`, `Dived`, `BothLast`, `HueSame`, `CrowdSame`, `HuesSame` | | DEFINED |

**Computation, no proof.**  One scripted search, `n = 8`, three colours, one CPU-second, not used in a proof: in none of the 90 last steps of the kind `HueLeft` without C1 did `g` have the last rank.  This agrees with item 1.  Nothing was
computed for `n ≥ 10`, so kind two was not simulated.

**Not covered here.**

* **`HueSame`** (kind two): exactly three colours, `n ≥ 10`, both leaders of the colour of `g`, which has the last rank, C1 does not hold, and the four foreign followers as in item 2.  It is **not** shown that it occurs, nor that it cannot,
  nor that the start is over in time after it.  By hand we expect that it occurs, by a run as in `SevenLastManyRoot.root_reached` with one more follower of rank `3` in each half; this is a guess and was not checked.
* **`EightLeft`**, C1 with `n = 8` and three or more colours, when none of the four states of `SevenLastManyEightRest.Ready` occurs in time.
* **`StopLeft`**, any palette, as in `SevenLastBareJoin.lean`: `OutFar` and `InLess` (both leaders home, the target of one off its column) and `StepLeft` (a last step of a leader with two or more old targets of followers).
* The cases are not shown to be disjoint, and no run is given in Lean that reaches one of them or that is never over.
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

namespace SevenLastHueLast

/-! ## 1. One half in numbers: two calls for a wrong rank need a dive -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (Disc Rim same_point spot_drop spot_mix spot_ray spot_break first_spot low_on)
open SevenLastSixBelow (way_lt way_gt)
open SevenLooseHalves (Kept)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f f₀ j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x x₀ : ℕ} {X L₀ : ℝ} {k₀ : ℕ}

/-- **From the first call `x₀` of a follower beside the nearest one on**, the leader and its target are in the disc under the level of the nearest follower, or at a signal point for a true rank, or at the point of `x₀`.  This is a step of
the proof of `SevenLastManyStates.wrong_one`, stated alone. -/
theorem spots (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (hf₀ : f₀ ∈ H) (f0ν : f₀ ≠ ν) (x0 : s₀ ≤ x₀) (x1 : x₀ < t)
    {z₀ : ℝ} (hc₀ : Cal H ρ κ M C S f₀ (y x₀) (P x₀) (v x₀) z₀) (rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g) (k1 : 1 ≤ k₀) (k2 : k₀ ≤ M) (e1 : P x₀ = C f₀ k₀) (e2 : v x₀ = L₀ - S f₀ k₀)
    (oth : ∀ q ∈ H, q ≠ f₀ → y x₀ q = L₀ ∨ y x₀ q = L₀ - ρ q) (yν : y x₀ ν = L₀ - ρ ν) : ∀ w, x₀ ≤ w → w ≤ t →
      (Disc (y w ν + ρ ν) (P w) (v w) ∨ Rim H A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P w) (v w)) ∧ (Disc (y w ν + ρ ν) (P' w) (v' w) ∨ Rim H A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P' w) (v' w)) := by
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f₀ hf₀ k₀ k1 k2
  have h₀ : 0 < P x₀ ∧ v x₀ < L₀ ∧ P x₀ ^ 2 + (L₀ - v x₀) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have hL₀ : y x₀ ν + ρ ν = L₀ := by rw [yν]; ring
  have rν := (F.sg.nums F.mem).2.2.2
  intro w h
  induction w, h using Nat.le_induction with
  | base =>
    intro _
    rw [hL₀]
    exact ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), first_spot F three nn hf₀ f0ν x0 x1.le rest k1 k2 e1 e2 oth yν⟩
  | succ w h ih =>
    intro h1
    obtain ⟨i1, i2⟩ := ih (by omega)
    have hL : y (w + 1) ν + ρ ν ≤ y w ν + ρ ν := by linarith [(F.fall w (by omega) h1 ν F.mem).1]
    rcases F.lead w (by omega) h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, m⟩
    · rw [a1, a2, a3, a4]
      exact ⟨spot_drop F.fan h₀ hL (spot_mix F.fan h₀ b0 b1 i1 i2), spot_drop F.fan h₀ hL i2⟩
    rw [a1, a2]
    refine ⟨spot_drop F.fan h₀ hL i1, spot_drop F.fan h₀ hL ?_⟩
    have lw := (low_on F hf₀ f0ν x0 hc₀ h (by omega)).1
    rcases m with ⟨m1, m2⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨m1, m2, -⟩ | ⟨-, -, m3⟩
    · rw [m1, m2]; exact i1
    · have : X' = y w ν + ρ ν := by
        have := (F.ray_near hj (X := X') a0 a1).1
        rcases all ν F.mem with h5 | h5 <;> linarith
      subst this
      rw [b3, b4]; exact spot_ray F.fan hj a0' a1'
    · rw [m1]; exact spot_break F.fan h₀ i1 m2 (nn _ (by omega) h1)
    · linarith [m3 ν (F.sub F.mem)]

/-- What the leader does before `x₀`: over the level `L`, or far under it, or level outwards, or in the disc; or it dives, and then `Dv` holds. -/
def Tours (Dv : Prop) (H : Finset (Fin N)) (A d : Fin N → ℝ) (ν : Fin N) (L P v P' v' : ℝ) : Prop :=
  (L < v ∧ L < v') ∨ (v < L - 1 / 3 ∧ v' < L - 1 / 3) ∨ (v' = v ∧ P' ≤ P) ∨
    ((Disc L P v ∨ Rim H A d (A ν) (L - d ν) L L P v) ∧ (Disc L P' v' ∨ Rim H A d (A ν) (L - d ν) L L P' v')) ∨ (Dv ∧ P' = P ∧ v' ≤ v)

/-- Every follower of the team was higher than `L - 3/2` at some time from `s₀` to `x₀`: the leader has made a dive. -/
def Dived (I : Finset (Fin N)) (y : ℕ → Fin N → ℝ) (s₀ x₀ : ℕ) (L : ℝ) : Prop := ∀ j ∈ I, ∃ w, s₀ ≤ w ∧ w ≤ x₀ ∧ L - 3 / 2 < y w j

/-- A point of the disc or of its rim is at most `1/3` under the level. -/
theorem spot_high {L p u : ℝ} (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h : Disc L p u ∨ Rim H A d (A ν) (L - d ν) L L p u) : L - 1 / 3 ≤ u ∧ 0 ≤ p := by
  rcases h with ⟨h, h1, h2, h3, h4⟩ | ⟨g, hg, rfl, rfl⟩ | ⟨rfl, rfl, -⟩
  · exact ⟨by nlinarith, h3⟩
  · obtain ⟨n1, -, n2, -⟩ := F.sg.nums hg
    exact ⟨by linarith, n1.le⟩
  · obtain ⟨n1, -, n2, -⟩ := F.sg.nums F.mem
    exact ⟨by linarith, n1.le⟩

/-- A signal point for a wrong rank is not in the disc and not a signal point for a true rank. -/
theorem wrong_out {L : ℝ} (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M) (ne : k ≠ rnk f) :
    ¬ (Disc L (C f k) (L - S f k) ∨ Rim H A d (A ν) (L - d ν) L L (C f k) (L - S f k)) := by
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f hf k k1 k2
  have key : ∀ g ∈ H, C f k = A g → False := fun g hg h => by
    rw [(F.sg.own g hg).1] at h
    obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg hf hg k1 k2 (F.sg.rk1 g hg) (F.sg.rkM g hg) h
    exact ne rfl
  rintro (⟨h, h1, h2, -, h4⟩ | ⟨g, hg, h, -⟩ | ⟨h, -⟩)
  · have : S f k ≤ h := by linarith
    nlinarith
  · exact key g hg h
  · exact key ν F.mem h

/-- **Before the first call beside `ν`** the leader is on one of the `Tours`: a level that can be read is `L`, or far from it (`lev`). -/
theorem tour_on {L : ℝ} (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (x1 : x₀ ≤ t)
    (lev : ∀ w X', s₀ ≤ w → w ≤ x₀ → (∀ q ∈ H, y w q = X' ∨ y w q = X' - ρ q) → X' = L ∨ L + 3 / 2 ≤ X' ∨ X' ≤ L - 3 / 2) :
    ∀ w, s₀ ≤ w → w ≤ x₀ → Tours (Dived I y s₀ x₀ L) H A d ν L (P w) (v w) (P' w) (v' w) := by
  intro w h
  have h₀ : 0 < A ν ∧ L - d ν < L ∧ A ν ^ 2 + (L - (L - d ν)) ^ 2 = 1 / 9 := by
    obtain ⟨n1, n2, -⟩ := F.sg.nums F.mem
    exact ⟨n1, by linarith, by rw [← F.fan.norm ν F.mem]; ring⟩
  induction w, h using Nat.le_induction with
  | base => exact fun _ => .inr (.inr (.inl ⟨F.root.1.2, F.root.1.1.le⟩))
  | succ w h ih =>
    intro h1
    rcases F.lead w h (by omega) with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, m⟩
    · rw [a1, a2, a3, a4]
      rcases ih (by omega) with ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i0, i1, i2⟩
      · exact .inl ⟨way_gt i1 i2 b0 b1, i2⟩
      · exact .inr (.inl ⟨way_lt i1 i2 b0 b1, i2⟩)
      · exact .inr (.inr (.inl ⟨by rw [i1]; ring, by nlinarith⟩))
      · exact .inr (.inr (.inr (.inl ⟨spot_mix F.fan h₀ b0 b1 i1 i2, i2⟩)))
      · exact .inr (.inr (.inr (.inr ⟨i0, by rw [i1]; ring, by nlinarith⟩)))
    rw [a1, a2]
    rcases m with ⟨m1, m2⟩ | ⟨X', i, hi, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨m1, m2, -⟩ | ⟨m1, m2, m3⟩
    · exact .inr (.inr (.inl ⟨m2, m1.le⟩))
    · obtain ⟨n1, n2⟩ := F.ray_near hi (X := X') a0 a1
      obtain ⟨n3, n4⟩ := F.ray_near hi (X := X') a0' a1'
      rcases lev w X' h (by omega) all with rfl | h5 | h5
      · exact .inr (.inr (.inr (.inl ⟨by rw [b1, b2]; exact spot_ray F.fan hi a0 a1, by rw [b3, b4]; exact spot_ray F.fan hi a0' a1'⟩)))
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr (.inl ⟨by linarith, by linarith⟩)
    · exact .inr (.inr (.inl ⟨m1, m2⟩))
    · rcases lt_or_ge (v w) (L - 1 / 3) with h5 | h5
      · exact .inr (.inl ⟨h5, m2.trans_lt h5⟩)
      · exact .inr (.inr (.inr (.inr ⟨fun j hj => ⟨w, h, by omega, by linarith [m3 j hj]⟩, m1, m2⟩)))

/-- On the `Tours` a leader that is far under the level stays there. -/
theorem tour_sunk {L : ℝ} {Dv : Prop} (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) {u : ℕ} (n0 : s₀ ≤ u) (x1 : x₀ ≤ t)
    (tour : ∀ w, s₀ ≤ w → w ≤ x₀ → Tours Dv H A d ν L (P w) (v w) (P' w) (v' w)) (start : v u < L - 1 / 3) : ∀ w, u ≤ w → w ≤ x₀ → v w < L - 1 / 3 := by
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ => start
  | succ w h ih =>
    intro h1
    have i := ih (by omega)
    rcases F.lead w (by omega) (by omega) with ⟨-, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, -⟩
    swap
    · rw [a2]; exact i
    rw [a4]
    rcases tour w (by omega) (by omega) with ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨-, i1, i2⟩
    · linarith
    · exact way_lt i1 i2 b0 b1
    · rw [i1]; simpa using i
    · linarith [(spot_high F i1).1]
    · nlinarith

/-- Without a dive, on the `Tours` a leader does not go down from its height at `u`, over the signal point of `ν` for rank `3`, to a point under it out of the disc. -/
theorem tour_low {L : ℝ} {Dv : Prop} (F : Flow H I A d ρ κ rnk 3 C S ν y z P v P' v' s₀ t) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (no : ¬ Dv) {u : ℕ} (n0 : s₀ ≤ u) (x1 : x₀ ≤ t)
    (tour : ∀ w, s₀ ≤ w → w ≤ x₀ → Tours Dv H A d ν L (P w) (v w) (P' w) (v' w)) (start : L - S ν 3 ≤ v u) :
    ∀ w, u ≤ w → w ≤ x₀ → L - S ν 3 ≤ v w ∨ (Disc L (P w) (v w) ∨ Rim H A d (A ν) (L - d ν) L L (P w) (v w)) := by
  have S33 := F.sg.third F.mem (by norm_num : 1 ≤ 3) le_rfl
  have S30 := (F.sg.pos ν F.mem 3 (by norm_num) le_rfl).2.1
  have h₀ : 0 < A ν ∧ L - d ν < L ∧ A ν ^ 2 + (L - (L - d ν)) ^ 2 = 1 / 9 := by
    obtain ⟨n1, n2, -⟩ := F.sg.nums F.mem
    exact ⟨n1, by linarith, by rw [← F.fan.norm ν F.mem]; ring⟩
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ => .inl start
  | succ w h ih =>
    intro h1
    have i := ih (by omega)
    rcases F.lead w (by omega) (by omega) with ⟨-, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, -⟩
    swap
    · rw [a1, a2]; exact i
    rcases tour w (by omega) (by omega) with ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i1, i2⟩ | ⟨i0, -⟩
    · left; have := way_gt i1 i2 b0 b1; rw [a4]; linarith
    · exfalso
      rcases i with i | i
      · linarith
      · linarith [(spot_high F i).1]
    · have ev : v (w + 1) = v w := by rw [a4, i1]; ring
      rw [ev]
      refine i.imp id fun i => spot_break F.fan h₀ i (by rw [a3]; nlinarith) ?_
      rw [a3]; nlinarith [(spot_high F i).2, nn w (by omega) (by omega)]
    · right; rw [a3, a4]; exact spot_mix F.fan h₀ b0 b1 i1 i2
    · exact absurd i0 no

/-- **After a call of another follower the leader does not come to a signal point of `ν` again.** -/
theorem tour_in (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (qν : q ≠ ν) (x0 : s₀ ≤ x₀) (x1 : x₀ ≤ t) {z₀ : ℝ} (hc₀ : Cal H ρ κ M C S q (y x₀) (P x₀) (v x₀) z₀) :
    ∀ w, x₀ ≤ w → w ≤ t → ∀ k, 1 ≤ k → k ≤ M → P w < C ν k := by
  obtain ⟨sep, own⟩ := F.sg.sep F.mem F.min
  have rν := (F.sg.nums F.mem).2.2.2
  have key : ∀ w, x₀ ≤ w → w ≤ t → P w < C ν M ∧ P' w < C ν M := by
    intro w h
    induction w, h using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨X, k, k1, k2, e1, e2, -, near, -⟩ := hc₀
      have e0 := near ν F.mem (F.min q hq qν)
      have h2 := F.sg.third hq k1 k2
      obtain ⟨a, a1, a2, h3⟩ := F.half x₀ x0 x1
      have hM := a2 M (k1.trans k2) le_rfl
      have h4 : Kept (ρ ν) a (P x₀) (v x₀) (P' x₀) (v' x₀) (y x₀ ν) := h3.elim (fun h3 => by
        have hP : P x₀ < a := by rw [e1]; exact a1 q hq qν k k1 k2
        have hl := h3.1.mark hP (by rw [e0, e2]; linarith)
        exact ⟨hl.1, hl.2.1, hP, hl.2.2 hP⟩) id
      exact ⟨h4.2.2.1.trans_le hM, h4.2.2.2.trans_le hM⟩
    | succ w h ih =>
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases F.lead w (by omega) (by omega) with ⟨⟨a1, -⟩, β, b0, b1, a3, -⟩ | ⟨⟨a1, -⟩, -, m⟩
      · rw [a1, a3]; exact ⟨way_lt i1 i2 b0 b1, i2⟩
      rw [a1]
      refine ⟨i1, ?_⟩
      rcases m with ⟨m1, -⟩ | ⟨X', i, hi, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, -, -, ⟨b5, b6⟩ | ⟨b5, -⟩⟩ | ⟨-, m2, -⟩ | ⟨m1, -⟩
      · rw [m1]; exact i1
      · have A0 := (F.sg.nums hi).1
        by_cases hiν : i = ν
        · subst hiν
          have := (low_on F hq qν x0 hc₀ h (by omega)).1
          have := (F.ray_near hi (X := X') a0 a1).1
          linarith
        · have := sep i hi hiν (rnk i) (F.sg.rk1 i hi) (F.sg.rkM i hi)
          rw [← (F.sg.own i hi).1] at this
          rw [b3]; nlinarith
      · have A0 := (F.sg.nums hi).1
        rw [b3]; rw [b1] at i1; nlinarith
      · linarith
      · rw [m1]; exact i1
  exact fun w h h' k k1 k2 => (key w h h').1.trans_le (own k k1 k2)

/-- **Two followers of one half with targets on the lowest row.**  `ν` is the nearest follower and `q` another one of rank at most `2` of three; both have old targets, at most `1/4` over the lowest row under `X`, and `ν` is at most `1/4`
under its row.  Then both were called for rank `3` under one level `L`, first `ν`, then `q` at `x₀`; and since both signal points are on the circle of radius `1/3`, the leader has dived between them.  Up to `x₀` no other follower of this half was
called, and after `x₀` the leader does not come to a signal point of `ν`. -/
theorem two_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (st : s₀ ≤ t) (hM : M = 3)
    (hq : q ∈ H) (qν : q ≠ ν) (rq : rnk q ≤ 2) (pν : z t ν < y t ν) (pq : z t q < y t q) (lν : z t ν ≤ X - 13 / 4) (lq : z t q ≤ X - 13 / 4) (hν : X - 1 / 4 ≤ y t ν + ρ ν) :
    ∃ L x₀, s₀ ≤ x₀ ∧ x₀ < t ∧ y x₀ ν = L - ρ ν ∧ (∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g) ∧ (∀ i ∈ H, i ≠ q → y x₀ i = L ∨ y x₀ i = L - ρ i) ∧ Dived I y s₀ x₀ L ∧
      (∀ w, x₀ ≤ w → w ≤ t → P w < A ν) ∧ L - 7 / 2 ≤ z t ν ∧ L - 7 / 2 ≤ z t q := by
  subst hM
  have rν := (F.sg.nums F.mem).2.2.2
  obtain ⟨xq, q0, q1, cq, -⟩ := F.last hq st le_rfl pq
  obtain ⟨xν, n0, n1, cν, keep⟩ := F.last F.mem st le_rfl pν
  have cq' : Cal H ρ κ 3 C S q (y xq) (P xq) (v xq) (z t q) := cq
  -- the first call beside `ν`
  have hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ H, f ≠ ν ∧ ∃ z', Cal H ρ κ 3 C S f (y x) (P x) (v x) z' := ⟨xq, q0, q1, q, hq, qν, _, cq⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, z₀, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ ν → ∀ z', ¬ Cal H ρ κ 3 C S g (y w) (P w) (v w) z' := fun w h1 h2 g hg gν z' hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, z', hc⟩
  have x0q : Nat.find hex ≤ xq := Nat.find_min' hex ⟨q0, q1, q, hq, qν, _, cq⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before x0q
  have rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν _)).1
  have hc₁ := hc₀
  obtain ⟨L, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := hc₁
  have yν := near ν F.mem (F.min f₀ hf₀ f0ν)
  have sp := spots F three nn hf₀ f0ν x0 x1 hc₀ rest k1 k2 e1 e2 oth yν
  have S3 := F.sg.third hf₀ k1 k2
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f₀ hf₀ k₀ k1 k2
  have hL : X - 1 / 4 ≤ L := by linarith [F.anti F.mem x0 x1.le le_rfl]
  obtain ⟨sep, own⟩ := F.sg.sep F.mem F.min
  -- the call of `q` is the call at `x₀`
  obtain ⟨rfl, rfl, aq⟩ : f₀ = q ∧ k₀ = 3 ∧ L - 7 / 2 ≤ z t q := by
    obtain ⟨Y, k, a1, a2, a3, a4, -, a5, -, a6⟩ := cq
    have yq := a5 ν F.mem (F.min q hq qν)
    have hY : X - 1 / 4 ≤ Y := by linarith [F.anti F.mem q0 q1.le le_rfl]
    have k3 : k = 3 := by
      by_contra h
      have : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
      linarith
    subst k3
    have eY : y xq ν + ρ ν = Y := by rw [yq]; ring
    have h := (sp xq x0q q1.le).1
    rw [eY, a3, a4] at h
    obtain ⟨b0, b1, b2⟩ := F.sg.pos q hq 3 a1 a2
    rcases h with ⟨h, h1, h2, -, h4⟩ | ⟨g, hg, h, -⟩ | h
    · exfalso
      have : S q 3 ≤ h := by linarith
      nlinarith
    · rw [(F.sg.own g hg).1] at h
      obtain ⟨rfl, h5⟩ := same_point F.fan F.sg hq hg a1 a2 (F.sg.rk1 g hg) (F.sg.rkM g hg) h
      omega
    · obtain ⟨h, -, h7⟩ := h
      rw [e1] at h
      obtain ⟨h5, h6⟩ := same_point F.fan F.sg hq hf₀ a1 a2 k1 k2 h
      exact ⟨h5.symm, h6.symm, by norm_num at a6; linarith⟩
  have bad := wrong_out (L := L) F hq k1 k2 (by omega)
  -- a third follower, at rest up to `x₀`, says which levels can be read
  obtain ⟨g, hg, gν, gq⟩ := three f₀ hf₀ f0ν
  have rg := (F.sg.nums hg).2.2.2
  have lev : ∀ w X', s₀ ≤ w → w ≤ x₀ → (y w g = X' ∨ y w g = X' - ρ g) → X' = L ∨ L + 3 / 2 ≤ X' ∨ X' ≤ L - 3 / 2 := fun w X' h1 h2 h => by
    have e := (rest g hg gν w h1 h2).trans (rest g hg gν x₀ x0 le_rfl).symm
    rcases h with h | h <;> rcases oth g hg gq with h' | h'
    · left; linarith
    · right; right; linarith
    · right; left; linarith
    · left; linarith
  have tour := tour_on F x1.le fun w X' h1 h2 h => lev w X' h1 h2 (h g hg)
  have inn := tour_in F hq qν x0 x1.le hc₀
  rcases lt_or_ge xν x₀ with hlt | hge
  swap
  · exfalso
    obtain ⟨Y, k, a1, a2, a3, -⟩ := cν
    linarith [inn xν hge n1.le k a1 a2]
  -- `ν` is called first
  obtain ⟨Y, k, a1, a2, a3, a4, a5, -, -, a6⟩ := cν
  have S3' := F.sg.third F.mem a1 a2
  have S0' := (F.sg.pos ν F.mem k a1 a2).2.1
  have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast a2
  have hY : Y ≤ L + 1 / 2 := by linarith
  obtain rfl : Y = L := by
    rcases lev xν Y n0 hlt.le (a5 g hg gν) with h5 | h5 | h5
    · exact h5
    · linarith
    · have := tour_sunk F n0 x1.le tour (by linarith) x₀ hlt.le le_rfl
      linarith
  obtain rfl : k = 3 := by
    by_contra h
    have : (k : ℝ) ≤ 2 := by exact_mod_cast (by omega : k ≤ 2)
    linarith
  refine ⟨Y, x₀, x0, x1, yν, rest, oth, by_contra fun no => ?_, fun w h1 h2 => ?_, by norm_num at a6; linarith, aq⟩
  · have far := F.sg.far ν F.mem f₀ hq (F.min f₀ hq qν) 3 3 (by norm_num) le_rfl (by norm_num) le_rfl
    rcases tour_low F nn no n0 x1.le tour a4.ge x₀ hlt.le le_rfl with h | h
    · linarith
    · rw [e1, e2] at h; exact bad h
  · rw [(F.sg.own ν F.mem).1]; exact inn w h1 h2 _ (F.sg.rk1 ν F.mem) (F.sg.rkM ν F.mem)

end numbers

/-! ## 2. Both leaders have the colour of `g` -/

section runs

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenSeenService (halfOf mem_half below far same_half sigD)
open SevenLooseHalves (folls mem_folls)
open SevenLooseHalt (inner_of)
open SevenLastFalls (Views)
open SevenLastPending (TwoHues)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side Rung Sees wrong_one low_on sees_of_gate)
open SevenLastHomeInside (ptC ptS)
open SevenLoosePending (team_le)
open SevenMixed (Duo)
open SevenLooseBreak (Low Opn)
open SevenLastBadInside (gate)
open SevenLastManyHuesSmall (rung_of_call)
open SevenLooseInner (Indoors)
open SevenLooseCut (inA)
open SevenLastHueLeft (Root LastRank foreign mem_foreign)
open SevenLastManyPlaces (C1)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i k p ν ν' : Fin w.1.n}
  {s₀ s t x T N J : ℕ} {H X Z : ℝ}

/-- **A follower that was not called before `m` keeps its height**; one that was, and each time for a target not under `Z`, has a target not under `Z`. -/
theorem kept_or_called (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) (hf : f ∈ halfOf (plc r α c s₀) β) (hi : ∀ u, Inner w.1.n (plc r α c u f).1) {m : ℕ} (mt : m ≤ t)
    (hZ : ∀ x, s₀ ≤ x → x < m → SevenLooseCut.Called r α c x f → Z ≤ (tgt r α c (x + 1) f).2) :
    ∀ u, s₀ ≤ u → u ≤ m → ((∀ v, s₀ ≤ v → v ≤ u → (plc r α c v f).2 = (plc r α c s₀ f).2) ∧ (tgt r α c u f).2 = (plc r α c s₀ f).2) ∨ Z ≤ (tgt r α c u f).2 := by
  have F := S.flow
  intro u h
  induction u, h using Nat.le_induction with
  | base => exact fun _ => .inl ⟨fun v h1 h2 => by rw [le_antisymm h2 h1], F.root.2 f hf⟩
  | succ u h ih =>
    intro h1
    by_cases h2 : (tgt r α c (u + 1) f).2 = (tgt r α c u f).2
    · rw [h2]
      refine (ih (by omega)).imp_left fun ⟨i1, i2⟩ => ⟨fun v h3 h4 => ?_, i2⟩
      rcases Nat.lt_or_ge u v with h5 | h5
      · obtain rfl : v = u + 1 := by omega
        have h6 : (plc r α c (u + 1) f).2 ≤ (plc r α c u f).2 ∧ (tgt r α c u f).2 ≤ (plc r α c (u + 1) f).2 := F.fall u h (by omega) f hf
        have := i1 u h le_rfl
        linarith [h6.1, h6.2]
      · exact i1 v h3 h5
    · refine .inr (hZ u h (by omega) ?_)
      by_contra hc
      rcases D.one u f with ⟨-, -, -, -, h3⟩ | ⟨hl, -⟩
      · exact h2 (by rw [h3])
      · exact hc ⟨hi u, hl, fun h => h2 (by rw [h, (D.look hl).1])⟩

/-- **A call in the half of `b'` seen from the half of `b`**, any number of colours. -/
theorem call_sees (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t) (h0 : s₀ ≤ x) (h1 : x < t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (hf : f ∈ halfOf (plc r α c s₀) b') (hc : SevenLooseCut.Called r α c x f) :
    ∃ Y, ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧ -offs b' (plc r α c x l').1 = ptC (plc r α c s₀) w.1.col b' f k ∧
      (∀ q ∈ halfOf (plc r α c s₀) b', q ≠ f → (plc r α c x q).2 = Y ∨ (plc r α c x q).2 = Y - below w.1.col q) ∧ (f ≠ ν' → (plc r α c x ν').2 = Y - below w.1.col ν') ∧
      Y - (k + 1 / 2) ≤ (tgt r α c (x + 1) f).2 ∧
      SevenLastManyStates.Sees (halfOf (plc r α c s₀) b) (inA w.1.col (plc r α c s₀) b) (sigD w.1.col (plc r α c s₀) b) (below w.1.col) ν Y (fun g => (plc r α c x g).2) (-offs b (plc r α c x l).1) (plc r α c x l).2 := by
  have D := O.duo
  have hC := rung_of_call D S' hf h0 h1 hc
  obtain ⟨hi, hlk, hz⟩ := hc
  obtain ⟨-, -, hT⟩ := D.look hlk
  have F := S'.flow
  have G := S.flow
  obtain ⟨X, k, k1, k2, p1, p2, oth, near, le, land⟩ := hC
  have hin := (JK x h0 h1.le).all D
  have tm := team_le D hin
  have tm₀ := team_le D ((JK s₀ le_rfl (h0.trans h1.le)).all D)
  have colm : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ → (plc r α c x q).1 = (plc r α c s₀ q).1 := fun {γ q} hq => D.column x fun β hβ hw => tm₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hq).1
  have hh : ∀ γ, halfOf (plc r α c x) γ = halfOf (plc r α c s₀) γ := fun γ => by ext q; rw [same_half tm₀ tm, mem_half]
  obtain ⟨c0, c1, -⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have ins : offs b' (plc r α c x l').1 < 0 := by linarith
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait (h1.le.trans tT)) (SevenLooseOver.no_home hin D.even D.n5) hi.foll hT).resolve_left hz
  obtain ⟨v1, v2, v3⟩ := sees_of_gate (ν := ν) tm D.even n8 (D.lead x) (D.lead' x) D.ne ins (JK x h0 h1.le).1.1 (by rw [hh]; exact hf) hd hdf hG (Ξ := X) (by linarith) (by linarith)
    (fun q hq hqf => oth q (by rwa [hh] at hq) hqf) (by rw [hh]; exact G.mem) (fun q hq hne => by
      rw [hh] at hq
      have := G.min q hq hne
      unfold far at this ⊢
      rwa [colm hq, colm G.mem])
  have num : ∀ q ∈ halfOf (plc r α c s₀) b, _ := fun q hq => SevenLoosePending.sigNum_eq (col := w.1.col) (b := b) (colm hq)
  rw [(num ν G.mem).1, (num ν G.mem).2] at v2
  refine ⟨X, k, k1, k2, p1, oth, fun h => near ν' F.mem (F.min f hf h), land, v1, v2, fun q hq => ?_⟩
  have := v3 q (by rw [hh]; exact hq)
  rwa [(num q hq).1, (num q hq).2] at this

/-- **One calling colour**: when `g` is called with both leaders on their base columns, and reads `X`, all followers off their rows under `X` have one colour. -/
theorem one_hue (tm : Team (plc r α c t) w.1.col e) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (hf : Foll w.1.n (plc r α c t f).1) (hk : Foll w.1.n (plc r α c t k).1) (f0 : gap w.1.col (plc r α c t) X f ≠ 0) (k0 : gap w.1.col (plc r α c t) X k ≠ 0) :
    w.1.col f = w.1.col k := by
  have hg := call.1.foll
  -- the callers are at most two
  have two : ∀ B : Finset (Fin w.1.n), (∀ i ∈ B, Foll w.1.n (plc r α c t i).1 ∧ ∃ β p, Leads (plc r α c t) β p ∧ Three.Caller w.1.col (plc r α c t) β p i) → B.card ≤ 2 := fun B hv => by
    refine (Finset.card_le_card_of_injOn (t := ({b, b'} : Finset ℝ)) (fun i => if h : i ∈ B then (hv i h).2.choose else 0) (fun i hi => ?_) fun i hi j hj h => ?_).trans Finset.card_le_two
    · have h1 : i ∈ B := hi
      obtain ⟨p, hp, -⟩ := (hv i h1).2.choose_spec
      simp only [dite_eq_left h1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact (D.third hp).imp And.left And.left
    · have h1 : i ∈ B := hi
      have h2 : j ∈ B := hj
      simp only [dite_eq_left h1, dite_eq_left h2] at h
      obtain ⟨p, hp, c1⟩ := (hv i h1).2.choose_spec
      obtain ⟨p', hp', c2⟩ := (hv j h2).2.choose_spec
      rw [← h] at hp' c2
      obtain rfl := tm.lead_one hp hp'
      exact SevenLastManyLeader.closest_one tm D.even hp.1 c1.1 c2.1 (c1.2.2 j c2.1 c2.2.1) (c2.2.2 i c1.1 c1.2.1)
  have six : 6 ≤ (Finset.univ.filter fun i => Foll w.1.n (plc r α c t i).1).card := by
    have h1 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h2 := SevenLateSignals.half_three tm D.even n8 (D.lead' t).1
    have h3 : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun i h1 h2 =>
      D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 h1).1) (mem_half.1 h1).2 (mem_half.1 h2).2)
    have h4 := Finset.card_le_card (Finset.union_subset (s := halfOf (plc r α c t) b) (t := halfOf (plc r α c t) b') (u := Finset.univ.filter fun i => Foll w.1.n (plc r α c t i).1)
      (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_half.1 hi).1⟩) fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_half.1 hi).1⟩)
    rw [Finset.card_union_of_disjoint h3] at h4
    omega
  have fit := fun i (hi : Foll w.1.n (plc r α c t i).1) => SevenLastPending.fit_views hg V hi
  have A := two (Finset.univ.filter fun i => Foll w.1.n (plc r α c t i).1 ∧ gap w.1.col (plc r α c t) X i ≠ 0) fun i hi => by
    obtain ⟨-, hi, h⟩ := Finset.mem_filter.1 hi
    obtain ⟨β, p, h1, h2, -⟩ := (fit i hi).2 h
    exact ⟨hi, β, p, h1, h2⟩
  have pick : ∀ B : Finset (Fin w.1.n), B.card ≤ 3 → ∃ i, Foll w.1.n (plc r α c t i).1 ∧ gap w.1.col (plc r α c t) X i = 0 ∧ i ∉ B := fun B hB => by
    by_contra hno
    push Not at hno
    have := Finset.card_le_card (s := Finset.univ.filter fun i => Foll w.1.n (plc r α c t i).1) (t := (Finset.univ.filter fun i => Foll w.1.n (plc r α c t i).1 ∧ gap w.1.col (plc r α c t) X i ≠ 0) ∪ B) fun i hi => by
      have hi := (Finset.mem_filter.1 hi).2
      by_cases h : gap w.1.col (plc r α c t) X i = 0
      · exact Finset.mem_union_right _ (hno i hi h)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h⟩)
    have := this.trans (Finset.card_union_le _ _)
    omega
  obtain ⟨u, u1, u2, u3⟩ := pick {g} (by simp)
  obtain ⟨d, h1, h2, -⟩ := (SevenHaltSix.foll_reads tm D.even hg (D.look call.2.1).2.2 home (Ξ := X) (fit g hg).1 ⟨u, by simpa using u3, u1, u2⟩).resolve_left call.2.2
  have B := two (Finset.univ.filter fun i => Foll w.1.n (plc r α c t i).1 ∧ gap w.1.col (plc r α c t) X i ≠ d) fun i hi => by
    obtain ⟨-, hi, h⟩ := Finset.mem_filter.1 hi
    obtain ⟨β, p, h1, h2, -⟩ := h1 i hi h
    exact ⟨hi, β, p, h1, h2⟩
  obtain ⟨j, j1, j2, j3⟩ := pick _ (B.trans (by norm_num))
  have d0 : d = 0 := by
    by_contra h
    exact j3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, j1, by rw [j2]; exact Ne.symm h⟩)
  rw [d0] at h2
  exact h2 f k hf hk f0 k0

/-- Two followers of other colours in the half of `b'`: the nearest one and another one. -/
theorem pair (R : Root r α c b b' e l l' ν ν' s₀ t T) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (h : 2 ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b').card) :
    ν' ∈ foreign r α c g t ∧ ∃ q ∈ foreign r α c g t, q ∈ halfOf (plc r α c t) b' ∧ q ≠ ν' ∧ ∀ i ∈ foreign r α c g t, i ∈ halfOf (plc r α c t) b' → i = ν' ∨ i = q := by
  obtain ⟨q₀, W⟩ := R.off_two call.1.foll V
  have W := fun i h1 h2 => W i h2 (R.foreign_off call V one h1)
  obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.1 h
  obtain ⟨i1, i2⟩ := Finset.mem_inter.1 hi
  obtain ⟨j1, j2⟩ := Finset.mem_inter.1 hj
  rcases W i i1 i2 with rfl | rfl <;> rcases W j j1 j2 with rfl | rfl
  · exact absurd rfl ij
  · exact ⟨i1, j, j1, j2, ij.symm, W⟩
  · exact ⟨j1, i, i1, i2, ij, W⟩
  · exact absurd rfl ij

/-- **No leader has another colour than `g`**, for the leader of `b`, if the one of `b'` has the colour of `g`. -/
theorem no_other (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (L : LastRank r α c g X t) (hc' : w.1.col l' = w.1.col g) (hc : w.1.col l ≠ w.1.col g) : False := by
  have D := R.opn.duo
  have tm := R.team
  have hg := call.1.foll
  have Lb := (D.lead t)
  have Lb' := (D.lead' t)
  have F := R.side.flow
  have F' := R.side'.flow
  have h3 : ((palette w.1.col).card : ℝ) = 3 := by exact_mod_cast L.three
  have eg : ∀ i, w.1.col i = w.1.col g → below w.1.col i = 7 / 2 := fun i hi => by unfold below; rw [hi, L.last]; norm_num
  have rl : ∀ i, w.1.col i ≠ w.1.col g → rk (palette w.1.col) (w.1.col i) ≤ 2 := fun i hi => by
    have h1 : rk (palette w.1.col) (w.1.col i) ≤ 3 := L.three ▸ rk_le _ _
    have h2 : rk (palette w.1.col) (w.1.col i) ≠ 3 := fun h => hi (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (h.trans L.last.symm))
    omega
  have fit : ∀ i, Foll w.1.n (plc r α c t i).1 → X - 1 / 4 ≤ (plc r α c t i).2 + below w.1.col i ∧ (plc r α c t i).2 + below w.1.col i ≤ X + 1 / 4 := fun i hi => by
    have h1 := abs_le.1 (SevenLastPending.fit_views hg V hi).1
    have h2 : gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - (X - below w.1.col i) := rfl
    rw [h2] at h1
    constructor <;> linarith [h1.1, h1.2]
  have low : ∀ f ∈ foreign r α c g t, (tgt r α c t f).2 < (plc r α c t f).2 ∧ (tgt r α c t f).2 ≤ X - 13 / 4 := fun f hf => by
    obtain ⟨h1, h2⟩ := L.low f hf
    have hi := (mem_foreign.1 hf).1
    refine ⟨lt_of_le_of_ne (R.sink f hi) (SevenLastManyTrue.height_ne D hi h1), ?_⟩
    have h4 : rowOf w.1.col X g = X - below w.1.col g := rfl
    rw [h4, eg g rfl] at h2; linarith
  have ownb : ∀ {i}, i ∈ halfOf (plc r α c t) b → i ∈ halfOf (plc r α c t) b' → False := fun h1 h2 =>
    D.ne (own_unique Lb.1 Lb'.1 (tm.onCol (mem_half.1 h1).1) (mem_half.1 h1).2 (mem_half.1 h2).2)
  -- the half of `l'` has a follower of the colour of `g`, so nobody signals to `l'` from across
  obtain ⟨-, -, cH'⟩ := R.counts call V one ⟨b', l', Lb', hc'⟩
  have three' := SevenLateSignals.half_three tm D.even R.eight Lb'.1
  obtain ⟨k, hk, hkc⟩ : ∃ k ∈ halfOf (plc r α c t) b', w.1.col k = w.1.col g := by
    by_contra hno
    push Not at hno
    have : (halfOf (plc r α c t) b').card ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b').card := Finset.card_le_card fun i hi =>
      Finset.mem_inter.2 ⟨mem_foreign.2 ⟨inner_of tm (mem_half.1 hi).1, hno i hi⟩, hi⟩
    omega
  have across : ¬ Own b' (plc r α c t g).1 → ¬ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col g → |(plc r α c t g).1 - b'| ≤ |(plc r α c t k).1 - b'| := fun h1 h2 => by
    have h5 : g ∈ halfOf (plc r α c t) b := (R.halves hg).resolve_right fun h => h1 (mem_half.1 h).2
    exact SevenLastHomeInside.closer tm D.even Lb.1 Lb'.1 D.ne ⟨inner_of tm hg, (mem_half.1 h5).2⟩ ⟨inner_of tm (mem_half.1 hk).1, (mem_half.1 hk).2⟩
      (h2 k (fun h => ownb h5 (h ▸ hk)) (mem_half.1 hk).1 hkc)
  have inn : ∀ {i}, Inner w.1.n (plc r α c t i).1 → ∀ u, Inner w.1.n (plc r α c u i).1 := fun hi u => D.inner u hi
  have ρ1 : ∀ i, 3 / 2 ≤ below w.1.col i := fun i => by
    have : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := by exact_mod_cast rk_pos (mem_palette w.1.col i)
    unfold below; linarith
  have rt : tgt r α c t g = plc r α c t g := (D.look call.2.1).1
  have ig := inn call.1
  -- what two followers of other colours in one half say
  have two : ∀ {β p ν}, Side r α c β p ν s₀ t → ∀ q, ν ∈ foreign r α c g t → q ∈ foreign r α c g t → q ∈ halfOf (plc r α c t) β → q ≠ ν →
      ∃ Y x₀, s₀ ≤ x₀ ∧ x₀ < t ∧ (plc r α c x₀ ν).2 = Y - below w.1.col ν ∧ (∀ i ∈ halfOf (plc r α c s₀) β, i ≠ ν → ∀ u, s₀ ≤ u → u ≤ x₀ → (plc r α c u i).2 = (plc r α c s₀ i).2) ∧
        (∀ i ∈ halfOf (plc r α c s₀) β, i ≠ q → (plc r α c x₀ i).2 = Y ∨ (plc r α c x₀ i).2 = Y - below w.1.col i) ∧ Dived (folls (plc r α c s₀)) (fun u i => (plc r α c u i).2) s₀ x₀ Y ∧
          (∀ u, x₀ ≤ u → u ≤ t → -offs β (plc r α c u p).1 < inA w.1.col (plc r α c s₀) β ν) ∧ Y - 7 / 2 ≤ (tgt r α c t ν).2 ∧ Y - 7 / 2 ≤ (tgt r α c t q).2 := fun {β p ν} S q hν hq hqh qν =>
    two_low (X := X) S.flow S.three S.nn R.late L.three (R.half.2 hqh) qν (rl q (mem_foreign.1 hq).2) (low ν hν).1 (low q hq).1 (low ν hν).2 (low q hq).2 (fit ν (mem_foreign.1 hν).1.foll).1
  have g0 : (plc r α c t g).2 - row X (rk (palette w.1.col) (w.1.col g)) = (plc r α c t g).2 - (X - 7 / 2) := by rw [L.last]; unfold row; norm_num
  -- `g` is in the half of `b'`, if it is off its row; and then it is under it
  by_cases on : (plc r α c t g).2 = X - 7 / 2
  swap
  · have off : gap w.1.col (plc r α c t) X g ≠ 0 := by
      have : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - below w.1.col g) := rfl
      rw [this, eg g rfl]; exact sub_ne_zero.2 on
    have ex : ∀ f ∈ foreign r α c g t, (plc r α c t f).2 = X - below w.1.col f := fun f hf => by
      by_contra h
      exact (mem_foreign.1 hf).2 (one_hue tm D R.eight home call V (mem_foreign.1 hf).1.foll hg (sub_ne_zero.2 h) off)
    obtain ⟨β, p, hp, hpc, hto, hcl⟩ := V.own.2 (by rw [g0]; exact sub_ne_zero.2 on)
    obtain ⟨eβ, -⟩ := (D.third hp).resolve_left fun h => hc (h.2 ▸ hpc)
    rw [eβ] at hto hcl
    have own : Own b' (plc r α c t g).1 := by_contra fun h => across h hcl
    have below_row : (plc r α c t g).2 < X - 7 / 2 := by
      rcases hto with h | h
      · rw [g0] at h; linarith [h.1]
      · exact absurd own h.2
    have gh : g ∈ halfOf (plc r α c s₀) b' := R.half.2 (mem_half.2 ⟨hg, own⟩)
    -- it is enough that no call of `g` was for a low target, and that `g` was high once
    have enough : (∀ x, s₀ ≤ x → x < t → SevenLooseCut.Called r α c x g → X - 7 / 2 ≤ (tgt r α c (x + 1) g).2) → (∃ u, s₀ ≤ u ∧ u ≤ t ∧ X - 7 / 2 < (plc r α c u g).2) → False := fun h1 ⟨u, u0, u1, u2⟩ => by
      rcases kept_or_called D R.side' gh ig le_rfl h1 t R.late le_rfl with ⟨h2, -⟩ | h2
      · linarith [h2 u u0 u1, h2 t R.late le_rfl]
      · rw [rt] at h2; linarith
    by_cases A : 2 ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b').card
    · obtain ⟨hν, q, hq, hqh, qν, -⟩ := pair R call V one A
      obtain ⟨Y, x₀, x0, x1, yν, -, -, dive, -, -, -⟩ := two R.side' q hν hq hqh qν
      obtain ⟨u, u0, u1, u2⟩ := dive g (mem_folls.2 (ig s₀))
      have h9 := F'.anti F'.mem x0 x1.le le_rfl
      have h10 := ex ν' hν
      simp only at h9 yν u2
      refine enough (fun x h0 h1 hx => ?_) ⟨u, u0, u1.trans x1.le, by linarith⟩
      obtain ⟨Z, k, k1, k2, -, -, h4, h5, -⟩ := call_sees R.opn R.eight R.le R.side R.side' h0 h1 R.ind gh hx
      have h6 := F'.anti F'.mem h0 h1.le le_rfl
      have h7 := h4 fun h => (mem_foreign.1 hν).2 (by rw [h])
      have h8 : (k : ℝ) ≤ 3 := by rw [L.three] at k2; exact_mod_cast k2
      linarith
    have B : 2 ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b).card := by
      have h1 : (foreign r α c g t).card ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b).card + (foreign r α c g t ∩ halfOf (plc r α c t) b').card := (congrArg Finset.card R.split).trans_le (Finset.card_union_le _ _)
      have := L.few.1
      omega
    obtain ⟨hν, q, hq, hqh, qν, -⟩ := pair R.symm call V one B
    obtain ⟨Y, x₀, x0, x1, yν, rest, oth, dive, out, aim, -⟩ := two R.side q hν hq hqh qν
    obtain ⟨u, u0, u1, u2⟩ := dive g (mem_folls.2 (ig s₀))
    have h9 := F.anti F.mem x0 x1.le le_rfl
    have h10 := ex ν hν
    have h11 := (low ν hν).2
    simp only at h9 yν u2 aim
    refine enough (fun x h0 h1 hx => ?_) ⟨u, u0, u1.trans x1.le, by linarith⟩
    by_contra hlow
    obtain ⟨Z, k, k1, k2, p1, o1, h4, h5, -, -, see⟩ := call_sees R.opn R.eight R.le R.side R.side' h0 h1 R.ind gh hx
    have h8 : (k : ℝ) ≤ 3 := by rw [L.three] at k2; exact_mod_cast k2
    have ZX : Z < X := by linarith
    rcases Nat.lt_or_ge x₀ x with xx | xx
    swap
    · -- before the dive a third follower of the half of `b` is at the level of `ν`
      obtain ⟨i, hi, iν, iq⟩ := R.side.three q (R.half.2 hqh) qν
      obtain ⟨v, v0, v1, v2⟩ := dive i (mem_folls.2 (inner_of R.team₀ (mem_half.1 hi).1))
      have e1 := rest i hi iν v v0 v1
      have e2 := rest i hi iν x h0 xx
      have e3 := rest i hi iν x₀ x0 le_rfl
      have e4 := oth i hi iq
      have e5 := see i hi
      have := ρ1 i
      simp only at v2 e1 e2 e3 e4 e5
      have e6 : (plc r α c x i).2 = Y := by rcases e4 with h | h <;> linarith
      rcases e5 with h | h | ⟨-, h, -⟩ <;> linarith
    -- after it `ν` is at the level of the call
    have e1 := F.anti F.mem h0 h1.le le_rfl
    have e2 := F.anti F.mem x0 xx.le h1.le
    have e3 := see ν F.mem
    have e4 := out x xx.le h1.le
    have := ρ1 ν
    simp only at e1 e2 e3 e4
    have e5 : (plc r α c x ν).2 = Z := by
      rcases e3 with h | h | ⟨-, -, h, -⟩
      · exact h
      · linarith
      · exact absurd h e4.ne
    have ZY : Z ≤ X - 5 / 4 := by linarith
    by_cases gν : g = ν'
    swap
    · have e6 := F'.anti F'.mem h0 h1.le le_rfl
      have e7 := (fit ν' (mem_half.1 (R.half.1 F'.mem)).1).1
      linarith [h4 gν]
    obtain ⟨i, hi, iν⟩ := R.side'.ex
    have hit := (mem_half.1 (R.half.1 hi)).1
    have e6 := F'.anti hi h0 h1.le le_rfl
    have e7 := (fit i hit).1
    obtain ⟨v, v0, v1, v2⟩ := dive i (mem_folls.2 (inn (inner_of tm hit) s₀))
    simp only at e6 v2
    have e8 : (plc r α c x i).2 = Z := (o1 i hi (gν ▸ iν)).resolve_right fun h => by linarith
    have quiet : ∀ x', s₀ ≤ x' → x' < x → SevenLooseCut.Called r α c x' i → X ≤ (tgt r α c (x' + 1) i).2 := fun x' h0' h1' hx' => by
      exfalso
      have := tour_in F' hi iν h0' (h1'.le.trans h1.le) (rung_of_call D R.side' hi h0' (h1'.trans h1) hx') x h1'.le h1.le k k1 k2
      rw [← gν] at this
      exact absurd p1 this.ne
    rcases kept_or_called D R.side' hi (inn (inner_of tm hit)) h1.le quiet x h0 le_rfl with ⟨h2, -⟩ | h2
    · linarith [h2 v v0 (by omega), h2 x h0 le_rfl]
    · have : (tgt r α c x i).2 ≤ (plc r α c x i).2 := F'.sink x h0 h1.le i hi
      linarith
  -- `g` is on its row, so it calls the leader of its half, and the other leader is on its row
  obtain ⟨-, -, hT⟩ := D.look call.2.1
  rcases SevenLastDown.look_why tm D.even hg hT home with h | ⟨a', X', V', κ, s, -, -, hz, hw⟩
  · exact call.2.2 h
  obtain ⟨rfl, rfl⟩ := SevenLastManyLeader.reads_one tm D.even R.eight V' V
  have g1 : (plc r α c t g).2 - row X' (rk (palette w.1.col) (w.1.col g)) = 0 := by rw [g0, on, sub_self]
  have move : s ≠ 0 := fun s0 => by
    refine SevenLastManyTrue.height_ne D (t := t + 1) (ig (t + 1)) (by rw [(D.look call.2.1).2.1]; exact call.2.2) ?_
    rw [(D.look call.2.1).2.1, hz, s0]; linear_combination (-κ) * g1
  have lrow : (plc r α c t l).2 = row X' (rk (palette w.1.col) (w.1.col l)) := by
    rcases hw with ⟨-, -, h⟩ | ⟨-, β, p, hp, hpc, ho, hcl⟩ | ⟨h, -⟩
    · refine h b l Lb (lt_of_not_ge fun h => ?_)
      have h1 : rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) (w.1.col l) := rk_lt (mem_palette _ _) (lt_of_le_of_ne h (Ne.symm hc))
      have h2 : rk (palette w.1.col) (w.1.col l) ≤ 3 := L.three ▸ rk_le _ _
      rw [L.last] at h1; omega
    · obtain ⟨eβ, -⟩ := (D.third hp).resolve_left fun h => hc (h.2 ▸ hpc)
      rw [eβ] at ho hcl
      exact (across ho hcl).elim
    · exact absurd h move
  have lr : (plc r α c t l).2 ≤ X' - 3 / 2 := by
    have := ρ1 l
    have h1 : row X' (rk (palette w.1.col) (w.1.col l)) = X' - below w.1.col l := by unfold row below; ring
    rw [lrow, h1]; linarith
  -- so nobody but `ν` was called in the half of `b`
  have calm : ∀ i ∈ halfOf (plc r α c s₀) b, i ≠ ν → (∀ v, s₀ ≤ v → v ≤ t → (plc r α c v i).2 = (plc r α c s₀ i).2) ∧ i ∉ foreign r α c g t := fun i hi iν => by
    have hit := (mem_half.1 (R.half.1 hi)).1
    have quiet : ∀ x, s₀ ≤ x → x < t → SevenLooseCut.Called r α c x i → X' + 1 ≤ (tgt r α c (x + 1) i).2 := fun x h0 h1 hx => by
      exfalso
      have h3 : (plc r α c t ν).2 + below w.1.col ν ≤ (plc r α c t l).2 + 1 / 3 := (low_on F hi iν h0 (rung_of_call D R.side hi h0 h1 hx) h1.le le_rfl).1
      linarith [(fit ν (mem_half.1 (R.half.1 F.mem)).1).1]
    rcases kept_or_called D R.side hi (inn (inner_of tm hit)) le_rfl quiet t R.late le_rfl with ⟨h1, h2⟩ | h1
    · exact ⟨h1, fun h => by linarith [(low i h).1, h1 t R.late le_rfl]⟩
    · have h2 : (tgt r α c t i).2 ≤ (plc r α c t i).2 := F.sink t R.late le_rfl i hi
      linarith [(fit i hit).2, ρ1 i]
  have A : 2 ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b').card := by
    have h1 : (foreign r α c g t).card ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b).card + (foreign r α c g t ∩ halfOf (plc r α c t) b').card := (congrArg Finset.card R.split).trans_le (Finset.card_union_le _ _)
    have h2 : (foreign r α c g t ∩ halfOf (plc r α c t) b).card ≤ 1 := (Finset.card_le_card (t := {ν}) fun i hi => by
      obtain ⟨h3, h4⟩ := Finset.mem_inter.1 hi
      exact Finset.mem_singleton.2 (by_contra fun h => (calm i (R.half.2 h4) h).2 h3)).trans (Finset.card_singleton _).le
    have := L.few.1
    omega
  obtain ⟨hν, q, hq, hqh, qν, -⟩ := pair R call V one A
  obtain ⟨Y, x₀, x0, x1, yν, -, -, dive, -, -, -⟩ := two R.side' q hν hq hqh qν
  obtain ⟨j, hj, jν⟩ := R.side.ex
  have hjt := (mem_half.1 (R.half.1 hj)).1
  obtain ⟨c1, c2⟩ := calm j hj jν
  have jc : w.1.col j = w.1.col g := by_contra fun h => c2 (mem_foreign.2 ⟨inner_of tm hjt, h⟩)
  obtain ⟨u, u0, u1, u2⟩ := dive j (mem_folls.2 (inn (inner_of tm hjt) s₀))
  have h9 := F'.anti F'.mem x0 x1.le le_rfl
  have h10 := (fit ν' (mem_half.1 (R.half.1 F'.mem)).1).1
  have h11 := (fit j hjt).2
  rw [eg j jc] at h11
  simp only at h9 yν u2
  linarith [c1 u u0 (u1.trans x1.le), c1 t R.late le_rfl]

/-- **What is left of `LastRank`**: both leaders have the colour of `g` (`both`), so there are ten robots or more (`ten`).  There are four followers of the two other colours (`four`), two in each half (`pair`).  They are exactly on their
rows under `X` (`rows`), and each has an old target, on the row of `g` or at most `1/4` above it (`band`, with `low`). -/
structure BothLast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop extends LastRank r α c g X t where
  ten : 10 ≤ w.1.n
  both : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col g
  four : (foreign r α c g t).card = 4
  pair : ∀ β, Base w.1.n β → (foreign r α c g t ∩ halfOf (plc r α c t) β).card = 2
  rows : ∀ f ∈ foreign r α c g t, gap w.1.col (plc r α c t) X f = 0
  band : ∀ f ∈ foreign r α c g t, rowOf w.1.col X g ≤ (tgt r α c t f).2

/-- The part `band` of `BothLast` for the half of `b'`: both calls were under one level, not under `X`. -/
theorem band_half (R : Root r α c b b' e l l' ν ν' s₀ t T) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g (w.1.col g) X)
    (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (L : LastRank r α c g X t) (rows : ∀ f ∈ foreign r α c g t, gap w.1.col (plc r α c t) X f = 0)
    (h : 2 ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b').card) (hf : f ∈ foreign r α c g t) (hfh : f ∈ halfOf (plc r α c t) b') : rowOf w.1.col X g ≤ (tgt r α c t f).2 := by
  have D := R.opn.duo
  obtain ⟨hν, q, hq, hqh, qν, only⟩ := pair R call V one h
  have eg : rowOf w.1.col X g = X - 7 / 2 := by unfold rowOf row; rw [L.last]; norm_num
  have low : ∀ i ∈ foreign r α c g t, (tgt r α c t i).2 < (plc r α c t i).2 ∧ (tgt r α c t i).2 ≤ X - 13 / 4 := fun i hi => by
    obtain ⟨h1, h2⟩ := L.low i hi
    have h3 := (mem_foreign.1 hi).1
    exact ⟨lt_of_le_of_ne (R.sink i h3) (SevenLastManyTrue.height_ne D h3 h1), by rw [eg] at h2; linarith⟩
  have h1 : rk (palette w.1.col) (w.1.col q) ≤ 3 := L.three ▸ rk_le _ _
  have h2 : rk (palette w.1.col) (w.1.col q) ≠ 3 := fun h => (mem_foreign.1 hq).2 (rk_eq_of_mem (mem_palette _ _) (mem_palette _ _) (h.trans L.last.symm))
  have h3 : (plc r α c t ν').2 = X - below w.1.col ν' := sub_eq_zero.1 (rows ν' hν)
  obtain ⟨Y, x₀, x0, x1, yν, -, -, -, -, a1, a2⟩ := two_low (X := X) R.side'.flow R.side'.three R.side'.nn R.late L.three (R.half.2 hqh) qν (by omega) (low ν' hν).1 (low q hq).1 (low ν' hν).2 (low q hq).2
    (by rw [h3]; linarith)
  have h4 : (plc r α c t ν').2 ≤ (plc r α c x₀ ν').2 := R.side'.flow.anti R.side'.flow.mem x0 x1.le le_rfl
  rw [eg]
  rcases only f hf hfh with rfl | rfl <;> linarith

/-- **Kind one does not occur**: at the first last step after a rest, both leaders have the colour of `g`, and all of `BothLast` holds. -/
theorem both_last (R : Root r α c b b' e l l' ν ν' s₀ t T) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g)
    (V : Views w.1.col (plc r α c t) g (w.1.col g) X) (one : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)) (L : LastRank r α c g X t) : BothLast r α c g X t := by
  have D := R.opn.duo
  have tm := R.team
  have both : w.1.col l = w.1.col g ∧ w.1.col l' = w.1.col g := by
    obtain ⟨β, p, hp, hpc⟩ := L.lead
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨hpc, by_contra fun h => no_other R.symm home call V one L hpc h⟩
    · exact ⟨by_contra fun h => no_other R home call V one L hpc h, hpc⟩
  have all : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col g := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [both.1, both.2]
  have ten : 10 ≤ w.1.n := by
    have h1 : w.1.n ≠ 8 := fun h => by
      obtain ⟨β, p, hp, hpc⟩ := L.other h
      exact hpc (all β p hp)
    have h2 := D.even
    rw [Nat.not_odd_iff] at h2
    have := R.eight
    omega
  have h4 : 4 ≤ (foreign r α c g t).card := by
    have h0 := L.three
    refine (by omega : 4 ≤ 2 * ((palette w.1.col).card - 1)).trans ((SevenLastHueLeft.others_ge tm.twice (w.1.col g) (mem_palette _ _)).trans (Finset.card_le_card fun i hi => ?_))
    have h1 := (Finset.mem_filter.1 hi).2
    refine mem_foreign.2 ⟨by_contra fun h2 => ?_, h1⟩
    obtain ⟨β, h3⟩ := SevenLastHueLeft.lead_or h2
    exact h1 (all β i h3)
  have hs : (foreign r α c g t).card ≤ (foreign r α c g t ∩ halfOf (plc r α c t) b).card + (foreign r α c g t ∩ halfOf (plc r α c t) b').card := (congrArg Finset.card R.split).trans_le (Finset.card_union_le _ _)
  have c1 := L.half b (D.lead t).1
  have c2 := L.half b' (D.lead' t).1
  have rows : ∀ f ∈ foreign r α c g t, gap w.1.col (plc r α c t) X f = 0 := fun f hf => by
    by_contra h
    obtain ⟨β, p, hp, hc, -⟩ := (SevenLastPending.fit_views call.1.foll V (mem_foreign.1 hf).1.foll).2 h
    exact (mem_foreign.1 hf).2 (hc.2.1.trans (all β p hp))
  refine ⟨L, ten, all, by omega, fun β hβ => ?_, rows, fun f hf => ?_⟩
  · rcases SevenLastManyHuesSmall.only_bases D.even (D.lead t).1 (D.lead' t).1 D.ne hβ with rfl | rfl <;> omega
  · rcases R.halves (mem_foreign.1 hf).1.foll with h | h
    · exact band_half R.symm call V one L rows (by omega) hf h
    · exact band_half R call V one L rows (by omega) hf h

/-! ## 3. The joins -/

open SevenLooseInner (LastStep)
open SevenLastJoined (TwoPending Stop first_same)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs side_of)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastBareJoin (StopLeft bareEpochs)
open SevenLastHueLeft (HueLast CrowdLast HuesLast)

/-- **The smaller residual**: `SevenLastHueLeft.HueLast` with `BothLast` for the same `g` and `X`. -/
def HueSame (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ g X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧ ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∧ BothLast r α c g X t

/-- It is part of `HueLast`. -/
theorem HueSame.last (h : HueSame r α c t) : HueLast r α c t := by
  obtain ⟨g, X, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, X, h1, h2, h3, h4, h5.toLastRank⟩

/-- It needs three colours and ten robots. -/
theorem HueSame.size (h : HueSame r α c t) : (palette w.1.col).card = 3 ∧ 10 ≤ w.1.n := by
  obtain ⟨g, X, -, -, -, -, h⟩ := h
  exact ⟨h.three, h.ten⟩

/-- **The state `Root` at the first last step after a rest**, if the run is still open, both leaders are on their base columns with their targets, and a follower is called. -/
theorem root_at (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    ∃ ν ν' s₀, Root r α c b b' e l l' ν ν' s₀ t T := by
  have D := O.duo
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 O.2 hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  unfold statesEpochs SevenLastManyEightRest.restEpochs SevenLastAloneAfter.darkEpochs at hE
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  rw [Nat.add_assoc] at hE
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  obtain ⟨s₁, s1, -, -, t', t0, tT, hL, first₁, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => O.3 u (hu.trans T1) h
  obtain rfl : t' = t := first_same st St first (not_lt.1 fun h5 => h4 t' t0 h5 hL) hL fun v h5 h6 => first₁ v (s1.trans (h1.trans h5)) h6
  rcases h with h | ⟨β, p, hp, h⟩ | ⟨-, JK, -⟩
  · exact (h (call.imp fun g hg => ⟨hg, fun β p hp => (home β p hp).1⟩)).elim
  · exact (h (home β p hp).2).elim
  have JK' := fun v h5 h6 => JK v (s1.trans h5) h6
  have first₀ := fun v h5 h6 => first₁ v (s1.trans h5) h6
  have hE₃ : r.EpochsBetween (N + 2 + 1) t' T := epochs_earlier tT (epochs_fewer hE₂ (by omega))
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE₃ t0 still JK' first₀
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE₃ t0 still (fun v h1 h2 => ⟨(JK' v h1 h2).1.symm, (JK' v h1 h2).2.symm⟩) first₀
  exact ⟨ν, ν', s₀, O, n8, tT.trans T1, t0, still, S, S', fun v h1 h2 => (JK' v h1 h2).1, (JK' t' t0 le_rfl).2.loose.sink⟩

/-- **`SevenLastHueLeft.over_or_hueLast` with the smaller residual**: from a rest, every even `n ≥ 8`, three or more colours, the start is over in time, or `HueSame`, or `EightLeft`. -/
theorem over_or_hueSame (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (many : 3 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HueSame r α c t ∨ EightLeft r α c l l' s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  rcases SevenLastHueLeft.over_or_hueLast D n8 hF hH hN hJ K st St first many home call hE with h | ⟨g, X, h1, h2, h3, h4, h5⟩ | h
  · exact .inl h
  · obtain ⟨ν, ν', s₀, R⟩ := root_at ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩ n8 hH hN hJ K st St first home call hE
    exact .inr (.inl ⟨g, X, h1, h2, h3, h4, both_last R (fun β p hp => (home β p hp).1) h1 h2 h3 h5⟩)
  · exact .inr (.inr h)

/-- `SevenLastHueLeft.CrowdLast` with `HueSame` in place of `HueLast`. -/
structure CrowdSame (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (J N s T t : ℕ) : Prop where
  many : 3 ≤ (palette w.1.col).card
  two : TwoPending r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  call : ∃ g, SevenLooseCut.Called r α c t g
  kind : HueSame r α c t ∨ (EightLeft r α c l l' s T ∧
    ∀ τ, r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) τ T → ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ)

/-- It is part of `CrowdLast`. -/
theorem CrowdSame.crowd (h : CrowdSame r α c b b' l l' J N s T t) : CrowdLast r α c b b' l l' J N s T t := ⟨h.many, h.two, h.home, h.call, h.kind.imp HueSame.last id⟩

/-- **Eight robots: only `EightLeft` is left of case C**, any palette of three or more colours. -/
theorem CrowdSame.eight (h : CrowdSame r α c b b' l l' J N s T t) (n10 : w.1.n < 10) : EightLeft r α c l l' s T := h.kind.elim (fun h => absurd h.size.2 (by omega)) And.left

/-- **Ten robots or more: only `HueSame` is left of case C**, and it needs exactly three colours. -/
theorem CrowdSame.hue (h : CrowdSame r α c b b' l l' J N s T t) (n10 : 10 ≤ w.1.n) : HueSame r α c t := h.kind.resolve_right fun h => absurd h.1.1 (by omega)

/-- **`SevenLastHueLeft.over_or_crowdLast` again, with the smaller residual**: over in time, or `CrowdSame`. -/
theorem over_or_crowdSame (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (two : TwoPending r α c t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ CrowdSame r α c b b' l l' J N s T t := by
  rcases SevenLastHueLeft.over_or_crowdLast D n8 hF hH hN hJ K st St first two home call hE with h | C
  · exact .inl h
  rcases SevenLastManyEightRest.over_or_never_ready D n8 hF hH hN hJ K hE with h | ⟨calm, -⟩
  · exact .inl h
  exact (over_or_hueSame D n8 hF hH hN hJ K st St first C.many home call hE).imp_right fun h => ⟨C.many, two, home, call, h.imp_right fun h => ⟨h, calm⟩⟩

/-- `SevenLastHueLeft.HuesLast` with `CrowdSame` in place of `CrowdLast`. -/
def HuesSame (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ (StopLeft r α c e b b' l l' s₀ t ∨ CrowdSame r α c b b' l l' J N s T t)

/-- **From a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesSame` at the first last step. -/
theorem over_or_huesSame (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HuesSame r α c e b b' l l' J N s T := by
  rcases SevenLastHueLeft.over_or_huesLast D n8 hF hH hN hJ K hE with h | ⟨s₀, t, tT, S, h | C⟩
  · exact .inl h
  · exact .inr ⟨s₀, t, tT, S, .inl h⟩
  have crowd := over_or_crowdSame (t := t) (T := T) D n8 hF hH hN hJ K S.late S.step (fun v h1 h2 => S.first v (S.root.trans h1) h2) C.two C.home C.call
  unfold bareEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastJoined.joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N = L₂ at hE crowd
  generalize SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE
  exact (crowd (epochs_fewer hE (by omega))).imp_right fun h => ⟨s₀, t, tT, S, .inr h⟩

end runs

end SevenLastHueLast
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
