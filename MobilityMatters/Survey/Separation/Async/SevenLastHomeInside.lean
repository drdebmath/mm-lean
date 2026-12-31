module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeWide
public import MobilityMatters.Survey.Separation.Async.SevenLastJoined

@[expose] public section

/-!
# Even teams, a last step with both leaders on their base columns: the target of `l` is never strictly inside

Hub task 7764, after 7751 (`SevenLastHomeWide.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

**Case B, both leaders home**: at the first last step `t` after a rest both leaders are exactly on their base columns.  Task 7751 closed the state `LeftWide`, but asked that the target of `l` is not strictly inside, or that the rank of `v`
is below the rank of `a` and `l` is low.  Here this condition is removed.

## Results

1. **The state does not occur** (`not_inside`): in `LeftHome`, which is `LeftWide` without its conditions on heights and targets of the leaders, the target of `l` is not strictly inside at the first last step after a rest, or the start is
   over in time.  Even `n ≥ 8`, both orders of the ranks, any height of `l` and of its target, any target of `l'`.
2. **So the start is over in time** (`over_of_leftHome`) from `LeftHome` with the condition `aim'` of `LeftWide` on `l'`, and no condition on the target of `l`.
3. **For any colours** (`home_inwards`), even `n ≥ 8`: if at the first last step after a rest a leader is at home with its target strictly inside, and the followers of its half are within `1/4` of rows under a common height, then
   (R) all followers of its half rest at the height of the leader, or (M) exactly one follower of its half is above its row under this height.

## Why

* **The last look.**  The leader went inwards from its base column at a look `u < t`, and is still at home at `t`.  It saw a service, whose reading is its own height `Ξ`: each follower of its half was at `Ξ` or on its row under `Ξ`.  After `u` nobody of
  the half is called, as a leader at home gives no signal of a service.
* **All at `Ξ`**: then all rest (`Flow.all_rest`).  This is (R).
* **Some on their rows**: the common height is at most `Ξ + 1/4`, so nobody rests at `Ξ`; and of two followers at `Ξ` with old targets the farther one was called when the nearer one was on its row, and this one was then lower for ever
  (`Flow.nearer`).  So there is one, `j`.  It lands above its row under `Ξ`: `Flow.near_lands` if `j` is the nearest follower of the half, `Flow.far_lands` if not.  This is (M).
* **`Flow.far_lands`** compares the last call of `j`, under a reading `X`, with the call of another follower `f`.  First `Ξ < X` (`Flow.sunk`).  So `f` moved after the call of `j`.  A later call of `f` needs the leader farther inside than it can come
  (`Flow.out_stay`).  So the call of `f` was earlier, and from then on the leader is not below the ray of `j` (`Flow.rise_stay`), so the rank that it signals to `j` is at most the rank of `j`.
* **`LeftHome`**: (R) puts two colours at one height, against `near`.  In (M) the one follower is `v`, and `v` is above its row under the common height.  A final view then needs `v` to call `l'`, which has the other colour, or needs `l` on its row, and
  `l` is above it (`LeftHome.not_above`).

Sections 1 and 2 are about numbers only: one half, its heights, targets and looks (`Raw`, `Flow`).  Section 3 reads them off a run (`raw_of`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders; `O : Opn` is `D` with a frame and a start that is not over up to `T`.  `hF : IsFrame`; `hH : Low` (in the frame each leader is at most `H` above each
robot); `hN`, `hJ` are lower bounds for `N`, `J`.  *Rested* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` to `t`, `t` not counted).  `St` is `LastStep` at `t`.

`LeftHome` at `t`, in full: both leaders exactly on their base columns (`home`, `home'`); `v` a follower in the half of `l` (`fv`, `ov`); all other followers of one colour `a` (`one`), not the colour of `v` (`ne`); `l` has the colour of `v` (`cl`), `l'` the
colour `a` (`cl'`); the followers of the half of `l` beside `v` at `Y`, places and targets (`half`); all followers, places and targets, at most `1/4` from their rows under the `X` that has `Y` as the row of `a` (`near`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`not_inside`** | `O`, `8 ≤ n`, `hH`, `hN`, Rested, `St`, `outEpochs N = 2 N + 6` epochs from `t` to `T` (`hE`), `S : LeftHome` at `t` | PROVED, over time: the target of `l` is not strictly inside |
| **`over_of_leftHome`** | `D`, `8 ≤ n`, `hF`, `hH`, `hN`, `hJ`, Rested, `St`, `S : LeftHome` at `t`, `aim'` (the condition of `LeftWide` on `l'`), `J + 2 N + 6` epochs from `t` to `T` (`hE`) | PROVED, over time |
| **`home_inwards`** | `O`, `8 ≤ n`, `hH`, `hN`, Rested, `hE` as for `not_inside`, `home` (`l'` on its base column at `t`), `inw` (its target strictly inside), `near` (the followers of its half, places only, at most `1/4` from rows under one `X`) | PROVED, over time |
| `LeftHome.not_above` | `S : LeftHome`, `D`, `8 ≤ n`, `St`, `hl` (`l` has an old target), `hi` (`l` is not lower than the common height) | PROVED, one step |
| `raw_of` | `O`, `6 ≤ n`, `hB0`, `hR` (`Rel` for both leaders up to `T`), `hN`, `N + 3` epochs from `t` to `T`, `st`, `h0` (a rest at `s₀`), from `s₀` to `t` `L` (`Loose`) and `W` (no leader outside), `first` | PROVED, over time |
| `call_inside` | `O`, `t ≤ T`, `W`, `hL` (no last step at `t`), `hi`, `ho` (a follower of the half of `l'`), `hl` (it looks), `hz` (new target) | PROVED, one look |
| `signs_of`, `closer` | `Team`, `n` even, one base for `signs_of`; for `closer` the bases, `b ≠ b'`, followers `g`, `k` of different halves and `h` (the order of their distances) | PROVED, one state |
| `Flow.out_start` | `F : Flow`, `j, f ∈ H`, `f ≠ ν`, `x ≤ t`, no `Down` for `j` from `s₀` to `x`, `s₀ ≤ x`, `1 ≤ k ≤ M`, `P x = C j k`, `v x = X - S j k`, `y x ν = X - ρ ν`, `y x f = X - ρ f`, `f ≠ j` | PROVED: numbers |
| `Flow.rise_start` | `F : Flow`, `j ∈ H`, `j ≠ ν`, `f ∈ H`, `f ≠ ν`, `m ≤ t`, no `Down` for `j` from `s₀` to `m`, `s₀ ≤ m`, `1 ≤ k' ≤ M`, `P m = C f k'`, `v m = X' - S f k'`, `y m j = X'`, `y m ν = X' - ρ ν`, `X' - d j ≤ v m` | PROVED: numbers |
| `Flow.rise_stay` | `F : Flow`, `j ∈ H`, `x ≤ t`, no `Down` for `j` from `s₀` to `x`, `s₀ ≤ m`, `Down` for `ν` at `m`, `y m ν + ρ ν - d j ≤ v m` and `≤ v' m` | PROVED: numbers |
| `Flow.home` | `F : Flow`, `s₀ ≤ t`, `hq`, `qν`, `three` (two and three followers in the half), `P0` (at home), `in'` (target strictly inside), `near` | PROVED: numbers |
| `Flow.far_lands`, `Flow.near_lands`, `Flow.all_rest`, `Flow.nearer`, `Flow.sunk` | `F : Flow`; at `u` the follower(s) at the height of the leader, `pend` (an old target; for `all_rest` none), the others as stated; for `near_lands` the leader at home; for `sunk` a call at `x < u` | PROVED: numbers |
| `Raw.half`, `Raw.flow` | `R : Raw`, `hν`, `min` (`ν` is the nearest follower), `hq` (another one) | PROVED: numbers |
| the other lemmas of `Signs`, `Flow`, and `move_of`, `part_le`, `way_le`, `way_ge`, `goOut_congr`, `rooted_symm`, `home_of_leftWide`, `Within.all` | as stated | PROVED: numbers, unfolding |
| `LeftHome`, `Within`, `Signs`, `Move`, `Cal`, `Flow`, `Raw`, `Down`, `ptC`, `ptS` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`over_of_wide` without two resting followers that call no leader**, for `n = 8` and `n = 10`: not treated.  It stays a hypothesis there.
* **(M) for other colours.**  It is not shown that (M) occurs, nor that it does not; `home_inwards` is no answer to whether the start is then over.  The same holds for (R).
* **The colours in `LeftHome`**: as in `LeftWide`, one follower `v` of another colour, in the half of `l`; `l` with the colour of `v`, `l'` with the colour `a`.
* **`l'` too high**: `over_of_leftHome` keeps `aim'`, so `l'` above `Y` (or above `Y + 1/2` with the rank of `v` below the one of `a` and a target strictly inside), and a target of `l'` not below `Y`, neither outside nor in this second case, are left.
* **Followers more than `1/4` from their rows**, or a second follower of the half of `l` that is off its row.
* **A time `t` that is not the first last step after a rest**, or a run with no such rest before it.
* **Which states occur.**  It is not shown that a first last step leads to `LeftHome`, nor that its other parts are reached.  No run is given that is not over.
* **Case A2.1**, **case C**, `n = 6`, and odd teams.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeInside

/-! ## 1. One half in numbers -/

section numbers

open SevenLooseCut (Fan Ride Outs)
open SevenSeenService (On Seen1)
open SevenLooseHalves (Lie Fit Kept Leg Under)
open SevenLooseInner (GoOut)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}

/-- **The signal points of a half**: `C g k` inside and `S g k` under the reading for the follower `g` and the rank `k`; `(A g, d g)` is the one for the true rank `rnk g`.  A farther follower, or a greater rank,
has a lower signal point. -/
structure Signs (H : Finset (Fin N)) (A d ρ κ : Fin N → ℝ) (rnk : Fin N → ℕ) (M : ℕ) (C S : Fin N → ℕ → ℝ) : Prop where
  rk1 : ∀ g ∈ H, 1 ≤ rnk g
  rkM : ∀ g ∈ H, rnk g ≤ M
  row : ∀ g ∈ H, ρ g = rnk g + 1 / 2
  own : ∀ g ∈ H, A g = C g (rnk g) ∧ d g = S g (rnk g)
  pos : ∀ g ∈ H, ∀ k, 1 ≤ k → k ≤ M → 0 < C g k ∧ 0 < S g k ∧ C g k ^ 2 + S g k ^ 2 = 1 / 9
  far : ∀ g ∈ H, ∀ j ∈ H, κ g < κ j → ∀ k k', 1 ≤ k → k ≤ M → 1 ≤ k' → k' ≤ M → S g k < S j k'
  turn : ∀ j ∈ H, ∀ k k', 1 ≤ k → k' ≤ M → k < k' → S j k < S j k'

/-- **One new target of the leader** at rest at `(P, v)`: none; along the ray of one follower `g` under a reading `X`, outwards if `g` is at `X`, inwards if it is on its row; a level break; a dive. -/
def Move (H I : Finset (Fin N)) (A d ρ κ y : Fin N → ℝ) (P v P' v' : ℝ) : Prop :=
  (P' = P ∧ v' = v) ∨
  (∃ X, ∃ g ∈ H, ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ (P = s * A g ∧ v = X - s * d g) ∧ (P' = s' * A g ∧ v' = X - s' * d g) ∧
    (∀ q ∈ H, y q = X ∨ y q = X - ρ q) ∧ (∀ q ∈ H, κ q < κ g → y q = X - ρ q) ∧ ((s < s' ∧ y g = X) ∨ (s' < s ∧ y g = X - ρ g))) ∨
  (v' = v ∧ P' ≤ P ∧ Under I y v) ∨ (P' = P ∧ v' ≤ v ∧ ∀ g ∈ I, v - 3 / 4 ≤ y g)

/-- **A call of `f`** for the rank `k` under `X`, with the new target `z'`. -/
def Cal (H : Finset (Fin N)) (ρ κ : Fin N → ℝ) (M : ℕ) (C S : Fin N → ℕ → ℝ) (f : Fin N) (y : Fin N → ℝ) (P v z' : ℝ) : Prop :=
  ∃ X, ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ P = C f k ∧ v = X - S f k ∧ (∀ q ∈ H, q ≠ f → y q = X ∨ y q = X - ρ q) ∧ (∀ q ∈ H, κ q < κ f → y q = X - ρ q) ∧ y f ≤ X ∧
    X - (k + 1 / 2) ≤ z'

/-- **The events of one half** from `s₀` to `t`, in numbers: heights `y` and targets `z` of the followers, place `(P, v)` and target `(P', v')` of the leader, `P` counted inwards.  At `s₀` all rest.
`half` is `SevenLoosePending.HalfKept` at each time. -/
structure Flow (H I : Finset (Fin N)) (A d ρ κ : Fin N → ℝ) (rnk : Fin N → ℕ) (M : ℕ) (C S : Fin N → ℕ → ℝ) (ν : Fin N) (y z : ℕ → Fin N → ℝ) (P v P' v' : ℕ → ℝ) (s₀ t : ℕ) : Prop where
  fan : Fan H A d ρ κ
  sg : Signs H A d ρ κ rnk M C S
  sub : H ⊆ I
  mem : ν ∈ H
  min : ∀ g ∈ H, g ≠ ν → κ ν < κ g
  sink : ∀ w, s₀ ≤ w → w ≤ t → ∀ g ∈ H, z w g ≤ y w g
  fall : ∀ w, s₀ ≤ w → w < t → ∀ g ∈ H, y (w + 1) g ≤ y w g ∧ z w g ≤ y (w + 1) g
  root : (P' s₀ = P s₀ ∧ v' s₀ = v s₀) ∧ ∀ g ∈ H, z s₀ g = y s₀ g
  foll : ∀ w, s₀ ≤ w → w < t → ∀ f ∈ H, z (w + 1) f = z w f ∨ Cal H ρ κ M C S f (y w) (P w) (v w) (z (w + 1) f)
  lead : ∀ w, s₀ ≤ w → w < t →
    ((P' (w + 1) = P' w ∧ v' (w + 1) = v' w) ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ P (w + 1) = P w + β * (P' w - P w) ∧ v (w + 1) = v w + β * (v' w - v w)) ∨
    ((P (w + 1) = P w ∧ v (w + 1) = v w) ∧ (P' w = P w ∧ v' w = v w) ∧ Move H I A d ρ κ (y w) (P w) (v w) (P' (w + 1)) (v' (w + 1)))
  half : ∀ w, s₀ ≤ w → w ≤ t → ∃ a, (∀ g ∈ H, g ≠ ν → ∀ k, 1 ≤ k → k ≤ M → C g k < a) ∧ (∀ k, 1 ≤ k → k ≤ M → a ≤ C ν k) ∧
    ((Fit H I ρ (y w) ν (d ν / A ν) a (P w) (v w) (P' w) (v' w) (z w ν) ∧ ∀ g ∈ H, g ≠ ν → z w g = y w g) ∨ Kept (ρ ν) a (P w) (v w) (P' w) (v' w) (y w ν))

/-- A signal point is at most `1/3` under the reading. -/
theorem Signs.third (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ M) : S g k ≤ 1 / 3 := by
  obtain ⟨h3, h4, h5⟩ := G.pos g hg k h1 h2
  nlinarith

/-- The numbers of the signal point for the true rank. -/
theorem Signs.nums (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) : 0 < A g ∧ 0 < d g ∧ d g ≤ 1 / 3 ∧ 3 / 2 ≤ ρ g := by
  obtain ⟨h1, h2⟩ := G.own g hg
  obtain ⟨h3, h4, -⟩ := G.pos g hg _ (G.rk1 g hg) (G.rkM g hg)
  have h5 : (1 : ℝ) ≤ rnk g := by exact_mod_cast G.rk1 g hg
  exact ⟨by rw [h1]; exact h3, by rw [h2]; exact h4, by rw [h2]; exact G.third hg (G.rk1 g hg) (G.rkM g hg), by rw [G.row g hg]; linarith⟩

/-- Farther inside is higher. -/
theorem Signs.wide (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) (hj : j ∈ H) {k k' : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ M) (h1' : 1 ≤ k') (h2' : k' ≤ M) (h : S g k < S j k') : C j k' < C g k := by
  obtain ⟨a1, a2, a3⟩ := G.pos g hg k h1 h2
  obtain ⟨b1, b2, b3⟩ := G.pos j hj k' h1' h2'
  by_contra hc
  nlinarith [not_lt.1 hc]

/-- **Two rays through one point**: seen on the ray of a nearer follower the reading is lower than at a signal point of `j`. -/
theorem Signs.cross (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) (hj : j ∈ H) (hκ : κ g < κ j) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ M) {σ X X₀ P v : ℝ} (e1 : P = σ * A g) (e2 : v = X₀ - σ * d g)
    (e3 : P = C j k) (e4 : v = X - S j k) : X₀ < X := by
  obtain ⟨a1, a2, -, -⟩ := G.nums hg
  obtain ⟨o1, o2⟩ := G.own g hg
  obtain ⟨b1, b2, -⟩ := G.pos j hj k h1 h2
  have h3 := G.far g hg j hj hκ _ _ (G.rk1 g hg) (G.rkM g hg) h1 h2
  have h4 := G.wide hg hj (G.rk1 g hg) (G.rkM g hg) h1 h2 h3
  rw [← o2] at h3; rw [← o1] at h4
  have h5 : C j k * d g < S j k * A g := by nlinarith
  have h6 : 0 < (S j k - σ * d g) * A g := by
    have : σ * d g * A g = C j k * d g := by rw [← e3, e1]; ring
    nlinarith
  have := (pos_iff_pos_of_mul_pos h6).2 a1
  linarith

variable {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- The follower `q` is more than `3/4` under the leader and under its target. -/
def Down (y : ℕ → Fin N → ℝ) (v v' : ℕ → ℝ) (q : Fin N) (w : ℕ) : Prop := y w q + 3 / 4 < v w ∧ y w q + 3 / 4 < v' w

namespace Flow

/-- A follower only sinks. -/
theorem anti (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hg : g ∈ H) {w w' : ℕ} (h0 : s₀ ≤ w) (h : w ≤ w') : w' ≤ t → y w' g ≤ y w g := by
  induction w', h using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ w' h ih => exact fun h1 => (F.fall w' (by omega) h1 g hg).1.trans (ih (by omega))

/-- **The last call of a pending follower.** -/
theorem last (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) {u : ℕ} (h0 : s₀ ≤ u) : u ≤ t → z u f < y u f →
    ∃ x, s₀ ≤ x ∧ x < u ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z u f) ∧ ∀ w, x < w → w ≤ u → z w f = z u f := by
  induction u, h0 using Nat.le_induction with
  | base => intro _ h; rw [F.root.2 f hf] at h; exact absurd h (lt_irrefl _)
  | succ u h0 ih =>
    intro h1 h2
    rcases F.foll u h0 h1 f hf with h | h
    · have h3 := (F.fall u h0 h1 f hf).1
      obtain ⟨x, x1, x2, x3, x4⟩ := ih (by omega) (by rw [← h]; linarith)
      refine ⟨x, x1, by omega, by rw [h]; exact x3, fun w h4 h5 => ?_⟩
      rcases Nat.lt_or_ge u w with h6 | h6
      · obtain rfl : w = u + 1 := by omega
        rfl
      · rw [h]; exact x4 w h4 h6
    · exact ⟨u, h0, Nat.lt_succ_self u, h, fun w h4 h5 => by rw [show w = u + 1 by omega]⟩

/-- A follower that rests at `w` and is not called up to `w'` does not move. -/
theorem still (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) {w w' : ℕ} (h0 : s₀ ≤ w) (h : w ≤ w') (rest : z w f = y w f) : w' ≤ t →
    (∀ x, w ≤ x → x < w' → z (x + 1) f = z x f) → y w' f = y w f ∧ z w' f = y w f := by
  induction w', h using Nat.le_induction with
  | base => exact fun _ _ => ⟨rfl, rest⟩
  | succ w' h ih =>
    intro h1 h2
    obtain ⟨h3, h4⟩ := ih (by omega) fun x h3 h4 => h2 x h3 (by omega)
    obtain ⟨h5, h6⟩ := F.fall w' (by omega) h1 f hf
    exact ⟨by linarith, by rw [h2 w' h (by omega), h4]⟩

/-- The target only changes by a call. -/
theorem same (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) {w w' : ℕ} (h0 : s₀ ≤ w) (h : w ≤ w') (h1 : w' ≤ t)
    (no : ∀ x, w ≤ x → x < w' → ¬ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f)) : z w' f = z w f := by
  induction w', h using Nat.le_induction with
  | base => rfl
  | succ w' h ih =>
    rw [← ih (by omega) fun x h3 h4 => no x h3 (by omega)]
    exact (F.foll w' (by omega) h1 f hf).resolve_right (no w' h (by omega))

/-- In a good view the reading is at most `1/3` above the leader. -/
theorem ray_near (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hg : g ∈ H) {s X : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : X - s * d g ≤ X ∧ X - 1 / 3 ≤ X - s * d g := by
  obtain ⟨-, h1, h2, -⟩ := F.sg.nums hg
  constructor <;> nlinarith

/-- **A follower that is `Down` stays so.** -/
theorem down_next (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) {w : ℕ} (h0 : s₀ ≤ w) (h1 : w < t) (h : Down y v v' q w) : Down y v v' q (w + 1) := by
  obtain ⟨h2, h3⟩ := h
  have h4 := (F.fall w h0 h1 q hq).1
  rcases F.lead w h0 h1 with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, m⟩
  · refine ⟨?_, by rw [e2]; linarith⟩
    have := SevenLooseHalves.lt_mix b0 b1 h2 h3
    rw [e4]; linarith
  refine ⟨by rw [e2]; linarith, ?_⟩
  rcases m with ⟨-, e⟩ | ⟨X, g, hg, s, s', s0, s1, s0', s1', ⟨-, a2⟩, ⟨-, a4⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
  · rw [e]; linarith
  · obtain ⟨n1, n2⟩ := F.ray_near hg (X := X) s0 s1
    obtain ⟨n3, n4⟩ := F.ray_near hg (X := X) s0' s1'
    have r := (F.sg.nums hq).2.2.2
    rcases all q hq with h5 | h5 <;> linarith
  · rw [e]; linarith
  · linarith [e q (F.sub hq)]

/-- `Down` lasts. -/
theorem down_on (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) {w w' : ℕ} (h0 : s₀ ≤ w) (h1 : w ≤ w') (h : Down y v v' q w) : w' ≤ t → Down y v v' q w' := by
  induction w', h1 using Nat.le_induction with
  | base => exact fun _ => h
  | succ w' h1 ih => exact fun h2 => F.down_next hq (by omega) h2 (ih (by omega))

/-- **The leg of the leader at `m`**: it rests since `s₀`, or its target is from a *Look* at some `w₀ < m` and it is on the way since. -/
theorem leg (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) {m : ℕ} (h0 : s₀ ≤ m) : m ≤ t →
    ((P' m = P m ∧ v' m = v m) ∧ P m = P s₀ ∧ v m = v s₀) ∨ ∃ w₀, s₀ ≤ w₀ ∧ w₀ < m ∧ (P' w₀ = P w₀ ∧ v' w₀ = v w₀) ∧ Move H I A d ρ κ (y w₀) (P w₀) (v w₀) (P' m) (v' m) ∧
      ∀ w, w₀ ≤ w → w ≤ m → ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ P w = P w₀ + γ * (P' m - P w₀) ∧ v w = v w₀ + γ * (v' m - v w₀) ∧ (P w₀ ≤ P' m → P w ≤ P m) := by
  induction m, h0 using Nat.le_induction with
  | base => exact fun _ => .inl ⟨F.root.1, rfl, rfl⟩
  | succ m h0 ih =>
    intro h1
    rcases F.lead m h0 h1 with ⟨⟨e1, e2⟩, β, b0, b1, e3, e4⟩ | ⟨⟨e1, e2⟩, e3, mv⟩
    · rcases ih (by omega) with ⟨⟨h2, h3⟩, h4, h5⟩ | ⟨w₀, w1, w2, w3, w4, w5⟩
      · rw [h2, sub_self, mul_zero, add_zero] at e3
        rw [h3, sub_self, mul_zero, add_zero] at e4
        exact .inl ⟨⟨by rw [e1, e3, h2], by rw [e2, e4, h3]⟩, by rw [e3, h4], by rw [e4, h5]⟩
      · refine .inr ⟨w₀, w1, by omega, w3, by rw [e1, e2]; exact w4, fun w h2 h3 => ?_⟩
        rw [e1, e2]
        rcases Nat.lt_or_ge m w with h4 | h4
        · obtain rfl : w = m + 1 := by omega
          obtain ⟨γ, g0, g1, e5, e6, -⟩ := w5 m w2.le le_rfl
          refine ⟨γ + β * (1 - γ), by nlinarith, by nlinarith, ?_, ?_, fun _ => le_rfl⟩
          · rw [e3, e5]; ring
          · rw [e4, e6]; ring
        · obtain ⟨γ, g0, g1, e5, e6, e7⟩ := w5 w h2 h4
          refine ⟨γ, g0, g1, e5, e6, fun h5 => (e7 h5).trans ?_⟩
          obtain ⟨γ', g0', g1', e5', -, -⟩ := w5 m w2.le le_rfl
          have : 0 ≤ P' m - P m := by rw [e5']; nlinarith
          rw [e3]; nlinarith
    · refine .inr ⟨m, h0, Nat.lt_succ_self m, e3, mv, fun w h2 h3 => ⟨0, le_rfl, zero_le_one, ?_, ?_, fun _ => ?_⟩⟩ <;>
      · obtain rfl | rfl : w = m ∨ w = m + 1 := by omega
        all_goals simp [e1, e2]

/-- **At a call of `f`, not the nearest one**, the nearest one is on its row, and the leader, place and target, is at most `1/3` under the reading. -/
theorem at_call (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (fν : f ≠ ν) {x k : ℕ} {X : ℝ} (h0 : s₀ ≤ x) (h1 : x ≤ t) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C f k)
    (e2 : v x = X - S f k) (near : ∀ q ∈ H, κ q < κ f → y x q = X - ρ q) : X - 1 / 3 ≤ v x ∧ X - 1 / 3 ≤ v' x ∧ ∀ q ∈ H, y x q = X - ρ q → Down y v v' q x := by
  have e0 := near ν F.mem (F.min f hf fν)
  have h2 := F.sg.third hf k1 k2
  have key : X - 1 / 3 ≤ v' x := by
    obtain ⟨a, a1, -, ⟨h3, -⟩ | h3⟩ := F.half x h0 h1
    · have := (h3.mark (by rw [e1]; exact a1 f hf fν k k1 k2) (by rw [e0, e2]; linarith)).2.1
      rw [e0] at this; linarith
    · have := h3.2.1
      rw [e0] at this; linarith
  refine ⟨by rw [e2]; linarith, key, fun q hq h => ?_⟩
  have := (F.sg.nums hq).2.2.2
  unfold Down
  rw [h]; constructor <;> linarith

/-- **While a follower `j` is pending at `u`, every nearer one was on its row at its call**, so none is at the height of the leader at `u`. -/
theorem nearer (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t) (pend : z u j < y u j) (hg : g ∈ H) (hκ : κ g < κ j) : y u g < v u := by
  obtain ⟨x, x1, x2, ⟨X, k, k1, k2, e1, e2, -, near, -⟩, -⟩ := F.last hj h0 h1 pend
  have jν : j ≠ ν := fun h => by
    subst h
    by_cases h : g = j
    · rw [h] at hκ; exact lt_irrefl _ hκ
    · exact lt_asymm hκ (F.min g hg h)
  have := F.down_on hg x1 x2.le ((F.at_call hj jν x1 (by omega) k1 k2 e1 e2 near).2.2 g hg (near g hg hκ)) h1
  linarith [this.1]

/-- **If all followers of the half are at the height of the leader at `u`, they rest.** -/
theorem all_rest (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (qν : q ≠ ν) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t) (all : ∀ g ∈ H, y u g = v u) (hj : j ∈ H) :
    z u j = y u j := by
  by_contra h
  have pend := lt_of_le_of_ne (F.sink u h0 h1 j hj) h
  by_cases jν : j ≠ ν
  · have := F.nearer hj h0 h1 pend F.mem (F.min j hj jν)
    rw [all ν F.mem] at this; exact lt_irrefl _ this
  obtain rfl := not_not.1 jν
  obtain ⟨x, x1, x2, ⟨X, k, k1, k2, e1, e2, oth, -, le, -⟩, zc⟩ := F.last hj h0 h1 pend
  have rj := (F.sg.nums hj).2.2.2
  have rq := (F.sg.nums hq).2.2.2
  have yj : ∀ w, x ≤ w → w ≤ u → v u ≤ y w j := fun w h2 h3 => by rw [← all j hj]; exact F.anti hj (by omega) h3 h1
  have yq : ∀ w, x ≤ w → w ≤ u → v u ≤ y w q := fun w h2 h3 => by rw [← all q hq]; exact F.anti hq (by omega) h3 h1
  have nd : ∀ w, x ≤ w → w ≤ u → ¬ Down y v v' q w := fun w h2 h3 h4 => by
    have := (F.down_on hq (by omega) h3 h4 h1).1
    rw [all q hq] at this; linarith
  -- the nearest follower is never low, so the others rest, and the leader does not rise
  have fit : ∀ w, x < w → w ≤ u → (∀ g ∈ H, g ≠ j → z w g = y w g) ∧ (y w q + 3 / 4 < v w → False) ∧ (v' w ≤ v w ∨ v u + 7 / 6 ≤ v w ∧ v u + 7 / 6 ≤ v' w) := fun w h2 h3 => by
    have y1 := yj w h2.le h3
    obtain ⟨a, -, -, ⟨T, rest⟩ | K⟩ := F.half w (by omega) (by omega)
    · refine ⟨rest, fun h4 => nd w h2.le h3 ⟨h4, T.others q hq qν h4⟩, ?_⟩
      rcases T.leg with ⟨h4, h5, -⟩ | ⟨h4, -⟩
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl h4
    · -- `Kept` lasts only if `j` is under the leader; the leader then is high over all of the half at `u`
      exfalso
      obtain ⟨K1, K2, -, -⟩ := K
      have : ∀ w', w ≤ w' → w' ≤ u → y w' j + ρ j ≤ v w' + 1 / 3 ∧ y w' j + ρ j ≤ v' w' + 1 / 3 := by
        intro w' h4
        induction w', h4 using Nat.le_induction with
        | base => exact fun _ => ⟨K1, K2⟩
        | succ w' h4 ih =>
          intro h5
          have h6 := (F.fall w' (by omega) (by omega) j hj).1
          have h7 := ih (by omega)
          have hd : Down y v v' j w' := ⟨by linarith [h7.1], by linarith [h7.2]⟩
          rcases F.lead w' (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -, m⟩
          · have := SevenLooseHalves.le_mix' (a := y w' j + ρ j - 1 / 3) b0 b1 (by linarith [h7.1] : _ ≤ v w') (by linarith [h7.2] : _ ≤ v' w')
            exact ⟨by rw [a4]; linarith, by rw [a2]; linarith [h7.2]⟩
          refine ⟨by rw [a2]; linarith [h7.1], ?_⟩
          rcases m with ⟨-, e⟩ | ⟨X', g, hg, s, s', s0, s1, s0', s1', ⟨-, a5⟩, ⟨-, a6⟩, al, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
          · rw [e]; linarith [h7.1]
          · obtain ⟨n1, n2⟩ := F.ray_near hg (X := X') s0 s1
            obtain ⟨n3, n4⟩ := F.ray_near hg (X := X') s0' s1'
            rcases al j hj with h8 | h8 <;> linarith [h7.1]
          · rw [e]; linarith [h7.1]
          · linarith [e j (F.sub hj), h7.1]
      have h4 := (this u h3 le_rfl).1
      rw [all j hj] at h4; linarith
  have h2 := F.sg.third hj k1 k2
  have h3 := (F.sg.pos j hj k k1 k2).2.1
  have qx : ∀ w, x < w → w ≤ u → y w q = v u := by
    intro w h4 h5
    have := F.still hq (by omega) h5 ((fit w h4 h5).1 q hq qν) h1 fun x' h6 h7 => by
      have a1 := (fit x' (by omega) (by omega)).1 q hq qν
      have a2 := (fit (x' + 1) (by omega) (by omega)).1 q hq qν
      obtain ⟨a3, a4⟩ := F.fall x' (by omega) (by omega) q hq
      rw [a2, a1]; linarith
    rw [← all q hq, this.1]
  have vx : v x < v u := by
    have q1 : y (x + 1) q = v u := qx _ (Nat.lt_succ_self x) x2
    have fx := F.fall x x1 (by omega) q hq
    rcases oth q hq qν with h4 | h4
    · -- `q` rests from the call on
      by_cases h5 : y x q = v u
      · rw [e2, ← h4, h5]; linarith
      · -- it moved in the step of the call, and was pending before; then `Kept` holds
        exfalso
        obtain ⟨a, a1, a2, ⟨-, rest⟩ | K⟩ := F.half x x1 (by omega)
        · have := rest q hq qν
          exact h5 (by linarith [fx.1, fx.2])
        · have := K.1
          linarith [K.2.2.1, a2 k k1 k2, e1]
    · exfalso
      obtain ⟨a, a1, a2, ⟨T, -⟩ | K⟩ := F.half x x1 (by omega)
      · have h5 : y x q + 3 / 4 < v x := by rw [h4, e2]; linarith
        exact nd x le_rfl x2.le ⟨h5, T.others q hq qν h5⟩
      · linarith [K.2.2.1, a2 k k1 k2, e1]
  have vw : ∀ w, x < w → w ≤ u → v w < v u := by
    intro w h4
    induction w, h4 using Nat.le_induction with
    | base =>
      intro h5
      rcases F.lead x x1 (by omega) with ⟨-, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -⟩
      · have h6 : v' x ≤ v x := by
          obtain ⟨a, a1, a2, ⟨T, -⟩ | K⟩ := F.half x x1 (by omega)
          · rcases T.leg with ⟨h6, -, -⟩ | ⟨h6, -⟩
            · linarith [yj x le_rfl x2.le]
            · exact h6
          · linarith [K.2.2.1, a2 k k1 k2, e1]
        rw [a4]; nlinarith
      · rw [a2]; exact vx
    | succ w h4 ih =>
      intro h5
      have h6 := ih (by omega)
      rcases F.lead w (by omega) (by omega) with ⟨-, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -⟩
      · have h7 : v' w ≤ v w := (fit w h4 (by omega)).2.2.resolve_right fun h => by linarith [h.1]
        rw [a4]; nlinarith
      · rw [a2]; exact h6
  exact lt_irrefl _ (vw u x2 le_rfl)

/-- **The nearest follower, pending at `u` at the height of the leader** while another one is on its row under this height, has a target `1` or more above its own row. -/
theorem near_lands (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t) (P0 : P u = 0) (y0 : y u ν = v u) (pend : z u ν < y u ν)
    (hf : f ∈ H) (fν : f ≠ ν) (yf : y u f = v u - ρ f) : v u - ρ ν + 1 ≤ z u ν := by
  have rν := (F.sg.nums F.mem).2.2.2
  have rf := (F.sg.nums hf).2.2.2
  obtain ⟨a, a1, a2, ⟨T, -⟩ | K⟩ := F.half u h0 h1
  swap
  · linarith [K.1]
  have a0 : 0 < a := (F.sg.pos f hf 1 le_rfl ((F.sg.rk1 f hf).trans (F.sg.rkM f hf))).1.trans (a1 f hf fν 1 le_rfl ((F.sg.rk1 f hf).trans (F.sg.rkM f hf)))
  rcases T.pend pend with h | ⟨X, k1, k2, k3, k4⟩
  · linarith [h.1]
  have eX : X = v u := by
    rcases k1 f hf fν with h | ⟨h, -⟩
    · linarith
    · linarith
  rcases k4 with h | ⟨-, h⟩
  · linarith
  · have := (h (by rw [P0]; exact a0)).2.1
    rw [P0] at this; linarith

/-- A part of a number is at most a bound of this number. -/
theorem part_le {s a c : ℝ} (h1 : s ≤ 1) (h2 : 0 ≤ a) (h3 : a ≤ c) : s * a ≤ c := (mul_le_of_le_one_left h2 h1).trans h3

/-- On the way from `a` down to `b` one is not below `b`. -/
theorem way_le {a b γ : ℝ} (g1 : γ ≤ 1) (h : b ≤ a) : b ≤ a + γ * (b - a) := by
  have := mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)
  linarith

/-- On the way from `a` down to `b` one is not above `a`. -/
theorem way_ge {a b γ : ℝ} (g0 : 0 ≤ γ) (h : b ≤ a) : a + γ * (b - a) ≤ a := by
  have := mul_nonneg g0 (sub_nonneg.2 h)
  linarith

/-- **A Look while `j` is not `Down`**: a ride is on the ray of `j` or of a nearer follower, under the height of `j`. -/
theorem look (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {w : ℕ} {p₁ v₁ : ℝ} (e : v' w = v w) (nd : ¬ Down y v v' j w) (m : Move H I A d ρ κ (y w) (P w) (v w) p₁ v₁) :
    (p₁ = P w ∧ v₁ = v w) ∨
    (∃ g ∈ H, ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ (P w = s * A g ∧ v w = y w j - s * d g) ∧ (p₁ = s' * A g ∧ v₁ = y w j - s' * d g) ∧
      (∀ q ∈ H, y w q = y w j ∨ y w q = y w j - ρ q) ∧ (∀ q ∈ H, κ q < κ g → y w q = y w j - ρ q) ∧ ((s < s' ∧ y w g = y w j) ∨ (s' < s ∧ y w g = y w j - ρ g)) ∧ (g = j ∨ κ g < κ j)) ∨
    (v₁ = v w ∧ p₁ ≤ P w ∧ Under I (y w) (v w)) ∨ (p₁ = P w ∧ v₁ ≤ v w ∧ ∀ g ∈ I, v w - 3 / 4 ≤ y w g) := by
  rcases m with h | ⟨X, g, hg, s, s', s0, s1, s0', s1', a, b, all, near, dir⟩ | h | h
  · exact .inl h
  · have rj := (F.sg.nums hj).2.2.2
    have n1 := (F.ray_near hg (X := X) s0 s1).2
    rw [← a.2] at n1
    have hr : y w j ≠ X - ρ j := fun h => nd ⟨by rw [h]; linarith, by rw [h, e]; linarith⟩
    have eX : X = y w j := ((all j hj).resolve_right hr).symm
    subst eX
    refine .inr (.inl ⟨g, hg, s, s', s0, s1, s0', s1', a, b, all, near, dir, ?_⟩)
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact hr (near j hj (lt_of_le_of_ne (not_lt.1 h2) fun h => h1 (F.fan.key g hg j hj h.symm)))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- At a call of `j` the target of the leader too is under the ray of the call. -/
theorem sunk_start (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {x k : ℕ} {X : ℝ} (h1 : x ≤ t) (nd : ∀ w, s₀ ≤ w → w ≤ x → ¬ Down y v v' j w)
    (x1 : s₀ ≤ x) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C j k) (e2 : v x = X - S j k) (yx : y x j = X) :
    v' x < X ∧ P' x * S j k ≤ (X - v' x) * C j k := by
  obtain ⟨c0, s0, cs⟩ := F.sg.pos j hj k k1 k2
  obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
  rcases F.leg x1 h1 with ⟨⟨a1, a2⟩, -⟩ | ⟨w₀, w1, w2, ⟨a1, a2⟩, m, way⟩
  · rw [a1, a2, e1, e2]; exact ⟨by linarith, by nlinarith⟩
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way x w2.le le_rfl
  have hX : X ≤ y w₀ j := by rw [← yx]; exact F.anti hj w1 w2.le (by omega)
  rcases F.look hj a2 (nd w₀ w1 (by omega)) m with ⟨b1, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, dir, gj⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
  · rw [b1, sub_self, mul_zero, add_zero] at a3
    rw [b2, sub_self, mul_zero, add_zero] at a4
    rw [b1, b2, ← a3, ← a4, e1, e2]; exact ⟨by linarith, by nlinarith⟩
  · have c1 : P x = (s + γ * (s' - s)) * A g := by rw [a3, b1.1, b2.1]; ring
    have c2 : v x = y w₀ j - (s + γ * (s' - s)) * d g := by rw [a4, b1.2, b2.2]; ring
    rcases gj with rfl | gj
    · have ss : s < s' := by
        rcases dir with h | h
        · exact h.1
        · linarith [h.2, (F.sg.nums hj).2.2.2]
      have q1 : s + γ * (s' - s) ≤ s' := by nlinarith
      obtain ⟨o1, o2⟩ := F.sg.own g hj
      obtain ⟨-, -, o3⟩ := F.sg.pos g hj _ (F.sg.rk1 g hj) (F.sg.rkM g hj)
      rw [← o1, ← o2] at o3
      have q0 : 0 ≤ s + γ * (s' - s) := by nlinarith
      generalize s + γ * (s' - s) = σ at *
      have q2 : S g k ≤ σ * d g := by linarith
      have q3 : C g k = σ * A g := by rw [← e1, c1]
      have q6 : S g k ^ 2 ≤ (σ * d g) ^ 2 := pow_le_pow_left₀ s0.le q2 2
      have q7 : σ ^ 2 * (A g ^ 2 + d g ^ 2) = σ ^ 2 * (1 / 9) := by rw [o3]
      rw [q3] at cs
      have q8 : 1 ≤ σ ^ 2 := by linarith
      have q4 : σ = 1 := le_antisymm (by linarith) (by by_contra h; nlinarith)
      have q5 : s' = 1 := by linarith
      subst q4 q5
      have q9 : X - (y w₀ g - 1 * d g) = S g k := by linarith
      rw [b2.1, b2.2, q9, q3]
      exact ⟨by linarith, by linarith⟩
    · exact absurd (F.sg.cross hg hj gj k1 k2 c1 c2 e1 e2) (not_lt.2 hX)
  · have a5 : P' x ≤ P x := by rw [a3]; exact way_le g1 b2
    have a6 : v' x = v x := by rw [a4, b1]; ring
    rw [a6, e2]; rw [e1] at a5; exact ⟨by linarith, by nlinarith⟩
  · have a5 : P' x = P x := by rw [a3, b1]; ring
    have a6 : v' x ≤ v x := by rw [a4]; exact way_le g1 b2
    rw [a5, e1]; rw [e2] at a6; exact ⟨by linarith, by nlinarith⟩

/-- **A pending follower `j`, not the nearest one, at the height of the leader at `u`, has sunk since its call.** -/
theorem sunk (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {u x k : ℕ} {X : ℝ} (h1 : u ≤ t) (nd : ∀ w, s₀ ≤ w → w ≤ u → ¬ Down y v v' j w)
    (yu : y u j = v u) (x1 : s₀ ≤ x) (x2 : x < u) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C j k) (e2 : v x = X - S j k) (le : y x j ≤ X)
    (low : ∀ g ∈ H, κ g < κ j → Down y v v' g x) : y u j < X := by
  by_contra hc
  have yj : ∀ w, x ≤ w → w ≤ u → y w j = X := fun w a b => le_antisymm ((F.anti hj x1 a (by omega)).trans le) ((not_lt.1 hc).trans (F.anti hj (by omega) b h1))
  obtain ⟨c0, s0, cs⟩ := F.sg.pos j hj k k1 k2
  obtain ⟨A0, d0, -, -⟩ := F.sg.nums hj
  have start := F.sunk_start hj (by omega) (fun w a b => nd w a (by omega)) x1 k1 k2 e1 e2 (yj x le_rfl x2.le)
  have key : ∀ w, x ≤ w → w ≤ u → (v w < X ∧ P w * S j k ≤ (X - v w) * C j k) ∧ v' w < X ∧ P' w * S j k ≤ (X - v' w) * C j k := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => exact fun _ => ⟨⟨by rw [e2]; linarith, by rw [e1, e2]; nlinarith⟩, start⟩
    | succ w h ih =>
      intro h2
      obtain ⟨⟨i1, i2⟩, i3, i4⟩ := ih (by omega)
      rcases F.lead w (by omega) (by omega) with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, ⟨-, a3⟩, m⟩
      · refine ⟨⟨by rw [a4]; linarith [SevenLooseHalves.lt_mix b0 b1 (neg_lt_neg i1) (neg_lt_neg i3)], ?_⟩, by rw [a2]; exact i3, by rw [a1, a2]; exact i4⟩
        rw [a3, a4]; nlinarith [mul_le_mul_of_nonneg_left i2 (sub_nonneg.2 b1), mul_le_mul_of_nonneg_left i4 b0]
      refine ⟨⟨by rw [a2]; exact i1, by rw [a1, a2]; exact i2⟩, ?_⟩
      have yw := yj w h (by omega)
      rcases F.look hj a3 (nd w (by omega) (by omega)) m with ⟨b1, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, dir, gj⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
      · rw [b1, b2]; exact ⟨i1, i2⟩
      · rw [yw] at b1 b2 dir
        obtain ⟨Ag, dg, -, rg⟩ := F.sg.nums hg
        have s0' : 0 < s := lt_of_le_of_ne t0 fun h => by rw [b1.2, ← h] at i1; linarith
        rw [b1.1, b1.2] at i2
        have i5 : A g * S j k ≤ d g * C j k := by
          have : s * (A g * S j k) ≤ s * (d g * C j k) := by linarith
          exact le_of_mul_le_mul_left this s0'
        rcases gj with rfl | gj
        · have ss : 0 < s' := by
            rcases dir with h | h
            · linarith [h.1]
            · linarith [h.2]
          rw [b2.1, b2.2]
          exact ⟨by linarith [mul_pos ss dg], by linarith [mul_le_mul_of_nonneg_left i5 t0']⟩
        · exfalso
          have h3 := F.sg.far g hg j hj gj _ _ (F.sg.rk1 g hg) (F.sg.rkM g hg) k1 k2
          have h4 := F.sg.wide hg hj (F.sg.rk1 g hg) (F.sg.rkM g hg) k1 k2 h3
          rw [← (F.sg.own g hg).2] at h3; rw [← (F.sg.own g hg).1] at h4
          linarith [mul_lt_mul_of_pos_right h4 s0, mul_lt_mul_of_pos_left h3 c0]
      · rw [b1]; exact ⟨i1, by nlinarith⟩
      · rw [b1]; exact ⟨by linarith, by nlinarith⟩
  have := (key u x2.le le_rfl).1.1
  rw [← yu, yj u x2.le le_rfl] at this; exact lt_irrefl _ this

/-- The signal point of rank `1` is the farthest inside. -/
theorem top1 (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (k' : ℕ) (a : 1 ≤ k') (b : k' ≤ M) : C j k' ≤ C j 1 := by
  rcases Nat.eq_or_lt_of_le a with h | h
  · rw [← h]
  · exact (F.sg.wide hj hj le_rfl (a.trans b) a b (F.sg.turn j hj 1 k' le_rfl b h)).le

/-- **At a call of `f`, not the nearest one, any other follower `j` that is not `Down` is at the reading, and farther.** -/
theorem call_at (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hf : f ∈ H) (fν : f ≠ ν) (fj : f ≠ j) {w k' : ℕ} {X' : ℝ} (a : s₀ ≤ w) (b : w ≤ t) (nd : ¬ Down y v v' j w)
    (c1 : 1 ≤ k') (c2 : k' ≤ M) (c3 : P w = C f k') (c4 : v w = X' - S f k') (c5 : ∀ q ∈ H, q ≠ f → y w q = X' ∨ y w q = X' - ρ q) (c6 : ∀ q ∈ H, κ q < κ f → y w q = X' - ρ q) :
    y w j = X' ∧ κ f < κ j := by
  have h := (F.at_call hf fν a b c1 c2 c3 c4 c6).2.2 j hj
  refine ⟨(c5 j hj (Ne.symm fj)).resolve_right fun h' => nd (h h'), ?_⟩
  by_contra h'
  exact nd (h (c6 j hj (lt_of_le_of_ne (not_lt.1 h') fun h => fj (F.fan.key f hf j hj h.symm))))

/-- A point of the ray of `j` or of a nearer follower is not under the signal point of `j`. -/
theorem ray_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hg : g ∈ H) (h : g = j ∨ κ g < κ j) (s' : ℝ) (_ : 0 ≤ s') (b : s' ≤ 1) : s' * d g ≤ d j := by
  refine part_le b (F.sg.nums hg).2.1.le ?_
  rcases h with rfl | h
  · exact le_rfl
  · rw [(F.sg.own g hg).2, (F.sg.own j hj).2]
    exact (F.sg.far g hg j hj h _ _ (F.sg.rk1 g hg) (F.sg.rkM g hg) (F.sg.rk1 j hj) (F.sg.rkM j hj)).le

/-- At the call of `j` the target of the leader is not farther inside than the first signal point of `j`, if `f` is on its row. -/
theorem out_start (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (hf : f ∈ H) (fν : f ≠ ν) {x k : ℕ} {X : ℝ} (h1 : x ≤ t)
    (nd : ∀ w, s₀ ≤ w → w ≤ x → ¬ Down y v v' j w) (x1 : s₀ ≤ x) (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C j k) (e2 : v x = X - S j k) (yν : y x ν = X - ρ ν) (yf : y x f = X - ρ f)
    (fj : f ≠ j) : P' x ≤ C j 1 := by
  have rf := (F.sg.nums hf).2.2.2
  have rν := (F.sg.nums F.mem).2.2.2
  rcases F.leg x1 h1 with ⟨⟨a1, -⟩, -⟩ | ⟨w₀, u1, u2, ⟨a1, a2⟩, m, way⟩
  · rw [a1, e1]; exact F.top1 hj k k1 k2
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way x u2.le le_rfl
  have Px : P x ≤ C j 1 := by rw [e1]; exact F.top1 hj k k1 k2
  rcases F.look hj a2 (nd w₀ u1 (by omega)) m with ⟨b1, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, all, nr, dir, gj⟩ | ⟨b1, b2, -⟩ | ⟨b1, b2, -⟩
  · rw [b1, sub_self, mul_zero, add_zero] at a3
    rw [b1, ← a3]; exact Px
  · rcases gj with rfl | gj
    · have := F.top1 hg _ (F.sg.rk1 g hg) (F.sg.rkM g hg)
      rw [← (F.sg.own g hg).1] at this
      have := (F.sg.nums hg).1
      rw [b2.1]; nlinarith
    exfalso
    have ray : ∀ w, w₀ ≤ w → w ≤ x → ∃ σ : ℝ, P w = σ * A g ∧ v w = y w₀ j - σ * d g := fun w h h' => by
      obtain ⟨γ, -, -, a3, a4, -⟩ := way w h h'
      exact ⟨s + γ * (s' - s), by rw [a3, b1.1, b2.1]; ring, by rw [a4, b1.2, b2.2]; ring⟩
    obtain ⟨σ, c7, c8⟩ := ray x u2.le le_rfl
    have hlt := F.sg.cross hg hj gj k1 k2 c7 c8 e1 e2
    have νx := F.anti F.mem u1 u2.le (by omega)
    have ν0 : y w₀ ν ≠ y w₀ j - ρ ν := fun h => by linarith
    have gν : g = ν := by
      by_contra h
      exact ν0 (nr ν F.mem (F.min g hg h))
    subst gν
    have y0 : y w₀ g = y w₀ j := (all g hg).resolve_right ν0
    have fx := F.anti hf u1 u2.le (by omega)
    have f0 : y w₀ f = y w₀ j := (all f hf).resolve_right fun h => by linarith
    have v0 := (F.ray_near hg (X := y w₀ j) t0 t1).1
    rw [← b1.2] at v0
    obtain ⟨a, -, -, ⟨-, rest⟩ | K⟩ := F.half w₀ u1 (by omega)
    swap
    · linarith [K.1]
    by_cases hc : ∃ w, w₀ ≤ w ∧ w < x ∧ Cal H ρ κ M C S f (y w) (P w) (v w) (z (w + 1) f)
    · obtain ⟨x', p1, p2, X'', k'', q1, q2, q3, q4, q5, q6, -, -⟩ := hc
      obtain ⟨σ', r1, r2⟩ := ray x' p1 p2.le
      have h3 := F.sg.cross hg hf (F.min f hf fν) q1 q2 r1 r2 q3 q4
      have h4 := (F.call_at hj hf fν fj (w := x') (by omega) (by omega) (nd x' (by omega) (by omega)) q1 q2 q3 q4 q5 q6).1
      have h5 := F.anti hj u1 p1 (by omega)
      linarith
    · have h3 := (F.still hf u1 u2.le (rest f hf fν) (by omega) fun x' p1 p2 => (F.foll x' (by omega) (by omega) f hf).resolve_right fun h => hc ⟨x', p1, p2, h⟩).1
      have h4 := F.sg.third hj k1 k2
      have h6 : 0 ≤ s + γ * (s' - s) := by nlinarith
      have h7 : v x = y w₀ j - (s + γ * (s' - s)) * d g := by rw [a4, b1.2, b2.2]; ring
      have h8 := mul_nonneg h6 (F.sg.nums hg).2.1.le
      linarith
  · have a5 : P' x ≤ P x := by rw [a3]; nlinarith
    exact a5.trans Px
  · have a5 : P' x = P x := by rw [a3, b1]; ring
    rw [a5]; exact Px

/-- After a call of `j` the leader is not farther inside than the first signal point of `j`. -/
theorem out_stay (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {x w k : ℕ} (h1 : w ≤ t) (nd : ∀ w', s₀ ≤ w' → w' ≤ w → ¬ Down y v v' j w') (x1 : s₀ ≤ x)
    (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C j k) (low : ∀ g ∈ H, κ g < κ j → Down y v v' g x) (start : P' x ≤ C j 1) : ∀ w', x ≤ w' → w' ≤ w → P w' ≤ C j 1 ∧ P' w' ≤ C j 1 := by
  intro w' h
  induction w', h using Nat.le_induction with
  | base => exact fun _ => ⟨by rw [e1]; exact F.top1 hj k k1 k2, start⟩
  | succ w' h ih =>
    intro h2
    obtain ⟨i1, i2⟩ := ih (by omega)
    rcases F.lead w' (by omega) (by omega) with ⟨⟨a1, -⟩, β, b0, b1, a3, -⟩ | ⟨⟨a1, -⟩, ⟨-, a3⟩, m⟩
    · exact ⟨by rw [a3]; nlinarith, by rw [a1]; exact i2⟩
    refine ⟨by rw [a1]; exact i1, ?_⟩
    rcases F.look hj a3 (nd w' (by omega) (by omega)) m with ⟨b1, -⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, dir, gj⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
    · rw [b1]; exact i1
    · have Ag := (F.sg.nums hg).1
      rcases gj with rfl | gj
      · have := F.top1 hg _ (F.sg.rk1 g hg) (F.sg.rkM g hg)
        rw [← (F.sg.own g hg).1] at this
        rw [b2.1]; nlinarith
      · have h3 := (F.down_on hg x1 h (low g hg gj) (by omega)).1
        have h4 := (F.ray_near hg (X := y w' j) t0 t1).1
        rw [← b1.2] at h4
        have h5 : s' < s := by
          rcases dir with h5 | h5
          · linarith [h5.2]
          · exact h5.1
        rw [b2.1]; rw [b1.1] at i1; nlinarith
    · exact b2.trans i1
    · rw [b1]; exact i1

/-- **No dive before a call of `f`**: the target of the leader is not under the ray of the farther follower `j`. -/
theorem rise_start (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fν : f ≠ ν) {m k' : ℕ} {X' : ℝ} (h1 : m ≤ t)
    (nd : ∀ w, s₀ ≤ w → w ≤ m → ¬ Down y v v' j w) (m1 : s₀ ≤ m) (c1 : 1 ≤ k') (c2 : k' ≤ M) (c3 : P m = C f k') (c4 : v m = X' - S f k') (yjm : y m j = X') (νm : y m ν = X' - ρ ν)
    (vm : X' - d j ≤ v m) : X' - d j ≤ v' m := by
  have rν := (F.sg.nums F.mem).2.2.2
  rcases F.leg m1 h1 with ⟨⟨-, a1⟩, -⟩ | ⟨w₀, u1, u2, ⟨a1, a2⟩, mv, way⟩
  · rw [a1]; exact vm
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way m u2.le le_rfl
  have hX' : X' ≤ y w₀ j := by rw [← yjm]; exact F.anti hj u1 u2.le (by omega)
  rcases F.look hj a2 (nd w₀ u1 (by omega)) mv with ⟨b1, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, -, gj⟩ | ⟨b1, -, -⟩ | ⟨b1, b2, b3⟩
  · rw [b2, sub_self, mul_zero, add_zero] at a4
    rw [b2, ← a4]; exact vm
  · rw [b2.2]; linarith [F.ray_low hj hg gj s' t0' t1']
  · rw [b1, sub_self, mul_zero, add_zero] at a4
    rw [b1, ← a4]; exact vm
  · -- no dive: the nearest follower would not reach its row in time
    exfalso
    have a5 : ∀ w, w₀ ≤ w → w ≤ m → P w = P w₀ := fun w h h' => by
      obtain ⟨γ, -, -, a3, -, -⟩ := way w h h'
      rw [a3, b1]; ring
    have a6 : v m ≤ v w₀ := by rw [a4]; exact way_ge g0 b2
    have h2 := F.sg.third hf c1 c2
    have h3 := b3 ν (F.sub F.mem)
    obtain ⟨a, l1, l2, hh⟩ := F.half w₀ u1 (by omega)
    have Pa : P w₀ < a := by rw [← a5 m u2.le le_rfl, c3]; exact l1 f hf fν k' c1 c2
    have keep := F.same F.mem u1 u2.le (by omega) fun x' p1 p2 ⟨_, k'', q1, q2, q3, _⟩ => by
      rw [a5 x' p1 p2.le] at q3
      linarith [l2 k'' q1 q2]
    rcases hh with ⟨T, -⟩ | K
    swap
    · linarith [K.1]
    have pν : z w₀ ν < y w₀ ν := by
      refine lt_of_le_of_ne (F.sink w₀ u1 (by omega) ν F.mem) fun h => ?_
      have h4 := F.sink m m1 (by omega) ν F.mem
      rw [keep, h] at h4
      linarith
    rcases T.pend pν with h | ⟨X'', n1, n2, n3, n4⟩
    · linarith [h.1]
    have n5 : y w₀ j = X'' := (n1 j hj jν).resolve_right fun h => nd w₀ u1 (by omega) ⟨h.2, by rw [a2]; exact h.2⟩
    rcases n4 with h | ⟨-, h⟩
    · have h4 := F.sink m m1 (by omega) ν F.mem
      rw [keep] at h4
      linarith
    · obtain ⟨g, hg, h4⟩ := (h Pa).2.2.2
      linarith [b3 g hg]

/-- While the nearest follower is `Down` on its row, the leader stays above the end of the ray of `j` under the reading of this row. -/
theorem rise_stay (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) {m x : ℕ} (h1 : x ≤ t) (nd : ∀ w, s₀ ≤ w → w ≤ x → ¬ Down y v v' j w) (m1 : s₀ ≤ m)
    (νlow : Down y v v' ν m) (vm : y m ν + ρ ν - d j ≤ v m) (start : y m ν + ρ ν - d j ≤ v' m) : ∀ w, m ≤ w → w ≤ x → y w ν + ρ ν - d j ≤ v w ∧ y w ν + ρ ν - d j ≤ v' w := by
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ => ⟨vm, start⟩
  | succ w h ih =>
    intro h2
    obtain ⟨i1, i2⟩ := ih (by omega)
    have h3 := (F.fall w (by omega) (by omega) ν F.mem).1
    rcases F.lead w (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, ⟨-, a3⟩, mv⟩
    · have := SevenLooseHalves.le_mix' b0 b1 i1 i2
      exact ⟨by rw [a4]; linarith, by rw [a2]; linarith⟩
    refine ⟨by rw [a2]; linarith, ?_⟩
    have h4 := (F.down_on F.mem m1 h νlow (by omega)).1
    rcases F.look hj a3 (nd w (by omega) (by omega)) mv with ⟨-, b2⟩ | ⟨g, hg, s, s', t0, t1, t0', t1', b1, b2, all, -, -, gj⟩ | ⟨b1, -, -⟩ | ⟨-, -, b3⟩
    · rw [b2]; linarith
    · have h5 := (F.ray_near hg (X := y w j) t0 t1).1
      rw [← b1.2] at h5
      have h6 := (all ν F.mem).resolve_left fun h => by linarith
      rw [b2.2]; linarith [F.ray_low hj hg gj s' t0' t1']
    · rw [b1]; linarith
    · linarith [b3 ν (F.sub F.mem)]

/-- **A pending follower `j`, not the nearest one, at the height of the leader at `u`** while all others are on their rows: it lands above its row. -/
theorem far_lands (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (hf : f ∈ H) (fν : f ≠ ν) (fj : f ≠ j) {u : ℕ} (h0 : s₀ ≤ u) (h1 : u ≤ t)
    (yu : y u j = v u) (pend : z u j < y u j) (rows : ∀ q ∈ H, q ≠ j → y u q = v u - ρ q) : v u - ρ j < z u j := by
  obtain ⟨x, x1, x2, ⟨X, k, k1, k2, e1, e2, oth, near, le, land⟩, zc⟩ := F.last hj h0 h1 pend
  have nd : ∀ w, s₀ ≤ w → w ≤ u → ¬ Down y v v' j w := fun w a b h => by linarith [(F.down_on hj a b h h1).1]
  have dn := (F.at_call hj jν x1 (by omega) k1 k2 e1 e2 near).2.2
  have low : ∀ g ∈ H, κ g < κ j → Down y v v' g x := fun g hg h => dn g hg (near g hg h)
  have hX := F.sunk hj h1 nd yu x1 x2 k1 k2 e1 e2 le low
  rw [yu] at hX
  have rf := (F.sg.nums hf).2.2.2
  have rν := (F.sg.nums F.mem).2.2.2
  have νj := F.min j hj jν
  have yν := near ν F.mem νj
  have yfu := rows f hf fj
  have yfx : v u - ρ f < y x f := by rcases oth f hf fj with h | h <;> linarith
  by_cases hcall : ∃ w, x ≤ w ∧ w < u ∧ Cal H ρ κ M C S f (y w) (P w) (v w) (z (w + 1) f)
  · -- `f` is called after `j`: the leader is too far out for that
    exfalso
    obtain ⟨w, w1, w2, X', k', c1, c2, c3, c4, c5, c6, -, -⟩ := hcall
    have fκ := (F.call_at hj hf fν fj (w := w) (by omega) (by omega) (nd w (by omega) w2.le) c1 c2 c3 c4 c5 c6).2
    have yf := near f hf fκ
    have start := F.out_start hj hf fν (by omega) (fun w a b => nd w a (by omega)) x1 k1 k2 e1 e2 yν yf fj
    have key := F.out_stay hj (w := w) (by omega) (fun w' a b => nd w' a (by omega)) x1 k1 k2 e1 low start
    have h3 := (key w w1 le_rfl).1
    have h4 := F.sg.wide hf hj c1 c2 le_rfl (k1.trans k2) (F.sg.far f hf j hj fκ k' 1 c1 c2 le_rfl (k1.trans k2))
    linarith
  -- `f` was already pending at the call of `j`
  have nocall : ∀ x', x ≤ x' → x' < u → ¬ Cal H ρ κ M C S f (y x') (P x') (v x') (z (x' + 1) f) := fun x' a b h => hcall ⟨x', a, b, h⟩
  have pf : z x f < y x f := by
    refine lt_of_le_of_ne (F.sink x x1 (by omega) f hf) fun h => ?_
    have := (F.still hf x1 x2.le h h1 fun x' a b => (F.foll x' (by omega) (by omega) f hf).resolve_right (nocall x' a b)).1
    linarith
  obtain ⟨m, m1, m2, ⟨X', k', c1, c2, c3, c4, c5, c6, -, -⟩, zf⟩ := F.last hf x1 (by omega) pf
  obtain ⟨yjm, fκ⟩ := F.call_at hj hf fν fj m1 (by omega) (nd m m1 (by omega)) c1 c2 c3 c4 c5 c6
  have νm := c6 ν F.mem (F.min f hf fν)
  have νlow := (F.at_call hf fν m1 (by omega) c1 c2 c3 c4 c6).2.2 ν F.mem νm
  have vm : X' - d j ≤ v m := by
    have := F.sg.far f hf j hj fκ k' _ c1 c2 (F.sg.rk1 j hj) (F.sg.rkM j hj)
    rw [← (F.sg.own j hj).2] at this
    rw [c4]; linarith
  have start := F.rise_start hj jν hf fν (by omega) (fun w a b => nd w a (by omega)) m1 c1 c2 c3 c4 yjm νm vm
  have key := F.rise_stay hj (x := x) (by omega) (fun w a b => nd w a (by omega)) m1 νlow (by linarith) (by linarith)
  have h3 := (key x m2.le le_rfl).1
  rw [yν, e2] at h3
  have h4 : k ≤ rnk j := by
    by_contra h
    have := F.sg.turn j hj _ k (F.sg.rk1 j hj) k2 (not_le.1 h)
    rw [← (F.sg.own j hj).2] at this
    linarith
  have h5 : (k : ℝ) ≤ rnk j := by exact_mod_cast h4
  rw [F.sg.row j hj]
  linarith

/-- **The leader leaves home inwards.**  At `t` it is at home with its target strictly inside, and the followers are within `1/4` of rows under a common `X'`.  Then all of the half rest at
the height of the leader, or exactly one follower is above its row under this height. -/
theorem home (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hq : q ∈ H) (qν : q ≠ ν) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (P0 : P t = 0) (in' : 0 < P' t) {X' : ℝ}
    (near : ∀ g ∈ H, |y t g - (X' - ρ g)| ≤ 1 / 4) :
    (∀ g ∈ H, y t g = v t ∧ z t g = v t) ∨ ∃ j ∈ H, v t - ρ j < y t j ∧ ∀ f ∈ H, f ≠ j → y t f ≤ v t - ρ f := by
  rcases F.leg st le_rfl with ⟨⟨a, -⟩, -⟩ | ⟨u, u1, u2, ⟨a1, a2⟩, m, way⟩
  · linarith
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way t u2.le le_rfl
  rw [P0] at a3
  rcases m with ⟨b1, -⟩ | ⟨X, g, hg, s, s', s0, s1, s0', s1', b1, b2, all, nr, dir⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
  · rw [b1] at a3 in'; linarith
  rotate_left
  · nlinarith
  · rw [b1] at a3 in'; linarith
  have Ag := (F.sg.nums hg).1
  have hs' : 0 < s' := by
    refine lt_of_le_of_ne s0' fun h => ?_
    rw [b2.1, ← h] at in'; linarith
  have hs : s = 0 := by
    by_contra h
    have h2 : 0 < s := lt_of_le_of_ne s0 (Ne.symm h)
    have h3 : 0 < P u := by rw [b1.1]; positivity
    have h4 : 0 < P u + γ * (P' t - P u) := by
      rcases g1.lt_or_eq with h5 | h5
      · nlinarith [mul_pos (sub_pos.2 h5) h3, mul_nonneg g0 in'.le]
      · rw [h5]; linarith
    linarith
  subst hs
  have Pu : P u = 0 := by rw [b1.1]; ring
  have vu : v u = X := by rw [b1.2]; ring
  subst vu
  have yg : y u g = v u := by
    rcases dir with h | h
    · exact h.2
    · linarith [h.1]
  -- the leader stays at home, so nobody is called
  have Pw : ∀ w, u ≤ w → w ≤ t → P w = 0 ∧ v w = v u := fun w h h' => by
    obtain ⟨γ, g0, g1, a3, a4, a5⟩ := way w h h'
    have h2 := a5 (by rw [Pu]; exact in'.le)
    rw [P0] at h2
    rw [Pu, zero_add, sub_zero] at a3
    have h3 : γ = 0 := by
      by_contra h3
      have : 0 < γ * P' t := mul_pos (lt_of_le_of_ne g0 (Ne.symm h3)) in'
      linarith
    exact ⟨by rw [a3, h3]; ring, by rw [a4, h3]; ring⟩
  have vt := (Pw t u2.le le_rfl).2
  have no : ∀ f ∈ H, ∀ x, u ≤ x → x < t → ¬ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) := fun f hf x h h' ⟨_, k, q1, q2, q3, _⟩ => by
    rw [(Pw x h h'.le).1] at q3
    linarith [(F.sg.pos f hf k q1 q2).1]
  have rest : ∀ f ∈ H, z u f = y u f → y t f = y u f ∧ z t f = y u f := fun f hf h =>
    F.still hf u1 u2.le h le_rfl fun x a b => (F.foll x (by omega) b f hf).resolve_right (no f hf x a b)
  rw [vt]
  by_cases hall : ∀ f ∈ H, y u f = v u
  · refine .inl fun f hf => ?_
    have := rest f hf (F.all_rest hq qν u1 u2.le hall hf)
    rwa [hall f hf] at this
  obtain ⟨f₀, hf₀, h⟩ := not_forall₂.1 hall
  have r0 := (all f₀ hf₀).resolve_left h
  have X1 : X' ≤ v u + 1 / 4 := by
    have h2 := F.anti hf₀ u1 u2.le le_rfl
    have h3 := (abs_le.1 (near f₀ hf₀)).1
    linarith
  have pend : ∀ f ∈ H, y u f = v u → z u f < y u f := fun f hf e => by
    refine lt_of_le_of_ne (F.sink u u1 u2.le f hf) fun h => ?_
    have h2 := (rest f hf h).1
    have h3 := (abs_le.1 (near f hf)).2
    have h4 := (F.sg.nums hf).2.2.2
    linarith
  have rows : ∀ f ∈ H, f ≠ g → y u f = v u - ρ f := fun f hf h => by
    refine (all f hf).resolve_left fun e => ?_
    rcases lt_trichotomy (κ f) (κ g) with h2 | h2 | h2
    · linarith [F.nearer hg u1 u2.le (pend g hg yg) hf h2]
    · exact h (F.fan.key f hf g hg h2)
    · linarith [F.nearer hf u1 u2.le (pend f hf e) hg h2]
  refine .inr ⟨g, hg, ?_, fun f hf h => by rw [← rows f hf h]; exact F.anti hf u1 u2.le le_rfl⟩
  have h2 := F.sink t st le_rfl g hg
  rw [F.same hg u1 u2.le le_rfl (no g hg)] at h2
  refine lt_of_lt_of_le ?_ h2
  by_cases gν : g = ν
  · subst gν
    have f0 : f₀ ≠ g := fun h' => h (h' ▸ yg)
    linarith [F.near_lands u1 u2.le Pu yg (pend g hg yg) hf₀ f0 r0]
  · obtain ⟨f, hf, fν, fg⟩ := three g hg gν
    exact F.far_lands hg gν hf fν fg u1 u2.le yg (pend g hg yg) rows

end Flow

/-! ## 2. The half invariant from the rest -/

/-- **The events of one half from a rest**, without an invariant: the looks of the leader are `SevenLooseHalves.Leg`, or `SevenLooseInner.GoOut` from its base column. -/
structure Raw (H I : Finset (Fin N)) (A d ρ κ : Fin N → ℝ) (rnk : Fin N → ℕ) (M : ℕ) (C S : Fin N → ℕ → ℝ) (ε : ℝ) (y z : ℕ → Fin N → ℝ) (P v P' v' : ℕ → ℝ) (s₀ t : ℕ) : Prop where
  fan : Fan H A d ρ κ
  sg : Signs H A d ρ κ rnk M C S
  sub : H ⊆ I
  eps : 0 < ε
  sink : ∀ w, s₀ ≤ w → w ≤ t → ∀ g ∈ H, z w g ≤ y w g
  fall : ∀ w, s₀ ≤ w → w < t → (∀ g ∈ I, y (w + 1) g ≤ y w g) ∧ ∀ g ∈ H, z w g ≤ y (w + 1) g
  root : (P' s₀ = P s₀ ∧ v' s₀ = v s₀) ∧ ∀ g ∈ H, z s₀ g = y s₀ g
  foll : ∀ w, s₀ ≤ w → w < t → ∀ f ∈ H, z (w + 1) f = z w f ∨ (Cal H ρ κ M C S f (y w) (P w) (v w) (z (w + 1) f) ∧ y (w + 1) = y w ∧ P (w + 1) = P w ∧ v (w + 1) = v w)
  lead : ∀ w, s₀ ≤ w → w < t →
    ((P' (w + 1) = P' w ∧ v' (w + 1) = v' w) ∧ ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ P (w + 1) = P w + β * (P' w - P w) ∧ v (w + 1) = v w + β * (v' w - v w)) ∨
    ((P (w + 1) = P w ∧ v (w + 1) = v w) ∧ (P' w = P w ∧ v' w = v w) ∧ (Leg H I A d ρ κ (y w) ε (P w) (v w) (P' (w + 1)) (v' (w + 1)) ∨
      (P w = 0 ∧ GoOut H A d ρ κ (y w) ε (v w) (P' (w + 1)) (v' (w + 1)))))

/-- The looks of the library as a `Move`: in a good view each follower is at the reading or on its row. -/
theorem move_of (F : Fan H A d ρ κ) {y : Fin N → ℝ} {ε P v P' v' : ℝ} (he : 0 < ε) (h : Leg H I A d ρ κ y ε P v P' v' ∨ (P = 0 ∧ GoOut H A d ρ κ y ε v P' v')) :
    Move H I A d ρ κ y P v P' v' := by
  rcases h with (h | ⟨X, g, hg, s, s', s0, s1, s0', s1', o1, o2, seen, near, dir⟩ | h | h) | ⟨h0, g, hg, s', s0', s1', o, ⟨y1, y2, y3⟩, far⟩
  · exact .inl h
  · -- only the follower of the ray can stand between the reading and its row, and then the leader is at the end of the ray
    have third : ∀ q ∈ H, X - ρ q < y q ∧ y q < X ∧ On (A q) (d q) X 1 P v → False := fun q hq ⟨h1, h2, h3⟩ => by
      obtain ⟨rfl, rfl⟩ := F.ray hg hq s0 one_pos o1 h3
      rcases dir with ⟨h4, -⟩ | ⟨-, h4, -⟩
      · linarith
      · linarith
    have all : ∀ q ∈ H, y q = X ∨ y q = X - ρ q := fun q hq => by
      rcases seen q hq with h | h | h
      · exact .inl h
      · exact .inr h
      · exact (third q hq h).elim
    refine .inr (.inl ⟨X, g, hg, s, s', s0.le, s1, s0', s1', o1, o2, all, near, ?_⟩)
    rcases dir with ⟨h4, h5, -⟩ | ⟨h4, h5, -⟩
    · exact .inl ⟨h4, (all g hg).resolve_right h5⟩
    · exact .inr ⟨h4, h5⟩
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · refine .inr (.inl ⟨v, g, hg, 0, s', le_rfl, zero_le_one, s0', s1', ⟨by rw [h0]; ring, by ring⟩, o, y3, y2, .inl ⟨?_, y1⟩⟩)
    rcases far with h | h <;> linarith

variable {ε : ℝ}

/-- `ν` has its signal points farther inside than the others. -/
theorem Signs.sep (G : Signs H A d ρ κ rnk M C S) (hν : ν ∈ H) (min : ∀ g ∈ H, g ≠ ν → κ ν < κ g) :
    (∀ g ∈ H, g ≠ ν → ∀ k, 1 ≤ k → k ≤ M → C g k < C ν M) ∧ ∀ k, 1 ≤ k → k ≤ M → C ν M ≤ C ν k := by
  have M1 := (G.rk1 ν hν).trans (G.rkM ν hν)
  refine ⟨fun g hg hne k k1 k2 => G.wide hν hg M1 le_rfl k1 k2 (G.far ν hν g hg (min g hg hne) M k M1 le_rfl k1 k2), fun k k1 k2 => ?_⟩
  rcases k2.eq_or_lt with h | h
  · rw [h]
  · exact (G.wide hν hν k1 k2 M1 le_rfl (G.turn ν hν k M k1 le_rfl h)).le

/-- **`HalfKept` in numbers, from the rest on**: the nearest follower `ν` fits, and the others rest; or `ν` is low for ever. -/
theorem Raw.half (R : Raw H I A d ρ κ rnk M C S ε y z P v P' v' s₀ t) (hν : ν ∈ H) (min : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (hq : q ∈ H ∧ q ≠ ν) {w : ℕ} (h0 : s₀ ≤ w) : w ≤ t →
    (Fit H I ρ (y w) ν (d ν / A ν) (C ν M) (P w) (v w) (P' w) (v' w) (z w ν) ∧ ∀ g ∈ H, g ≠ ν → z w g = y w g) ∨ Kept (ρ ν) (C ν M) (P w) (v w) (P' w) (v' w) (y w ν) := by
  obtain ⟨sp, own⟩ := R.sg.sep hν min
  have ha : ∀ g ∈ H, g ≠ ν → A g < C ν M := fun g hg h => by rw [(R.sg.own g hg).1]; exact sp g hg h _ (R.sg.rk1 g hg) (R.sg.rkM g hg)
  have hd : ∀ g ∈ H, d g ≤ 1 / 3 := fun g hg => (R.sg.nums hg).2.2.1
  obtain ⟨Aν, dν, -, -⟩ := R.sg.nums hν
  induction w, h0 using Nat.le_induction with
  | base =>
    intro _
    refine .inl ⟨?_, fun g hg _ => R.root.2 g hg⟩
    rw [R.root.1.1, R.root.1.2, R.root.2 ν hν]
    exact ⟨.inr ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun _ h => ⟨h, h, id⟩, fun _ _ _ h => h, fun h => absurd h (lt_irrefl _)⟩
  | succ w h0 ih =>
    intro h1
    have fallν := (R.fall w h0 h1).1 ν (R.sub hν)
    have kept : Kept (ρ ν) (C ν M) (P w) (v w) (P' w) (v' w) (y w ν) → Kept (ρ ν) (C ν M) (P (w + 1)) (v (w + 1)) (P' (w + 1)) (v' (w + 1)) (y (w + 1) ν) := fun K => by
      rcases R.lead w h0 h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, ⟨a3, a4⟩, h⟩
      · rw [a1, a2, a3, a4]; exact K.move b0 b1 fallν
      · rw [a3, a4] at K
        rw [a1, a2]
        have K' : Kept (ρ ν) (C ν M) (P w) (v w) (P' (w + 1)) (v' (w + 1)) (y w ν) := by
          rcases h with h | ⟨-, h⟩
          · exact K.look R.fan hν R.sub min ha hd h
          · exact SevenLooseInner.kept_out K R.fan hν min ha hd h
        exact ⟨by linarith [K'.1], by linarith [K'.2.1], K'.2.2⟩
    rcases ih (by omega) with ⟨T, rest⟩ | K
    swap
    · exact .inr (kept K)
    by_cases hc : ∃ f ∈ H, f ≠ ν ∧ z (w + 1) f ≠ z w f
    · obtain ⟨f, hf, fν, h⟩ := hc
      obtain ⟨⟨X, k, k1, k2, e1, e2, -, near, -⟩, -⟩ := (R.foll w h0 h1 f hf).resolve_left h
      have c1 := R.sg.third hf k1 k2
      have c2 : P w < C ν M := by rw [e1]; exact sp f hf fν k k1 k2
      have c3 := near ν hν (min f hf fν)
      obtain ⟨c4, c5, c6⟩ := T.mark c2 (by rw [c3, e2]; linarith)
      exact .inr (kept ⟨c4, c5, c2, c6 c2⟩)
    have same : ∀ g ∈ H, g ≠ ν → z (w + 1) g = z w g := fun g hg h => by_contra fun h' => hc ⟨g, hg, h, h'⟩
    have stay : ∀ g ∈ H, g ≠ ν → y (w + 1) g = y w g := fun g hg h => by
      have := (R.fall w h0 h1).1 g (R.sub hg)
      have := (R.fall w h0 h1).2 g hg
      linarith [rest g hg h]
    refine .inl ⟨?_, fun g hg h => by rw [same g hg h, stay g hg h, rest g hg h]⟩
    have S1 : Fit H I ρ (y w) ν (d ν / A ν) (C ν M) (P (w + 1)) (v (w + 1)) (P' (w + 1)) (v' (w + 1)) (z w ν) := by
      rcases R.lead w h0 h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, ⟨a3, a4⟩, h⟩
      · rw [a1, a2, a3, a4]; exact T.move (div_pos dν Aν) b0 b1
      · rw [a3, a4] at T
        rw [a1, a2]
        rcases h with h | ⟨h', h⟩
        · exact T.look R.fan hν R.sub min hq ha hd rfl h
        · exact SevenLooseInner.fit_out T h' R.fan hν min hq ha hd rfl h
    have S2 := S1.fall (y' := y (w + 1)) (R.sub hν) (R.fall w h0 h1).1 ((R.fall w h0 h1).2 ν hν) stay
    rcases R.foll w h0 h1 ν hν with h | ⟨⟨X, k, k1, k2, e1, e2, oth, -, le, land⟩, ey, eP, ev⟩
    · rw [h]; exact S2
    refine S2.call R.fan.row (.inr ⟨by rw [eP, e1]; exact own k k1 k2, X, fun g hg h => by rw [ey]; exact oth g hg h, by rw [ey]; exact le, ?_, ?_, ?_⟩)
    · rw [ev, e2]; linarith [(R.sg.pos ν hν k k1 k2).2.1]
    · rw [ev, e2]; linarith [R.sg.third hν k1 k2]
    rcases Nat.lt_or_ge k (rnk ν) with h | h
    · left
      have : (k : ℝ) + 1 ≤ rnk ν := by exact_mod_cast h
      rw [R.sg.row ν hν]; linarith
    · right
      obtain ⟨o1, o2⟩ := R.sg.own ν hν
      have h3 : d ν ≤ S ν k ∧ C ν k ≤ A ν := by
        rw [o1, o2]
        rcases h.eq_or_lt with h | h
        · rw [h]; exact ⟨le_rfl, le_rfl⟩
        · have := R.sg.turn ν hν _ k (R.sg.rk1 ν hν) k2 h
          exact ⟨this.le, (R.sg.wide hν hν (R.sg.rk1 ν hν) (R.sg.rkM ν hν) k1 k2 this).le⟩
      have h4 : C ν k * (d ν / A ν) ≤ d ν := by
        rw [mul_div_assoc', div_le_iff₀ Aν]
        nlinarith [h3.2]
      rw [eP, ev, e1, e2]; linarith [h3.1]

/-- From the rest on, `Raw` is a `Flow` for the nearest follower `ν`. -/
theorem Raw.flow (R : Raw H I A d ρ κ rnk M C S ε y z P v P' v' s₀ t) (hν : ν ∈ H) (min : ∀ g ∈ H, g ≠ ν → κ ν < κ g) (hq : q ∈ H ∧ q ≠ ν) :
    Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t where
  fan := R.fan
  sg := R.sg
  sub := R.sub
  mem := hν
  min := min
  sink := R.sink
  fall w h0 h1 g hg := ⟨(R.fall w h0 h1).1 g (R.sub hg), (R.fall w h0 h1).2 g hg⟩
  root := R.root
  foll w h0 h1 f hf := (R.foll w h0 h1 f hf).imp_right And.left
  lead w h0 h1 := (R.lead w h0 h1).imp_right fun ⟨a, b, h⟩ => ⟨a, b, move_of R.fan R.eps h⟩
  half _ h0 h1 := ⟨C ν M, (R.sg.sep hν min).1, (R.sg.sep hν min).2, R.half hν min hq h0 h1⟩

end numbers

/-! ## 3. The half of a leader in a run -/

section runs

open SevenSeenService (halfOf mem_half below far sigD sigA)
open SevenLooseCut (inA)
open SevenLooseHalves (folls mem_folls Nearest Beside)
open SevenLooseInner (GoOut LastStep)
open SevenLooseReturn (Loose)
open SevenLastHomeWide (Mem LeftWide not_nearest over_of_leftWide)
open SevenLastFalls (Views)
open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Snd Duo)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn Rel)
open SevenLooseHalt (inner_of)
open SevenRowGroups (ne_zero Fol colOf fol_iff at_col on_col foll_far offs_base)
open SevenReturns (offs_mix offs_end)
open SevenLastHomeOld (top)

/-- The signal point for the follower `g` and the rank `k` under the reading `0`: inside, and under the reading. -/
def ptC {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) (g : Fin n) (k : ℕ) : ℝ := -offs b (sig n (palette col).card b 0 (x g).1 k).1

/-- See `ptC`. -/
def ptS {n m : ℕ} (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) (g : Fin n) (k : ℕ) : ℝ := -(sig n (palette col).card b 0 (x g).1 k).2

/-- The signal points of a half of a team are `Signs`. -/
theorem signs_of {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (hodd : ¬ Odd n) (hb : Base n b) :
    Signs (halfOf x b) (inA col x b) (sigD col x b) (below col) (far x b) (fun g => rk (palette col) (col g)) (palette col).card (ptC x col b) (ptS x col b) := by
  have h0 := ne_zero h.n5 hodd hb
  have hn : 0 < n := by have := h.n5; omega
  have hπ := Real.pi_pos
  have at' : ∀ g ∈ halfOf x b, ∃ j : ℕ, 1 ≤ j ∧ far x b g = j ∧ ∀ k, 1 ≤ k → k ≤ (palette col).card → 0 < theta n (palette col).card j k ∧ theta n (palette col).card j k < Real.pi / 2 ∧
      ptC x col b g k = Real.cos (theta n (palette col).card j k) / 3 ∧ ptS x col b g k = Real.sin (theta n (palette col).card j k) / 3 := fun g hg => by
    obtain ⟨hf, ho⟩ := mem_half.1 hg
    obtain ⟨j, j1, j2, hj⟩ := SevenLooseHalves.sig_at h.n5 hodd hb (h.onCol hf) ho hf
    refine ⟨j, j1, j2, fun k k1 k2 => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hj _ k 0 k1 k2
    exact ⟨a1, a2, a3, by unfold ptS; rw [a4]; ring⟩
  refine ⟨fun g _ => rk_pos (mem_palette col g), fun g _ => rk_le _ _, fun g _ => rfl, fun g _ => ⟨?_, rfl⟩, fun g hg k k1 k2 => ?_, fun g hg j hj hlt k k' k1 k2 k1' k2' => ?_, fun j hj k k' k1 k2' hlt => ?_⟩
  · unfold ptC; rw [offs_end h0]; rfl
  · obtain ⟨j, -, -, hj⟩ := at' g hg
    obtain ⟨a1, a2, a3, a4⟩ := hj k k1 k2
    have c := Real.cos_pos_of_mem_Ioo ⟨by linarith, a2⟩
    have s := Real.sin_pos_of_pos_of_lt_pi a1 (by linarith)
    rw [a3, a4]
    exact ⟨by linarith, by linarith, by linarith [Real.sin_sq_add_cos_sq (theta n (palette col).card j k), (by ring : (Real.cos (theta n (palette col).card j k) / 3) ^ 2 +
      (Real.sin (theta n (palette col).card j k) / 3) ^ 2 = (Real.sin (theta n (palette col).card j k) ^ 2 + Real.cos (theta n (palette col).card j k) ^ 2) / 9)]⟩
  · obtain ⟨i, -, i2, hi⟩ := at' g hg
    obtain ⟨i', -, i2', hi'⟩ := at' j hj
    obtain ⟨a1, -, -, a4⟩ := hi k k1 k2
    obtain ⟨-, b2, -, b4⟩ := hi' k' k1' k2'
    rw [i2, i2'] at hlt
    rw [a4, b4]
    have := SevenLooseHalves.theta_lt hn k1 k2 k1' (by exact_mod_cast hlt : i < i')
    linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) b2.le this]
  · obtain ⟨i, -, -, hi⟩ := at' j hj
    obtain ⟨a1, -, -, a4⟩ := hi k k1 (by omega)
    obtain ⟨-, b2, -, b4⟩ := hi k' (by omega) k2'
    have hM : (0 : ℝ) < (palette col).card := by exact_mod_cast (by omega : 0 < (palette col).card)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : theta n (palette col).card i k < theta n (palette col).card i k' := by
      unfold theta
      have : (k : ℝ) < k' := by exact_mod_cast hlt
      exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
    rw [a4, b4]
    linarith [Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) b2.le this]

/-- `GoOut` uses its numbers only on the half. -/
theorem goOut_congr {N : ℕ} {H : Finset (Fin N)} {A d ρ κ A' d' κ' y : Fin N → ℝ} {ε v P' v' : ℝ} (h : ∀ g ∈ H, A g = A' g ∧ d g = d' g ∧ κ g = κ' g) (G : GoOut H A d ρ κ y ε v P' v') :
    GoOut H A' d' ρ κ' y ε v P' v' := by
  obtain ⟨q, hq, s', a, b, c, ⟨d1, d2, d3⟩, f⟩ := G
  obtain ⟨h1, h2, h3⟩ := h q hq
  refine ⟨q, hq, s', a, b, by rw [← h1, ← h2]; exact c, ⟨d1, fun g hg hlt => d2 g hg ?_, d3⟩, f⟩
  rwa [(h g hg).2.2, h3]

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g q v p : Fin w.1.n} {a : Fin w.1.m}
  {s s₀ t u T N J : ℕ} {B H X Y : ℝ}

/-- No leader is outside at `t`.  Their targets are free, other than in `SevenLooseInner.Indoors`. -/
def Within (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop := offs b (plc r α c t l).1 ≤ 0 ∧ offs b' (plc r α c t l').1 ≤ 0

/-- `Within` for all leaders. -/
theorem Within.all (W : Within r α c b b' l l' t) (D : Duo r α c e b b' l l') : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => by
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [W.1, W.2]

/-- A follower of the half of `l'` gets a new target only while `l'` is strictly inside, unless there is a last step.  (`SevenLooseInner.called_inside` for free targets of the leaders.) -/
theorem call_inside (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (W : Within r α c b b' l l' t) (hL : ¬ LastStep r α c t) (hi : Inner w.1.n (plc r α c t g).1) (ho : Own b' (plc r α c t g).1)
    (hl : r.Looks t g) (hz : tgt r α c (t + 1) g ≠ plc r α c t g) : offs b' (plc r α c t l').1 < 0 := by
  have D := O.duo
  have hin := W.all D
  rcases SevenSeenService.foll_look (SevenLoosePending.team_le D hin) (O.no_wait ht) (SevenLooseOver.no_home hin D.even D.n5) hi.foll (D.look hl).2.2 with h | h | ⟨β, p, hp, hown, X, k, k1, k2, hs, -⟩
  · exact absurd h hz
  · exact absurd (.inl ⟨g, ⟨hi, hl, hz⟩, h⟩) hL
  · obtain rfl : β = b' := own_unique hp.1 (D.lead' t).1 ⟨e g, (e g).isLt, Settle.inner_at D.n5 (D.cells t) hi⟩ hown ho
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells t) hp (D.lead' t)
    have hf := (fol_iff D.n5 (D.cells t)).2 hi
    rw [hs, at_col D.n5 (D.cells t) hf]
    exact (SevenRowGroups.sig_point D.n5 D.even hp.1 (on_col g) (by rw [← at_col D.n5 (D.cells t) hf]; exact hown) (foll_far hf hp.1) k1 k2).1

/-- **The half of `l'` in a run**, from a rest at `s₀` to `t`, with no last step before `t` and no leader outside, in numbers. -/
theorem raw_of (O : Opn r α c e b b' l l' T) (hn : 6 ≤ w.1.n) (hB0 : 0 ≤ B) (hR : ∀ t ≤ T, Rel r α c B l t ∧ Rel r α c B l' t)
    (hN : B + 2 * (palette w.1.col).card + 4 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) t T) (st : s₀ ≤ t) (h0 : tgt r α c s₀ = plc r α c s₀)
    (L : ∀ u, s₀ ≤ u → u ≤ t → Loose r α c b b' l l' u) (W : ∀ u, s₀ ≤ u → u ≤ t → Within r α c b b' l l' u) (first : ∀ u, s₀ ≤ u → u < t → ¬ LastStep r α c u) :
    Raw (halfOf (plc r α c s₀) b') (folls (plc r α c s₀)) (inA w.1.col (plc r α c s₀) b') (sigD w.1.col (plc r α c s₀) b') (below w.1.col) (far (plc r α c s₀) b')
      (fun g => rk (palette w.1.col) (w.1.col g)) (palette w.1.col).card (ptC (plc r α c s₀) w.1.col b') (ptS (plc r α c s₀) w.1.col b') (δ / α)
      (fun u g => (plc r α c u g).2) (fun u g => (tgt r α c u g).2) (fun u => -offs b' (plc r α c u l').1) (fun u => (plc r α c u l').2)
      (fun u => -offs b' (tgt r α c u l').1) (fun u => (tgt r α c u l').2) s₀ t := by
  have D := O.duo
  have tT := epochs_le hE
  have tm := fun u h1 h2 => SevenLoosePending.team_le D ((W u h1 h2).all D)
  have tm₀ := tm s₀ le_rfl st
  have inn : ∀ {g}, g ∈ halfOf (plc r α c s₀) b' → Inner w.1.n (plc r α c s₀ g).1 := fun {g} hg β hβ hw => tm₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hg).1
  have colm : ∀ {g} u, g ∈ halfOf (plc r α c s₀) b' → (plc r α c u g).1 = (plc r α c s₀ g).1 := fun u hg => D.column u (inn hg)
  have halfs : ∀ u, s₀ ≤ u → u ≤ t → halfOf (plc r α c u) b' = halfOf (plc r α c s₀) b' := fun u h1 h2 => by
    ext g; rw [SevenSeenService.same_half tm₀ (tm u h1 h2), mem_half]
  refine ⟨SevenLooseCut.fan_of tm₀ D.even hn (D.lead' s₀).1 D.b0', signs_of tm₀ D.even (D.lead' s₀).1, fun g hg => mem_folls.2 (inn hg), D.step_pos,
    fun u h1 h2 g hg => (L u h1 h2).sink g (D.inner u (inn hg)), fun u h1 h2 => ⟨fun g hg => ((L u h1 h2.le).sink.fall D (D.inner u (mem_folls.1 hg))).1,
      fun g hg => ((L u h1 h2.le).sink.fall D (D.inner u (inn hg))).2⟩, ⟨⟨by simp only [h0], by simp only [h0]⟩, fun g _ => by simp only [h0]⟩, fun u h1 h2 g hg => ?_, fun u h1 h2 => ?_⟩
  · -- a call
    rcases D.one u g with ⟨-, -, -, -, e2⟩ | ⟨hl, e0, e1, -⟩
    · left; simp only [e2]
    by_cases hz : tgt r α c (u + 1) g = plc r α c u g
    · left; simp only [hz, (D.look hl).1]
    have hi := D.inner u (inn hg)
    have ho : Own b' (plc r α c u g).1 := by rw [colm u hg]; exact (mem_half.1 hg).2
    have hneg := call_inside O (by omega) (W u h1 h2.le) (first u h1 h2) hi ho hl hz
    have Be : Beside r α c b b' l l' u u := fun v h3 h4 => by
      obtain rfl : v = u := by omega
      exact ⟨(W v h1 h2.le).1, hneg⟩
    have hgu : g ∈ halfOf (plc r α c u) b' := by rw [halfs u h1 h2.le]; exact hg
    rcases SevenLooseHalves.call_in D Be le_rfl le_rfl hl hgu with h | ⟨X, k, hK, hs, m1, m2, -⟩
    · exact absurd h hz
    have mem : ∀ q ∈ halfOf (plc r α c s₀) b', SevenPoor.In e b' q := fun q hq => (SevenLooseHalves.half_at D Be le_rfl le_rfl (by rw [halfs u h1 h2.le]; exact hq)).2.2.1
    have hi0 := D.b0'
    refine .inr ⟨⟨X, k, hK.pos, hK.le, ?_, ?_, fun q hq hne => ?_, fun q hq hlt => ?_, m1, m2⟩, by simp only [e1], by simp only [e1], by simp only [e1]⟩
    · obtain ⟨j, -, -, hj⟩ := SevenLooseHalves.sig_at D.n5 D.even (D.lead' u).1 ((tm u h1 h2.le).onCol hi.foll) ho hi.foll
      simp only [hs]; unfold ptC
      rw [(hj _ k X hK.pos hK.le).2.2.1, ← colm u hg, (hj _ k 0 hK.pos hK.le).2.2.1]
    · obtain ⟨j, -, -, hj⟩ := SevenLooseHalves.sig_at D.n5 D.even (D.lead' u).1 ((tm u h1 h2.le).onCol hi.foll) ho hi.foll
      simp only [hs]; unfold ptS
      rw [(hj _ k X hK.pos hK.le).2.2.2, ← colm u hg, (hj _ k 0 hK.pos hK.le).2.2.2]; ring
    · exact hK.rest q hne (mem q hq)
    · refine SevenLooseHalves.rows_of_call (tm u h1 h2.le) hn D.even (D.cells u) hK (D.look hl).2.2 hz (mem q hq) ?_
      have c1 := at_col D.n5 (D.cells u) (mem q hq).1
      have c2 := at_col D.n5 (D.cells u) (mem g hg).1
      rw [← c1, ← c2, colm u hq, colm u hg]; exact hlt
  · -- the leader
    rcases D.one u l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, e0, e2, -⟩
    · refine .inl ⟨⟨by simp only [e2], by simp only [e2]⟩, β, b0, b1, ?_, ?_⟩
      · simp only [e1]; exact SevenLooseHalves.offs_way D.b0' _ _ _
      · simp only [e1]; rfl
    have e1 : plc r α c (u + 1) l' = plc r α c u l' := by rw [e2]
    refine .inr ⟨⟨by simp only [e1], by simp only [e1]⟩, ⟨by simp only [(D.look hl).1], by simp only [(D.look hl).1]⟩, ?_⟩
    have hin := (W u h1 h2.le).all D
    have hT := (D.look hl).2.2
    have hI : ∀ g, g ∈ folls (plc r α c s₀) ↔ Inner w.1.n (plc r α c u g).1 := fun g => mem_folls.trans ⟨fun h => D.inner u h, fun h => D.inner s₀ h⟩
    have fin : ∀ {Z}, _ → (plc r α c u l').2 ≤ Z - 2 * (palette w.1.col).card - 2 → ¬ Snd w.1.col (plc r α c u) l' → False := fun {Z} hZ h3 hS =>
      O.finished_end hB0 hR hl (SevenLooseOver.no_home hin D.even D.n5) hS (.inr ⟨Z, hZ, .inl h3⟩) hN (epochs_earlier (by omega) hE)
    rcases (W u h1 h2.le).2.lt_or_eq with h | h
    · rcases SevenLooseHalves.leg_of tm₀ (tm u h1 h2.le) D.even (D.lead' u) D.b0' D.step_pos hT hin h hI with ⟨hS, Z, hZ, h3⟩ | h3
      · exact (fin hZ h3 hS).elim
      · exact .inl h3
    by_cases hz : tgt r α c (u + 1) l' = plc r α c u l'
    · exact .inl (.inl ⟨by simp only [hz], by simp only [hz]⟩)
    have hx : (plc r α c u l').1 = b' := SevenOver.offs_zero h
    by_cases hS : Snd w.1.col (plc r α c u) l'
    · refine .inr ⟨by simp only [h, neg_zero], ?_⟩
      have G := SevenLooseInner.out_of (tm u h1 h2.le) (D.cells u) hn D.even (D.lead' u) D.b0' D.step_pos hT hS hin hx hz fun h1' => first u h1 h2 (.inr ⟨b', l', D.lead' u, hx, hl, hS, hz, h1'⟩)
      rw [halfs u h1 h2.le] at G
      refine goOut_congr (fun g hg => ?_) G
      have := SevenLoosePending.sigNum_eq (col := w.1.col) (b := b') (colm u hg)
      exact ⟨this.2, this.1, by unfold far; rw [colm u hg]⟩
    · rcases SevenLooseInner.leg_base (I := folls (plc r α c s₀)) D.n5 D.even (D.lead' u) D.b0' hT hS hin hI with ⟨Z, hZ, h3⟩ | h3
      · exact (fin hZ h3 hS).elim
      · exact .inl h3

/-- **How a leader leaves its base column inwards**: at the first last step `t` after a rest the leader `l'` is at home with its target strictly inside, and the followers of its half are within `1/4` of
rows under a common `X`.  Then all of its half rest at the height of `l'`, or exactly one follower of the half is above its row under this height. -/
theorem home_inwards (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (near : ∀ g ∈ halfOf (plc r α c t) b', |gap w.1.col (plc r α c t) X g| ≤ 1 / 4) :
    (∀ g ∈ halfOf (plc r α c t) b', (plc r α c t g).2 = (plc r α c t l').2 ∧ (tgt r α c t g).2 = (plc r α c t l').2) ∨
      ∃ j ∈ halfOf (plc r α c t) b', 0 < gap w.1.col (plc r α c t) (plc r α c t l').2 j ∧ ∀ f ∈ halfOf (plc r α c t) b', f ≠ j → gap w.1.col (plc r α c t) (plc r α c t l').2 f ≤ 0 := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have L := SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE' h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  have W : ∀ u, s₀ ≤ u → u ≤ t → Within r α c b b' l l' u := fun u h5 h6 => by
    have h7 : ¬ (0 < offs b (plc r α c u l).1 ∨ 0 < offs b' (plc r α c u l').1) := fun h => by
      obtain ⟨v, hv, h⟩ := SevenLooseReturn.over_of_place_out D O.frame hH hN (L u h5 h6) h (epochs_earlier h6 hE)
      exact O.opn v hv h
    exact ⟨not_lt.1 fun h => h7 (.inl h), not_lt.1 fun h => h7 (.inr h)⟩
  have R := raw_of (N := N) O (by omega) hB0 hR (by linarith) hE' h1 h3 L W h4
  have tm₀ := SevenLoosePending.team_le D ((W s₀ le_rfl h1).all D)
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ (SevenLoosePending.team_le D ((W t h1 le_rfl).all D)), mem_half]
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) (by omega) D.even (D.lead' s₀).1
  have three : ∀ j ∈ halfOf (plc r α c s₀) b', j ≠ ν → ∃ f ∈ halfOf (plc r α c s₀) b', f ≠ ν ∧ f ≠ j := fun j hj jν => by
    have h5 := SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1
    have h6 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
    have h7 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
    obtain ⟨h8, h9⟩ := Finset.mem_erase.1 hf
    obtain ⟨h9, h10⟩ := Finset.mem_erase.1 h9
    exact ⟨f, h10, h9, h8⟩
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - below w.1.col g) := fun Z g => rfl
  rw [hh] at near ⊢
  simp only [gp] at near ⊢
  rcases (R.flow V.mem V.min hq).home h1 hq.1 hq.2 three (by show -offs b' (plc r α c t l').1 = 0; rw [home, offs_base D.b0', neg_zero]) (neg_pos.2 inw) near with h | ⟨j, hj, h, h'⟩
  · exact .inl h
  · exact .inr ⟨j, hj, by linarith, fun f hf hne => by linarith [h' f hf hne]⟩

/-- A follower of the half of `b` is farther from the other base than each follower of the other half. -/
theorem closer {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' : ℝ} {g k : Fin n} (tm : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b')
    (hg : Mem x b g) (hk : Mem x b' k) (h : |(x g).1 - b'| ≤ |(x k).1 - b'|) : False := by
  obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (tm.onCol hg.1.foll))
  obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs (tm.onCol hk.1.foll))
  have h3 := h
  have key : (x g).1 = (x k).1 := by
    have h0 := SevenRowGroups.half_pos tm.n5
    have og : 0 ≤ (x g).1 * b := hg.2
    have ok : 0 ≤ (x k).1 * b' := hk.2
    have bb := SevenLastHomeWide.bases ho hb hb' ne
    rcases (base_even ho).1 hb' with h4 | h4
    · rw [h4] at ok h3
      have h5 : b = -half n := by linarith
      rw [h5] at og
      have a1 : 0 ≤ (x k).1 := nonneg_of_mul_nonneg_left ok h0
      have a2 : (x g).1 ≤ 0 := by nlinarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h3
      linarith
    · rw [h4] at ok h3
      have h5 : b = half n := by linarith
      rw [h5] at og
      have a1 : 0 ≤ (x g).1 := nonneg_of_mul_nonneg_left og h0
      have a2 : (x k).1 ≤ 0 := by nlinarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h3
      linarith
  exact ne (own_unique hb hb' (tm.onCol hg.1.foll) hg.2 (key ▸ hk.2))

/-- `RestRooted` for the two leaders in the other order. -/
theorem rooted_symm (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) : SevenLastOutsideOld.RestRooted r α c b' b l' l s := by
  obtain ⟨s₀, h1, h2, h3, h4⟩ := K
  exact ⟨s₀, h1, h2.symm, h3, h4⟩

/-! ## 4. One follower of another colour beside `l` -/

/-- **`LeftWide` without its two conditions on targets**: nothing is asked of the heights of the leaders or of their targets, and nothing of the order of the ranks. -/
structure LeftHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' v : Fin w.1.n) (a : Fin w.1.m) (Y : ℝ) (t : ℕ) : Prop where
  home : (plc r α c t l).1 = b
  home' : (plc r α c t l').1 = b'
  fv : Inner w.1.n (plc r α c t v).1
  ov : Own b (plc r α c t v).1
  one : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → w.1.col i = a
  ne : w.1.col v ≠ a
  cl : w.1.col l = w.1.col v
  cl' : w.1.col l' = a
  half : ∀ i, i ≠ v → Inner w.1.n (plc r α c t i).1 → Own b (plc r α c t i).1 → (plc r α c t i).2 = Y ∧ (tgt r α c t i).2 = Y
  near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) (top w.1.col a Y) i| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) (top w.1.col a Y) i| ≤ 1 / 4

/-- `LeftWide` is a part of `LeftHome`. -/
theorem home_of_leftWide (K : LeftWide r α c b b' l l' v a Y t) : LeftHome r α c b b' l l' v a Y t :=
  ⟨K.home, K.home', K.fv, K.ov, K.one, K.ne, K.cl, K.cl', K.half, K.near⟩

/-- **`v` is not above its row under a leader `l` that is not lower than the reading** at a last step: `v` could only be called back by `l'`, which has the other colour, or `l` would be placed on its row. -/
theorem LeftHome.not_above (S : LeftHome r α c b b' l l' v a Y t) (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (St : LastStep r α c t) (hl : tgt r α c t l ≠ plc r α c t l)
    (hi : top w.1.col a Y ≤ (plc r α c t l).2) : ¬ 0 < gap w.1.col (plc r α c t) (top w.1.col a Y) v := fun hv => by
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [S.home, S.home']
  have tm := SevenLoosePending.team_le D (t := t) fun β p hp => by rw [home β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  have un : ∀ {β g}, g ∈ halfOf (plc r α c t) β → Mem (plc r α c t) β g := fun hg => ⟨inner_of tm (mem_half.1 hg).1, (mem_half.1 hg).2⟩
  have ca : ∀ {g}, g ≠ v → Inner w.1.n (plc r α c t g).1 → w.1.col g = a := fun {g} h1 h2 => S.one g h1 h2
  -- beside any robot `i` each half has a follower of the colour `a`
  have other : ∀ i, (∃ g, g ≠ v ∧ g ≠ i ∧ Mem (plc r α c t) b g) ∧ ∃ k, k ≠ v ∧ k ≠ i ∧ Mem (plc r α c t) b' k := fun i => by
    have pick : ∀ β, Base w.1.n β → ∃ g, g ≠ v ∧ g ≠ i ∧ Mem (plc r α c t) β g := fun β hβ => by
      have h5 := SevenLateSignals.half_three tm D.even n8 hβ
      have h6 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) β) (a := v)
      have h7 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c t) β).erase v) (a := i)
      obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c t) β).erase v).erase i).card)
      obtain ⟨h8, h9⟩ := Finset.mem_erase.1 hf
      obtain ⟨h9, h10⟩ := Finset.mem_erase.1 h9
      exact ⟨f, h9, h8, un h10⟩
    exact ⟨pick b (D.lead t).1, pick b' (D.lead' t).1⟩
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - (rk (palette w.1.col) (w.1.col g) + 1 / 2)) := fun Z g => rfl
  have tp : top w.1.col a Y = Y + rk (palette w.1.col) a + 1 / 2 := rfl
  -- a follower `g` of the colour `a` in the half of `l` is not off its row
  have onrow : ∀ {g Z}, g ≠ v → Mem (plc r α c t) b g → gap w.1.col (plc r α c t) Z g = 0 → Z = top w.1.col a Y := fun {g Z} h1 h2 h3 => by
    rw [gp, (S.half g h1 h2.1 h2.2).1, ca h1 h2.1] at h3
    rw [tp]; linarith
  have notb : ∀ {β p}, Leads (plc r α c t) β p → ¬ Own β (plc r α c t v).1 → β = b' ∧ p = l' := fun hp ho => by
    rcases D.third hp with ⟨rfl, rfl⟩ | h
    · exact absurd S.ov ho
    · exact h
  rcases SevenLastJoined.kind_of_home D (by omega) St home with ⟨i, a₀, X, hc, V⟩ | ⟨β, p, a₀, X, hp, -, hlk, hr, -, F, -, -⟩
  · -- a follower `i` is called
    have eX : X = top w.1.col a Y := by
      obtain ⟨⟨g, gv, gi, mg⟩, k, kv, ki, mk⟩ := other i
      refine onrow gv mg (by_contra fun h => ?_)
      obtain ⟨β, p, hp, hcol, htw, hcl, -⟩ := (V.others g gi mg.1.foll).2 h
      rw [ca gv mg.1] at hcol
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact S.ne (S.cl.symm.trans hcol)
      · have h5 := hcl k ki mk.1.foll ((ca kv mk.1).trans (ca gv mg.1).symm)
        exact closer tm D.even (D.lead t).1 hp.1 D.ne mg mk h5
    subst eX
    by_cases vi : v = i
    · subst vi
      have h1 := (abs_le.1 V.own.1)
      have h2 := (abs_le.1 (S.near v S.fv).1)
      rw [gp] at h2
      unfold row at h1
      have e1 : rk (palette w.1.col) a₀ = rk (palette w.1.col) (w.1.col v) := by
        have h3 : (rk (palette w.1.col) a₀ : ℝ) < rk (palette w.1.col) (w.1.col v) + 1 := by linarith
        have h4 : (rk (palette w.1.col) (w.1.col v) : ℝ) < rk (palette w.1.col) a₀ + 1 := by linarith
        have h3 : rk (palette w.1.col) a₀ < rk (palette w.1.col) (w.1.col v) + 1 := by exact_mod_cast h3
        have h4 : rk (palette w.1.col) (w.1.col v) < rk (palette w.1.col) a₀ + 1 := by exact_mod_cast h4
        omega
      have e2 : a₀ = w.1.col v := SevenLastFalls.rk_close V.mem (mem_palette _ _) (by rw [e1, sub_self, abs_zero]; exact one_pos)
      obtain ⟨β, p, hp, hcol, htw, -⟩ := V.own.2 (by unfold row; rw [gp] at hv; rw [e1]; linarith)
      rcases htw with ⟨h, -⟩ | ⟨-, h⟩
      · unfold row at h; rw [gp] at hv; rw [e1] at h; linarith
      · obtain ⟨-, rfl⟩ := notb hp h
        exact S.ne (e2.symm.trans (hcol.symm.trans S.cl'))
    · obtain ⟨β, p, hp, hcol, htw, -⟩ := (V.others v vi S.fv.foll).2 hv.ne'
      rcases htw with ⟨h, -⟩ | ⟨-, h⟩
      · linarith
      · obtain ⟨-, rfl⟩ := notb hp h
        exact S.ne (hcol.symm.trans S.cl')
  · -- a leader takes the step: it is `l'`, as `l` has an old target
    obtain ⟨rfl, rfl⟩ : β = b' ∧ p = l' := (D.third hp).resolve_left fun h => hl (h.2 ▸ hr)
    have np : ∀ {g}, Inner w.1.n (plc r α c t g).1 → g ≠ p := fun hg h => hg _ hp.1 (h ▸ hp.2)
    have lp : l ≠ p := fun h => S.ne (S.cl.symm.trans ((congrArg _ h).trans S.cl'))
    have eX : X = top w.1.col a Y := by
      obtain ⟨⟨g, gv, -, mg⟩, k, kv, -, mk⟩ := other v
      refine onrow gv mg (by_contra fun h => ?_)
      obtain ⟨β', q, hq, hcol, hcl, hs⟩ := SevenSeenInside.final_off F mg.1 (np mg.1) fun h' => h (by rw [gp]; unfold SevenSeenInside.lev at h'; linarith)
      rw [ca gv mg.1] at hcol hcl
      rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [ite_eq_right lp] at hcol
        exact S.ne (S.cl.symm.trans hcol)
      · exact closer tm D.even (D.lead t).1 hp.1 D.ne mg mk (hcl k (np mk.1) mk.1 (ca kv mk.1))
    subst eX
    have hoff : off (palette w.1.col) (top w.1.col a Y) (plc r α c t v, w.1.col v) = gap w.1.col (plc r α c t) (top w.1.col a Y) v := rfl
    obtain ⟨-, -, turn⟩ := (F.1 _ (SevenSeenInside.mem_seenBy (np S.fv)) S.fv.foll).2 (by rw [hoff]; exact hv.ne')
    have P := (turn b (D.lead t).1 _ (SevenSeenInside.mem_seenBy lp) (D.lead t).2).1 (by rw [hoff]; exact hv) S.ov S.cl fun q' hq' hf hc => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq'
      have hi' := inner_of tm hf
      simp only [ite_eq_right (np hi')] at hc
      have : i = v := by_contra fun h => S.ne (hc.symm.trans (ca h hi'))
      rw [this]
    have h1 : (plc r α c t l).2 = top w.1.col a Y - (rk (palette w.1.col) (w.1.col l) + 1 / 2) := P.2.2
    have h2 : (0 : ℝ) ≤ rk (palette w.1.col) (w.1.col l) := Nat.cast_nonneg _
    linarith

/-- **The target of `l` is not strictly inside** at the first last step after a rest, in the state `LeftHome`: for both orders of the ranks, and for any height of `l` and of its target. -/
theorem not_inside (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (S : LeftHome r α c b b' l l' v a Y t) : ¬ offs b (tgt r α c t l).1 < 0 := fun hin => by
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [S.home, offs_base D.b0]) (by rw [S.home', offs_base D.b0'])
  have inn : ∀ {g}, g ∈ halfOf (plc r α c t) b → Inner w.1.n (plc r α c t g).1 := fun hg => inner_of tm (mem_half.1 hg).1
  have vm : v ∈ halfOf (plc r α c t) b := mem_half.2 ⟨S.fv.foll, S.ov⟩
  have gp : ∀ (Z : ℝ) g, gap w.1.col (plc r α c t) Z g = (plc r α c t g).2 - (Z - (rk (palette w.1.col) (w.1.col g) + 1 / 2)) := fun Z g => rfl
  have tp : top w.1.col a Y = Y + rk (palette w.1.col) a + 1 / 2 := rfl
  obtain ⟨g, hg, g', hg', gv, gv', gg⟩ : ∃ g ∈ halfOf (plc r α c t) b, ∃ g' ∈ halfOf (plc r α c t) b, g ≠ v ∧ g' ≠ v ∧ g ≠ g' := by
    have h3 := SevenLateSignals.half_three tm D.even n8 (D.lead t).1
    have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b) (a := v)
    obtain ⟨g, hg, g', hg', gg⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) b).erase v).card)
    exact ⟨g, (Finset.mem_erase.1 hg).2, g', (Finset.mem_erase.1 hg').2, (Finset.mem_erase.1 hg).1, (Finset.mem_erase.1 hg').1, gg⟩
  have hY : ∀ {g}, g ∈ halfOf (plc r α c t) b → g ≠ v → (plc r α c t g).2 = Y ∧ w.1.col g = a := fun {g} h1 h2 => ⟨(S.half g h2 (inn h1) (mem_half.1 h1).2).1, S.one g h2 (inn h1)⟩
  rcases home_inwards (l := l') (l' := l) (b := b') (b' := b) O.symm n8 hH.symm hN (rooted_symm K) st first hE S.home hin (fun g hg => (S.near g (inn hg)).1) with h | ⟨j, hj, h1, h2⟩
  · -- one height for two colours
    have h3 := (h g hg).1
    rw [(hY hg gv).1] at h3
    have h4 := abs_le.1 (S.near v S.fv).1
    rw [gp, (h v vm).1, ← h3, tp] at h4
    refine S.ne (SevenLastFalls.rk_close (mem_palette _ _) (S.cl' ▸ mem_palette _ _) (abs_lt.2 ⟨by linarith, by linarith⟩))
  · -- `v` is the one follower above its row
    have hi : top w.1.col a Y ≤ (plc r α c t l).2 := by
      have : ∀ {g}, g ∈ halfOf (plc r α c t) b → g ≠ v → g ≠ j → top w.1.col a Y ≤ (plc r α c t l).2 := fun {g} h3 h4 h5 => by
        have h6 := h2 g h3 h5
        rw [gp, (hY h3 h4).1, (hY h3 h4).2] at h6
        rw [tp]; linarith
      by_cases h3 : g = j
      · exact this hg' gv' fun h => gg (h3.trans h.symm)
      · exact this hg gv h3
    have jv : j = v := by_contra fun h => by
      rw [gp, (hY hj h).1, (hY hj h).2] at h1
      rw [tp] at hi; linarith
    subst jv
    refine S.not_above D n8 St (fun h => ?_) hi ?_
    · rw [h, S.home, offs_base D.b0] at hin; exact lt_irrefl _ hin
    · rw [gp] at h1 ⊢; linarith

/-- **Over in time from `LeftHome`**, with the condition `aim'` of `LeftWide` on `l'` and none on the target of `l`. -/
theorem over_of_leftHome (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (S : LeftHome r α c b b' l l' v a Y t)
    (aim' : ((plc r α c t l').2 ≤ Y ∧ ((tgt r α c t l').2 < Y ∨ 0 < offs b' (tgt r α c t l').1)) ∨
      (rk (palette w.1.col) (w.1.col v) < rk (palette w.1.col) a ∧ (plc r α c t l').2 ≤ Y + 1 / 2 ∧ (tgt r α c t l').2 ≤ Y + 1 / 2 ∧ offs b' (tgt r α c t l').1 < 0))
    (hE : r.EpochsBetween (J + SevenLooseReturn.outEpochs N) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have h := not_inside O n8 hH hN K st first St (epochs_fewer hE (by omega)) S
  exact hO (over_of_leftWide D n8 hF hH hN hJ ⟨S.home, S.home', .inl (not_lt.1 h), aim', S.fv, S.ov, S.one, S.ne, S.cl, S.cl', S.half, S.near⟩
    (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)))

end runs

end SevenLastHomeInside
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
