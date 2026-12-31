module

public import MobilityMatters.Survey.Separation.Async.SevenLastAloneHigh

/-!
# Even teams, `n ≥ 8`: the last half of case A2.1 up to a service with the level `R`

Hub task 7727, after 7722 (`SevenLastAloneHigh.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

Case A2.1 of `SevenLastAloneHigh.over_or_left_high`: at the first last step `t` a leader looks with a final view under `X`, all leaders are on their base columns with their targets, one follower `f` is
pending, the others rest and have one colour `a`, and the colour of `f` comes after `a`.  Let `R` be the row of `a` under `X`; the target of `f` is at or under the row of `f` under `R`.
**Here the start is shown to be over in time, except when a service with the level `R` begins while `f` is stopped exactly on its row under `R`; and then either this row is the target of `f`, or no follower
rests on `R` when `f` goes on.  Case A2.1 does not disappear**: what follows this service stays open.

## Results

1. **A follower at rest and another one more than `κ + 1/2` lower, place and target: over in time** (`over_of_split`), whatever the leaders and the other followers do.  So `f` cannot go on while some
   follower rests on `R`.
2. **From A2.1 to the service** (`over_or_served`): over in time, or at some `s` the state `Served` holds with the old target of `f`, and this target is the row of `f` under `R`, or `f` leaves the row at some
   `v > s` and no follower rests on `R` at `v` (`Leaves`).
3. **The reduction with this in place of A2.1** (`over_or_left_after`), the new version of `over_or_left_high`.

## Why

* **Result 1.**  The rows of one service, and those of one final phase, are at most `κ + 1/2` apart.  So no reading of any view fits both followers (`no_reading`), whatever the colours: no view is good, no
  follower that looks moves its target, and the two followers stay so for ever.  A leader that never has a good view goes outwards for ever, and `dark_over` counts the epochs up to `Over`.
* **Before the service** (`Way`).  While `f` is above its row under `R`, only the final phase under `X` fits, so a leader with a good view stays on its base column and does not go up, and the others keep
  heights that `Fit` allows (`Way.next`).  Some follower that no leader calls rests on `R` (`Way.free`).  If no good view comes before `f` is lower than its row, result 1 ends the start.  If the row is the
  target and no good view comes, `dark_over` does.
* **The first good view with `f` on the row** (`Way.served`).  It is a service with the level `R`: all others are on `R`, and both leaders are at home there.  A leader with a lower target is excluded by
  `SevenLastMono.over_of_sunk` (`Way.sunk`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Frame* is `hF : IsFrame`.  *Low* is `hH`: in the frame each leader is at most `H` above each
follower.  *Sizes* are `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, with `κ` the number of colours.  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at
some `u ≤ T`, which may be before `t`.  `O : Opn` is `D`, Frame, and that the start is not over up to `T`; so what has it among its hypotheses is a step of a proof by contradiction.

`P : Parts` is `O`, `8 ≤ n`, `Team x₀`, `f` a follower without the colour `a`, all other followers with it, `Present`, two colours, `a` of rank `1` and in the palette, the colour of `f` of rank `2`, and
`d ≤ X - 4`.  `W : Way` at `t` is `Rim` for both leaders, `Fit` for the place and target of each other follower, `d` the target of `f`, `f` at a height in `[d, X - 9/4]`, and for each leader that its target
is not above it, or that both are above `R`.  In these, `R = X - 3/2`, and `h0` says that `x₀` is the state at an earlier time (in `Way.serves`, at `t`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_of_split`** | `D`, Frame, Low, Sizes, `hk`, `hf` (`k` and `f` are followers), `S : Split` (`k` rests at `y`; `f`, place and target, is more than `κ + 1/2` lower), Epochs (`darkEpochs`) | PROVED here, over time |
| **`over_or_served`** (A2.1) | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `t`, `hb` (each leader is on its base column with its target), `hf` (`f` a follower), `rest` (each other follower has its place as its target), `hfa`, `one` (`f` has not the colour `a`, the others have), `fit` (their heights are `Fit` under `X`), `nf` (`f` is at most `1/4` off its row under `X`), `hP : Present`, `far` (its target is at least `3/4` below this row), `hR` (`R` is the row of `a` under `X`), Epochs (`afterEpochs + J + N + 5`) | PROVED here, over time; the second alternative is OPEN |
| **`over_or_left_after`** | `D`, `8 ≤ n`, Frame, Low, Sizes, `K : LooseOrder` at `s`, Epochs (those of `over_or_left_high`, and `afterEpochs + J + N + 5`): over, or a first last step in A1, A2.1 (with `Served` later), B, C or D | PROVED here, over time; the five cases are OPEN |
| `dark_over` | `D`, Frame, Low, Sizes, `hk`, `S : Dark` from `s` to `T` (no home line, no good view for `l'`, no follower under `F`, `k` rests at `y`), `top` (at `s`, `l'`, place and target, is at most `H + 4κ + 5` above `F`), Epochs (`darkEpochs`) | PROVED here, over time |
| `Split.blind`, `Split.next` | `O`, `t ≤ T`, `hk`, `hf`, `Split` at `t` | PROVED here, one state, one event |
| `outward_next` | `O`, no home line at `t`, no good view for `l'`, `Outward` at `t` | PROVED here, one event |
| `no_reading`, `snd_shown`, `split_blind` | the two followers and their distance; `snd_shown`: a good view | PROVED here, one state |
| `Way.serves` | `P`, `h0`, `W`, Low, Sizes, Epochs (`afterEpochs`) | PROVED here, over time |
| `Way.served`, `Way.sunk` | `P`, `h0`, `W`, Low, Sizes, Epochs (`sunkEpochs`); `served`: `f` on `X - 4` and a leader with a good view; `sunk`: the others on `R`, `l'` at home on `R` with a target under `R` | PROVED here, over time; `sunk` is a contradiction |
| `Way.next`, `Way.lead_next` | `P`, `h0`, `W`, `t ≤ T`, and `f` is above `X - 4` or the leaders (for `lead_next`, `l'`) have no good view | PROVED here, one event |
| `Way.good_final` | `P`, `W`, `t ≤ T`, `f` above `X - 4`, `l'` looks at `t` with a good view | PROVED here, one event |
| `Way.at_base`, `Way.good_base`, `Way.free`, `Way.no_home`, `Parts.free`, `Parts.row_a`, `Parts.row_f`, `Parts.symm`, `Way.symm` | `P` or `W` or both; `at_base`: both leaders on their base columns; `good_base`: some good view; the two `free`: a follower that no leader calls, or `Team`; `no_home`: `h0` | PROVED here, one state |
| `Parts.no_rest` | `P`, Low, Sizes, `f`, place and target, under `X - 4` at `v`, Epochs (`darkEpochs`), `i` a follower | PROVED here, over time |

**Not covered here.**  At the first last step `t`, `Loose` holds, some robot has an old target, and one of these is true.

* **A2.1, after `Served`.**  All followers but `f` are on `R`, both leaders are at home on `R`, `f` is stopped on its row under `R`, and a service with the level `R` begins.  Open are both alternatives:
  (i) the old target of `f` is this row, so `f` stays there; (ii) it is lower, and `f` goes on when each other follower has left `R` or has a target other than `R`.  What is missing is an invariant for
  this service.  `SevenLastPairLost.Late` is not one in case (ii), since it asks that no target is under `R - 5/2`.  It is also not shown to hold in case (i): another follower may still have an old target up
  to `1/4` under `R`, and a leader may have an old target outside its base column; `Served` allows both, and no run that has them is given.  For (ii) after `f` has gone on, `SevenLastPending.over_of_far` and
  `SevenLastPlain.over_of_anyOld` are not applied, since the state at `v` is not described beyond `Leaves`.
* **A1.**  A leader strictly inside its base column with its target on it, all followers exactly on their rows, at most one of them with an old target: not touched.
* **B.**  Some leader has an old target off its base column, inside or outside: not touched.
* **C** (two or more followers with old targets) and **D** (the step of a called follower while one other follower is pending, with `Remains`) as in `SevenLastSixAway.lean`: not touched.
* **`n = 6`** in A2.1: `Parts` needs `n ≥ 8`; `SevenLastFarAlone.over_or_left_far` is what is known.

Also not covered: that a run comes to `LooseOrder` from every entry to the start; what follows such a last step in the five cases, so a bound for the whole start; `n = 4`; odd teams; the correctness of
the whole program and the headline row for Theorem 2.  No admitted run that is never over is given, and none is excluded in the open cases.

No simulation and no search was run for this file; all statements marked PROVED are proofs.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastAloneAfter

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseInner (LastStep LooseOrder)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseReturn (Loose)
open SevenLastFalls (gap_eq)
open SevenHaltSix (Fit Rim rim_base)
open SevenLastPending (Present Tame Crowd depth crowd_eight tame_fit)
open SevenLastBadInside (Shown gate)
open SevenLastMono (team_in out_stay)
open SevenLastAlone (aloneEpochs)

section state

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f k p i : Fin n} {v X ρ : ℝ} {c : Fin n → Fin m} {z : ℝ × ℝ}

/-- **Two followers more than `κ + 1/2` apart fit no reading**: whatever colours one guesses, their places are no service and no final phase, under any level. -/
theorem no_reading (hk : Foll n (x k).1) (hf : Foll n (x f).1) (h : (x f).2 + (palette col).card + 1 / 2 < (x k).2) :
    ¬ InService n (palette col) (Shown x c v) X ∧ ¬ InFinal n (palette col) (Shown x c v) X := by
  have lf : (rk (palette col) (c f) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  constructor
  · intro H
    have hu : (x k).2 - v ≤ X := by
      rcases H.2.1 _ (Shown.mem k) hk with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
      · exact le_of_eq h1
      · have h1 : (x k).2 - v = X - ((rk (palette col) (c k) : ℝ) + 1 / 2) := h1
        have : (0 : ℝ) ≤ rk (palette col) (c k) := Nat.cast_nonneg _
        linarith
      · exact le_of_lt h1
    have hl : X - ((palette col).card + 1 / 2) ≤ (x f).2 - v := by
      rcases H.2.1 _ (Shown.mem f) hf with (h1 | h1) | ⟨-, -, -, ⟨h1, -⟩, -⟩
      · have h1 : (x f).2 - v = X := h1
        have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
        linarith
      · have h1 : (x f).2 - v = X - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h1
        linarith
      · have h1 : X - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 - v := h1
        linarith
    linarith
  · intro H
    have h1 : |(x k).2 - v - (X - ((rk (palette col) (c k) : ℝ) + 1 / 2))| ≤ 1 / 4 := (H.1 _ (Shown.mem k) hk).1
    have h2 : |(x f).2 - v - (X - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (H.1 _ (Shown.mem f) hf).1
    have : (0 : ℝ) ≤ rk (palette col) (c k) := Nat.cast_nonneg _
    linarith [(abs_le.1 h1).2, (abs_le.1 h2).1]

/-- The view of a robot, as `Shown` with the colours that it guesses. -/
theorem snd_shown (h : Snd col x p) : ∃ c : Fin n → Fin m, (∀ j, j ≠ p → c j = col j) ∧ ∃ X, InService n (palette col) (Shown x c 0) X ∨ InFinal n (palette col) (Shown x c 0) X := by
  obtain ⟨a, -, -, X, hX⟩ := h
  refine ⟨fun j => if j = p then a else col j, fun j hj => ite_eq_right hj, X, ?_⟩
  have e : Shown x (fun j => if j = p then a else col j) 0 = Finset.univ.image fun j => (x j, if j = p then a else col j) := by
    unfold Shown; simp only [sub_zero]
  rw [e]; exact hX

/-- **While two followers are that far apart, no view is good and every follower stays.** -/
theorem split_blind (hk : Foll n (x k).1) (hf : Foll n (x f).1) (h : (x f).2 + (palette col).card + 1 / 2 < (x k).2) :
    ¬ Snd col x p ∧ ∀ (_ : Team x col e) (_ : ¬ ∃ H, WaitX x H) (_ : ¬ ∃ H, HomeX x H) (_ : Foll n (x i).1) (_ : Turn col x i ρ z), z = x i := by
  refine ⟨fun hS => ?_, fun tm hW hH hi hT => ?_⟩
  · obtain ⟨c, -, X, hX⟩ := snd_shown hS
    exact hX.elim (no_reading hk hf h).1 (no_reading hk hf h).2
  · refine (gate tm hW hH hi hT).resolve_right ?_
    rintro ⟨c, -, -, X, hX⟩
    exact hX.elim (no_reading hk hf h).1 (no_reading hk hf h).2

end state

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X R d : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f k p : Fin w.1.n}
  {s t v T N J : ℕ} {a : Fin w.1.m}

/-! ## Blind for ever -/

/-- The leader goes outwards, or it is outside `2/5` with its target. -/
def Outward (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  min (2 / 5) (offs b' (plc r α c t l').1) ≤ offs b' (tgt r α c t l').1

/-- From some time on no view of `l'` is good, there is no home line, and no follower goes under `F`. -/
structure Dark (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l' : Fin w.1.n) (F y : ℝ) (k : Fin w.1.n) (s T : ℕ) : Prop where
  home : ∀ τ, s ≤ τ → τ ≤ T → ¬ ∃ H, HomeX (plc r α c τ) H
  snd : ∀ τ, s ≤ τ → τ ≤ T → ¬ Snd w.1.col (plc r α c τ) l'
  low : ∀ τ, s ≤ τ → τ ≤ T → ∀ i, Inner w.1.n (plc r α c τ i).1 → F ≤ (plc r α c τ i).2
  rest : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ k).2 = y ∧ (tgt r α c τ k).2 = y

/-- Epochs up to `Over` once a leader never has a good view again. -/
def darkEpochs (J N : ℕ) : ℕ := 1 + ((J * (J + N + 5) + (N + 3) + 1) + (J + (N + 2 + 1) + 1))

theorem outward_next (O : Opn r α c e b b' l l' T) (hH : ¬ ∃ H, HomeX (plc r α c t) H) (hS : ¬ Snd w.1.col (plc r α c t) l')
    (h : Outward r α c b' l' t) : Outward r α c b' l' (t + 1) := by
  have D := O.duo
  unfold Outward at h ⊢
  rcases D.one t l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    rw [e2, e3]
    rcases le_or_gt (2 / 5) (offs b' (tgt r α c t l').1) with h1 | h1
    · exact (min_le_left _ _).trans h1
    · have h2 : offs b' (plc r α c t l').1 ≤ offs b' (tgt r α c t l').1 := (min_le_iff.1 h).resolve_left (not_le.2 h1)
      exact (min_le_right _ _).trans (by nlinarith)
  · rw [e2]; exact (D.bad_mono hl ⟨hH, hS⟩).1

/-- **A leader that has no good view any more ends the start in time.** -/
theorem dark_over {F y : ℝ} (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hk : Inner w.1.n (plc r α c 0 k).1) (S : Dark r α c l' F y k s T) (top : (plc r α c s l').2 ≤ F + (H + 4 * (palette w.1.col).card + 5) ∧ (tgt r α c s l').2 ≤ F + (H + 4 * (palette w.1.col).card + 5))
    (hE : r.EpochsBetween (darkEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hrel⟩ := O.rels hH
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have hρ := D.step_pos
  obtain ⟨u, ⟨s₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : s₁ ≤ u := h1
  obtain ⟨u', E₂, E₃⟩ := epochs_add _ E₂
  have t1 := epochs_le E₂
  have t2 := epochs_le E₃
  obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E l'
  -- the leader has looked, so it goes outwards
  have out : ∀ τ, v + 1 ≤ τ → τ ≤ T → Outward r α c b' l' τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro h
      have h1 := (D.look v3).2.1
      unfold Outward
      rw [h1]
      exact (D.bad_mono v3 ⟨S.home v v1 (by omega), S.snd v v1 (by omega)⟩).1
    | succ τ hτ ih => exact fun h => outward_next O (S.home τ (by omega) (by omega)) (S.snd τ (by omega) (by omega)) (ih (by omega))
  rcases SevenLooseBreak.good_or_column (N₁ := J) (K := J) D hF hH hN (by linarith) (by linarith [hH.1]) E₂ with ⟨q, hq, h⟩ | ⟨q, q1, q2, -, h⟩ | ⟨q, q1, q2, h⟩
  · exact hO q (by omega) h
  · exact S.snd q (by omega) (by omega) h
  have hr : Rim r α c b' l' q := by
    have h1 := out q (by omega) (by omega)
    unfold Outward at h1
    exact ⟨h, (le_min (by norm_num) h).trans h1, fun h2 => (lt_min (by norm_num) h2).trans_le h1⟩
  have h2 : ∀ τ, s ≤ τ → τ ≤ T → (plc r α c τ l').2 ≤ F + (H + 4 * (palette w.1.col).card + 5) ∧ (tgt r α c τ l').2 ≤ F + (H + 4 * (palette w.1.col).card + 5) := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => top
    | succ τ hτ ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases D.one τ l' with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e1, e2, SevenOver.part_snd]
        exact ⟨SevenLastInside.mix_le b0 b1 i1 i2, i2⟩
      · rw [e2]
        exact ⟨i1, (D.bad_mono hl ⟨S.home τ hτ (by omega), S.snd τ hτ (by omega)⟩).2.trans i1⟩
  have h3 := (h2 q (by omega) (by omega)).2
  refine SevenLastMono.blind_end O hB hrel (N := N) (by linarith) hk (F := F) (y := y) J q hr (fun τ h1 h2 => ⟨S.home τ (by omega) h2, S.snd τ (by omega) h2⟩)
    (fun τ h1 h2 => S.low τ (by omega) h2) (fun τ h1 h2 => ?_) (by linarith) (epochs_earlier q2 E₃)
  obtain ⟨h4, h5⟩ := S.rest τ (by omega) h2
  rw [h4, h5, sub_self, abs_zero]; norm_num

/-! ## A follower far under one that rests -/

/-- `k` rests at the height `y`, and `f`, place and target, is more than `κ + 1/2` lower. -/
def Split (r : SepERun (axesAt δ) program w.1 w.junk) (α c y : ℝ) (k f : Fin w.1.n) (t : ℕ) : Prop :=
  ((plc r α c t k).2 = y ∧ (tgt r α c t k).2 = y) ∧ (plc r α c t f).2 + (palette w.1.col).card + 1 / 2 < y ∧ (tgt r α c t f).2 + (palette w.1.col).card + 1 / 2 < y

/-- Then there is no home line, no leader has a good view, and every follower that looks stays. -/
theorem Split.blind {y : ℝ} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hk : Inner w.1.n (plc r α c 0 k).1) (hf : Inner w.1.n (plc r α c 0 f).1) (S : Split r α c y k f t) :
    (¬ ∃ H, HomeX (plc r α c t) H) ∧ (∀ p, ¬ Snd w.1.col (plc r α c t) p) ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → r.Looks t i → tgt r α c (t + 1) i = plc r α c t i := by
  have D := O.duo
  have hk' := D.inner t hk
  have hf' := D.inner t hf
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have lt : (plc r α c t f).2 + (palette w.1.col).card + 1 / 2 < (plc r α c t k).2 := by rw [S.1.1]; exact S.2.1
  have nh : ¬ ∃ H, HomeX (plc r α c t) H := by
    rintro ⟨H, h, -⟩
    rw [h k hk', h f hf'] at lt; linarith
  refine ⟨nh, fun p => (split_blind (e := e) (z := (0, 0)) (ρ := 0) (i := k) hk'.foll hf'.foll lt).1, fun i hi hl => ?_⟩
  have hT := (D.look hl).2.2
  by_cases h1 : 0 < offs b (plc r α c t l).1
  · exact out_stay O ht hi hT (D.lead t) h1
  by_cases h2 : 0 < offs b' (plc r α c t l').1
  · exact out_stay O ht hi hT (D.lead' t) h2
  exact (split_blind (p := l) hk'.foll hf'.foll lt).2 (team_in D (not_lt.1 h1) (not_lt.1 h2)) (O.no_wait ht) nh hi.foll hT

theorem Split.next {y : ℝ} (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (hk : Inner w.1.n (plc r α c 0 k).1) (hf : Inner w.1.n (plc r α c 0 f).1) (S : Split r α c y k f t) :
    Split r α c y k f (t + 1) := by
  have D := O.duo
  obtain ⟨-, -, st⟩ := S.blind O ht hk hf
  obtain ⟨⟨k1, k2⟩, f1, f2⟩ := S
  constructor
  · rcases D.one t k with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2, SevenOver.part_snd, k1, k2]; exact ⟨by ring, rfl⟩
    · rw [st k (D.inner t hk) hl, e2]; exact ⟨k1, k1⟩
  · rcases D.one t f with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2, SevenOver.part_snd]
      have := SevenLastBadInside.mix_lt (x := (plc r α c t f).2) (y := (tgt r α c t f).2) (q := y - (palette w.1.col).card - 1 / 2) b0 b1 (by linarith) (by linarith)
      exact ⟨by linarith, f2⟩
    · rw [st f (D.inner t hf) hl, e2]; exact ⟨f1, f1⟩

/-- **A follower at rest and another one more than `κ + 1/2` lower, place and target: the start is over in time.**  Nothing is asked of the leaders or of the other followers. -/
theorem over_of_split {y : ℝ} (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hk : Inner w.1.n (plc r α c 0 k).1) (hf : Inner w.1.n (plc r α c 0 f).1) (S : Split r α c y k f s) (hE : r.EpochsBetween (darkEpochs J N) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨hB, hrel⟩ := O.rels hH
  have sT := epochs_le hE
  have Sk : ∀ τ, s ≤ τ → τ ≤ T → Split r α c y k f τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => S
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) hk hf
  -- the lowest place or target of a follower
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => Inner w.1.n (plc r α c 0 i).1) (fun i => min (plc r α c s i).2 (tgt r α c s i).2)
    ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
  have hi := (Finset.mem_filter.1 hi).2
  obtain ⟨F, eF⟩ : ∃ F, F = min (plc r α c s i).2 (tgt r α c s i).2 := ⟨_, rfl⟩
  have low : ∀ τ, s ≤ τ → τ ≤ T → ∀ j, Inner w.1.n (plc r α c 0 j).1 → F ≤ (plc r α c τ j).2 ∧ F ≤ (tgt r α c τ j).2 := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro _ j hj
      have := hm j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)
      rw [← eF] at this
      exact le_min_iff.1 this
    | succ τ hτ ih =>
      intro h j hj
      obtain ⟨i1, i2⟩ := ih (by omega) j hj
      rcases D.one τ j with ⟨γ, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
      · rw [e1, e2, SevenOver.part_snd]; exact ⟨SevenLastBadInside.mix_ge b0 b1 i1 i2, i2⟩
      · rw [((Sk τ hτ (by omega)).blind O (by omega) hk hf).2.2 j (D.inner τ hj) hl, e2]; exact ⟨i1, i1⟩
  refine (dark_over (F := F) (y := y) (k := k) D hF hH hN hJ hk ⟨fun τ h1 h2 => ((Sk τ h1 h2).blind O h2 hk hf).1, fun τ h1 h2 => ((Sk τ h1 h2).blind O h2 hk hf).2.1 l',
    fun τ h1 h2 j hj => (low τ h1 h2 j (D.inner 0 hj)).1, fun τ h1 h2 => (Sk τ h1 h2).1⟩ ?_ hE).elim fun u hu => hO u hu.1 hu.2
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hrel s sT).2 i (D.inner s hi)
  rw [eF, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  exact ⟨le_min (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩

/-! ## Before the service: the way of `f` down to its row under `R` -/

/-- **The parts of case A2.1**, fixed in time: `f` is the only follower of its colour, of rank `2`, and the others have the colour `a`, of rank `1`.  With `R = X - 3/2`, the row of `a` under `X`,
`X - 4 = R - 5/2` is the row of `f` under `R`; the old target `d` of `f` is not above it. -/
structure Parts (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' f : Fin w.1.n) (a : Fin w.1.m) (X d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ)
    (T : ℕ) : Prop where
  O : Opn r α c e b b' l l' T
  n8 : 8 ≤ w.1.n
  tm : Team x₀ w.1.col e
  hf : Inner w.1.n (plc r α c 0 f).1
  hfa : w.1.col f ≠ a
  one : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → w.1.col i = a
  pres : Present r α c l l'
  k2 : (palette w.1.col).card = 2
  ra : (rk (palette w.1.col) a : ℝ) = 1
  rf : (rk (palette w.1.col) (w.1.col f) : ℝ) = 2
  mem : a ∈ palette w.1.col
  dB : d ≤ X - 4

theorem Parts.symm {x₀ : Fin w.1.n → ℝ × ℝ} (P : Parts r α c e b b' l l' f a X d x₀ T) : Parts r α c e b' b l' l f a X d x₀ T :=
  ⟨P.O.symm, P.n8, P.tm, P.hf, P.hfa, P.one, SevenLastCross.present_symm P.pres, P.k2, P.ra, P.rf, P.mem, P.dB⟩

/-- **The state while `f` goes down**: no leader is inside; the others have heights that fit `X`, place and target; `f` has its target `d` and is `3/4` or more under `R = X - 3/2`; a leader does not go up,
or it is above `R` with its target. -/
structure Way (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (X d : ℝ) (x₀ : Fin w.1.n → ℝ × ℝ) (t : ℕ) : Prop where
  rim : Rim r α c b l t
  rim' : Rim r α c b' l' t
  fits : ∀ i, i ≠ f → Inner w.1.n (plc r α c 0 i).1 → Fit w.1.col x₀ i (gap w.1.col (plc r α c t) X i) ∧ Fit w.1.col x₀ i ((tgt r α c t i).2 - rowOf w.1.col X i)
  aim : (tgt r α c t f).2 = d
  pl : d ≤ (plc r α c t f).2 ∧ (plc r α c t f).2 ≤ X - 9 / 4
  up : (tgt r α c t l).2 ≤ (plc r α c t l).2 ∨ (X - 3 / 2 < (plc r α c t l).2 ∧ X - 3 / 2 < (tgt r α c t l).2)
  up' : (tgt r α c t l').2 ≤ (plc r α c t l').2 ∨ (X - 3 / 2 < (plc r α c t l').2 ∧ X - 3 / 2 < (tgt r α c t l').2)

theorem Way.symm {x₀ : Fin w.1.n → ℝ × ℝ} (W : Way r α c b b' l l' f X d x₀ t) : Way r α c b' b l' l f X d x₀ t :=
  ⟨W.rim', W.rim, W.fits, W.aim, W.pl, W.up', W.up⟩

section way

variable {x₀ : Fin w.1.n → ℝ × ℝ} (P : Parts r α c e b b' l l' f a X d x₀ T)

include P

theorem Parts.row_a (hi : k ≠ f) (hi' : Inner w.1.n (plc r α c 0 k).1) (Y : ℝ) : rowOf w.1.col Y k = Y - 3 / 2 := by
  unfold rowOf row; rw [P.one k hi hi', P.ra]; ring

theorem Parts.row_f (Y : ℝ) : rowOf w.1.col Y f = Y - 5 / 2 := by
  unfold rowOf row; rw [P.rf]; ring

/-- A follower beside `f` and `i` that no leader calls. -/
theorem Parts.free (tm : Team (plc r α c t) w.1.col e) (i : Fin w.1.n) : ∃ k, k ≠ f ∧ k ≠ i ∧ Inner w.1.n (plc r α c 0 k).1 ∧ ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p k := by
  obtain ⟨k, hk, hk', hn⟩ := (crowd_eight (t := t) P.O.duo P.n8 f i).free tm P.O.duo.even
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2, P.O.duo.inner 0 (inner_of tm hk'), fun β p hp C => hn ⟨β, p, hp, C.2.1.symm, fun j _ hj hc => C.2.2 j hj (hc.trans C.2.1)⟩⟩

/-- Such a follower, for the state `x₀`, rests on `R`. -/
theorem Way.free (W : Way r α c b b' l l' f X d x₀ t) (hk : k ≠ f) (hk' : Inner w.1.n (plc r α c 0 k).1) (h : ∀ β p, Leads x₀ β p → ¬ Caller w.1.col x₀ β p k) :
    (plc r α c t k).2 = X - 3 / 2 ∧ (tgt r α c t k).2 = X - 3 / 2 := by
  obtain ⟨h1, h2⟩ := W.fits k hk hk'
  have h1 : (plc r α c t k).2 - rowOf w.1.col X k = 0 := h1.free h
  have h2 := h2.free h
  rw [P.row_a hk hk'] at h1 h2
  exact ⟨by linarith, by linarith⟩

theorem Way.no_home (h0 : x₀ = plc r α c s) (W : Way r α c b b' l l' f X d x₀ t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  subst h0
  obtain ⟨k, k1, -, k2, k3⟩ := P.free P.tm f
  have h1 := h k (P.O.duo.inner t k2)
  have h2 := h f (P.O.duo.inner t P.hf)
  have h3 := (W.free P k1 k2 k3).1
  linarith [W.pl.2]

theorem Way.at_base (W : Way r α c b b' l l' f X d x₀ t) (h1 : offs b (plc r α c t l).1 = 0) (h2 : offs b' (plc r α c t l').1 = 0) :
    Team (plc r α c t) w.1.col e ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) ∧
      ∀ j, j ≠ f → Foll w.1.n (plc r α c t j).1 → Fit w.1.col (plc r α c t) j (gap w.1.col (plc r α c t) X j) := by
  have D := P.O.duo
  have K := SevenHaltSix.at_home (Ξ := X) (K := fun _ _ => True) D (fun _ _ => ⟨trivial, trivial⟩) h1 h2
  exact ⟨K.team, K.home, fun j hjf hj => (W.fits j hjf (D.inner 0 (inner_of K.team hj))).1.same P.tm K.team⟩

theorem Way.good_base (W : Way r α c b b' l l' f X d x₀ t) (hS : Snd w.1.col (plc r α c t) p) : offs b (plc r α c t l).1 = 0 ∧ offs b' (plc r α c t l').1 = 0 := by
  have D := P.O.duo
  exact ⟨le_antisymm (not_lt.1 fun h => out_not_snd (D.lead t) h D.b0 p hS) W.rim.1, le_antisymm (not_lt.1 fun h => out_not_snd (D.lead' t) h D.b0' p hS) W.rim'.1⟩

/-- **A good view while `f` is above its row under `R`** is final: the leader stays on its base column and does not go up. -/
theorem Way.good_final (W : Way r α c b b' l l' f X d x₀ t) (tT : t ≤ T) (hB : X - 4 < (plc r α c t f).2) (hl : r.Looks t l') (hS : Snd w.1.col (plc r α c t) l') :
    (tgt r α c (t + 1) l').1 = b' ∧ (tgt r α c (t + 1) l').2 ≤ (plc r α c t l').2 := by
  have D := P.O.duo
  obtain ⟨z1, z2⟩ := W.good_base P hS
  obtain ⟨tm, home, hK⟩ := W.at_base P z1 z2
  have ne : ∀ {j}, j ∉ ({f} : Finset (Fin w.1.n)) → j ≠ f := fun h => by simpa using h
  have C : SevenLastPending.Crowd {f} (plc r α c t) := by simpa using crowd_eight (t := t) D P.n8 f f
  have hf := D.inner t P.hf
  obtain ⟨k, k1, -, k2, k3⟩ := P.free tm f
  have k4 := (hK k k1 (D.inner t k2).foll).free k3
  have sh : SevenLastPending.Shut {f} w.1.col (plc r α c t) X := .inr (.inr ⟨f, Finset.mem_singleton_self f, hf.foll, fun k hk hi => by
    rw [P.row_a (ne hk) (D.inner 0 hi), P.row_f]
    constructor <;> intro h <;> linarith [W.pl.2]⟩)
  obtain ⟨a', ha, Y, hI⟩ := SevenLastPending.good_final tm home sh ⟨k, by simpa using k1, (D.inner t k2).foll, k4⟩ (fun j h1 h2 => (hK j (ne h1) h2).1)
    (fun i hi => by rw [Finset.mem_singleton.1 hi]; linarith [W.pl.2]) (D.lead' t) hS
  obtain ⟨j, -, hj, j0⟩ := SevenLastPending.final_zero tm D.even C (D.lead' t) hI
  obtain ⟨h3, h4⟩ := SevenHaltSix.final_look tm D.even (D.lead' t) home (D.look hl).2.2 (P.O.no_wait tT) ha hI ⟨j, hj, j0⟩
  refine ⟨h3, h4 fun β p hp => ?_⟩
  obtain ⟨i, h1, h2⟩ := P.pres p ((D.third hp).imp And.right And.right)
  exact ⟨i, (D.inner t h1).foll, h2⟩

/-- One event for the leader `l'`. -/
theorem Way.lead_next (h0 : x₀ = plc r α c s) (W : Way r α c b b' l l' f X d x₀ t) (tT : t ≤ T) (hB : X - 4 < (plc r α c t f).2 ∨ ¬ Snd w.1.col (plc r α c t) l') :
    Rim r α c b' l' (t + 1) ∧
      ((tgt r α c (t + 1) l').2 ≤ (plc r α c (t + 1) l').2 ∨ (X - 3 / 2 < (plc r α c (t + 1) l').2 ∧ X - 3 / 2 < (tgt r α c (t + 1) l').2)) := by
  have D := P.O.duo
  have nh := W.no_home P h0
  obtain ⟨R1, R2, R3⟩ := W.rim'
  rcases D.one t l' with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + β * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    constructor
    · unfold Rim
      rw [e2, e3]
      refine ⟨by nlinarith, R2, fun h3 => ?_⟩
      by_contra h4
      have h5 : offs b' (tgt r α c t l').1 = 0 := le_antisymm (not_lt.1 h4) R2
      have h6 : offs b' (plc r α c t l').1 = 0 := le_antisymm (not_lt.1 fun h => h4 (R3 h)) R1
      rw [h5, h6] at h3
      simp at h3
    · rw [e1, e2, SevenOver.part_snd]
      rcases W.up' with h | ⟨h1, h2⟩
      · exact .inl (SevenLastBadInside.mix_ge b0 b1 h le_rfl)
      · right
        have := SevenLastBadInside.mix_lt b0 b1 (neg_lt_neg h1) (neg_lt_neg h2)
        exact ⟨by linarith, h2⟩
  · by_cases hS : Snd w.1.col (plc r α c t) l'
    · obtain ⟨h3, h4⟩ := W.good_final P tT (hB.resolve_right (not_not.2 hS)) hl hS
      have z2 := (W.good_base P hS).2
      unfold Rim
      rw [e2]
      refine ⟨?_, .inl h4⟩
      rw [h3, z2, offs_base D.b0']
      exact ⟨le_rfl, le_rfl, id⟩
    · obtain ⟨h3, h4⟩ := D.bad_mono hl ⟨nh, hS⟩
      unfold Rim
      rw [e2]
      exact ⟨⟨R1, (le_min (by norm_num) R1).trans h3, fun h => (lt_min (by norm_num) h).trans_le h3⟩, .inl h4⟩

/-- **One event keeps the state**, unless `f` is on its row under `R` and some leader has a good view, or `f` has gone under this row. -/
theorem Way.next (h0 : x₀ = plc r α c s) (W : Way r α c b b' l l' f X d x₀ t) (tT : t ≤ T)
    (hB : X - 4 < (plc r α c t f).2 ∨ (¬ Snd w.1.col (plc r α c t) l ∧ ¬ Snd w.1.col (plc r α c t) l')) : Way r α c b b' l l' f X d x₀ (t + 1) := by
  have D := P.O.duo
  have A := W.lead_next P h0 tT (hB.imp_right And.right)
  have A' := W.symm.lead_next P.symm h0 tT (hB.imp_right And.left)
  refine ⟨A'.1, A.1, fun i hif hi => ?_, ?_, ?_, A'.2, A.2⟩
  · obtain ⟨k1, k2⟩ := W.fits i hif hi
    have hi' := D.inner t hi
    rcases D.one t i with ⟨β, b0, b1, e1, e2⟩ | ⟨-, -, e2, hT⟩
    · have e3 : gap w.1.col (plc r α c (t + 1)) X i =
          gap w.1.col (plc r α c t) X i + β * ((tgt r α c t i).2 - rowOf w.1.col X i - gap w.1.col (plc r α c t) X i) := by
        unfold gap; rw [e1]; show _ + β * (_ - _) - _ = _; ring
      rw [e2, e3]
      exact ⟨k1.mix k2 b0 b1, k2⟩
    · rw [e2]
      refine ⟨k1, ?_⟩
      rcases SevenLastMono.stay_or_home P.O tT W.rim W.rim' hi' hT with h | ⟨z1, z2⟩
      · rw [h]; exact k1
      · obtain ⟨tm, home, hK⟩ := W.at_base P z1 z2
        obtain ⟨k, c1, c2, c3, c4⟩ := P.free tm i
        have hk := (D.inner t c3).foll
        exact (SevenHaltSix.fit_look tm D.even hi'.foll hT home (hK i hif hi'.foll) ⟨k, c2, hk, (hK k c1 hk).free c4, c4⟩).same tm P.tm
  all_goals
    have hf := D.inner t P.hf
    have pl := W.pl
    rcases D.one t f with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e0, e2, hT⟩
  · rw [e2]; exact W.aim
  · -- `f` looks: then its target was its row under `R`, and it stays there
    have h1 : (plc r α c t f).2 = d := by rw [← e0]; exact W.aim
    rcases SevenLastMono.stay_or_home P.O tT W.rim W.rim' hf hT with h | ⟨z1, z2⟩
    · rw [h]; exact h1
    obtain ⟨tm, home, hK⟩ := W.at_base P z1 z2
    have C : SevenLastPending.Crowd {f} (plc r α c t) := by simpa using crowd_eight (t := t) D P.n8 f f
    obtain ⟨h2, -⟩ := SevenLastPending.wild_look tm D.even C hf.foll (Finset.mem_singleton_self f) hT home (Ξ := X) (d := gap w.1.col (plc r α c t) X f)
      (fun j h1 h2 => tame_fit (hK j (by simpa using h1) h2)) (.inl rfl) (by linarith)
    have g1 : gap w.1.col (plc r α c t) X f = d - (X - 5 / 2) := by unfold gap; rw [P.row_f, h1]
    rw [g1, P.row_f] at h2
    rcases h2 with h2 | ⟨a', ha, -, h2⟩
    · linarith
    · exfalso
      have h3 : (rk (palette w.1.col) a' : ℝ) ≤ 2 := by exact_mod_cast P.k2 ▸ rk_le (palette w.1.col) a'
      have h4 := (abs_le.1 h2).1
      rw [P.rf] at h4
      linarith [P.dB]
  · rw [e1, SevenOver.part_snd, W.aim]
    exact ⟨SevenLastBadInside.mix_ge b0 b1 pl.1 le_rfl, SevenLastInside.mix_le b0 b1 pl.2 (pl.1.trans pl.2)⟩
  · rw [e2]; exact pl

end way

/-! ## The state at which a service under `R` can begin -/

/-- **A service with the level `R` begins**: all followers beside `f` are on `R`, one of them perhaps with an old target at most `1/4` lower; `f` is stopped on its row under `R`; both leaders are at home
on `R`, with their targets on this height and not inside. -/
structure Served (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' f : Fin w.1.n) (R : ℝ) (t : ℕ) : Prop where
  foll : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = R ∧ R - 1 / 4 ≤ (tgt r α c t i).2 ∧ (tgt r α c t i).2 ≤ R
  row : (plc r α c t f).2 = rowOf w.1.col R f
  lead : plc r α c t l = (b, R) ∧ (tgt r α c t l).2 = R ∧ 0 ≤ offs b (tgt r α c t l).1
  lead' : plc r α c t l' = (b', R) ∧ (tgt r α c t l').2 = R ∧ 0 ≤ offs b' (tgt r α c t l').1

section served

variable {x₀ : Fin w.1.n → ℝ × ℝ} (P : Parts r α c e b b' l l' f a X d x₀ T)

include P

/-- The leader `l'` with a target under `R`: the start is over in time (`SevenLastMono.over_of_sunk`).  Its own row may be this target. -/
theorem Way.sunk (h0 : x₀ = plc r α c s) (W : Way r α c b b' l l' f X d x₀ t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (row : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = X - 3 / 2)
    (hp : plc r α c t l' = (b', X - 3 / 2)) (und : (tgt r α c t l').2 < X - 3 / 2) (hE : r.EpochsBetween (SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := P.O.duo
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  have hB' := (D.lead' s).1
  have hB := (D.lead s).1
  have tm : Team (plc r α c s) w.1.col e := h0 ▸ P.tm
  obtain ⟨k₁, k₀, n1, n0, i1, i0, o1, o0, lt⟩ := SevenLastMono.pair_ex (g := f) tm (D.cells s) D.even n6 hB' (.inr P.n8)
  obtain ⟨u, -, un, -, iu, -, ou, -, -⟩ := SevenLastMono.pair_ex (g := f) tm (D.cells s) D.even n6 hB (.inr P.n8)
  have one : ∀ {i}, i ≠ f → Inner w.1.n (plc r α c s i).1 → w.1.col i = a := fun h1 h2 => P.one _ h1 (D.inner 0 h2)
  have on : ∀ {i}, Inner w.1.n (plc r α c s i).1 → OnCol w.1.n (plc r α c s i).1 := fun {i} hi => ⟨e i, (e i).isLt, Settle.inner_at D.n5 (D.cells s) hi⟩
  have I : SevenLastMono.Idle (plc r α c s) w.1.col b b' k₀ k₁ u := ⟨i0.foll, i1.foll, iu.foll, (one n1 i1).trans (one n0 i0).symm, (one un iu).trans (one n0 i0).symm, lt,
    own_closer hB (on iu) ou fun h => D.ne (own_unique hB hB' (on i0) h o0), o0, o1⟩
  have free : ∀ β q, Leads x₀ β q → ¬ Caller w.1.col x₀ β q k₀ := fun β q hq C =>
    I.free (fun β h => SevenLastMono.two_bases D h) ⟨β, q, h0 ▸ hq, fun k _ hk hc => by
      have := C.2.2 k (h0 ▸ hk) (hc.trans C.2.1)
      rwa [h0] at this⟩
  obtain ⟨p0, t0⟩ := W.free P n0 (D.inner 0 i0) free
  have t1 := (W.fits k₁ n1 (D.inner 0 i1)).2.1
  rw [P.row_a n1 (D.inner 0 i1)] at t1
  have z : offs b' b' = 0 := offs_base D.b0'
  have m0 := le_min W.rim'.2.1 (show (0 : ℝ) ≤ 2 / 5 by norm_num)
  have S : SevenLastMono.Sunk r α c b b' l l' k₀ k₁ (X - 3 / 2) t :=
    ⟨p0, t0, by rw [row k₁ n1 (D.inner t i1), sub_self, abs_zero]; norm_num, t1, W.rim', by unfold SevenLastMono.Below; rw [hp, z]; norm_num, .inl (by linarith),
      fun h => h.elim (fun h => absurd W.rim.1 (not_le.2 h)) fun h => absurd W.rim.2.1 (not_le.2 h)⟩
  obtain ⟨u', hu', h⟩ := SevenLastMono.over_of_sunk D n6 P.O.frame hH hN (by linarith) P.pres (I.at D i0 i1 iu t) (D.inner t i0) (D.inner t i1) (D.inner t iu) S hE
  exact P.O.opn u' hu' h

/-- **A good view while `f` is on its row under `R`**: a service under `R` begins, or the start is over in time. -/
theorem Way.served (h0 : x₀ = plc r α c s) (W : Way r α c b b' l l' f X d x₀ t) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hf4 : (plc r α c t f).2 = X - 4) (hp : p = l ∨ p = l') (hS : Snd w.1.col (plc r α c t) p)
    (hE : r.EpochsBetween (SevenLastMono.sunkEpochs J N (SevenStartEnds.size δ w.1)) t T) : Served r α c b b' l l' f (X - 3 / 2) t := by
  have D := P.O.duo
  have n6 : 6 ≤ w.1.n := by have := P.n8; omega
  obtain ⟨z1, z2⟩ := W.good_base P hS
  obtain ⟨tm, home, hK⟩ := W.at_base P z1 z2
  have hf := D.inner t P.hf
  have hR : row X (rk (palette w.1.col) a) = X - 3 / 2 := by unfold row; rw [P.ra]; ring
  have g1 : gap w.1.col (plc r α c t) X f = -(3 / 2) := by unfold gap; rw [P.row_f, hf4]; ring
  have hL : Leads (plc r α c t) (if p = l then b else b') p := by
    by_cases h : p = l
    · rw [ite_eq_left h, h]; exact D.lead t
    · rw [ite_eq_right h, hp.resolve_left h]; exact D.lead' t
  obtain ⟨-, -, h1, -, h2⟩ := SevenLastMono.service_of_good (Ξ := X) (f := f) (a := a) tm n6 D.even home
    (fun j hj hj' => ⟨(hK j hj hj').1, fun h => by
      obtain ⟨β, q, hq, C, -⟩ := (hK j hj hj').2 h
      exact ⟨β, q, hq, C.2.1.symm, fun k _ hk hc => C.2.2 k hk (hc.trans C.2.1)⟩⟩) hf.foll (by rw [g1]; norm_num) (by rw [hf4]; linarith)
    (fun j hj hj' => P.one j hj (D.inner 0 (inner_of tm hj'))) hL hS
  rw [hR] at h1 h2
  have row : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 = X - 3 / 2 := fun i h h' => h1 i h h'.foll
  have pl := h2 b l (D.lead t)
  have pl' := h2 b' l' (D.lead' t)
  have t1 : (tgt r α c t l').2 = X - 3 / 2 := by
    have h3 : ¬ (tgt r α c t l').2 < X - 3 / 2 := fun h => W.sunk P h0 hH hN hJ row pl' h hE
    rcases W.up' with h | ⟨h, -⟩
    · rw [pl'] at h; exact le_antisymm h (not_lt.1 h3)
    · rw [pl'] at h; exact absurd h (lt_irrefl _)
  have t2 : (tgt r α c t l).2 = X - 3 / 2 := by
    have h3 : ¬ (tgt r α c t l).2 < X - 3 / 2 := fun h => W.symm.sunk P.symm h0 hH.symm hN hJ row pl h hE
    rcases W.up with h | ⟨h, -⟩
    · rw [pl] at h; exact le_antisymm h (not_lt.1 h3)
    · rw [pl] at h; exact absurd h (lt_irrefl _)
  refine ⟨fun i hi hi' => ?_, by rw [hf4, P.row_f]; ring, ⟨pl, t2, W.rim.2.1⟩, pl', t1, W.rim'.2.1⟩
  have hi0 := D.inner 0 hi'
  obtain ⟨h3, h4⟩ := (W.fits i hi hi0).2
  have er := P.row_a hi hi0 X
  rw [er] at h3 h4
  refine ⟨row i hi hi', by linarith [(abs_le.1 h3).1], ?_⟩
  -- a follower that a leader calls belongs to the half of this leader, so it is called down
  by_contra h
  have h := not_le.1 h
  obtain ⟨β, q, hq, C, h5⟩ := h4 (sub_ne_zero.2 h.ne')
  have no : ¬ Own β (x₀ i).1 := by
    rcases h5 with ⟨h5, -⟩ | ⟨-, h5⟩
    · linarith
    · exact h5
  subst h0
  obtain ⟨j, -, jf, -, ij, -, oj, -, -⟩ := SevenLastMono.pair_ex (g := f) P.tm (D.cells s) D.even n6 hq.1 (.inr P.n8)
  have h6 := C.2.2 j ij.foll ((P.one j jf (D.inner 0 ij)).trans ((P.one i hi hi0).symm.trans C.2.1))
  exact absurd h6 (not_le.2 (own_closer hq.1 ⟨e j, (e j).isLt, Settle.inner_at D.n5 (D.cells s) ij⟩ oj no))

end served

/-! ## The colour of the pending follower comes after that of the others -/

/-- Epochs for case A2.1 up to `Served`, or up to `Over`. -/
def afterEpochs (J N S : ℕ) : ℕ := 1 + (darkEpochs J N + SevenLastMono.sunkEpochs J N S)

/-- **`f` goes on**: at `v` it is under its row under `R` for the first time after `s`, with the same old target, and no follower rests on `R`. -/
def Leaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c R d : ℝ) (f : Fin w.1.n) (s v : ℕ) : Prop :=
  (∀ τ, s ≤ τ → τ < v → (plc r α c τ f).2 = rowOf w.1.col R f ∧ (tgt r α c τ f).2 = d) ∧ ((plc r α c v f).2 < rowOf w.1.col R f ∧ (tgt r α c v f).2 = d) ∧
    ∀ i, Inner w.1.n (plc r α c v i).1 → ¬ ((plc r α c v i).2 = R ∧ (tgt r α c v i).2 = R)

section last

variable {x₀ : Fin w.1.n → ℝ × ℝ} (P : Parts r α c e b b' l l' f a X d x₀ T)

include P

/-- **`f` under its row under `R` while some follower rests on `R`**: excluded, since the start would be over. -/
theorem Parts.no_rest (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h1 : (plc r α c v f).2 < X - 4) (h2 : (tgt r α c v f).2 < X - 4) (hE : r.EpochsBetween (darkEpochs J N) v T) (i : Fin w.1.n) (hi : Inner w.1.n (plc r α c v i).1) :
    ¬ ((plc r α c v i).2 = X - 3 / 2 ∧ (tgt r α c v i).2 = X - 3 / 2) := fun h => by
  have hκ : ((palette w.1.col).card : ℝ) = 2 := by exact_mod_cast P.k2
  obtain ⟨u, hu, h⟩ := over_of_split P.O.duo P.O.frame hH hN hJ (P.O.duo.inner 0 hi) P.hf ⟨h, by rw [hκ]; linarith, by rw [hκ]; linarith⟩ hE
  exact P.O.opn u hu h

/-- **From case A2.1 to the service.** -/
theorem Way.serves (h0 : x₀ = plc r α c t) (W : Way r α c b b' l l' f X d x₀ t) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (hE : r.EpochsBetween (afterEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    ∃ s, t ≤ s ∧ s ≤ T ∧ Served r α c b b' l l' f (X - 3 / 2) s ∧ (tgt r α c s f).2 = d ∧ (d = X - 4 ∨ ∃ v, s < v ∧ v ≤ T ∧ Leaves r α c (X - 3 / 2) d f s v) := by
  have D := P.O.duo
  obtain ⟨u, ⟨u₁, E, h1⟩, E₂⟩ := epochs_add _ hE
  have h1 : u₁ ≤ u := h1
  have E₁ := E₂
  obtain ⟨u₂, E₂, E₃⟩ := epochs_add _ E₂
  have t1 := epochs_le E₂
  have t2 := epochs_le E₃
  have eB : rowOf w.1.col (X - 3 / 2) f = X - 4 := by rw [P.row_f]; ring
  obtain ⟨v₁, v1, v2, v3, v4, v5⟩ := SevenLooseCut.next_look D E f
  have v4 : (plc r α c v₁ f).2 = d := by rw [v4]; exact W.aim
  -- the state holds as long as `f` is not on its row, or lower, with a good view of some leader
  have keep : ∀ q, t ≤ q → q ≤ T → (∀ τ, t ≤ τ → τ < q → X - 4 < (plc r α c τ f).2 ∨ (¬ Snd w.1.col (plc r α c τ) l ∧ ¬ Snd w.1.col (plc r α c τ) l')) →
      Way r α c b b' l l' f X d x₀ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact fun _ _ => W
    | succ q hq ih => exact fun h h' => (ih (by omega) fun τ h1 h2 => h' τ h1 (by omega)).next P h0 (by omega) (h' q hq (by omega))
  -- the first such time at which a leader has a good view with `f` low
  have first : ∀ q, q ≤ T + 1 → ¬ (∀ τ, t ≤ τ → τ < q → X - 4 < (plc r α c τ f).2 ∨ (¬ Snd w.1.col (plc r α c τ) l ∧ ¬ Snd w.1.col (plc r α c τ) l')) →
      ∃ s, t ≤ s ∧ s < q ∧ Way r α c b b' l l' f X d x₀ s ∧ (plc r α c s f).2 ≤ X - 4 ∧ ∃ p, (p = l ∨ p = l') ∧ Snd w.1.col (plc r α c s) p := by
    intro q hq hx
    have hx : ∃ s, t ≤ s ∧ s < q ∧ (plc r α c s f).2 ≤ X - 4 ∧ (Snd w.1.col (plc r α c s) l ∨ Snd w.1.col (plc r α c s) l') := by
      by_contra h
      refine hx fun τ h1 h2 => ?_
      by_contra h3
      rw [not_or, not_lt, ← not_or, not_not] at h3
      exact h ⟨τ, h1, h2, h3⟩
    obtain ⟨s, ⟨s1, s2, s3, s4⟩, hm⟩ : ∃ s, (t ≤ s ∧ s < q ∧ (plc r α c s f).2 ≤ X - 4 ∧ (Snd w.1.col (plc r α c s) l ∨ Snd w.1.col (plc r α c s) l')) ∧
        ∀ τ, τ < s → ¬ (t ≤ τ ∧ τ < q ∧ (plc r α c τ f).2 ≤ X - 4 ∧ (Snd w.1.col (plc r α c τ) l ∨ Snd w.1.col (plc r α c τ) l')) :=
      ⟨Nat.find hx, Nat.find_spec hx, fun τ => Nat.find_min hx⟩
    refine ⟨s, s1, s2, keep s s1 (by omega) fun τ m1 m2 => ?_, s3, s4.elim (fun h => ⟨l, .inl rfl, h⟩) fun h => ⟨l', .inr rfl, h⟩⟩
    by_contra h3
    rw [not_or, not_lt, ← not_or, not_not] at h3
    exact hm τ m2 ⟨m1, by omega, h3⟩
  rcases P.dB.lt_or_eq with hd | hd
  · -- the target of `f` is lower: `v` is the first time at which `f` is under its row
    have hx : ∃ v, t ≤ v ∧ (plc r α c v f).2 < X - 4 := ⟨v₁, v1, by rw [v4]; exact hd⟩
    obtain ⟨v, ⟨m1, m2⟩, hm⟩ : ∃ v, (t ≤ v ∧ (plc r α c v f).2 < X - 4) ∧ ∀ τ, τ < v → ¬ (t ≤ τ ∧ (plc r α c τ f).2 < X - 4) := ⟨Nat.find hx, Nat.find_spec hx, fun τ => Nat.find_min hx⟩
    have m3 : v ≤ v₁ := by
      by_contra h
      exact hm v₁ (not_le.1 h) ⟨v1, by rw [v4]; exact hd⟩
    have Ed : r.EpochsBetween (darkEpochs J N) v T := epochs_earlier (by omega : v ≤ u) (epochs_fewer E₁ (Nat.le_add_right _ _))
    by_cases hq : ∀ τ, t ≤ τ → τ < v → X - 4 < (plc r α c τ f).2 ∨ (¬ Snd w.1.col (plc r α c τ) l ∧ ¬ Snd w.1.col (plc r α c τ) l')
    · exfalso
      have Wv := keep v m1 (by omega) hq
      obtain ⟨k, k1, -, k2, k3⟩ := P.free (h0 ▸ P.tm) f
      rw [← h0] at k3
      exact P.no_rest hH hN hJ m2 (by rw [Wv.aim]; exact hd) Ed k (D.inner v k2) (Wv.free P k1 k2 k3)
    obtain ⟨s, s1, s2, Ws, s3, p, hp, hS⟩ := first v (by omega) hq
    have s4 : (plc r α c s f).2 = X - 4 := le_antisymm s3 (not_lt.1 fun h => hm s s2 ⟨s1, h⟩)
    -- `f` is stopped from `s` on
    have stop : ∀ τ, s ≤ τ → τ < v → (plc r α c τ f).2 = X - 4 ∧ (tgt r α c τ f).2 = d := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => ⟨s4, Ws.aim⟩
      | succ τ hτ ih =>
        intro h
        obtain ⟨i1, i2⟩ := ih (by omega)
        rcases D.one τ f with ⟨γ, b0, b1, e1, e2⟩ | ⟨-, e0, -⟩
        · refine ⟨le_antisymm ?_ (not_lt.1 fun h' => hm _ h ⟨by omega, h'⟩), by rw [e2, i2]⟩
          rw [e1, SevenOver.part_snd]; exact SevenLastInside.mix_le b0 b1 i1.le (by rw [i2]; exact hd.le)
        · rw [e0, i1] at i2; exact absurd i2 hd.ne'
    have aimv : (tgt r α c v f).2 = d := by
      obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      obtain ⟨i1, i2⟩ := stop v' (by omega) (by omega)
      rcases D.one v' f with ⟨γ, -, -, -, e2⟩ | ⟨-, e0, -⟩
      · rw [e2, i2]
      · rw [e0, i1] at i2; exact absurd i2 hd.ne'
    refine ⟨s, s1, by omega, Ws.served P h0 hH hN hJ s4 hp hS (epochs_earlier (by omega) E₃), Ws.aim, .inr ⟨v, s2, by omega, fun τ h1 h2 => ?_, ?_, fun i hi =>
      P.no_rest hH hN hJ m2 (by rw [aimv]; exact hd) Ed i hi⟩⟩
    · rw [eB]; exact stop τ h1 h2
    · rw [eB]; exact ⟨m2, aimv⟩
  · -- the target of `f` is its row under `R`
    by_cases hq : ∀ τ, t ≤ τ → τ < u₂ + 1 → X - 4 < (plc r α c τ f).2 ∨ (¬ Snd w.1.col (plc r α c τ) l ∧ ¬ Snd w.1.col (plc r α c τ) l')
    swap
    · obtain ⟨s, s1, s2, Ws, s3, p, hp, hS⟩ := first (u₂ + 1) (by omega) hq
      exact ⟨s, s1, by omega, Ws.served P h0 hH hN hJ (le_antisymm s3 (hd ▸ Ws.pl.1)) hp hS (epochs_earlier (by omega) E₃), Ws.aim, .inl hd⟩
    exfalso
    have Wk : ∀ q, t ≤ q → q ≤ u₂ → Way r α c b b' l l' f X d x₀ q := fun q h1 h2 => keep q h1 (by omega) fun τ m1 m2 => hq τ m1 (by omega)
    have down : ∀ τ, v₁ ≤ τ → τ ≤ u₂ → (plc r α c τ f).2 = d := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => v4
      | succ τ hτ ih =>
        intro h
        have i1 := ih (by omega)
        rcases D.one τ f with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e2, -⟩
        · rw [e1, SevenOver.part_snd, i1, (Wk τ (by omega) (by omega)).aim]; ring
        · rw [e2]; exact i1
    obtain ⟨k, k1, -, k2, k3⟩ := P.free (h0 ▸ P.tm) f
    rw [← h0] at k3
    obtain ⟨-, hrel⟩ := P.O.rels hH
    have h5 := (hrel u (by omega)).2 f (D.inner u P.hf)
    rw [down u (by omega) t1] at h5
    have low : ∀ τ, u ≤ τ → τ ≤ u₂ → ∀ i, Inner w.1.n (plc r α c τ i).1 → d ≤ (plc r α c τ i).2 := fun τ h1 h2 i hi => by
      by_cases hif : i = f
      · rw [hif, down τ (by omega) h2]
      · have h6 := ((Wk τ (by omega) h2).fits i hif (D.inner 0 hi)).1.1
        unfold gap at h6
        rw [P.row_a hif (D.inner 0 hi)] at h6
        linarith [(abs_le.1 h6).1]
    have dark : Dark r α c l' d (X - 3 / 2) k u u₂ :=
      ⟨fun τ h1 h2 => (Wk τ (by omega) h2).no_home P h0, fun τ h1 h2 => ((hq τ (by omega) (by omega)).resolve_left (by rw [down τ (by omega) h2, hd]; exact lt_irrefl _)).2,
        low, fun τ h1 h2 => (Wk τ (by omega) h2).free P k1 k2 k3⟩
    obtain ⟨u', hu', h⟩ := dark_over D P.O.frame hH hN hJ k2 dark ⟨h5.1.1, h5.2.1⟩ E₂
    exact P.O.opn u' (by omega) h

end last

/-! ## Case A2.1 -/

/-- **Case A2.1 with the colour of `f` after the colour `a` of the others.**  The start is over in time, or a service with the level `R` begins at some `s`, `f` stopped on its row under `R` with
its old target: this target is its row, or `f` goes on at some later `v`, and then no follower rests on `R`. -/
theorem over_or_served (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : LooseOrder r α c b b' l l' t)
    (hb : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hf : Inner w.1.n (plc r α c t f).1)
    (rest : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i)
    (hfa : w.1.col f ≠ a) (one : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → w.1.col i = a)
    (fit : ∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → Fit w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i))
    (nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4) (hP : Present r α c l l')
    (far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) (hR : R = row X (rk (palette w.1.col) a))
    (hE : r.EpochsBetween (afterEpochs J N (SevenStartEnds.size δ w.1) + (J + N + 5)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ s, t ≤ s ∧ s ≤ T ∧ Served r α c b b' l l' f R s ∧ (tgt r α c s f).2 = (tgt r α c t f).2 ∧
      ((tgt r α c t f).2 = rowOf w.1.col R f ∨ ∃ v, s < v ∧ v ≤ T ∧ Leaves r α c R (tgt r α c t f).2 f s v) := by
  rcases SevenLastAloneHigh.over_or_aloneAfter D n8 hF hH hN hJ K hb hf rest hfa one (fun i h1 h2 => tame_fit (fit i h1 h2)) nf hP far (epochs_fewer hE (Nat.le_add_left _ _)) with h | ⟨lt, cross, -, -⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  right
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have oneF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → w.1.col i = a := fun i h1 h2 => one i h1 (inner_of tm h2)
  have tameF : ∀ i, i ≠ f → Foll w.1.n (plc r α c t i).1 → Tame {f} w.1.col (plc r α c t) i (gap w.1.col (plc r α c t) X i) := fun i h1 h2 => tame_fit (fit i h1 (inner_of tm h2))
  obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
  have ha : a ∈ palette w.1.col := by rw [← oneF j hj hj']; exact mem_palette w.1.col j
  have two : ∀ i, w.1.col i = a ∨ w.1.col i = w.1.col f := fun i => by
    have inn : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = a ∨ w.1.col k = w.1.col f := fun k hk => by
      by_cases h : k = f
      · exact .inr (by rw [h])
      · exact .inl (one k h hk)
    rcases SevenLastLeft.foll_or_lead D t i with hi | hi
    · exact inn i hi
    · obtain ⟨k, h1, h2⟩ := hP i hi
      rw [← h2]; exact inn k (D.inner t h1)
  obtain ⟨k2, ⟨r1, r2⟩ | ⟨r1, r2⟩⟩ := SevenLastBadInside.ranks hfa two ha
  swap
  · omega
  have ra : (rk (palette w.1.col) a : ℝ) = 1 := by exact_mod_cast r1
  have rf : (rk (palette w.1.col) (w.1.col f) : ℝ) = 2 := by exact_mod_cast r2
  have eR : R = X - 3 / 2 := by rw [hR]; unfold row; rw [ra]; ring
  have eB : rowOf w.1.col R f = X - 4 := by unfold rowOf row; rw [rf, eR]; ring
  have eX : rowOf w.1.col X f = X - 5 / 2 := by unfold rowOf row; rw [rf]; ring
  rw [← hR, eB] at cross
  have f1 := abs_le.1 nf
  have f2 : gap w.1.col (plc r α c t) X f = (plc r α c t f).2 - rowOf w.1.col X f := rfl
  rw [f2, eX] at f1
  have P : Parts r α c e b b' l l' f a X (tgt r α c t f).2 (plc r α c t) T :=
    ⟨O, n8, tm, D.inner 0 hf, hfa, fun i h1 h2 => one i h1 (D.inner t h2), hP, k2, ra, rf, ha, cross⟩
  have k1 := SevenLastAloneHigh.kept_rows D.symm n8 tm K.half oneF tameF nf hR
  have k2 := SevenLastAloneHigh.kept_rows D n8 tm K.half' oneF tameF nf hR
  have W : Way r α c b b' l l' f X (tgt r α c t f).2 (plc r α c t) t := by
    refine ⟨rim_base D.b0 (hb _ _ (D.lead t)).1 (hb _ _ (D.lead t)).2, rim_base D.b0' (hb _ _ (D.lead' t)).1 (hb _ _ (D.lead' t)).2, fun i h1 h2 => ?_, rfl, ⟨by linarith, by linarith⟩,
      k1.symm.imp And.right fun h => ⟨by linarith [h.1], by linarith [h.2]⟩, k2.symm.imp And.right fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have h := fit i h1 (D.inner t h2)
    rw [rest i h1 (D.inner t h2)]
    exact ⟨h, h⟩
  obtain ⟨s, s1, s2, S, h1, h2⟩ := W.serves P rfl hH hN hJ (epochs_fewer hE (Nat.le_add_right _ _))
  rw [← eR] at S h2
  exact ⟨s, s1, s2, S, h1, by rw [eB]; exact h2⟩

/-- **The reduction with case A2.1 cut to the service with the level `R`** (`SevenLastAloneHigh.over_or_left_high` with `over_or_served`). -/
theorem over_or_left_after (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : LooseOrder r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastSixAway.leftEpochs6 w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1) +
      aloneEpochs J N (SevenStartEnds.size δ w.1) +
      (aloneEpochs J N (SevenStartEnds.size δ w.1) + aloneEpochs J N (SevenStartEnds.size δ w.1)) + (J + N + 5) + (afterEpochs J N (SevenStartEnds.size δ w.1) + (J + N + 5))) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ Loose r α c b b' l l' t ∧
      ((∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → LooseOrder r α c b b' l l' t) ∧ tgt r α c t ≠ plc r α c t ∧
      ((∃ β q X, Leads (plc r α c t) β q ∧ offs β (plc r α c t q).1 < 0 ∧ (tgt r α c t q).1 = β ∧
          (∀ i, Inner w.1.n (plc r α c t i).1 → gap w.1.col (plc r α c t) X i = 0) ∧
          ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j) ∨
        (∃ β p f X a R, Leads (plc r α c t) β p ∧ r.Looks t p ∧ (∀ β q, Leads (plc r α c t) β q → (plc r α c t q).1 = β ∧ (tgt r α c t q).1 = β) ∧
          Inner w.1.n (plc r α c t f).1 ∧ (∀ i, i ≠ f → Inner w.1.n (plc r α c t i).1 → tgt r α c t i = plc r α c t i ∧ w.1.col i = a) ∧
          (∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧ Present r α c l l' ∧
          rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col f) ∧ R = row X (rk (palette w.1.col) a) ∧
          (∃ β q, Leads (plc r α c t) β q ∧ Own β (plc r α c t f).1 ∧ R + 3 / 4 < (plc r α c t q).2 ∧ R + 3 / 4 < (tgt r α c t q).2) ∧
          ∃ s', t ≤ s' ∧ s' ≤ T ∧ Served r α c b b' l l' f R s' ∧ (tgt r α c s' f).2 = (tgt r α c t f).2 ∧
            ((tgt r α c t f).2 = rowOf w.1.col R f ∨ ∃ v, s' < v ∧ v ≤ T ∧ Leaves r α c R (tgt r α c t f).2 f s' v)) ∨
        (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
        (∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j) ∨
        ∃ g f a X, SevenLooseCut.Called r α c t g ∧ Inner w.1.n (plc r α c t f).1 ∧ f ≠ g ∧ SevenLastFalls.Views w.1.col (plc r α c t) g a X ∧
          SevenLastSixAway.Remains r α c l l' f g a X t) := by
  obtain ⟨T', E₁, E₂⟩ := epochs_add _ hE
  have hT := epochs_le E₂
  rcases SevenLastAloneHigh.over_or_left_high D n8 hF hH hN hJ K E₁ with ⟨u, hu, h⟩ | ⟨t, t1, t2, hL, first, S, LO, h0, h⟩
  · exact .inl ⟨u, hu.trans hT, h⟩
  rcases h with h | ⟨β, p, f, X, a, hp, hl, hb, hf, -, rest, hX, hP, one, lt, cross, high, -⟩ | h
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inl h⟩
  · have tm := team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
    have nf : |gap w.1.col (plc r α c t) X f| ≤ 1 / 4 := by
      obtain ⟨c', -, hX⟩ := hX
      rw [← lev_gap]; exact final_near hX hf (ne_of tm hf.foll hp)
    have K' := LO fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
    have far : (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4) := by
      have : (0 : ℝ) ≤ rk (palette w.1.col) a := Nat.cast_nonneg _
      by_cases h : (1 : ℝ) ≤ rk (palette w.1.col) a
      · unfold rowOf row at cross ⊢; linarith
      · exfalso
        obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
        have ha : a ∈ palette w.1.col := by rw [← (one j hj (inner_of tm hj')).1]; exact mem_palette w.1.col j
        exact h (by exact_mod_cast rk_pos ha)
    rcases over_or_served D n8 hF hH hN hJ K' hb hf rest (fun h => by rw [h] at lt; exact lt_irrefl _ lt) (fun i h1 h2 => (one i h1 h2).1) (fun i h1 h2 => (one i h1 h2).2) nf hP far rfl
      (epochs_earlier t2 E₂) with h | h
    · exact .inl h
    · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0,
        .inr (.inl ⟨β, p, f, X, a, _, hp, hl, hb, hf, fun i h1 h2 => ⟨rest i h1 h2, (one i h1 h2).1⟩, hX, hP, lt, rfl, high, h⟩)⟩
  · exact .inr ⟨t, t1, t2.trans hT, hL, first, S, LO, h0, .inr (.inr h)⟩


end SevenLastAloneAfter

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
