module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutDropped

@[expose] public section

/-!
# Even teams, case B with both leaders home: with two colours no state is `Dropped`

Hub task 7963, after 7941 (`SevenLastHomeOutDropped.lean`), item (3) there.  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.

**The question.**  `dropped_ends` of 7941 says that a `Dropped` state ends the start in time.  Does such a state occur in an admitted run, with the history of case B from the first last step?  The task begins with `n = 8` and two colours.

## Results

1. **Two colours: no** (`not_dropped_two`).  No state of any run is `Dropped`, for every `n`, so for `n = 8`; with any history, with either order of the leaders, whether the start is over or not.  **`Dropped` needs three colours** (`dropped_three`).
2. **Two colours: the smaller residual of 7941 is not strictly smaller.**  `HomeMet` and `HomeDropped` are the same (`homeMet_iff`), and so are `OutMet` and `OutDropped` (`outMet_iff`).  A run that is `HomeDropped` and not `HomeMet` has three colours or more (`three_of_strict`).
3. **What a `Dropped` state looks like in colours** (`dropped_shape`, `dropped_only`): the leaders share a colour that no follower has; the half of `l` has one colour; a follower outside this half has another, later in the palette; with exactly three colours no follower
   has a third one.

## Why

**The proofs are short, and the reason is in the definition**: `Dropped` contains `Stand` of `SevenLastHomeOutLift.lean`, where the leaders have a colour that no follower has while the followers have two colours.  These are three.  No run is followed, so no assumption on the
frame, on the epochs, on rest or on the first last step is used.

## Status

| Statement | Hypotheses | Status |
|---|---|---|
| **`dropped_three`** | `h : Dropped` | PROVED: at least three colours; one state |
| **`not_dropped_two`** | `h2`: at most two colours | PROVED: no state is `Dropped`; any `n`, any time |
| **`homeMet_iff`** | `h2` | PROVED: `HomeMet` if and only if `HomeDropped`, at the same times |
| `outMet_iff` | `h2` | PROVED: `OutMet` if and only if `OutDropped`, at the same times |
| `OutDropped.met_or_dropped`; `HomeDropped.met_or_dropped` | `h`, the larger residual | PROVED: the smaller one, or some state from `t` to `T` is `Dropped`; any colours |
| **`three_of_strict`** | `h : HomeDropped`, `no : ¬ HomeMet` | PROVED: at least three colours, and some state from `t` to `T` is `Dropped` |
| `dropped_shape` | `h : Dropped` | PROVED, one state |
| `dropped_only` | `h : Dropped`, `h3`: exactly three colours | PROVED, one state |
| `lift_three` | `h : Lift`, `hu : Hues` (followers of two colours) | PROVED: at least three colours; one state |

No theorem is only stated.  No search and no simulation was run for this file; everything in the table is a proof.

**Not covered here**, neither proved nor refuted:

* **Whether `Dropped` is reached with three colours or more**, alone or with the history of case B: no admitted run is given, and no exclusion.  So for three colours or more `dropped_ends` might still be about states that do not occur.
* **Whether `HomeMet` is strictly smaller than `HomeDropped` with three colours or more.**  A run that reaches `Dropped` alone would not show it: the run must also not be `HomeMet`.
* **Whether `HomeMet` itself occurs**, with two colours or more: its cases `Called` and `InLess` are their own tasks.
* **`Halfway` at a first last step**: it does not contain `Stand`, and nothing is said about it here.
* Everything else that 7941 lists as open is taken over: a leader off its base column at `t`, case C, `n = 6`, odd teams.  So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutDroppedReach

open SevenSpan (plc tgt)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutHalfway
open SevenLastHomeOutLift
open SevenLastHomeOutSkewed (Dropped OutDropped HomeDropped)
open SevenLastHomeOutDropped (OutMet HomeMet)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {l l' : Fin w.1.n} {t T : ℕ} {H X : ℝ}

/-! ## 1. `Dropped` needs three colours -/

/-- **`Dropped` needs three colours**: that of the leaders, which no follower has, and two of followers. -/
theorem dropped_three (h : Dropped r α c b b' l l' H t) : 3 ≤ (palette w.1.col).card := by
  obtain ⟨g, Z, K, -⟩ := h.skewed.stale.again.state
  obtain ⟨m, hm, hc⟩ := K.low
  exact K.apart.three ⟨m, g, hm, K.mg.1, hc⟩

/-- **With at most two colours no state of any run is `Dropped`**, for every `n` and at every time. -/
theorem not_dropped_two (h2 : (palette w.1.col).card ≤ 2) : ¬ Dropped r α c b b' l l' H t := fun h => by
  have := dropped_three h
  omega

/-- `Lift` needs three colours too, if the followers have two. -/
theorem lift_three (h : Lift r α c b b' l l' H t) (hu : Hues r α c) : 3 ≤ (palette w.1.col).card := h.apart.three hu

/-- **The colours at `Dropped`**: the leaders share a colour that no follower has; all followers of the half of `l` have the colour of `g`; and some follower `m` outside this half has another colour, later in the palette. -/
theorem dropped_shape (h : Dropped r α c b b' l l' H t) :
    w.1.col l = w.1.col l' ∧ (∀ j, Fo r α c j → w.1.col j ≠ w.1.col l) ∧ ∃ g m, InHalf r α c b g ∧ (∀ j, InHalf r α c b j → w.1.col j = w.1.col g) ∧
      Fo r α c m ∧ ¬ InHalf r α c b m ∧ (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col m) := by
  obtain ⟨g, Z, K, -⟩ := h.skewed.stale.again.state
  obtain ⟨m, hm, hc⟩ := K.low
  refine ⟨K.apart.1, K.apart.2, g, m, K.mg, K.half, hm, fun hh => hc (K.half m hh), ?_⟩
  have h1 := K.below hm hc
  have h2 := K.lev
  unfold rowOf row at h1 h2
  linarith

/-- **With exactly three colours** the followers have two: at `Dropped` there are followers `g`, `m` of different colours, and each follower has one of these. -/
theorem dropped_only (h : Dropped r α c b b' l l' H t) (h3 : (palette w.1.col).card = 3) :
    ∃ g m, InHalf r α c b g ∧ Fo r α c m ∧ w.1.col m ≠ w.1.col g ∧ ∀ j, Fo r α c j → w.1.col j = w.1.col g ∨ w.1.col j = w.1.col m := by
  obtain ⟨g, Z, K, -⟩ := h.skewed.stale.again.state
  obtain ⟨m, hm, hc⟩ := K.low
  refine ⟨g, m, K.mg, hm, hc, fun j hj => ?_⟩
  have hs : ({w.1.col m, w.1.col g, w.1.col l} : Finset (Fin w.1.m)) = palette w.1.col := by
    refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [h3, Finset.card_eq_three.2 ⟨_, _, _, hc, K.apart.2 m hm, K.apart.2 g K.mg.1, rfl⟩])
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> exact mem_palette _ _
  have hp := mem_palette w.1.col j
  rw [← hs] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with k | k | k
  · exact .inr k
  · exact .inl k
  · exact absurd k (K.apart.2 j hj)

/-! ## 2. The residuals of case B -/

/-- **`OutDropped` is `OutMet`, or some state from `t` to `T` is `Dropped`.** -/
theorem OutDropped.met_or_dropped (h : OutDropped r α c b b' l l' X t T) : OutMet r α c b b' l l' X t T ∨ ∃ H σ, t ≤ σ ∧ σ ≤ T ∧ Dropped r α c b b' l l' H σ := by
  obtain ⟨h0, u, σ, ⟨h1, h2, h3⟩, hu, h4 | ⟨-, H, -, -, -, -, -, -, -, R⟩⟩ := h
  · exact .inl ⟨h0.old, u, σ, ⟨h1, h2, h3⟩, hu, h4⟩
  · exact .inr ⟨H, σ, by omega, h3, R⟩

/-- **`HomeDropped` is `HomeMet`, or some state from `t` to `T` is `Dropped`.** -/
theorem HomeDropped.met_or_dropped (h : HomeDropped r α c b b' l l' t T) : HomeMet r α c b b' l l' t T ∨ ∃ H σ, t ≤ σ ∧ σ ≤ T ∧ Dropped r α c b b' l l' H σ := by
  obtain ⟨X, R, h | h⟩ := h
  · exact (OutDropped.met_or_dropped h).imp_left fun h => ⟨X, R, .inl h⟩
  · exact .inl ⟨X, R, .inr h⟩

/-- **With at most two colours `OutMet` and `OutDropped` are the same.** -/
theorem outMet_iff (h2 : (palette w.1.col).card ≤ 2) : OutMet r α c b b' l l' X t T ↔ OutDropped r α c b b' l l' X t T :=
  ⟨fun h => h.outDropped, fun h => (OutDropped.met_or_dropped h).resolve_right fun ⟨_, _, _, _, k⟩ => not_dropped_two h2 k⟩

/-- **With at most two colours `HomeMet` and `HomeDropped` are the same**: the smaller residual of 7941 is not strictly smaller there. -/
theorem homeMet_iff (h2 : (palette w.1.col).card ≤ 2) : HomeMet r α c b b' l l' t T ↔ HomeDropped r α c b b' l l' t T :=
  ⟨fun h => h.homeDropped, fun h => (HomeDropped.met_or_dropped h).resolve_right fun ⟨_, _, _, _, k⟩ => not_dropped_two h2 k⟩

/-- **A run that is `HomeDropped` and not `HomeMet`** has at least three colours, and reaches `Dropped`. -/
theorem three_of_strict (h : HomeDropped r α c b b' l l' t T) (no : ¬ HomeMet r α c b b' l l' t T) :
    3 ≤ (palette w.1.col).card ∧ ∃ H σ, t ≤ σ ∧ σ ≤ T ∧ Dropped r α c b b' l l' H σ := by
  obtain ⟨H, σ, h1, h2, h3⟩ := (HomeDropped.met_or_dropped h).resolve_left no
  exact ⟨dropped_three h3, H, σ, h1, h2, h3⟩

end SevenLastHomeOutDroppedReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
