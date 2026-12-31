module

public import MobilityMatters.Survey.Separation.Async.SevenSeenInside
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Seventh revision for `separation/async`: `SevenSeen.InsideEnds` without a view of a service, even `n ≥ 8`

Hub task 7203.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189; the rule LAST SIGNAL and the final phase are on pp. 187-188.  **The program is our
own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right
or wrong.  No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN.**  Proved is its conclusion for even `n ≥ 8` and stretches in which no leader sees a
service (`NoService`), with `43 · size` epochs: `over_of_noService`.  The hypothesis `NoSignal` of `SevenSeenInside.one_xi`
is not needed any more; it is derived (`noSignal`).

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: the same for even `n ≥ 8` without a view of a service | `SevenSeenOver.over_of_noService` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, `NoService`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: item (1), the leaders arrive and `NoSignal` holds after `size` epochs | `SevenSeenOver.noSignal` | PROVED (CONDITIONAL: the same) |
| ours: item (2), from one `Ξ` to `Over` in 38 epochs | `SevenSeenOver.Stage.ends` | PROVED (CONDITIONAL: `Stage`) |
| ours: one *Look* brings a leader nearer by `2 δ / (n α)` | `SevenSeenOver.Calm.nearer` | PROVED (CONDITIONAL: `Calm`) |
| p. 188, LAST SIGNAL: one *Look* of a leader that sees a final phase | `SevenSeenOver.lead_go` | PROVED, one *Look* |
| p. 188, LAST SIGNAL: one *Look* of a follower, both leaders on their base columns | `SevenSeenOver.foll_go` | PROVED, one *Look* |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `SevenSeenInside.NoService`: no *Look* of a leader sees `InService`, whatever own colour it takes.

`Calm` is what these three give for a run with two named leaders (`calm_of`); `Stage` is the same with one `Ξ` and the leaders on
their base columns, and `Calm.stage` gives it four epochs after the arrival.  Both are used only inside this file.

## Why

1. **Arrival.**  A leader off its base column that sees a final phase goes to `(b, Ξ)` (`lead_go`).  It is on the ray of a signal
   point (`off_ray`).  For even `n` the angle of a signal is at most `π/2 - π/n`, so the horizontal part of a step is at least
   `2/n` of the step (`sig_wide`, `ray_wide`).  The width of the frame bounds `n α`, so `size` epochs are enough (`size_steps`).
2. **One `Ξ`**: `SevenSeenInside.one_xi`, four epochs.  Now only the *callers* are left, the closest follower of the colour of
   each leader; there are at most two.
3. **Signs** (`Stage.signs`).  After two epochs a caller of one leader only is on the side of its row towards that leader.
4. **A pair** (`LeadEnv.pair`).  A leader and its caller, when it is their turn, are `Fixed` after eight epochs: the leader is
   on its row, or it waits at `Ξ`, or the call is complete and the leader is on its way down.  This is a statement on four
   functions of the time.  If the caller never completes a call, the leader is on its row or on `Ξ` (`LeadEnv.quiet`).
5. **The cases** (`Stage.ends`).  Two callers and one colour: both pairs at once (`two_same`).  Two colours: the leader of the
   earlier colour first; while it or its caller is off its row, the other caller is silent (`hush`), and then the state is
   clean already; else the second pair follows (`two_diff`).  One caller for both leaders: the leader of its own half first
   (`one_caller`).  No follower of the colour of the leaders: both go up to `Ξ` (`no_caller`).

**Where all views have to be good.**  Whether a pair works is not a matter of its own *Looks* only.  The view of the *other* leader
shows that a leader between the rows has a complete call (`LeadEnv.seen`, by `home_place`), that a call has the right side
(`Stage.signs`), that only one colour is off its row, and that the earlier leader is done (`Stage.off_view`, used in `hush` and
`one_caller`).  In the run `SevenLowLooks.bad_run` (task 7190, `n = 6`) both leaders begin with *Looks* at unsound places and
go straight down; the lemmas above say nothing about such a stretch.

## What is left for `InsideEnds` (a flat list)

1. Even `n ≥ 8`: stretches in which a leader sees a service, so `NoService` fails.
2. `n = 6` without a view of a service: PROVED in `Async/SevenSeenSix.lean` (task 7210), which uses `Calm` (`n ≥ 6`) and `Stage` of
   this file; `SevenSeenInside.one_xi` needs three followers that are not extreme.
3. Odd `n`: one leader on the middle column; `SevenMixed.Duo` does not cover it.

**Changed by task 7210**, so that `n = 6` can use this file: `foll_go` and the field `Stage.exact` ask for one exact follower that
calls no leader (before: three exact followers), `Calm` and `calm_of` ask for `n ≥ 6`, and `Calm.stage_of` is split off from
`Calm.stage`.  `noSignal` and `over_of_noService` are stated as before.

No search and no simulation was run for this file.  The constant `43` is not claimed to be the best one.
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

namespace SevenSeenOver

open Settle (Cells facts_of le_mix mix_le mix_lt)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (Key looks_same)
open SevenSeenInside (seenBy)

/-! ## A leader and its caller, as four sequences of numbers -/

section pair

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- What holds after a *Look* of robot `i`, and is kept, holds from the end of an epoch on. -/
theorem settle {P : ℕ → Prop} {a a' T : ℕ} (he : r.Epoch a a') (i : Fin w.1.n) (aT : a' ≤ T)
    (h : ∀ t, a ≤ t → t < T → P t ∨ r.Looks t i → P (t + 1)) : ∀ t, a' ≤ t → t ≤ T → P t := by
  have h1 := he.1
  have h0 := SevenSeen.Team.after (P := P) he i (fun t h1 h2 => h t h1 (by omega))
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t ht ih => exact fun hT => h t (by omega) (by omega) (.inl (ih (by omega)))

/-- `v` is between `0` and `u`. -/
def Btw (v u : ℝ) : Prop := (0 ≤ v ∧ v ≤ u) ∨ (u ≤ v ∧ v ≤ 0)

theorem Btw.self (u : ℝ) : Btw u u := (le_total 0 u).imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨le_rfl, h⟩

theorem Btw.zero {v u : ℝ} (h : Btw v u) (hu : u = 0) : v = 0 := by
  rcases h with h | h <;> linarith [h.1, h.2]

theorem Btw.mix {v u β : ℝ} (h : Btw v u) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Btw v (u + β * (v - u)) :=
  h.imp (fun h => ⟨h.1, le_mix b0 b1 h.2 le_rfl⟩) fun h => ⟨mix_le b0 b1 h.1 le_rfl, h.2⟩

theorem Btw.back {u β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) : Btw (u + β * (0 - u)) u := by
  rcases le_total 0 u with h | h
  · exact .inl ⟨le_mix b0 b1 h le_rfl, mix_le b0 b1 le_rfl h⟩
  · exact .inr ⟨le_mix b0 b1 le_rfl h, mix_le b0 b1 h le_rfl⟩

/-- **A leader `p` in the final phase of one `Ξ`, as seen by itself and by the other leader `q`.**  `X`, `Y` are the heights
of its place and target over its row, `H` the height of `Ξ`; `u`, `v` are the offsets of its caller `g`, place and target,
counted towards `p`, so `u = 1/4` is a complete call. -/
structure LeadEnv (r : SepERun (axesAt δ) program w.1 w.junk) (p q : Fin w.1.n) (X Y u : ℕ → ℝ) (H : ℝ) (s T : ℕ) : Prop where
  pos : 0 < H
  move : ∀ t, s ≤ t → t < T → ¬ r.Looks t p →
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ X (t + 1) = X t + β * (Y t - X t) ∧ Y (t + 1) = Y t
  look : ∀ t, s ≤ t → t < T → r.Looks t p → X (t + 1) = X t ∧ X t ≤ H ∧ ∃ Z β, 0 ≤ β ∧ β ≤ 1 ∧
    Y (t + 1) = X t + β * (Z - X t) ∧ ((u t = 1 / 4 ∧ Z = 0) ∨ (u t ≠ 1 / 4 ∧ (Z = X t ∨ Z = H) ∧ (X t = 0 → Z = X t)))
  seen : ∀ t, s ≤ t → t < T → r.Looks t q → X t = 0 ∨ X t = H ∨ (u t = 1 / 4 ∧ 0 ≤ X t)

/-- **The caller `g`**: while `p` is not on its row the call does not fall, then it only goes back. -/
structure CallEnv (r : SepERun (axesAt δ) program w.1 w.junk) (g : Fin w.1.n) (X u v : ℕ → ℝ) (s T : ℕ) : Prop where
  le : ∀ t, s ≤ t → t ≤ T → v t ≤ 1 / 4
  move : ∀ t, s ≤ t → t < T → ¬ r.Looks t g →
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ u (t + 1) = u t + β * (v t - u t) ∧ v (t + 1) = v t
  look : ∀ t, s ≤ t → t < T → r.Looks t g → u (t + 1) = u t ∧ (X t ≠ 0 → u t ≤ v (t + 1)) ∧
    (X t = 0 → Btw (v (t + 1)) (u t))

theorem LeadEnv.mono {p q : Fin w.1.n} {X Y u : ℕ → ℝ} {H : ℝ} {s T s' T' : ℕ} (E : LeadEnv r p q X Y u H s T) (h : s ≤ s')
    (h' : T' ≤ T) : LeadEnv r p q X Y u H s' T' :=
  ⟨E.pos, fun t h1 h2 => E.move t (h.trans h1) (by omega), fun t h1 h2 => E.look t (h.trans h1) (by omega),
    fun t h1 h2 => E.seen t (h.trans h1) (by omega)⟩

/-- Where the leader is after three epochs. -/
def Low (X Y H : ℝ) : Prop := (0 ≤ X ∧ X ≤ H) ∧ (0 ≤ Y ∧ Y ≤ H) ∧ (X = 0 → Y = 0)

theorem Low.step {X Y H β : ℝ} (h : Low X Y H) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Low (X + β * (Y - X)) Y H := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨⟨le_mix b0 b1 h1 h3, mix_le b0 b1 h2 h4⟩, ⟨h3, h4⟩, fun h => ?_⟩
  by_contra hY
  have hY' := lt_of_le_of_ne h3 (Ne.symm hY)
  have e : (1 - β) * X + β * Y = 0 := by linarith
  have k1 := mul_nonneg (sub_nonneg.2 b1) h1
  have k2 := mul_nonneg b0 h3
  have k3 : β * Y = 0 := by linarith
  rcases mul_eq_zero.1 k3 with k | k
  · subst k; exact hY (h5 (by linarith))
  · exact hY k

/-- **After three epochs the leader is between its row and `Ξ`, and once on its row it rests there.** -/
theorem LeadEnv.low {p q : Fin w.1.n} {X Y u : ℕ → ℝ} {H : ℝ} {s s' T : ℕ} (E : LeadEnv r p q X Y u H s T)
    (hE : r.EpochsBetween 3 s s') (hT : s' ≤ T) : ∀ t, s' ≤ t → t ≤ T → Low (X t) (Y t) H := by
  obtain ⟨a₁, E₁, a₂, E₂, a₃, E₃, h⟩ := hE
  have h : a₃ ≤ s' := h
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have H0 := E.pos
  have q1 := settle (P := fun t => X t ≤ H ∧ Y t ≤ H ∧ (0 ≤ X t → 0 ≤ Y t)) (T := T) E₁ p (by omega) fun t h1 h2 hP => by
    by_cases hl : r.Looks t p
    · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t (by omega) h2 hl
      have z1 : Z ≤ H ∧ (0 ≤ X t → 0 ≤ Z) := by
        rcases hZ with ⟨-, rfl⟩ | ⟨-, rfl | rfl, -⟩
        · exact ⟨H0.le, fun _ => le_rfl⟩
        · exact ⟨x2, id⟩
        · exact ⟨le_rfl, fun _ => H0.le⟩
      rw [x1, y1]
      exact ⟨x2, mix_le b0 b1 x2 z1.1, fun h => le_mix b0 b1 h (z1.2 h)⟩
    · obtain ⟨p1, p2, p3⟩ := hP.resolve_right hl
      obtain ⟨β, b0, b1, x1, y1⟩ := E.move t (by omega) h2 hl
      rw [x1, y1]
      refine ⟨mix_le b0 b1 p1 p2, p2, fun h => ?_⟩
      by_contra hY
      rcases le_or_gt 0 (X t) with h0 | h0
      · exact hY (p3 h0)
      · exact absurd h (not_le.2 (mix_lt b0 b1 h0 (not_le.1 hY)))
  have q2 := settle (P := fun t => 0 ≤ X t ∧ 0 ≤ Y t) (T := T) E₂ q (by omega) fun t h1 h2 hP => by
    have hP : 0 ≤ X t ∧ 0 ≤ Y t := by
      rcases hP with hP | hl
      · exact hP
      · have : 0 ≤ X t := by
          rcases E.seen t (by omega) h2 hl with h | h | h
          · exact h.ge
          · rw [h]; exact H0.le
          · exact h.2
        exact ⟨this, (q1 t h1 h2.le).2.2 this⟩
    by_cases hl : r.Looks t p
    · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t (by omega) h2 hl
      rw [x1, y1]
      refine ⟨hP.1, le_mix b0 b1 hP.1 ?_⟩
      rcases hZ with ⟨-, rfl⟩ | ⟨-, rfl | rfl, -⟩
      · exact le_rfl
      · exact hP.1
      · exact H0.le
    · obtain ⟨β, b0, b1, x1, y1⟩ := E.move t (by omega) h2 hl
      rw [x1, y1]
      exact ⟨le_mix b0 b1 hP.1 hP.2, hP.2⟩
  have q3 := settle (P := fun t => Low (X t) (Y t) H) (T := T) E₃ p (by omega) fun t h1 h2 hP => by
    by_cases hl : r.Looks t p
    · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t (by omega) h2 hl
      obtain ⟨g1, g2, -⟩ := q1 (t + 1) (by omega) (by omega)
      obtain ⟨g3, g4⟩ := q2 (t + 1) (by omega) (by omega)
      refine ⟨⟨g3, g1⟩, ⟨g4, g2⟩, fun h => ?_⟩
      rw [x1] at h
      have : Z = 0 := by
        rcases hZ with ⟨-, h'⟩ | ⟨-, -, h'⟩
        · exact h'
        · rw [h' h, h]
      rw [y1, this, h]; ring
    · obtain ⟨β, b0, b1, x1, y1⟩ := E.move t (by omega) h2 hl
      rw [x1, y1]
      exact (hP.resolve_right hl).step b0 b1
  exact fun t h1 h2 => q3 t (by omega) h2

/-- A leader that is on its row at some time stays there. -/
theorem LeadEnv.stay {p q : Fin w.1.n} {X Y u : ℕ → ℝ} {H : ℝ} {s T : ℕ} (E : LeadEnv r p q X Y u H s T)
    (hL : ∀ t, s ≤ t → t ≤ T → Low (X t) (Y t) H) {t : ℕ} (h1 : s ≤ t) (h0 : X t = 0) : ∀ t', t ≤ t' → t' ≤ T → X t' = 0 := by
  intro t' ht
  induction t', ht using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t' ht ih =>
    intro hT
    have hx := ih (by omega)
    by_cases hl : r.Looks t' p
    · rw [(E.look t' (by omega) (by omega) hl).1, hx]
    · obtain ⟨β, b0, b1, x1, -⟩ := E.move t' (by omega) (by omega) hl
      rw [x1, hx, (hL t' (by omega) (by omega)).2.2 hx]; ring

/-- **The end of the pair.**  The leader rests on its row and the call goes back; or the leader is not on its row, the call
does not fall, and the leader waits on `Ξ`, or the call is complete and rests, and the leader comes down. -/
def Fixed (X Y u v H : ℝ) : Prop :=
  (X = 0 ∧ Y = 0 ∧ Btw v u) ∨ (X ≠ 0 ∧ u ≤ v ∧ (0 ≤ Y ∧ Y ≤ X ∧ X ≤ H) ∧ ((X = H ∧ Y = H) ∨ (u = 1 / 4 ∧ v = 1 / 4)))

/-- **PAIR**: after eight epochs the pair is `Fixed`, and stays so. -/
theorem LeadEnv.pair {p q g : Fin w.1.n} {X Y u v : ℕ → ℝ} {H : ℝ} {s s' T : ℕ} (E : LeadEnv r p q X Y u H s T)
    (C : CallEnv r g X u v s T) (hE : r.EpochsBetween 8 s s') (hT : s' ≤ T) :
    ∀ t, s' ≤ t → t ≤ T → Fixed (X t) (Y t) (u t) (v t) H := by
  obtain ⟨a₃, hE₃, hE⟩ := epochs_add 3 (b := 5) hE
  have low := E.low hE₃ ((epochs_le hE).trans hT)
  have e0 := epochs_le hE₃
  obtain ⟨a₄, E₄, a₅, E₅, a₆, E₆, a₇, E₇, a₈, E₈, h⟩ := hE
  have h : a₈ ≤ s' := h
  have e4 := E₄.1
  have e5 := E₅.1
  have e6 := E₆.1
  have e7 := E₇.1
  have e8 := E₈.1
  have H0 := E.pos
  -- a leader that is on its row stays there
  have back : ∀ t, a₃ ≤ t → t < T → X t = 0 → X (t + 1) = 0 := fun t h1 h2 h =>
    (E.mono e0 le_rfl).stay low h1 h (t + 1) (by omega) (by omega)
  have q4 := settle (P := fun t => X t ≠ 0 → u t ≤ v t) (T := T) E₄ g (by omega) fun t h1 h2 hP hx => by
    have hx' : X t ≠ 0 := fun h => hx (back t h1 h2 h)
    by_cases hl : r.Looks t g
    · obtain ⟨u1, u2, -⟩ := C.look t (by omega) h2 hl
      rw [u1]; exact u2 hx'
    · obtain ⟨β, b0, b1, u1, v1⟩ := C.move t (by omega) h2 hl
      rw [u1, v1]; exact mix_le b0 b1 (hP.resolve_right hl hx') le_rfl
  have full : ∀ t, a₃ ≤ t → t < T → X t ≠ 0 → u t = 1 / 4 → v t = 1 / 4 → u (t + 1) = 1 / 4 ∧ v (t + 1) = 1 / 4 := by
    intro t h1 h2 hx hu hv
    by_cases hl : r.Looks t g
    · obtain ⟨u1, u2, -⟩ := C.look t (by omega) h2 hl
      have := u2 hx
      exact ⟨by rw [u1, hu], le_antisymm (C.le (t + 1) (by omega) (by omega)) (by rwa [hu] at this)⟩
    · obtain ⟨β, b0, b1, u1, v1⟩ := C.move t (by omega) h2 hl
      rw [u1, v1, hu, hv]; exact ⟨by ring, rfl⟩
  have called : ∀ t, a₄ ≤ t → t ≤ T → X t ≠ 0 → u t = 1 / 4 → v t = 1 / 4 := fun t h1 h2 hx hu =>
    le_antisymm (C.le t (by omega) h2) (hu ▸ q4 t h1 h2 hx)
  have q5 := settle (P := fun t => X t = 0 ∨ (u t = 1 / 4 ∧ v t = 1 / 4) ∨ (X t = H → Y t = H)) (T := T) E₅ p (by omega)
    fun t h1 h2 hP => by
      by_cases hx : X t = 0
      · exact .inl (back t (by omega) h2 hx)
      by_cases hl : r.Looks t p
      · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t (by omega) h2 hl
        rcases hZ with ⟨hu, -⟩ | ⟨-, hZ, -⟩
        · exact .inr (.inl (full t (by omega) h2 hx hu (called t h1 h2.le hx hu)))
        · refine .inr (.inr fun h => ?_)
          rw [x1] at h
          rw [y1, h]
          rcases hZ with rfl | rfl
          · rw [h]; ring
          · ring
      · obtain ⟨β, b0, b1, x1, y1⟩ := E.move t (by omega) h2 hl
        rcases (hP.resolve_right hl).resolve_left hx with ⟨hu, hv⟩ | hP
        · exact .inr (.inl (full t (by omega) h2 hx hu hv))
        · refine .inr (.inr fun h => ?_)
          rw [y1]
          obtain ⟨⟨-, l1⟩, ⟨-, l2⟩, -⟩ := low t (by omega) h2.le
          by_contra hY
          have hY' := lt_of_le_of_ne l2 hY
          rw [x1] at h
          have k1 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 l1)
          have k2 := mul_nonneg b0 (sub_nonneg.2 l2)
          have k3 : β * (H - Y t) = 0 := by nlinarith
          rcases mul_eq_zero.1 k3 with k | k
          · subst k; exact hY (hP (by linarith))
          · exact hY (by linarith)
  have q6 := settle (P := fun t => X t = 0 ∨ (X t = H ∧ Y t = H) ∨ (u t = 1 / 4 ∧ v t = 1 / 4)) (T := T) E₆ q (by omega)
    fun t h1 h2 hP => by
      by_cases hx : X t = 0
      · exact .inl (back t (by omega) h2 hx)
      have hP : (X t = H ∧ Y t = H) ∨ (u t = 1 / 4 ∧ v t = 1 / 4) := by
        rcases hP with hP | hl
        · exact hP.resolve_left hx
        · rcases (E.seen t (by omega) h2 hl).resolve_left hx with h | ⟨h, -⟩
          · rcases (q5 t h1 h2.le).resolve_left hx with h' | h'
            · exact .inr h'
            · exact .inl ⟨h, h' h⟩
          · exact .inr ⟨h, called t (by omega) h2.le hx h⟩
      rcases hP with ⟨hX, hY⟩ | ⟨hu, hv⟩
      · by_cases hl : r.Looks t p
        · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t (by omega) h2 hl
          rcases hZ with ⟨hu, -⟩ | ⟨-, hZ, -⟩
          · exact .inr (.inr (full t (by omega) h2 hx hu (called t (by omega) h2.le hx hu)))
          · refine .inr (.inl ⟨by rw [x1, hX], ?_⟩)
            have : Z = H := hZ.elim (fun h => h.trans hX) id
            rw [y1, this, hX]; ring
        · obtain ⟨β, b0, b1, x1, y1⟩ := E.move t (by omega) h2 hl
          exact .inr (.inl ⟨by rw [x1, hX, hY]; ring, by rw [y1, hY]⟩)
      · exact .inr (.inr (full t (by omega) h2 hx hu hv))
  have q7 := settle (P := fun t => X t = 0 → Btw (v t) (u t)) (T := T) E₇ g (by omega) fun t h1 h2 hP hx' => by
    by_cases hx : X t = 0
    · by_cases hl : r.Looks t g
      · obtain ⟨u1, -, u3⟩ := C.look t (by omega) h2 hl
        rw [u1]; exact u3 hx
      · obtain ⟨β, b0, b1, u1, v1⟩ := C.move t (by omega) h2 hl
        rw [u1, v1]; exact (hP.resolve_right hl hx).mix b0 b1
    · rcases (q6 t (by omega) h2.le).resolve_left hx with ⟨hX, hY⟩ | ⟨hu, hv⟩
      · exfalso
        by_cases hl : r.Looks t p
        · rw [(E.look t (by omega) h2 hl).1] at hx'; exact hx hx'
        · obtain ⟨β, b0, b1, x1, -⟩ := E.move t (by omega) h2 hl
          rw [x1, hX, hY] at hx'; linarith
      · obtain ⟨g1, g2⟩ := full t (by omega) h2 hx hu hv
        rw [g1, g2]; exact Btw.self _
  have q8 := settle (P := fun t => X t ≠ 0 → Y t ≤ X t) (T := T) E₈ p (by omega) fun t h1 h2 hP hx' => by
    have hx : X t ≠ 0 := fun h => hx' (back t (by omega) h2 h)
    by_cases hl : r.Looks t p
    · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t (by omega) h2 hl
      rw [x1, y1]
      refine mix_le b0 b1 le_rfl ?_
      rcases hZ with ⟨-, rfl⟩ | ⟨hu, hZ, -⟩
      · exact (low t (by omega) h2.le).1.1
      · rcases (q6 t (by omega) h2.le).resolve_left hx with ⟨hX, -⟩ | ⟨hu', -⟩
        · rcases hZ with h | h
          · exact h.le
          · rw [h, hX]
        · exact absurd hu' hu
    · obtain ⟨β, b0, b1, x1, y1⟩ := E.move t (by omega) h2 hl
      rw [x1, y1]; exact le_mix b0 b1 (hP.resolve_right hl hx) le_rfl
  intro t h1 h2
  obtain ⟨⟨l1, l2⟩, ⟨l3, l4⟩, l5⟩ := low t (by omega) h2
  by_cases hx : X t = 0
  · exact .inl ⟨hx, l5 hx, q7 t (by omega) h2 hx⟩
  · exact .inr ⟨hx, q4 t (by omega) h2 hx, ⟨l3, q8 t (by omega) h2 hx, l2⟩, (q6 t (by omega) h2).resolve_left hx⟩

/-- **A leader that nobody calls rests on its row or on `Ξ`** after eight epochs. -/
theorem LeadEnv.quiet {p q : Fin w.1.n} {X Y u : ℕ → ℝ} {H : ℝ} {s s' T : ℕ} (E : LeadEnv r p q X Y u H s T)
    (hu : ∀ t, s ≤ t → t < T → u t ≠ 1 / 4) (hE : r.EpochsBetween 8 s s') (hT : s' ≤ T) :
    ∀ t, s' ≤ t → t ≤ T → (X t = 0 ∧ Y t = 0) ∨ (X t = H ∧ Y t = H) := by
  have E' : LeadEnv r p q X Y (fun _ => 0) H s T := by
    refine ⟨E.pos, E.move, fun t h1 h2 hl => ?_, fun t h1 h2 hl => ?_⟩
    · obtain ⟨x1, x2, Z, β, b0, b1, y1, hZ⟩ := E.look t h1 h2 hl
      exact ⟨x1, x2, Z, β, b0, b1, y1, .inr ⟨by norm_num, (hZ.resolve_left fun h => hu t h1 h2 h.1).2⟩⟩
    · exact (E.seen t h1 h2 hl).imp id fun h => h.imp id fun h => absurd h.1 (hu t h1 h2)
  have C : CallEnv r p X (fun _ => 0) (fun _ => 0) s T :=
    ⟨fun _ _ _ => by norm_num, fun _ _ _ _ => ⟨0, le_rfl, zero_le_one, by ring, rfl⟩,
      fun _ _ _ _ => ⟨rfl, fun _ => le_rfl, fun _ => Btw.self 0⟩⟩
  intro t h1 h2
  rcases E'.pair C hE hT t h1 h2 with ⟨h, h', -⟩ | ⟨-, -, -, h | ⟨h, -⟩⟩
  · exact .inl ⟨h, h'⟩
  · exact .inr h
  · norm_num at h

end pair

/-! ## The final view of a leader -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {p j : Fin n} {a : Fin m} {b Ξ : ℝ}

theorem gap_lower (v : ℝ) (f : Fin n) : gap col (lower v x) (Ξ - v) f = gap col x Ξ f := by
  unfold gap lower rowOf row; simp only; ring

theorem gap_off (f : Fin n) : off (palette col) Ξ (x f, col f) = gap col x Ξ f := rfl

/-- **A pattern of the final phase on the places is the reading.**  `Q` are places of robots, all followers among them. -/
theorem reading_of {Q : GridView m} (hn : 5 ≤ n) (hc : Cells x e) (hsub : ∀ q ∈ Q, ∃ j, q = (x j, col j))
    (hcol' : ∀ f, Foll n (x f).1 → OnCol n (x f).1)
    (hall : ∀ f, Foll n (x f).1 → (x f, col f) ∈ Q) (hl : ∃ b, Base n b ∧ ∃ l ∈ Q, Near l.1.1 b)
    (h1 : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (h2 : ∀ f, Foll n (x f).1 → |gap col x Ξ f| ≤ 1 / 4 ∧ (gap col x Ξ f ≠ 0 → ∃ b l, Leads x b l ∧
      ((x l, col l) ∈ Q → col l = col f) ∧ (∀ k, Foll n (x k).1 → col k = col f → |(x f).1 - b| ≤ |(x k).1 - b|) ∧
      Towards x b f (gap col x Ξ f)))
    (h3 : ∀ f f', Foll n (x f).1 → Foll n (x f').1 → gap col x Ξ f ≠ 0 → gap col x Ξ f' ≠ 0 → col f = col f') :
    Reading n (palette col) Q Ξ ∧ Legit n (palette col) Q Ξ := by
  have cne : ∀ {f b}, Calls n (palette col) Q Ξ (x f, col f) b → gap col x Ξ f ≠ 0 := by
    rintro f b ⟨-, -, ⟨a, -⟩ | ⟨a, -⟩⟩
    · exact a.ne
    · exact a.ne'
  have hP : Pattern n (palette col) Q Ξ := by
    refine ⟨?_, fun q hq hqf => ?_, fun q hq q' hq' hqf hqf' b hc hc' => ?_⟩
    · obtain ⟨f, hf, hg⟩ := h1
      exact ⟨_, hall f hf, hf, sub_eq_zero.1 hg⟩
    · obtain ⟨f, rfl⟩ := hsub q hq
      refine ⟨(h2 f hqf).1, fun hg => ?_⟩
      obtain ⟨b, l, hl, -, hcl, ht⟩ := (h2 f hqf).2 hg
      refine ⟨b, hl.1, fun q' hq' hqf' hc => ?_, ht⟩
      obtain ⟨g, rfl⟩ := hsub q' hq'
      exact hcl g hqf' hc
    · obtain ⟨f, rfl⟩ := hsub q hq
      obtain ⟨f', rfl⟩ := hsub q' hq'
      exact h3 f f' hqf hqf' (cne hc) (cne hc')
  have hO : OnePattern n (palette col) Q Ξ := by
    refine ⟨hP, fun q hq q' hq' hqf hqf' hg hg' => ?_⟩
    obtain ⟨f, rfl⟩ := hsub q hq
    obtain ⟨f', rfl⟩ := hsub q' hq'
    exact h3 f f' hqf hqf' hg hg'
  have hL : Legit n (palette col) Q Ξ := by
    intro q hq hqf b hC q' hq' hN
    obtain ⟨f, rfl⟩ := hsub q hq
    obtain ⟨l', rfl⟩ := hsub q' hq'
    obtain ⟨b', l, hl, hcol, -, ht⟩ := (h2 f hqf).2 (cne hC)
    have hbb : b = b' := by
      have hon : OnCol n (x f).1 := hcol' f hqf
      rcases hC.2.2 with ⟨g1, o1⟩ | ⟨g1, o1⟩ <;> rcases ht with ⟨g2, o2⟩ | ⟨g2, o2⟩
      · exact own_unique hC.1 hl.1 hon o1 o2
      · exact absurd (g1 : gap col x Ξ f < 0) (not_lt.2 g2.le)
      · exact absurd (g1 : 0 < gap col x Ξ f) (not_lt.2 g2.le)
      · exact not_own_one hC.1 hl.1 o1 o2
    subst hbb
    obtain rfl := SevenSpan.lead_one hn hc hl ⟨hC.1, wide_of_near hN⟩
    exact hcol hq'
  have hFull : Full n Q := by
    intro j hj hfj
    have hb : ¬ Base n ((j : ℝ) - half n) := fun hb => hfj _ hb (by unfold Near; rw [sub_self, abs_zero]; norm_num)
    have hi : Inner n (x (e.symm ⟨j, hj⟩)).1 := (Settle.inner_iff hn hc).2 (by rwa [Equiv.apply_symm_apply])
    exact ⟨_, hall _ hi.foll, by rw [Settle.inner_at hn hc hi, Equiv.apply_symm_apply]⟩
  exact ⟨⟨hO, .inl hL, fun Ξ' hO' hL' => (pattern_unique hn hFull (.inr hl) hP hL hO'.1 (hL' hL)).le⟩, hL⟩

/-- **A signal point is far enough from the base column**: its distance `1/3` to the base is at most `n / 2` times its
horizontal distance. -/
theorem sig_wide {κ k : ℕ} {u : ℝ} (ho : ¬ Odd n) (hb : Base n b) (hu : OnCol n u) (hO : Own b u) (hf : Foll n u)
    (k1 : 1 ≤ k) (k2 : k ≤ κ) (Ξ : ℝ) :
    ∃ c d : ℝ, sig n κ b Ξ u k = (b + c, Ξ - d) ∧ c ^ 2 + d ^ 2 = 1 / 9 ∧ 4 * (1 / 9) ≤ (n : ℝ) ^ 2 * c ^ 2 := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset hb hu hO hf
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨_, _, sig_eval n κ b Ξ k hi hs, ?_, ?_⟩
  · have := Real.sin_sq_add_cos_sq (theta n κ i k)
    rw [mul_pow, hs2]; linarith
  have hi3 : 2 * i + 2 ≤ n := by
    rcases Nat.not_odd_iff_even.1 ho with ⟨q, hq⟩; omega
  have hi3 : 2 * (i : ℝ) + 2 ≤ n := by exact_mod_cast hi3
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hn0 : (0 : ℝ) < n := by linarith
  have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have k2' : (k : ℝ) ≤ κ := by exact_mod_cast k2
  have hκ0 : (0 : ℝ) < κ := by linarith
  have h1 : theta n κ i k ≤ Real.pi / 2 - Real.pi / n := by
    have e1 : Real.pi / 2 - Real.pi / n = ((n : ℝ) / 2 - 1) * κ * (Real.pi / (n * κ)) := by field_simp
    rw [e1]
    unfold theta
    refine mul_le_mul_of_nonneg_right ?_ (div_pos Real.pi_pos (mul_pos hn0 hκ0)).le
    nlinarith
  have h2 : 2 / n ≤ Real.cos (theta n κ i k) := by
    have h3 : Real.cos (Real.pi / 2 - Real.pi / n) ≤ Real.cos (theta n κ i k) :=
      Real.cos_le_cos_of_nonneg_of_le_pi t0.le (by
        have := div_pos Real.pi_pos hn0
        linarith [Real.pi_pos]) h1
    rw [Real.cos_pi_div_two_sub] at h3
    refine le_trans ?_ h3
    have h4 := Real.mul_le_sin (x := Real.pi / n) (div_pos Real.pi_pos hn0).le
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith))
    have e2 : 2 / Real.pi * (Real.pi / n) = 2 / n := by
      have := Real.pi_pos.ne'
      field_simp
    rwa [e2] at h4
  have h5 : 2 ≤ n * Real.cos (theta n κ i k) := by
    rw [div_le_iff₀ hn0] at h2; linarith
  rw [mul_pow, hs2]
  nlinarith

/-- **A leader off its base column in a final view**: all followers are on their rows, and the leader is on a ray. -/
theorem off_ray (h : InFinal n (palette col) (seenBy col x p a) Ξ) (hp : ∀ f, Foll n (x f).1 → f ≠ p)
    {l : Fin n} (hl : Leads x b l) (hx : (x l).1 ≠ b) :
    (∀ f, Foll n (x f).1 → gap col x Ξ f = 0) ∧ ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s, 0 ≤ s ∧ s ≤ 1 ∧
      x l = onWay b Ξ (signalFor col x b Ξ f) s := by
  have mem := Finset.mem_image_of_mem (fun i => (x i, if i = p then a else col i)) (Finset.mem_univ l)
  rcases h.2 b hl.1 _ mem hl.2 with ⟨-, h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨hr, h1 | ⟨-, h1, -⟩⟩
  · exact absurd h1 hx
  · exact absurd (congrArg Prod.fst h1) hx
  · exact absurd h1 hx
  · refine ⟨fun f hf => sub_eq_zero.2 (hr _ (SevenSeenInside.mem_seenBy (hp f hf)) hf), ?_⟩
    rcases h1 with h1 | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, e1, e2⟩, -⟩
    · exact absurd (congrArg Prod.fst h1) hx
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hq
      have hfp : f ≠ p := hp f hqf
      refine ⟨f, hqf, hqo, s, s0, s1, ?_⟩
      simp only [hfp, ite_false] at e1 e2
      unfold onWay signalFor
      refine Prod.ext ?_ ?_
      · show (x l).1 = b + s * _
        exact sub_eq_iff_eq_add'.1 e1
      · show (x l).2 = Ξ + s * _
        exact sub_eq_iff_eq_add'.1 e2
  · exact absurd h1 hx

/-- On such a ray the horizontal distance is at least `2 / n` of the distance to the base. -/
theorem ray_wide (ho : ¬ Odd n) (hb : Base n b) {f : Fin n} (hf : Foll n (x f).1) (hO : Own b (x f).1)
    (hon : OnCol n (x f).1) {s : ℝ} {z : ℝ × ℝ} (hz : z = onWay b Ξ (signalFor col x b Ξ f) s) :
    4 * ((z.1 - b) ^ 2 + (z.2 - Ξ) ^ 2) ≤ (n : ℝ) ^ 2 * (z.1 - b) ^ 2 := by
  obtain ⟨c, d, e1, e2, e3⟩ := sig_wide ho hb hon hO hf (rk_pos (mem_palette col f)) (rk_le (palette col) (col f)) Ξ
  have e1 : signalFor col x b Ξ f = (b + c, Ξ - d) := e1
  rw [hz, e1]
  unfold onWay
  simp only
  have : 0 ≤ s ^ 2 * ((n : ℝ) ^ 2 * c ^ 2 - 4 * (1 / 9)) := mul_nonneg (sq_nonneg s) (by linarith)
  rw [← e2] at this
  nlinarith

end views

/-! ## One *Look* of a leader that sees a final phase -/

section leaderLook

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {p i l : Fin n} {a : Fin m} {b Ξ ρ : ℝ}
  {z : ℝ × ℝ}

/-- All followers are on their rows, and the leader `l` is on the ray to the signal point of a follower. -/
def OnRay (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ b : ℝ) (l : Fin n) : Prop :=
  (∀ f, Foll n (x f).1 → gap col x Ξ f = 0) ∧ ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s, 0 ≤ s ∧ s ≤ 1 ∧
    x l = onWay b Ξ (signalFor col x b Ξ f) s

/-- The follower `f` gives a complete last signal in the direction of the base `b`. -/
def Full (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b Ξ : ℝ) (f : Fin n) : Prop :=
  (Own b (x f).1 ∧ gap col x Ξ f = -(1 / 4)) ∨ (¬ Own b (x f).1 ∧ gap col x Ξ f = 1 / 4)

theorem seenBy_down (v : ℝ) : Length.down v (seenBy col x p a) = seenBy col (lower v x) p a := by
  unfold Length.down
  rw [Finset.image_image]
  rfl

theorem final_down {K : Finset (Fin m)} {S : GridView m} (v : ℝ) (h : InFinal n K S Ξ) :
    InFinal n K (Length.down v S) (Ξ - v) := by
  obtain ⟨h2, h3⟩ := h
  refine ⟨(Length.all_down v).2 fun q hq hf => ?_, fun b hb => (Length.all_down v).2 fun l hl hw => ?_⟩
  · rw [Length.off_down]
    obtain ⟨h4, h5⟩ := h2 q hq hf
    refine ⟨h4, fun h => ?_⟩
    obtain ⟨h6, h7, h8⟩ := h5 h
    exact ⟨(Length.all_down v).2 fun q' hq' hf' h9 => h6 q' hq' hf' (by rwa [Length.off_down] at h9),
      (Length.callsOwn_down ..).2 h7, (Length.inTurn_down ..).2 h8⟩
  · exact (Length.leadPlace_down ..).2 (h3 b hb l hl hw)

theorem OnRay.down (h : OnRay col x Ξ b l) (v : ℝ) : OnRay col (lower v x) (Ξ - v) b l := by
  obtain ⟨h1, f, hf, ho, s, s0, s1, hs⟩ := h
  refine ⟨fun f hf => by rw [gap_lower]; exact h1 f hf, f, hf, ho, s, s0, s1, ?_⟩
  rw [Service.way_lower, ← hs]; rfl

/-- **No signal is live in a final phase**: a leader on its base column shows none, and a leader on the ray of a last signal
shows one that is obeyed already. -/
theorem no_live (h : Team x col e) {Q : GridView m} (hsub : ∀ q ∈ Q, ∃ j, q = (x j, col j))
    (hall : ∀ f, Foll n (x f).1 → (x f, col f) ∈ Q) (hl : Leads x b l) (hp : (x l).1 = b ∨ OnRay col x Ξ b l) (Ξ' : ℝ) :
    ¬ Two.Live n (palette col) Q b (x l) Ξ' := by
  rintro ⟨q, hq, k, ⟨hs1, k1, k2, hog, hg, hgood⟩, c1, -⟩
  obtain ⟨g, rfl⟩ := hsub q hq
  have hoff : (x l).1 ≠ b := by
    rw [hs1]; exact SevenMixed.sig_off hl.1 (h.onCol hg) hog hg k1 k2
  obtain ⟨rest, f, hf, hof, s, h0, h1, ex⟩ := hp.resolve_left hoff
  obtain ⟨σ', a, d, hσ, ha, hd, hc, -, e'⟩ := sig_form hl.1 (h.onCol hg) hog hg k1 k2
  obtain ⟨-, -, a1, a2, -⟩ := h.way_facts (col := col) (Ξ := Ξ) hl.1 hf hof h0 h1
  rw [← ex] at a1 a2
  obtain ⟨r, hr, hro, hrg⟩ := h.served_ne hl.1 g
  have hd' : d < 1 / 3 := by nlinarith
  have a3 : (x l).2 = Ξ' - d := by rw [hs1, e' Ξ']
  obtain rfl : Ξ' = Ξ := good_unique (mem_palette col r)
    (hgood _ (hall r hr) hr hro fun e2 => hrg (h.foll_inj hr hg (congrArg Prod.fst e2)))
    (.inr (sub_eq_zero.1 (rest r hr))) (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨-, rfl, ek⟩ := h.way_decode hl.1 hf hof hg hog h0 h1 k1 k2 (ex.symm.trans hs1)
  have := sub_eq_zero.1 (rest _ hg)
  rw [ek] at c1
  exact absurd this c1.ne'

/-- **A leader that sees a final phase follows the rule LAST SIGNAL** (heights from the robot). -/
theorem lead_call (h : Team x col e) (ho : ¬ Odd n) {Q : GridView m} {σ : ℝ} {t : ℝ × ℝ} (hQ : Sight x col i Q)
    (h0 : (x i).2 = 0) (hl : Leads x b i) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (hI : InFinal n (palette col) (seenBy col x i a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0)
    (ht : Three.LeaderStep σ n (palette col) Q b (x i).1 t) : CallStep n (palette col) Q b (x i).1 Ξ t := by
  have e0 : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl h0.symm
  have hT : tidy n Q = Q := tidy_eq (h.sees_near hQ)
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hsub : ∀ q ∈ Q, ∃ j, q = (x j, col j) := fun q hq => by obtain ⟨j, -, hj⟩ := (hQ q).1 hq; exact ⟨j, hj⟩
  have hall : ∀ f, Foll n (x f).1 → (x f, col f) ∈ Q := fun f hf => hQ.mem (fne hf)
  have inj : ∀ {j k}, x j = x k → j = k := fun {j k} e' => by
    have c := h.cell j
    rw [e'] at c
    exact e.injective (Fin.ext (c.index (h.cell k).near))
  have seen : ∀ {f}, Foll n (x f).1 → (x f, col f) ∈ seenBy col x i a := fun hf => SevenSeenInside.mem_seenBy (fne hf)
  obtain ⟨hRd, hL⟩ := reading_of (col := col) (Ξ := Ξ) (Q := Q) h.n5 (fun j => by
      rcases h.cell j with ⟨hb, hN⟩ | h'
      · exact .inl ⟨hb, wide_of_near hN⟩
      · exact .inr h') hsub (fun f hf => h.onCol hf) hall (by
      have hbb : -b ≠ b := by
        have hr : (5 : ℝ) ≤ n := by exact_mod_cast h.n5
        have hh : half n = ((n : ℝ) - 1) / 2 := rfl
        rcases (base_even ho).1 hl.1 with e' | e' <;> rw [e', hh] <;> intro e' <;> linarith
      have hb' : Base n (-b) := (base_neg n b).2 hl.1
      obtain ⟨l, hl'⟩ := h.lead_ex hb'
      exact ⟨-b, hb', _, hQ.mem (fun e' => hbb (h.lead_base (e' ▸ hl') hl)), h.lead_near hl'⟩) hex
    (fun f hf => ⟨(hI.1 _ (seen hf) hf).1, fun hg => by
      obtain ⟨-, ⟨β, q, hq, hw, hc, hC⟩, -⟩ := (hI.1 _ (seen hf) hf).2 hg
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
      refine ⟨β, l, ⟨hC.1, hw⟩, fun hlQ => ?_, fun k hk e' => hC.2.1 _ (seen hk) hk e', hC.2.2⟩
      obtain ⟨j, hj, e'⟩ := (hQ _).1 hlQ
      have hli : l ≠ i := by rw [inj (congrArg Prod.fst e')]; exact hj
      simpa [hli] using hc⟩)
    (fun f f' hf hf' hg hg' => ((hI.1 _ (seen hf') hf').2 hg').1 _ (seen hf) hf hg)
  have nolive : ∀ {b l}, Leads x b l → ∀ Ξ', ¬ Two.Live n (palette col) Q b (x l) Ξ' := fun {b l} hl' =>
    no_live h hsub hall hl' (by
      by_cases hx : (x l).1 = b
      · exact .inl hx
      · exact .inr (off_ray hI (fun f hf => fne hf) hl' hx))
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨Ξ', hLv⟩, -⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨⟨Ξ', b', hb', -, q, hq, hn, hLv⟩, -⟩ | ⟨-, ht⟩⟩⟩
  · rw [e0] at hLv; exact absurd hLv (nolive hl Ξ')
  · exfalso
    rcases hB with hB | ⟨q, hq, b', hb', -, hw, hB⟩
    · exact hin b i hl hB
    · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
      exact hin b' l ⟨hb', hw⟩ hB
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    exact absurd hLv (nolive ⟨hb', wide_of_near hn⟩ Ξ')
  rcases ht with ⟨-, Ξ', ⟨hR', -⟩, ht⟩ | ⟨hno, -⟩
  · obtain rfl := reading_unique hRd hR'
    exact ht
  · exact absurd ⟨Ξ, hRd, hL⟩ hno

/-- **One *Look* of a leader that sees a final phase**: to `(b, Ξ)` from off its base column, or if nobody has the colour of
the other leader; else on the base column to the row of a follower that gives a complete last signal, and without one it
stays on `Ξ` or on a row, or goes to `Ξ`. -/
theorem lead_go (h : Team x col e) (ho : ¬ Odd n) (hl : Leads x b i) (hT : SevenMixed.Turn col x i ρ z)
    (hH : ¬ ∃ H, SevenOver.HomeX x H) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1)
    (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x i a) Ξ)
    (hex : ∃ f, Foll n (x f).1 ∧ gap col x Ξ f = 0) :
    ∃ (zt : ℝ × ℝ) (β : ℝ), 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) zt β ∧ (β = 1 ∨ ρ ^ 2 ≤ Service.sqDist (x i) z) ∧
      ((((x i).1 ≠ b ∨ ∃ b' l', Leads x b' l' ∧ b' ≠ b ∧ ∀ f, Foll n (x f).1 → col f ≠ col l') ∧ zt = (b, Ξ)) ∨
        ((x i).1 = b ∧ zt.1 = b ∧ ((∃ f, Foll n (x f).1 ∧ Full col x b Ξ f ∧ zt.2 = rowOf col Ξ f) ∨
          ((¬ ∃ f, Foll n (x f).1 ∧ Full col x b Ξ f) ∧
            ((zt = x i ∧ ((x i).2 = Ξ ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (x i).2 = row Ξ k)) ∨
              (zt.2 = Ξ ∧ ∀ k, 1 ≤ k → k ≤ (palette col).card → (x i).2 ≠ row Ξ k)))))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, hd⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : ¬ Inner n (x i).1 := fun hu => hu b hl.1 hl.2
  rcases hs with ⟨⟨H, hH'⟩, -⟩ | ⟨-, ⟨⟨H, hW'⟩, -⟩ | ⟨-, ⟨hu', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  · exact absurd hu' hu
  obtain rfl := wide_unique h.n5 hb' hl.1 hw' hl.2
  have hN : ∀ q ∈ seenBy col x i a, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b ∧ ¬ Outside b q.1.1 := by
    intro q hq b hb hw
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨h.lead_near ⟨hb, hw⟩, hin b l ⟨hb, hw⟩⟩
  rcases hs with ⟨-, ht⟩ | ⟨hno, -⟩
  swap
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ ⟨fun b hb q hq hw => hN q hq b hb hw, Ξ, .inr hI⟩
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hI' := final_down (x i).2 hI
  rw [seenBy_down] at hI'
  have hC := lead_call (i := i) (b := b') (x := lower (x i).2 x) h' ho hQ (sub_self _) hl hin hI' (by
    obtain ⟨f, hf, hg⟩ := hex
    exact ⟨f, hf, by rw [gap_lower]; exact hg⟩) ht
  have fne : ∀ {f}, Foll n (x f).1 → f ≠ i := fun hf e' => h.not_foll hl (e' ▸ hf)
  have hrow : ∀ k, row (Ξ - (x i).2) k + (x i).2 = row Ξ k := fun k => by rw [Length.row_down]; ring
  have cal : ∀ k, Called n (palette col) Q b' (Ξ - (x i).2) k ↔ ∃ f, Foll n (x f).1 ∧ Full col x b' Ξ f ∧
      rk (palette col) (col f) = k := by
    intro k
    constructor
    · rintro ⟨q, hq, hqf, hk, hc⟩
      obtain ⟨f, -, rfl⟩ := (hQ q).1 hq
      refine ⟨f, hqf, ?_, hk⟩
      have e1 : off (palette col) (Ξ - (x i).2) (lower (x i).2 x f, col f) = gap col x Ξ f := gap_lower _ _
      rw [e1] at hc; exact hc
    · rintro ⟨f, hf, hc, hk⟩
      refine ⟨_, hQ.mem (fne hf), hf, hk, ?_⟩
      have e1 : off (palette col) (Ξ - (x i).2) (lower (x i).2 x f, col f) = gap col x Ξ f := gap_lower _ _
      rw [e1]; exact hc
  refine ⟨(t.1, t.2 + (x i).2), β, b0, b1, hz, hd, ?_⟩
  rcases hC with ⟨hc, rfl⟩ | ⟨hnc, hC⟩
  · refine .inl ⟨hc.imp id ?_, Prod.ext rfl (sub_add_cancel _ _)⟩
    rintro ⟨b', hb', hbb, q, hq, hn, hab⟩
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    exact ⟨b', l, ⟨hb', wide_of_near hn⟩, hbb, fun f hf => hab _ (hQ.mem (fne hf)) hf⟩
  have hub : (x i).1 = b' := by by_contra hx; exact hnc (.inl hx)
  refine .inr ⟨hub, ?_⟩
  rcases hC with ⟨-, k, hk, rfl⟩ | ⟨hnk, hC⟩
  · obtain ⟨f, hf, hc, rfl⟩ := (cal k).1 hk
    exact ⟨rfl, .inl ⟨f, hf, hc, hrow _⟩⟩
  have none : ¬ ∃ f, Foll n (x f).1 ∧ Full col x b' Ξ f := by
    rintro ⟨f, hf, hc⟩
    refine hnk ⟨_, (cal _).2 ⟨f, hf, hc, rfl⟩, fun k hk => ?_⟩
    obtain ⟨g, hg, hc', rfl⟩ := (cal k).1 hk
    have ne0 : ∀ {f}, Full col x b' Ξ f → gap col x Ξ f ≠ 0 := by
      rintro f (⟨-, h⟩ | ⟨-, h⟩) <;> rw [h] <;> norm_num
    have := ((hI.1 _ (SevenSeenInside.mem_seenBy (fne hf)) hf).2 (ne0 hc)).1 _ (SevenSeenInside.mem_seenBy (fne hg)) hg
      (ne0 hc')
    have this : col g = col f := this
    rw [this]
  rcases hC with ⟨⟨-, hr⟩, rfl⟩ | ⟨hr, rfl⟩
  · exact ⟨rfl, .inr ⟨none, .inr ⟨sub_add_cancel _ _, fun k k1 k2 h => hr k k1 k2 (by rw [Length.row_down, h, sub_self])⟩⟩⟩
  · refine ⟨hub, .inr ⟨none, .inl ⟨Prod.ext rfl (zero_add _), ?_⟩⟩⟩
    by_contra hcon
    push Not at hcon
    refine hr ⟨fun h => hcon.1 (by linarith), fun k k1 k2 h => hcon.2 k k1 k2 ?_⟩
    rw [← hrow, ← h, zero_add]

end leaderLook

/-! ## One *Look* of a follower in a final phase -/

section followerLook

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- The leader `p` with base `β` is not on the row of its colour, and `i` is the follower that has to call it. -/
def Wants (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ β : ℝ) (p i : Fin n) : Prop :=
  Leads x β p ∧ Caller col x β p i ∧ gap col x Ξ p ≠ 0

/-- A leader of a colour before that of `i` is not on its row. -/
def Before (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (Ξ : ℝ) (i : Fin n) : Prop :=
  ∃ β p, Leads x β p ∧ col p < col i ∧ gap col x Ξ p ≠ 0

/-- **One *Look* of a follower while both leaders are on their base columns** and another follower, which is the caller of no
leader, is exactly on its row: it stays, goes to a complete call of a leader of its colour, or goes back to its row. -/
theorem foll_go (h : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z)
    (home : ∀ b l, Leads x b l → (x l).1 = b) (hg : |gap col x Ξ i| ≤ 1 / 4)
    (h3 : ∃ f, f ≠ i ∧ Foll n (x f).1 ∧ gap col x Ξ f = 0 ∧ ∀ β p, Leads x β p → ¬ Caller col x β p f) :
    z = x i ∨ ∃ β d : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (d - gap col x Ξ i) ∧
      ((d = -(1 / 4) ∧ (∃ β p, Wants col x Ξ β p i ∧ Own β (x i).1) ∧ ¬ Before col x Ξ i ∧
          ∀ f, Foll n (x f).1 → col f ≠ col i → gap col x Ξ f = 0) ∨
        (d = 1 / 4 ∧ (∃ β p, Wants col x Ξ β p i) ∧ (∀ β p, Wants col x Ξ β p i → ¬ Own β (x i).1) ∧
          ¬ Before col x Ξ i ∧ ∀ f, Foll n (x f).1 → col f ≠ col i → gap col x Ξ f = 0) ∨
        (d = 0 ∧ ((¬ ∃ β p, Wants col x Ξ β p i) ∨ Before col x Ξ i))) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  obtain ⟨b₀, hb₀⟩ := Team.base_ex n
  obtain ⟨l₀, hl₀⟩ := h.lead_ex hb₀
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu', -⟩⟩ | ⟨-, ⟨-, H, hW, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact .inl (stay ht)
  · exact absurd hu hu'
  · exfalso
    have := (((SevenOver.waitAt_iff hA).1 hW).1 b₀ l₀ hl₀).1
    rw [home b₀ l₀ hl₀] at this
    unfold offs at this
    split_ifs at this with h0
    · rw [h0, abs_zero] at this; norm_num at this
    · rw [sub_self, mul_zero] at this; norm_num at this
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  have hR := hQ.all (sub_self _)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨⟨t', hO⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c', hc', Ξ', hRd, hS⟩ | ⟨-, ht⟩⟩⟩
  · exfalso
    obtain ⟨b', hb', q, hq, hn, Ξ', k, ⟨hs1, k1, k2, hog, hg, -⟩, -⟩ := hO
    obtain ⟨l', -, rfl⟩ := (hQ q).1 hq
    have h1 := home b' l' ⟨hb', wide_of_near hn⟩
    have hs1 : lower (x i).2 x l' = _ := hs1
    have hs1 := congrArg Prod.fst hs1
    exact SevenMixed.sig_off hb' (h.onCol hg) hog hg k1 k2 (hs1.symm.trans h1)
  · exact .inl (stay ht)
  swap
  · exact .inl (stay ht)
  -- the reading is `Ξ`
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), c') Q := ⟨_, rfl⟩
  rw [← hWd] at hRd hS
  have mem : ∀ {f}, f ≠ i → (lower (x i).2 x f, col f) ∈ W := fun hf => by
    rw [hWd]; exact Finset.mem_insert_of_mem (hQ.mem hf)
  obtain ⟨⟨⟨-, hP, -⟩, hLone⟩, -, -⟩ := hRd
  by_cases hne : Ξ' = Ξ - (x i).2
  swap
  · refine .inl (stay ?_)
    obtain ⟨f, hfi, hf, hg0, hno⟩ := h3
    have own : (((x i).1, (0 : ℝ)), c') ∈ W := by rw [hWd]; exact Finset.mem_insert_self _ _
    have off0 : off (palette col) Ξ' (lower (x i).2 x f, col f) ≠ 0 := by
      intro h0
      apply hne
      unfold off row at h0
      unfold gap rowOf row at hg0
      have h0 : (x f).2 - (x i).2 - (Ξ' - (rk (palette col) (col f) + 1 / 2)) = 0 := h0
      linarith
    -- `f` calls a leader of its colour; it would be the caller if `i` took the colour of `f` for its own
    have bad : Legit n (palette col) W Ξ' → c' ≠ col f := by
      intro hLg hcf
      obtain ⟨β, hC⟩ := (hP _ (mem hfi) hf).2 off0
      obtain ⟨p, hp⟩ := h.lead_ex hC.1
      have hpi : p ≠ i := fun e' => h.not_foll hp (e' ▸ hi)
      have hpc : col p = col f := hLg _ (mem hfi) hf β hC _ (mem hpi) (h.lead_near hp)
      refine hno β p hp ⟨hf, hpc.symm, fun f' hf' hc => ?_⟩
      by_cases e' : f' = i
      · rw [e']; exact hC.2.1 _ own hi hcf
      · exact hC.2.1 _ (mem e') hf' (hc.trans hpc)
    rcases hS with ⟨-, ht⟩ | ⟨hLg, hS⟩
    · exact ht
    have hLg : Legit n (palette col) W Ξ' := by_contra fun h => hLg ⟨ho, h⟩
    rcases hS with ⟨-, ⟨hSt, -⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩
    · exact absurd (sub_eq_zero.2 (hSt.2 _ (mem hfi) hf (Ne.symm (bad hLg)))) off0
    · exact ht
    · by_cases h0 : off (palette col) Ξ' (((x i).1, (0 : ℝ)), c') = 0
      · rw [ht, ← sub_eq_zero.1 h0]
      · exact absurd (hLone _ own _ (mem hfi) hi hf h0 off0) (bad hLg)
  subst hne
  -- the own colour is the true one
  obtain rfl : c' = col i := by
    have h1 := (hP (((x i).1, (0 : ℝ)), c') (by rw [hWd]; exact Finset.mem_insert_self _ _) hi).1
    have h1 : |(0 : ℝ) - row (Ξ - (x i).2) (rk (palette col) c')| ≤ 1 / 4 := h1
    refine rk_eq_of_mem hc' (mem_palette col i) (SevenSeenInside.same_row (Ξ := Ξ) (y := (x i).2) ?_ ?_)
    · rw [show (x i).2 + (rk (palette col) c' : ℝ) + 1 / 2 - Ξ = 0 - row (Ξ - (x i).2) (rk (palette col) c') by unfold row; ring]
      exact h1
    · rw [show (x i).2 + (rk (palette col) (col i) : ℝ) + 1 / 2 - Ξ = gap col x Ξ i by unfold gap rowOf row; ring]
      exact hg
  have hWm : ∀ q, q ∈ W ↔ ∃ j, q = (lower (x i).2 x j, col j) := fun q => by
    rw [hWd]
    exact hR q
  have g0 : ∀ j, gap col (lower (x i).2 x) (Ξ - (x i).2) j = gap col x Ξ j := gap_lower _
  have rowi : ∀ j, (lower (x i).2 x j).2 ≠ row (Ξ - (x i).2) (rk (palette col) (col j)) ↔ gap col x Ξ j ≠ 0 := fun j => by
    rw [← g0 j]; exact sub_ne_zero.symm
  have wants : ∀ β, Needs n (palette col) W (Ξ - (x i).2) (x i).1 (col i) β ↔ ∃ p, Wants col x Ξ β p i := by
    intro β
    constructor
    · rintro ⟨hβ, hcl, q, hq, q1, q2, q3⟩
      obtain ⟨p, rfl⟩ := (hWm q).1 hq
      have q1 : (x p).1 = β := q1
      have q2 : col p = col i := q2
      refine ⟨p, ⟨hβ, by rw [q1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩,
        ⟨hi, q2.symm, fun f hf hc => ?_⟩, (rowi p).1 (by rw [q2]; exact q3)⟩
      exact hcl _ ((hWm _).2 ⟨f, rfl⟩) hf (hc.trans q2)
    · rintro ⟨p, hp, hc, hg⟩
      refine ⟨hp.1, fun q hq hqf hqc => ?_, _, (hWm _).2 ⟨p, rfl⟩, home β p hp, hc.2.1.symm, ?_⟩
      · obtain ⟨f, rfl⟩ := (hWm q).1 hq
        exact hc.2.2 f hqf (hqc.trans hc.2.1)
      · have := (rowi p).2 hg
        rwa [← hc.2.1] at this
  have bef : LowerOff n (palette col) W (Ξ - (x i).2) (col i) ↔ Before col x Ξ i := by
    constructor
    · rintro ⟨β, hβ, q, hq, q1, q2, q3⟩
      obtain ⟨p, rfl⟩ := (hWm q).1 hq
      exact ⟨β, p, ⟨hβ, wide_of_near q1⟩, q2, (rowi p).1 q3⟩
    · rintro ⟨β, p, hp, q2, q3⟩
      exact ⟨β, hp.1, _, (hWm _).2 ⟨p, rfl⟩, h.lead_near hp, q2, (rowi p).2 q3⟩
  have aim : ∀ d, t.2 = row (Ξ - (x i).2) (rk (palette col) (col i)) + d → z.2 = (x i).2 + β * (d - gap col x Ξ i) := by
    intro d hd
    rw [hz]
    show (x i).2 + β * (t.2 + (x i).2 - (x i).2) = _
    rw [hd]
    unfold gap rowOf row; ring
  rcases hS with ⟨-, ht⟩ | ⟨-, ⟨⟨hN, hlo⟩, ⟨hSt, hS⟩ | ⟨-, ht⟩⟩ | ⟨hno, ht⟩⟩
  · exact .inl (stay ht)
  · have others : ∀ f, Foll n (x f).1 → col f ≠ col i → gap col x Ξ f = 0 := fun f hf hc => by
      rw [← g0 f]; exact sub_eq_zero.2 (hSt.2 _ ((hWm _).2 ⟨f, rfl⟩) hf hc)
    have hlo' := fun h => hlo (bef.2 h)
    rcases hS with ⟨⟨β', hN', hO⟩, ht⟩ | ⟨hno, ht⟩
    · obtain ⟨p, hp⟩ := (wants β').1 hN'
      exact .inr ⟨β, -(1 / 4), b0, b1, aim _ (by rw [ht]; ring), .inl ⟨rfl, ⟨β', p, hp, hO⟩, hlo', others⟩⟩
    · obtain ⟨β', hN'⟩ := hN
      obtain ⟨p, hp⟩ := (wants β').1 hN'
      exact .inr ⟨β, 1 / 4, b0, b1, aim _ (by rw [ht]), .inr (.inl ⟨rfl, ⟨β', p, hp⟩,
        fun β p hp hO => hno ⟨β, (wants β).2 ⟨p, hp⟩, hO⟩, hlo', others⟩)⟩
  · exact .inl (stay ht)
  · refine .inr ⟨β, 0, b0, b1, aim 0 (by rw [ht, add_zero]), .inr (.inr ⟨rfl, ?_⟩)⟩
    by_cases hb : Before col x Ξ i
    · exact .inr hb
    · exact .inl fun ⟨β, p, hp⟩ => hno ⟨⟨β, (wants β).2 ⟨p, hp⟩⟩, fun h => hb (bef.1 h)⟩

end followerLook

/-! ## A stretch with one `Ξ` and the leaders on their base columns -/

section stage

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {Ξ : ℝ} {s T : ℕ}

/-- **The final phase of one `Ξ`** from time `s` to `T`: the leaders stay on their base columns, every follower is within `1/4`
of its row, who is not the closest one of the colour of a leader rests exactly on its row, and every leader that looks sees a
final phase of this `Ξ` for some own colour. -/
structure Stage (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (Ξ : ℝ) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  home : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  near : ∀ t, s ≤ t → t ≤ T → ∀ g, Foll w.1.n (plc r α c t g).1 →
    |gap w.1.col (plc r α c t) Ξ g| ≤ 1 / 4 ∧ |gap w.1.col (tgt r α c t) Ξ g| ≤ 1 / 4
  rest : ∀ t, s ≤ t → t ≤ T → ∀ g, Foll w.1.n (plc r α c t g).1 →
    (∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p g) →
    gap w.1.col (plc r α c t) Ξ g = 0 ∧ gap w.1.col (tgt r α c t) Ξ g = 0
  view : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
    ∃ a ∈ palette w.1.col, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ
  exact : ∀ t, s ≤ t → t ≤ T → ∀ i, ∃ f, f ≠ i ∧ Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 ∧
    ∀ β p, Leads (plc r α c t) β p → ¬ Caller w.1.col (plc r α c t) β p f

theorem gap_way {n m : ℕ} {col : Fin n → Fin m} {x z : Fin n → ℝ × ℝ} {i : Fin n} {q : ℝ × ℝ} {β : ℝ}
    (h : z i = partWay (x i) q β) :
    gap col z Ξ i = gap col x Ξ i + β * (q.2 - rowOf col Ξ i - gap col x Ξ i) := by
  unfold gap; rw [h]; unfold partWay; simp only; ring

namespace Stage

theorem symm (S : Stage r α c e b b' l l' Ξ s T) : Stage r α c e b' b l' l Ξ s T :=
  ⟨S.duo.symm, S.home, S.near, S.rest, S.view, S.exact⟩

theorem mono (S : Stage r α c e b b' l l' Ξ s T) {s' T' : ℕ} (h : s ≤ s') (h' : T' ≤ T) : Stage r α c e b b' l l' Ξ s' T' :=
  ⟨S.duo, fun t h1 h2 => S.home t (h.trans h1) (h2.trans h'), fun t h1 h2 => S.near t (h.trans h1) (h2.trans h'),
    fun t h1 h2 => S.rest t (h.trans h1) (h2.trans h'), fun t h1 h2 => S.view t (h.trans h1) (by omega),
    fun t h1 h2 => S.exact t (h.trans h1) (h2.trans h')⟩

variable (S : Stage r α c e b b' l l' Ξ s T)

include S

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨S.duo.n5, fun j => ?_, S.duo.two, w.2.2.2⟩
  rcases S.duo.cells t j with ⟨hb, hw⟩ | h
  · refine .inl ⟨hb, ?_⟩
    rw [(S.home t h1 h2 _ j ⟨hb, hw⟩).1]
    unfold Near; rw [sub_self, abs_zero]; norm_num
  · exact .inr h

theorem no_home {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : ¬ ∃ H, SevenOver.HomeX (plc r α c t) H := by
  rintro ⟨H, -, -, β, p, hp, hne⟩
  exact hne (S.home t h1 h2 β p hp).1

theorem no_wait {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : ¬ ∃ H, SevenOver.WaitX (plc r α c t) H := by
  rintro ⟨H, h, -⟩
  have := (h b l (S.duo.lead t)).1
  rw [(S.home t h1 h2 b l (S.duo.lead t)).1] at this
  unfold offs at this
  rw [ite_eq_right S.duo.b0, sub_self, mul_zero] at this
  norm_num at this

theorem inside {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {β : ℝ} {p : Fin w.1.n} (hp : Leads (plc r α c t) β p) :
    ¬ Outside β (plc r α c t p).1 := by
  rw [(S.home t h1 h2 β p hp).1]
  unfold Outside
  split_ifs with hb
  · rw [hb, abs_zero]; norm_num
  · rw [sub_self, mul_zero]; exact lt_irrefl _

/-- No *Look*: the robot goes on towards its target. -/
theorem go {t : ℕ} {i : Fin w.1.n} (h : ¬ r.Looks t i) : ∃ β, 0 ≤ β ∧ β ≤ 1 ∧
    gap w.1.col (plc r α c (t + 1)) Ξ i = gap w.1.col (plc r α c t) Ξ i + β *
      (gap w.1.col (tgt r α c t) Ξ i - gap w.1.col (plc r α c t) Ξ i) ∧
    gap w.1.col (tgt r α c (t + 1)) Ξ i = gap w.1.col (tgt r α c t) Ξ i := by
  rcases S.duo.one t i with ⟨β, b0, b1, h1, h2⟩ | h'
  · exact ⟨β, b0, b1, gap_way h1, by unfold gap; rw [h2]⟩
  · exact absurd h'.1 h

theorem same_foll {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {g : Fin w.1.n}
    (h : Foll w.1.n (plc r α c t g).1) : Foll w.1.n (plc r α c t' g).1 :=
  ((S.team h1 h2).same_foll (S.team h1' h2')).2 h

theorem same_caller {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {β : ℝ} {p g : Fin w.1.n}
    (h : Caller w.1.col (plc r α c t) β p g) : Caller w.1.col (plc r α c t') β p g :=
  (S.team h1 h2).same_caller (S.team h1' h2') h

theorem same_own {t t' : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) (h1' : s ≤ t') (h2' : t' ≤ T) {g : Fin w.1.n}
    (h : Foll w.1.n (plc r α c t g).1) : (plc r α c t' g).1 = (plc r α c t g).1 :=
  (S.team h1 h2).same_abs (S.team h1' h2') h

end Stage

/-- The direction of a call of `g` towards the base `b`: down in the own half, up in the other one. -/
def dir {n : ℕ} (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : ℝ := if Own b (x g).1 then -1 else 1

theorem dir_or {n : ℕ} (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : dir x b g = -1 ∨ dir x b g = 1 := by
  unfold dir; split_ifs <;> simp

theorem dir_full {n m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {b : ℝ} {g : Fin n} :
    Full col x b Ξ g ↔ dir x b g * gap col x Ξ g = 1 / 4 := by
  unfold Full dir
  split_ifs with h
  · simp only [h, true_and, not_true, false_and, or_false]
    constructor <;> intro h <;> linarith
  · simp only [h, false_and, not_false_eq_true, true_and, false_or, one_mul]

theorem dir_towards {n m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {b : ℝ} {g : Fin n} :
    Towards x b g (gap col x Ξ g) ↔ 0 < dir x b g * gap col x Ξ g := by
  unfold Towards dir
  split_ifs with h
  · simp only [h, and_true, not_true, and_false, or_false]
    constructor <;> intro h <;> linarith
  · simp only [h, and_false, not_false_eq_true, and_true, false_or, one_mul]

/-- **The place of a leader on its base column in a final view.**  Its colour in the view is `a'`. -/
theorem home_place {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {p q : Fin n} {a : Fin m} {β : ℝ} {e' : Fin n ≃ Fin n}
    (h : Team x col e') (hp : ∀ f, Foll n (x f).1 → f ≠ p) (hI : InFinal n (palette col) (seenBy col x p a) Ξ) (hq : Leads x β q) (hx : (x q).1 = β) :
    ((x q).2 = row Ξ (rk (palette col) (if q = p then a else col q)) ∧
      ∃ f, Foll n (x f).1 ∧ (if f = p then a else col f) = (if q = p then a else col q)) ∨ (x q).2 = Ξ ∨
    (row Ξ (rk (palette col) (if q = p then a else col q)) ≤ (x q).2 ∧ (x q).2 ≤ Ξ ∧
      ∃ f, Foll n (x f).1 ∧ (if f = p then a else col f) = (if q = p then a else col q) ∧
        Calls n (palette col) (seenBy col x p a) Ξ (x f, if f = p then a else col f) β ∧
        |off (palette col) Ξ (x f, if f = p then a else col f)| = 1 / 4) ∨
    ((∀ f, Foll n (x f).1 → (if f = p then a else col f) ≠ (if q = p then a else col q)) ∧
      row Ξ (palette col).card ≤ (x q).2 ∧ (x q).2 ≤ Ξ) := by
  have mem : ∀ j, (x j, if j = p then a else col j) ∈ seenBy col x p a := fun j =>
    Finset.mem_image_of_mem (fun i => (x i, if i = p then a else col i)) (Finset.mem_univ j)
  rcases hI.2 β hq.1 _ (mem q) hq.2 with ⟨⟨f, hf, hff, hfc⟩, -, h1⟩ | h1 | ⟨-, h1, h2, f, hf, hff, hfc, hC, hg⟩ |
    ⟨-, (h1 | ⟨f, hf, hff, hfo, ⟨s, s0, s1, e1, e2⟩, -⟩) | ⟨h1, -, h2, h3⟩⟩
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hf
    exact .inl ⟨h1, f, hff, hfc⟩
  · exact .inr (.inl (congrArg Prod.snd h1))
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hf
    exact .inr (.inr (.inl ⟨h1, h2, f, hff, hfc, hC, hg⟩))
  · exact .inr (.inl (congrArg Prod.snd h1))
  · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hf
    right; left
    have e1 : (x q).1 - β = s * ((sigOf n (palette col) β Ξ (x f, if f = p then a else col f)).1 - β) := e1
    have e2 : (x q).2 - Ξ = s * ((sigOf n (palette col) β Ξ (x f, if f = p then a else col f)).2 - Ξ) := e2
    have hs : s = 0 := by
      rw [hx, sub_self] at e1
      refine (mul_eq_zero.1 e1.symm).resolve_right fun h' => ?_
      have hap := hp f hff
      refine SevenMixed.sig_off hq.1 (h.onCol hff) hfo hff (k := rk (palette col) (col f)) (κ := (palette col).card) (Ξ := Ξ)
          (rk_pos (mem_palette col f)) (rk_le _ _) ?_
      have := sub_eq_zero.1 h'
      simpa [sigOf, hap] using this
    rw [hs, zero_mul] at e2
    linarith
  · exact .inr (.inr (.inr ⟨fun f hf => h1 _ (mem f) hf, h2, h3⟩))

end stage

/-! ## The two environments in a run -/

section envs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {Ξ : ℝ} {s T : ℕ}

namespace Stage

variable (S : Stage r α c e b b' l l' Ξ s T)

include S

theorem lead_ne {t : ℕ} {β : ℝ} {p f : Fin w.1.n} (h1 : s ≤ t) (h2 : t ≤ T) (hp : Leads (plc r α c t) β p)
    (hf : Foll w.1.n (plc r α c t f).1) : f ≠ p := fun e' => (S.team h1 h2).not_foll hp (e' ▸ hf)

/-- Who is off its row at a *Look* of a leader calls a leader of its colour, and all others off their rows have its colour. -/
theorem off_view {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {β : ℝ} {p f : Fin w.1.n} (hp : Leads (plc r α c t) β p)
    (hl : r.Looks t p) (hf : Foll w.1.n (plc r α c t f).1) (hg : gap w.1.col (plc r α c t) Ξ f ≠ 0) :
    (∀ g, Foll w.1.n (plc r α c t g).1 → gap w.1.col (plc r α c t) Ξ g ≠ 0 → w.1.col g = w.1.col f) ∧
    (∃ β' p', Leads (plc r α c t) β' p' ∧ Towards (plc r α c t) β' f (gap w.1.col (plc r α c t) Ξ f) ∧
      (p' ≠ p → Caller w.1.col (plc r α c t) β' p' f)) ∧
    ∀ β' p', Leads (plc r α c t) β' p' → p' ≠ p → w.1.col p' ≤ w.1.col f →
      (w.1.col p' = w.1.col f → 0 < gap w.1.col (plc r α c t) Ξ f ∧ Own β' (plc r α c t f).1 ∧
        Caller w.1.col (plc r α c t) β' p' f) → gap w.1.col (plc r α c t) Ξ p' = 0 := by
  obtain ⟨a, -, hI⟩ := S.view t h1 h2 β p hp hl
  have ne := fun {f} => S.lead_ne (f := f) h1 h2.le hp
  obtain ⟨-, h⟩ := hI.1 _ (SevenSeenInside.mem_seenBy (ne hf)) hf
  obtain ⟨h3, ⟨β', q, hq, hw, hc, hC⟩, h5⟩ := h hg
  obtain ⟨p', -, rfl⟩ := Finset.mem_image.1 hq
  refine ⟨fun g hg hg' => h3 _ (SevenSeenInside.mem_seenBy (ne hg)) hg hg', ⟨β', p', ⟨hC.1, hw⟩, hC.2.2, fun hne => ?_⟩, ?_⟩
  · have hc : w.1.col p' = w.1.col f := by simpa [hne] using hc
    exact ⟨hf, hc.symm, fun k hk hkc => hC.2.1 _ (SevenSeenInside.mem_seenBy (ne hk)) hk (hkc.trans hc)⟩
  · intro β₁ p₁ hp₁ hne hle hcal
    obtain ⟨k1, k2, -⟩ := h5 β₁ hp₁.1 _ (SevenSeenInside.mem_seenBy hne) hp₁.2
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact sub_eq_zero.2 (k2 hlt).2.2
    · obtain ⟨g1, g2, g3⟩ := hcal heq
      refine sub_eq_zero.2 (k1 g1 g2 heq ?_).2.2
      intro q hq hqf hqc
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq
      have hk : k ≠ p := ne hqf
      have hqc : w.1.col k = w.1.col f := by simpa [hk] using hqc
      exact g3.2.2 k hqf (hqc.trans heq.symm)

/-- **One *Look* of a follower.** -/
theorem foll_look {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {i : Fin w.1.n} (hl : r.Looks t i) (hi : Foll w.1.n (plc r α c t i).1) :
    ∃ β d : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ gap w.1.col (tgt r α c (t + 1)) Ξ i =
        gap w.1.col (plc r α c t) Ξ i + β * (d - gap w.1.col (plc r α c t) Ξ i) ∧
      ((d = gap w.1.col (plc r α c t) Ξ i) ∨
        (d = -(1 / 4) ∧ (∃ β p, Wants w.1.col (plc r α c t) Ξ β p i ∧ Own β (plc r α c t i).1) ∧
          ¬ Before w.1.col (plc r α c t) Ξ i ∧
          ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col i → gap w.1.col (plc r α c t) Ξ f = 0) ∨
        (d = 1 / 4 ∧ (∃ β p, Wants w.1.col (plc r α c t) Ξ β p i) ∧
          (∀ β p, Wants w.1.col (plc r α c t) Ξ β p i → ¬ Own β (plc r α c t i).1) ∧
          ¬ Before w.1.col (plc r α c t) Ξ i ∧
          ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col i → gap w.1.col (plc r α c t) Ξ f = 0) ∨
        (d = 0 ∧ ((¬ ∃ β p, Wants w.1.col (plc r α c t) Ξ β p i) ∨ Before w.1.col (plc r α c t) Ξ i))) := by
  obtain ⟨-, -, hT⟩ := S.duo.look hl
  rcases foll_go (S.team h1 h2.le) S.duo.even hi hT (fun β p hp => (S.home t h1 h2.le β p hp).1) (S.near t h1 h2.le i hi).1
    (S.exact t h1 h2.le i) with h | ⟨β, d, b0, b1, hz, hd⟩
  · exact ⟨0, _, le_rfl, zero_le_one, by unfold gap; rw [h]; ring, .inl rfl⟩
  · exact ⟨β, d, b0, b1, by unfold gap at hz ⊢; rw [hz]; ring, .inr hd⟩

/-- **PAIR, the leader**: `g` is its caller, the other colour is present, and the caller of the other leader is `g` or never
calls into this direction. -/
theorem leadEnv {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g)
    (hpr : ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col l')
    (ho : ∀ f, Caller w.1.col (plc r α c s) b' l' f → f = g ∨ ∀ t, s ≤ t → t ≤ T →
      0 ≤ dir (plc r α c s) b' f * gap w.1.col (plc r α c t) Ξ f) (hsT : s ≤ T) :
    LeadEnv r l l' (fun t => gap w.1.col (plc r α c t) Ξ l) (fun t => gap w.1.col (tgt r α c t) Ξ l)
      (fun t => dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g) (Ξ - rowOf w.1.col Ξ l) s T := by
  have hcol : w.1.col g = w.1.col l := hg.2.1
  have hdir : ∀ {t}, s ≤ t → t ≤ T → ∀ {β f}, Foll w.1.n (plc r α c t f).1 → dir (plc r α c t) β f = dir (plc r α c s) β f := by
    intro t h1 h2 β f hf
    unfold dir; rw [S.same_own h1 h2 le_rfl hsT hf]
  have hrow : ∀ {f}, w.1.col f = w.1.col l → rowOf w.1.col Ξ f = rowOf w.1.col Ξ l := fun h => by unfold rowOf; rw [h]
  -- a complete call for `l` comes from `g`
  have full : ∀ {t}, s ≤ t → t ≤ T → ∀ f, Foll w.1.n (plc r α c t f).1 → Full w.1.col (plc r α c t) b Ξ f → f = g := by
    intro t h1 h2 f hf hfu
    have h4 := dir_full.1 hfu
    have hne : gap w.1.col (plc r α c t) Ξ f ≠ 0 := fun h => by rw [h, mul_zero] at h4; norm_num at h4
    have : ∃ β p, Leads (plc r α c t) β p ∧ Caller w.1.col (plc r α c t) β p f := by
      by_contra hcon
      push Not at hcon
      exact hne (S.rest t h1 h2 f hf hcon).1
    obtain ⟨β, p, hp, hc⟩ := this
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (S.team h1 h2).caller_one S.duo.even hp.1 hc (S.same_caller le_rfl hsT h1 h2 hg)
    · refine (ho f (S.same_caller h1 h2 le_rfl hsT hc)).resolve_right fun h => ?_
      have h5 := h t h1 h2
      rw [← hdir h1 h2 hf] at h5
      refine S.duo.ne ((S.team h1 h2).towards_one (S.duo.lead t).1 hp.1 hf (dir_towards.2 (by linarith)) (dir_towards.2 (lt_of_le_of_ne h5 fun h => ?_))
        (mul_self_pos.2 hne))
      rcases mul_eq_zero.1 h.symm with h | h
      · rcases dir_or (plc r α c t) β f with h' | h' <;> rw [h'] at h <;> norm_num at h
      · exact hne h
  refine ⟨?_, fun t h1 h2 hl => S.go hl, fun t h1 h2 hl => ?_, fun t h1 h2 hl => ?_⟩
  · have := rowOf_le w.1.col Ξ l
    linarith
  · obtain ⟨-, hx, hT⟩ := S.duo.look hl
    obtain ⟨a, ha, hI⟩ := S.view t h1 h2 b l (S.duo.lead t) hl
    have hhome := (S.home t h1 h2.le b l (S.duo.lead t)).1
    have hte := S.team h1 h2.le
    have top : (plc r α c t l).2 ≤ Ξ := by
      rcases home_place hte (fun f hf => S.lead_ne h1 h2.le (S.duo.lead t) hf) hI (S.duo.lead t) hhome with
        ⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, -, h⟩
      · rw [h]; exact Service.row_card_le _ _
      · exact h.le
      · exact h
      · exact h
    refine ⟨by simp only [hx], by unfold gap; linarith, ?_⟩
    obtain ⟨f₁, hf₁⟩ := S.exact t h1 h2.le l
    obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := lead_go hte S.duo.even (S.duo.lead t) hT (S.no_home h1 h2.le) (S.no_wait h1 h2.le)
      (fun β p hp => S.inside h1 h2.le hp) ha hI ⟨f₁, hf₁.2.1, hf₁.2.2.1⟩
    refine ⟨zt.2 - rowOf w.1.col Ξ l, β, b0, b1, gap_way hz, ?_⟩
    have fg := S.same_foll le_rfl hsT h1 h2.le hg.1
    rcases hc with ⟨h | ⟨β', p', hp', hne, hab⟩, -⟩ | ⟨-, -, ⟨f, hf, hfu, h⟩ | ⟨hno, h⟩⟩
    · exact absurd hhome h
    · rcases S.duo.third hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · obtain ⟨f, hf, hfc⟩ := hpr
        exact absurd hfc (hab f (S.same_foll le_rfl hsT h1 h2.le hf))
    · obtain rfl := full h1 h2.le f hf hfu
      refine .inl ⟨by rw [← hdir h1 h2.le hf]; exact dir_full.1 hfu, ?_⟩
      rw [h, hrow hcol, sub_self]
    · refine .inr ⟨fun hu => hno ⟨g, fg, dir_full.2 (by rw [hdir h1 h2.le fg]; exact hu)⟩, ?_⟩
      rcases h with ⟨rfl, -⟩ | ⟨h, hk⟩
      · exact ⟨.inl rfl, fun _ => rfl⟩
      · exact ⟨.inr (by rw [h]), fun h0 => absurd (sub_eq_zero.1 h0)
          (hk _ (rk_pos (mem_palette w.1.col l)) (rk_le _ _))⟩
  · obtain ⟨a, ha, hI⟩ := S.view t h1 h2 b' l' (S.duo.lead' t) hl
    have hhome := (S.home t h1 h2.le b l (S.duo.lead t)).1
    have hte := S.team h1 h2.le
    have hll : l ≠ l' := fun h => S.duo.ne (hte.lead_base (S.duo.lead t) (h ▸ S.duo.lead' t))
    have hne := fun f (hf : Foll w.1.n (plc r α c t f).1) => S.lead_ne h1 h2.le (S.duo.lead' t) hf
    have fg := S.same_foll le_rfl hsT h1 h2.le hg.1
    rcases home_place hte hne hI (S.duo.lead t) hhome with ⟨h, -⟩ | h | ⟨h, -, f, hf, hfc, hC, hq⟩ | ⟨h, -⟩
    · rw [ite_eq_right hll] at h
      exact .inl (sub_eq_zero.2 h)
    · exact .inr (.inl (by unfold gap; rw [h]))
    · rw [ite_eq_right (hne f hf)] at hC hq
      rw [ite_eq_right hll] at h
      have hq : |gap w.1.col (plc r α c t) Ξ f| = 1 / 4 := hq
      have hto := dir_towards.1 hC.2.2
      have hfull : dir (plc r α c t) b f * gap w.1.col (plc r α c t) Ξ f = 1 / 4 := by
        rcases dir_or (plc r α c t) b f with h' | h' <;> rw [h'] at hto ⊢
        · rw [abs_of_neg (by linarith)] at hq; linarith
        · rw [abs_of_pos (by linarith)] at hq; linarith
      obtain rfl := full h1 h2.le f hf (dir_full.2 hfull)
      exact .inr (.inr ⟨by rw [← hdir h1 h2.le hf]; exact hfull, sub_nonneg.2 h⟩)
    · exfalso
      have := h g fg
      rw [ite_eq_right (hne g fg), ite_eq_right hll] at this
      exact this hcol

/-- **PAIR, the caller**: `g` calls `l` while `l` is not on its row, if no leader of an earlier colour is off its row and `g`
does not prefer the other leader. -/
theorem callEnv {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g) (hsT : s ≤ T)
    (hB : ∀ t, s ≤ t → t < T → gap w.1.col (plc r α c t) Ξ l ≠ 0 → ¬ Before w.1.col (plc r α c t) Ξ g)
    (hW : ∀ t, s ≤ t → t < T → ∀ β p, Wants w.1.col (plc r α c t) Ξ β p g →
      gap w.1.col (plc r α c t) Ξ l ≠ 0 ∧ (Own b (plc r α c s g).1 ∨ p = l)) :
    CallEnv r g (fun t => gap w.1.col (plc r α c t) Ξ l) (fun t => dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g)
      (fun t => dir (plc r α c s) b g * gap w.1.col (tgt r α c t) Ξ g) s T := by
  have bound : ∀ {v : ℝ}, |v| ≤ 1 / 4 → dir (plc r α c s) b g * v ≤ 1 / 4 := fun {v} h => by
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases dir_or (plc r α c s) b g with h' | h' <;> rw [h'] <;> linarith
  refine ⟨fun t h1 h2 => bound (S.near t h1 h2 g (S.same_foll le_rfl hsT h1 h2 hg.1)).2, fun t h1 h2 hl => ?_, fun t h1 h2 hl => ?_⟩
  · obtain ⟨β, b0, b1, x1, x2⟩ := S.go hl
    exact ⟨β, b0, b1, by rw [x1]; ring, by rw [x2]⟩
  have fg := S.same_foll le_rfl hsT h1 h2.le hg.1
  have hx := (S.duo.look hl).2.1
  have hu := bound (S.near t h1 h2.le g fg).1
  have own : ∀ β, (Own β (plc r α c t g).1 ↔ Own β (plc r α c s g).1) := fun β => by rw [S.same_own h1 h2.le le_rfl hsT fg]
  obtain ⟨β, d, b0, b1, hy, hd⟩ := S.foll_look h1 h2 hl fg
  have ey : dir (plc r α c s) b g * gap w.1.col (tgt r α c (t + 1)) Ξ g = dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g +
      β * (dir (plc r α c s) b g * d - dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g) := by rw [hy]; ring
  refine ⟨by simp only [hx], fun h0 => ?_, fun h0 => ?_⟩
  · have h0 : gap w.1.col (plc r α c t) Ξ l ≠ 0 := h0
    have want : Wants w.1.col (plc r α c t) Ξ b l g := ⟨S.duo.lead t, S.same_caller le_rfl hsT h1 h2.le hg, h0⟩
    show _ ≤ dir (plc r α c s) b g * gap w.1.col (tgt r α c (t + 1)) Ξ g
    rw [ey]
    have goal : dir (plc r α c s) b g * d = 1 / 4 → dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g ≤
        dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g +
          β * (dir (plc r α c s) b g * d - dir (plc r α c s) b g * gap w.1.col (plc r α c t) Ξ g) := fun h => by
      rw [h]; nlinarith
    rcases hd with rfl | ⟨rfl, ⟨β', p, hw, ho⟩, -⟩ | ⟨rfl, -, hno, -⟩ | ⟨rfl, h | h⟩
    · linarith
    · refine goal ?_
      have hob : Own b (plc r α c s g).1 := by
        rcases (hW t h1 h2 β' p hw).2 with h | rfl
        · exact h
        · rw [(S.team h1 h2.le).lead_base (S.duo.lead t) hw.1]; exact (own _).1 ho
      unfold dir; rw [ite_eq_left hob]; norm_num
    · refine goal ?_
      unfold dir; rw [ite_eq_right fun h => hno b l want ((own b).2 h)]; norm_num
    · exact absurd ⟨b, l, want⟩ h
    · exact absurd h (hB t h1 h2 h0)
  · have h0 : gap w.1.col (plc r α c t) Ξ l = 0 := h0
    show Btw (dir (plc r α c s) b g * gap w.1.col (tgt r α c (t + 1)) Ξ g) _
    rw [ey]
    rcases hd with rfl | ⟨-, ⟨β', p, hw, -⟩, -⟩ | ⟨-, ⟨β', p, hw⟩, -⟩ | ⟨rfl, -⟩
    · rw [sub_self, mul_zero, add_zero]; exact Btw.self _
    · exact absurd h0 (hW t h1 h2 β' p hw).1
    · exact absurd h0 (hW t h1 h2 β' p hw).1
    · rw [mul_zero]; exact Btw.back b0 b1

end Stage

end envs

/-! ## Signs, silent callers, and the end -/

section ends

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {Ξ : ℝ} {s T : ℕ}

/-- The height of the place of robot `i` over its row at time `t`. -/
abbrev pgap (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) (i : Fin w.1.n) : ℝ := gap w.1.col (plc r α c t) Ξ i

/-- The height of the target of robot `i` over its row at time `t`. -/
abbrev tgap (r : SepERun (axesAt δ) program w.1 w.junk) (α c Ξ : ℝ) (t : ℕ) (i : Fin w.1.n) : ℝ := gap w.1.col (tgt r α c t) Ξ i

namespace Stage

variable (S : Stage r α c e b b' l l' Ξ s T)

include S

theorem dir_at {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {β : ℝ} {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) :
    dir (plc r α c t) β f = dir (plc r α c s) β f := by
  unfold dir; rw [S.same_own h1 h2 le_rfl (h1.trans h2) hf]

theorem still {t : ℕ} {i : Fin w.1.n} (h : r.Looks t i) (j : Fin w.1.n) : pgap r α c Ξ (t + 1) j = pgap r α c Ξ t j := by
  unfold pgap; rw [(S.duo.look h).2.1]

/-- **The sign of a call is right after two epochs**: `g` calls only `l`, and its place and target are on the side towards
`l`. -/
theorem signs {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g) (solo : ¬ Caller w.1.col (plc r α c s) b' l' g) {s' : ℕ}
    (hE : r.EpochsBetween 2 s s') (hT : s' ≤ T) : ∀ t, s' ≤ t → t ≤ T →
      0 ≤ dir (plc r α c s) b g * pgap r α c Ξ t g ∧ 0 ≤ dir (plc r α c s) b g * tgap r α c Ξ t g := by
  obtain ⟨a₁, E₁, a₂, E₂, h⟩ := hE
  have h : a₂ ≤ s' := h
  have e1 := E₁.1
  have e2 := E₂.1
  have hsT : s ≤ T := by omega
  have solo' : ∀ {t}, s ≤ t → t ≤ T → ∀ {β p}, Leads (plc r α c t) β p → Caller w.1.col (plc r α c t) β p g → β = b ∧ p = l := by
    intro t h1 h2 β p hp hc
    rcases S.duo.third hp with h | ⟨rfl, rfl⟩
    · exact h
    · exact absurd (S.same_caller h1 h2 le_rfl hsT hc) solo
  have p1 := settle (P := fun t => 0 ≤ dir (plc r α c s) b g * tgap r α c Ξ t g ∨
      dir (plc r α c s) b g * pgap r α c Ξ t g ≤ dir (plc r α c s) b g * tgap r α c Ξ t g) (T := T) E₁ g (by omega)
    fun t h1 h2 hP => by
      by_cases hl : r.Looks t g
      · have fg := S.same_foll le_rfl hsT h1 h2.le hg.1
        obtain ⟨β, d, b0, b1, hy, hd⟩ := S.foll_look h1 h2 hl fg
        have hx := S.still hl g
        have ey : dir (plc r α c s) b g * tgap r α c Ξ (t + 1) g = dir (plc r α c s) b g * pgap r α c Ξ t g +
            β * (dir (plc r α c s) b g * d - dir (plc r α c s) b g * pgap r α c Ξ t g) := by
          unfold tgap; rw [hy]; ring
        rw [hx, ey]
        have goal : 0 ≤ dir (plc r α c s) b g * d → 0 ≤ dir (plc r α c s) b g * pgap r α c Ξ t g +
            β * (dir (plc r α c s) b g * d - dir (plc r α c s) b g * pgap r α c Ξ t g) ∨
            dir (plc r α c s) b g * pgap r α c Ξ t g ≤ dir (plc r α c s) b g * pgap r α c Ξ t g +
              β * (dir (plc r α c s) b g * d - dir (plc r α c s) b g * pgap r α c Ξ t g) := fun h => by
          rcases le_total 0 (dir (plc r α c s) b g * pgap r α c Ξ t g) with h' | h'
          · exact .inl (le_mix b0 b1 h' h)
          · exact .inr (by nlinarith)
        rcases hd with rfl | ⟨rfl, ⟨β', p, hw, ho⟩, -⟩ | ⟨rfl, ⟨β', p, hw⟩, hno, -⟩ | ⟨rfl, -⟩
        · exact .inr (by rw [sub_self, mul_zero, add_zero])
        · obtain ⟨rfl, rfl⟩ := solo' h1 h2.le hw.1 hw.2.1
          refine goal ?_
          rw [← S.dir_at h1 h2.le fg]; unfold dir; rw [ite_eq_left ho]; norm_num
        · obtain ⟨rfl, rfl⟩ := solo' h1 h2.le hw.1 hw.2.1
          refine goal ?_
          rw [← S.dir_at h1 h2.le fg]; unfold dir; rw [ite_eq_right (hno _ _ hw)]; norm_num
        · exact goal (by rw [mul_zero])
      · obtain ⟨β, b0, b1, x1, x2⟩ := S.go hl
        have hP := hP.resolve_right hl
        unfold pgap tgap at hP ⊢
        rw [x1, x2]
        refine hP.imp id fun hP => ?_
        nlinarith
  refine fun t h1 h2 => settle (P := fun t => 0 ≤ dir (plc r α c s) b g * pgap r α c Ξ t g ∧
    0 ≤ dir (plc r α c s) b g * tgap r α c Ξ t g) (T := T) E₂ l (by omega) (fun t h1 h2 hP => ?_) t (by omega) h2
  have hx : 0 ≤ dir (plc r α c s) b g * pgap r α c Ξ (t + 1) g := by
    by_cases hl : r.Looks t l
    · rw [S.still hl g]
      have h1' : s ≤ t := by omega
      have fg := S.same_foll le_rfl hsT h1' h2.le hg.1
      by_cases h0 : pgap r α c Ξ t g = 0
      · rw [h0, mul_zero]
      obtain ⟨-, ⟨β, p, hp, hto, hc⟩, -⟩ := S.off_view h1' h2 (S.duo.lead t) hl fg h0
      have : β = b := by
        by_cases hpl : p = l
        · exact (S.team h1' h2.le).lead_base hp (hpl ▸ S.duo.lead t)
        · exact (solo' h1' h2.le hp (hc hpl)).1
      subst this
      rw [← S.dir_at h1' h2.le fg]
      exact (dir_towards.1 hto).le
    · obtain ⟨hP1, hP2⟩ := hP.resolve_right hl
      by_cases hl' : r.Looks t g
      · rw [S.still hl' g]; exact hP1
      · obtain ⟨β, b0, b1, x1, -⟩ := S.go hl'
        unfold pgap at hP1 ⊢; unfold tgap at hP2
        rw [x1]
        have := le_mix b0 b1 hP1 hP2
        calc _ ≤ _ := this
          _ = _ := by ring
  refine ⟨hx, ?_⟩
  rcases p1 (t + 1) (by omega) (by omega) with h | h
  · exact h
  · exact hx.trans h

/-- **A silent caller**: `g` looks only while a call is not its turn, and whenever `q` looks, `g` is on its row.  Then `g`
rests on its row after two epochs. -/
theorem hush {g q : Fin w.1.n} (hg : Foll w.1.n (plc r α c s g).1)
    (hb : ∀ t, s ≤ t → t < T → Before w.1.col (plc r α c t) Ξ g ∨
      ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f ≠ w.1.col g ∧ pgap r α c Ξ t f ≠ 0)
    (hq : ∀ t, s ≤ t → t < T → r.Looks t q → pgap r α c Ξ t g = 0) {s' : ℕ}
    (hE : r.EpochsBetween 2 s s') (hT : s' ≤ T) : ∀ t, s' ≤ t → t ≤ T → pgap r α c Ξ t g = 0 ∧ tgap r α c Ξ t g = 0 := by
  obtain ⟨a₁, E₁, a₂, E₂, h⟩ := hE
  have h : a₂ ≤ s' := h
  have e1 := E₁.1
  have e2 := E₂.1
  have hsT : s ≤ T := by omega
  have p1 := settle (P := fun t => Btw (tgap r α c Ξ t g) (pgap r α c Ξ t g)) (T := T) E₁ g (by omega) fun t h1 h2 hP => by
    by_cases hl : r.Looks t g
    · have fg := S.same_foll le_rfl hsT h1 h2.le hg
      obtain ⟨β, d, b0, b1, hy, hd⟩ := S.foll_look h1 h2 hl fg
      have no : (¬ Before w.1.col (plc r α c t) Ξ g ∧
          ∀ f, Foll w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col g → gap w.1.col (plc r α c t) Ξ f = 0) → False := by
        rintro ⟨h3, h4⟩
        rcases hb t h1 h2 with h | ⟨f, hf, hc, h0⟩
        · exact h3 h
        · exact h0 (h4 f hf hc)
      rw [S.still hl g]
      show Btw (gap w.1.col (tgt r α c (t + 1)) Ξ g) _
      rw [hy]
      rcases hd with rfl | ⟨-, -, h3⟩ | ⟨-, -, -, h3⟩ | ⟨rfl, -⟩
      · rw [sub_self, mul_zero, add_zero]; exact Btw.self _
      · exact (no h3).elim
      · exact (no h3).elim
      · exact Btw.back b0 b1
    · obtain ⟨β, b0, b1, x1, x2⟩ := S.go hl
      unfold pgap tgap at hP ⊢
      rw [x1, x2]
      exact (hP.resolve_right hl).mix b0 b1
  refine fun t h1 h2 => settle (P := fun t => pgap r α c Ξ t g = 0 ∧ tgap r α c Ξ t g = 0) (T := T) E₂ q (by omega)
    (fun t h1 h2 hP => ?_) t (by omega) h2
  have hx : pgap r α c Ξ (t + 1) g = 0 := by
    by_cases hl : r.Looks t q
    · rw [S.still hl g]; exact hq t (by omega) h2 hl
    · obtain ⟨hP1, hP2⟩ := hP.resolve_right hl
      by_cases hl' : r.Looks t g
      · rw [S.still hl' g]; exact hP1
      · obtain ⟨β, b0, b1, x1, -⟩ := S.go hl'
        unfold pgap at hP1 ⊢; unfold tgap at hP2
        rw [x1, hP1, hP2]; ring
  exact ⟨hx, (p1 (t + 1) (by omega) (by omega)).zero hx⟩

/-- **The end**: the conditions of `Finish`, by heights over the rows, give a clean state. -/
theorem isOver {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T)
    (hpr : ∀ β p, Leads (plc r α c t) β p → ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = w.1.col p)
    (hlead : ∀ β p, Leads (plc r α c t) β p → (pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0) ∨
      (pgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p ∧ tgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p) ∨
      ((0 ≤ tgap r α c Ξ t p ∧ tgap r α c Ξ t p ≤ pgap r α c Ξ t p ∧ pgap r α c Ξ t p ≤ Ξ - rowOf w.1.col Ξ p) ∧
        ∃ f, Caller w.1.col (plc r α c t) β p f ∧ dir (plc r α c t) β f * pgap r α c Ξ t f = 1 / 4 ∧
          dir (plc r α c t) β f * tgap r α c Ξ t f = 1 / 4))
    (hback : ∀ f, Foll w.1.n (plc r α c t f).1 → pgap r α c Ξ t f ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧
      Caller w.1.col (plc r α c t) β p f ∧ 0 < dir (plc r α c t) β f * pgap r α c Ξ t f ∧
        (pgap r α c Ξ t f * tgap r α c Ξ t f < pgap r α c Ξ t f ^ 2 → pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0))
    (hout : ∀ f, Foll w.1.n (plc r α c t f).1 → tgap r α c Ξ t f ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧
      Caller w.1.col (plc r α c t) β p f ∧ 0 < dir (plc r α c t) β f * tgap r α c Ξ t f ∧
        (pgap r α c Ξ t f * tgap r α c Ξ t f < tgap r α c Ξ t f ^ 2 →
          pgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p ∧ tgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p))
    (hown : ∀ f, Foll w.1.n (plc r α c t f).1 → (0 < pgap r α c Ξ t f ∨ 0 < tgap r α c Ξ t f) → ∀ β p, Leads (plc r α c t) β p →
      Own β (plc r α c t f).1 → Caller w.1.col (plc r α c t) β p f → pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0)
    (hord : ∀ f, Foll w.1.n (plc r α c t f).1 → (pgap r α c Ξ t f ≠ 0 ∨ tgap r α c Ξ t f ≠ 0) →
      (∀ f', Foll w.1.n (plc r α c t f').1 → (pgap r α c Ξ t f' ≠ 0 ∨ tgap r α c Ξ t f' ≠ 0) → w.1.col f' = w.1.col f) ∧
      ∀ β p, Leads (plc r α c t) β p → (w.1.col p < w.1.col f → pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0) ∧
        (w.1.col f < w.1.col p → (pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0) ∨
          (pgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p ∧ tgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p))) :
    Over r α c t := by
  have hte := S.team h1 h2
  have done : ∀ {β p}, Leads (plc r α c t) β p → pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0 →
      LeadDone w.1.col (plc r α c t) (tgt r α c t) Ξ β p := fun {β p} hp h => by
    obtain ⟨x1, y1⟩ := S.home t h1 h2 β p hp
    have x2 := sub_eq_zero.1 h.1
    have y2 := sub_eq_zero.1 h.2
    exact ⟨hpr β p hp, Prod.ext x1 x2, Prod.ext (y1.trans x1.symm) (y2.trans x2.symm)⟩
  have waits : ∀ {β p}, Leads (plc r α c t) β p → pgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p ∧
      tgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p → LeadWaits (plc r α c t) (tgt r α c t) Ξ β p := fun {β p} hp h => by
    obtain ⟨x1, y1⟩ := S.home t h1 h2 β p hp
    have x2 := sub_left_inj.1 h.1
    have y2 := sub_left_inj.1 h.2
    exact ⟨Prod.ext x1 x2, Prod.ext (y1.trans x1.symm) (y2.trans x2.symm)⟩
  have colu : ∀ f, Foll w.1.n (plc r α c t f).1 → (tgt r α c t f).1 = (plc r α c t f).1 := fun f hf => by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => hte.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c t) e := fun j => ((S.duo.stay t).2 j).2
    rw [Settle.inner_at S.duo.n5 hc (Settle.same_inner S.duo.n5 (S.duo.cells t) hc hi), Settle.inner_at S.duo.n5 (S.duo.cells t) hi]
  have hto : ∀ {β f v}, Towards (plc r α c t) β f v ↔ 0 < dir (plc r α c t) β f * v := by
    intro β f v
    unfold Towards dir
    split_ifs with h
    · simp only [h, and_true, not_true, and_false, or_false]
      constructor <;> intro h <;> linarith
    · simp only [h, and_false, not_false_eq_true, and_true, false_or, one_mul]
  have hF : Finish w.1.col (plc r α c t) (tgt r α c t) Ξ := by
    refine ⟨fun f hf => ⟨colu f hf, S.near t h1 h2 f hf⟩, fun f hf h0 => ?_, fun f hf h0 => ?_, fun f hf h0 β p hp ho hc => ?_,
      fun β p hp => ?_, fun f hf h0 => ?_⟩
    · obtain ⟨β, p, hp, hc, h3, h4⟩ := hback f hf h0
      exact ⟨β, p, hp, hc, hto.2 h3, fun h => done hp (h4 h)⟩
    · obtain ⟨β, p, hp, hc, h3, h4⟩ := hout f hf h0
      exact ⟨β, p, hp, hc, hto.2 h3, fun h => .inr (waits hp (h4 h))⟩
    · exact done hp (hown f hf h0 β p hp ho hc)
    · rcases hlead β p hp with h | h | ⟨⟨h3, h4, h5⟩, f, hc, h6, h7⟩
      · exact .inl (done hp h)
      · exact .inr (.inl (waits hp h))
      · obtain ⟨x1, y1⟩ := S.home t h1 h2 β p hp
        unfold tgap at h3 h4; unfold pgap at h4 h5; unfold gap at h3 h4 h5
        have h8 : gap w.1.col (tgt r α c t) Ξ f = gap w.1.col (plc r α c t) Ξ f := by
          rcases dir_or (plc r α c t) β f with h | h <;> rw [h] at h6 h7 <;> unfold pgap at h6 <;> unfold tgap at h7 <;> linarith
        refine .inr (.inr (.inl ⟨x1, y1, by linarith, by linarith, by linarith, f, hc, ?_, ?_, hto.2 (by rw [h6]; norm_num)⟩))
        · exact Prod.ext (colu f hc.1) (sub_left_inj.1 h8)
        · unfold pgap at h6
          rcases dir_or (plc r α c t) β f with h | h <;> rw [h] at h6
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
    · obtain ⟨h3, h4⟩ := hord f hf h0
      exact ⟨h3, fun β p hp => ⟨fun h => done hp ((h4 β p hp).1 h), fun h => ((h4 β p hp).2 h).symm.imp (waits hp) (done hp)⟩⟩
  refine .inl ((Service.clean_iff S.duo.n5 S.duo.two w.2.2.2).2 ⟨(S.duo.stay t).framed, fun β p hp => hte.lead_near hp, Ξ,
    .inr hF, fun β p hp hab => ?_⟩)
  obtain ⟨f, hf, hc⟩ := hpr β p hp
  exact absurd hc (hab f hf)

end Stage

end ends

/-! ## The cases -/

section cases

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {Ξ : ℝ} {s T : ℕ}

theorem Fixed.lead {X Y u v H : ℝ} (h : Fixed X Y u v H) : (X = 0 ∧ Y = 0) ∨ (X = H ∧ Y = H) ∨
    ((0 ≤ Y ∧ Y ≤ X ∧ X ≤ H) ∧ u = 1 / 4 ∧ v = 1 / 4) := by
  rcases h with ⟨h1, h2, -⟩ | ⟨-, -, h3, h4 | h4⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr (.inl h4)
  · exact .inr (.inr ⟨h3, h4⟩)

theorem Fixed.back {X Y u v H : ℝ} (h : Fixed X Y u v H) (hu : 0 ≤ u) (hp : u * v < u ^ 2) : X = 0 ∧ Y = 0 := by
  rcases h with ⟨h1, h2, -⟩ | ⟨-, h2, -⟩
  · exact ⟨h1, h2⟩
  · nlinarith

theorem Fixed.out {X Y u v H : ℝ} (h : Fixed X Y u v H) (hv : 0 < v) (hp : u * v < v ^ 2) : X = H ∧ Y = H := by
  rcases h with ⟨-, -, h3 | h3⟩ | ⟨-, -, -, h4 | h4⟩
  · nlinarith [h3.1, h3.2]
  · linarith [h3.2]
  · exact h4
  · rw [h4.1, h4.2] at hp; norm_num at hp

theorem dir_mul {n : ℕ} (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) (A B : ℝ) : dir x b g * A * (dir x b g * B) = A * B := by
  rcases dir_or x b g with h | h <;> rw [h] <;> ring

theorem dir_sq {n : ℕ} (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) (A : ℝ) : (dir x b g * A) ^ 2 = A ^ 2 := by
  rcases dir_or x b g with h | h <;> rw [h] <;> ring

theorem dir_pos {n : ℕ} {x : Fin n → ℝ × ℝ} {b : ℝ} {g : Fin n} {A : ℝ} (h : 0 ≤ dir x b g * A) (hA : A ≠ 0) :
    0 < dir x b g * A := by
  refine lt_of_le_of_ne h fun h' => ?_
  rcases dir_or x b g with h1 | h1 <;> rw [h1] at h' <;> exact hA (by linarith)

namespace Stage

variable (S : Stage r α c e b b' l l' Ξ s T)

include S

theorem signs_at {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g) (solo : ¬ Caller w.1.col (plc r α c s) b' l' g) {s' : ℕ}
    (hE : r.EpochsBetween 2 s s') (hT : s' ≤ T) : ∀ t, s' ≤ t → t ≤ T →
      0 ≤ dir (plc r α c t) b g * pgap r α c Ξ t g ∧ 0 ≤ dir (plc r α c t) b g * tgap r α c Ξ t g := fun t h1 h2 => by
  have h0 := epochs_le hE
  have h1' : s ≤ t := h0.trans h1
  rw [S.dir_at h1' h2 (S.same_foll le_rfl (h1'.trans h2) h1' h2 hg.1)]
  exact S.signs hg solo hE hT t h1 h2

theorem lead_at {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g)
    (hpr : ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col l')
    (ho : ∀ f, Caller w.1.col (plc r α c s) b' l' f → f = g ∨ ∀ t, s ≤ t → t ≤ T →
      0 ≤ dir (plc r α c t) b' f * pgap r α c Ξ t f) (hsT : s ≤ T) :
    LeadEnv r l l' (fun t => pgap r α c Ξ t l) (fun t => tgap r α c Ξ t l)
      (fun t => dir (plc r α c s) b g * pgap r α c Ξ t g) (Ξ - rowOf w.1.col Ξ l) s T :=
  S.leadEnv hg hpr (fun f hf => (ho f hf).imp id fun h t h1 h2 => by
    rw [← S.dir_at h1 h2 (S.same_foll le_rfl hsT h1 h2 hf.1)]; exact h t h1 h2) hsT

theorem pair_at {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g)
    (hpr : ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col l')
    (ho : ∀ f, Caller w.1.col (plc r α c s) b' l' f → f = g ∨ ∀ t, s ≤ t → t ≤ T →
      0 ≤ dir (plc r α c t) b' f * pgap r α c Ξ t f)
    (hB : ∀ t, s ≤ t → t < T → pgap r α c Ξ t l ≠ 0 → ¬ Before w.1.col (plc r α c t) Ξ g)
    (hW : ∀ t, s ≤ t → t < T → ∀ β p, Wants w.1.col (plc r α c t) Ξ β p g →
      pgap r α c Ξ t l ≠ 0 ∧ (Own b (plc r α c s g).1 ∨ p = l)) {s' : ℕ} (hE : r.EpochsBetween 8 s s') (hT : s' ≤ T) :
    ∀ t, s' ≤ t → t ≤ T → Fixed (pgap r α c Ξ t l) (tgap r α c Ξ t l) (dir (plc r α c t) b g * pgap r α c Ξ t g)
      (dir (plc r α c t) b g * tgap r α c Ξ t g) (Ξ - rowOf w.1.col Ξ l) := fun t h1 h2 => by
  have h0 := epochs_le hE
  have h1' : s ≤ t := h0.trans h1
  rw [S.dir_at h1' h2 (S.same_foll le_rfl (h1'.trans h2) h1' h2 hg.1)]
  exact (S.lead_at hg hpr ho (h0.trans hT)).pair (S.callEnv hg (h0.trans hT) hB hW) hE hT t h1 h2

theorem quiet_at {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g)
    (hpr : ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col l')
    (ho : ∀ f, Caller w.1.col (plc r α c s) b' l' f → f = g ∨ ∀ t, s ≤ t → t ≤ T →
      0 ≤ dir (plc r α c t) b' f * pgap r α c Ξ t f)
    (hu : ∀ t, s ≤ t → t < T → dir (plc r α c t) b g * pgap r α c Ξ t g ≠ 1 / 4) {s' : ℕ} (hE : r.EpochsBetween 8 s s')
    (hT : s' ≤ T) : ∀ t, s' ≤ t → t ≤ T → (pgap r α c Ξ t l = 0 ∧ tgap r α c Ξ t l = 0) ∨
      (pgap r α c Ξ t l = Ξ - rowOf w.1.col Ξ l ∧ tgap r α c Ξ t l = Ξ - rowOf w.1.col Ξ l) := by
  have h0 := epochs_le hE
  refine (S.lead_at hg hpr ho (h0.trans hT)).quiet (fun t h1 h2 => ?_) hE hT
  rw [← S.dir_at h1 h2.le (S.same_foll le_rfl (h0.trans hT) h1 h2.le hg.1)]
  exact hu t h1 h2

/-- Who is off its row, place or target, is the closest follower of the colour of a leader. -/
theorem off_caller {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (h : pgap r α c Ξ t f ≠ 0 ∨ tgap r α c Ξ t f ≠ 0) :
    Caller w.1.col (plc r α c t) b l f ∨ Caller w.1.col (plc r α c t) b' l' f := by
  by_contra hcon
  push Not at hcon
  have := S.rest t h1 h2 f hf fun β p hp hc => by
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcon.1 hc
    · exact hcon.2 hc
  rcases h with h | h
  · exact h this.1
  · exact h this.2

theorem lead_ll : l ≠ l' := fun h => S.duo.ne
  (wide_unique S.duo.n5 (S.duo.lead 0).1 (S.duo.lead' 0).1 (S.duo.lead 0).2 (h ▸ (S.duo.lead' 0).2))

/-- **The end with two callers.** -/
theorem over_two {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {g g' : Fin w.1.n} (hg : Caller w.1.col (plc r α c t) b l g)
    (hg' : Caller w.1.col (plc r α c t) b' l' g') (hne : g ≠ g')
    (F : Fixed (pgap r α c Ξ t l) (tgap r α c Ξ t l) (dir (plc r α c t) b g * pgap r α c Ξ t g)
      (dir (plc r α c t) b g * tgap r α c Ξ t g) (Ξ - rowOf w.1.col Ξ l))
    (F' : Fixed (pgap r α c Ξ t l') (tgap r α c Ξ t l') (dir (plc r α c t) b' g' * pgap r α c Ξ t g')
      (dir (plc r α c t) b' g' * tgap r α c Ξ t g') (Ξ - rowOf w.1.col Ξ l'))
    (sg : 0 ≤ dir (plc r α c t) b g * pgap r α c Ξ t g ∧ 0 ≤ dir (plc r α c t) b g * tgap r α c Ξ t g)
    (sg' : 0 ≤ dir (plc r α c t) b' g' * pgap r α c Ξ t g' ∧ 0 ≤ dir (plc r α c t) b' g' * tgap r α c Ξ t g')
    (hc : w.1.col l = w.1.col l' ∨ (w.1.col l < w.1.col l' ∧
      (((pgap r α c Ξ t l = 0 ∧ tgap r α c Ξ t l = 0) ∧ pgap r α c Ξ t g = 0 ∧ tgap r α c Ξ t g = 0) ∨
        (pgap r α c Ξ t g' = 0 ∧ tgap r α c Ξ t g' = 0)))) : Over r α c t := by
  have hte := S.team h1 h2
  have who : ∀ f, Foll w.1.n (plc r α c t f).1 → (pgap r α c Ξ t f ≠ 0 ∨ tgap r α c Ξ t f ≠ 0) → f = g ∨ f = g' :=
    fun f hf h => (S.off_caller h1 h2 hf h).imp (fun h => hte.caller_one S.duo.even (S.duo.lead t).1 h hg)
      fun h => hte.caller_one S.duo.even (S.duo.lead' t).1 h hg'
  have L := S.duo.lead t
  have L' := S.duo.lead' t
  have back : ∀ {β p f}, Leads (plc r α c t) β p → Caller w.1.col (plc r α c t) β p f →
      Fixed (pgap r α c Ξ t p) (tgap r α c Ξ t p) (dir (plc r α c t) β f * pgap r α c Ξ t f)
        (dir (plc r α c t) β f * tgap r α c Ξ t f) (Ξ - rowOf w.1.col Ξ p) →
      0 ≤ dir (plc r α c t) β f * pgap r α c Ξ t f → pgap r α c Ξ t f ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧
      Caller w.1.col (plc r α c t) β p f ∧ 0 < dir (plc r α c t) β f * pgap r α c Ξ t f ∧
        (pgap r α c Ξ t f * tgap r α c Ξ t f < pgap r α c Ξ t f ^ 2 → pgap r α c Ξ t p = 0 ∧ tgap r α c Ξ t p = 0) :=
    fun {β p f} hp hc F hs h0 => ⟨β, p, hp, hc, dir_pos hs h0, fun h => F.back hs (by rw [dir_mul, dir_sq]; exact h)⟩
  have out : ∀ {β p f}, Leads (plc r α c t) β p → Caller w.1.col (plc r α c t) β p f →
      Fixed (pgap r α c Ξ t p) (tgap r α c Ξ t p) (dir (plc r α c t) β f * pgap r α c Ξ t f)
        (dir (plc r α c t) β f * tgap r α c Ξ t f) (Ξ - rowOf w.1.col Ξ p) →
      0 ≤ dir (plc r α c t) β f * tgap r α c Ξ t f → tgap r α c Ξ t f ≠ 0 → ∃ β p, Leads (plc r α c t) β p ∧
      Caller w.1.col (plc r α c t) β p f ∧ 0 < dir (plc r α c t) β f * tgap r α c Ξ t f ∧
        (pgap r α c Ξ t f * tgap r α c Ξ t f < tgap r α c Ξ t f ^ 2 →
          pgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p ∧ tgap r α c Ξ t p = Ξ - rowOf w.1.col Ξ p) :=
    fun {β p f} hp hc F hs h0 => ⟨β, p, hp, hc, dir_pos hs h0, fun h => F.out (dir_pos hs h0) (by rw [dir_mul, dir_sq]; exact h)⟩
  refine S.isOver h1 h2 (fun β p hp => ?_) (fun β p hp => ?_) (fun f hf h0 => ?_) (fun f hf h0 => ?_)
    (fun f hf h0 β p hp ho hcl => ?_) (fun f hf h0 => ?_)
  · rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, hg.1, hg.2.1⟩
    · exact ⟨g', hg'.1, hg'.2.1⟩
  · rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact F.lead.imp id fun h => h.imp id fun h => ⟨h.1, g, hg, h.2⟩
    · exact F'.lead.imp id fun h => h.imp id fun h => ⟨h.1, g', hg', h.2⟩
  · rcases who f hf (.inl h0) with rfl | rfl
    · exact back L hg F sg.1 h0
    · exact back L' hg' F' sg'.1 h0
  · rcases who f hf (.inr h0) with rfl | rfl
    · exact out L hg F sg.2 h0
    · exact out L' hg' F' sg'.2 h0
  · exfalso
    have : dir (plc r α c t) β f = -1 := by unfold dir; rw [ite_eq_left ho]
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := hte.caller_one S.duo.even hp.1 hcl hg
      rw [this] at sg
      rcases h0 with h0 | h0 <;> linarith [sg.1, sg.2]
    · obtain rfl := hte.caller_one S.duo.even hp.1 hcl hg'
      rw [this] at sg'
      rcases h0 with h0 | h0 <;> linarith [sg'.1, sg'.2]
  · have cg : w.1.col g = w.1.col l := hg.2.1
    have cg' : w.1.col g' = w.1.col l' := hg'.2.1
    have quiet' : pgap r α c Ξ t g' = 0 → (pgap r α c Ξ t l' = 0 ∧ tgap r α c Ξ t l' = 0) ∨
        (pgap r α c Ξ t l' = Ξ - rowOf w.1.col Ξ l' ∧ tgap r α c Ξ t l' = Ξ - rowOf w.1.col Ξ l') := fun h => by
      rcases F'.lead with h' | h' | ⟨-, h', -⟩
      · exact .inl h'
      · exact .inr h'
      · rw [h, mul_zero] at h'; norm_num at h'
    rcases hc with hc | ⟨hc, ⟨hl, z1, z2⟩ | ⟨z1, z2⟩⟩
    · have all : ∀ f, f = g ∨ f = g' → w.1.col f = w.1.col l := by
        rintro f (rfl | rfl)
        · exact cg
        · exact cg'.trans hc.symm
      have cf := all f (who f hf h0)
      refine ⟨fun f' hf' h' => (all f' (who f' hf' h')).trans cf.symm, fun β p hp => ?_⟩
      have cp : w.1.col p = w.1.col f := by
        rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact cf.symm
        · exact hc.symm.trans cf.symm
      exact ⟨fun h => absurd cp h.ne, fun h => absurd cp h.ne'⟩
    · have ng : ∀ f, Foll w.1.n (plc r α c t f).1 → (pgap r α c Ξ t f ≠ 0 ∨ tgap r α c Ξ t f ≠ 0) → f = g' := fun f hf h => by
        rcases who f hf h with rfl | h'
        · rcases h with h | h
          · exact absurd z1 h
          · exact absurd z2 h
        · exact h'
      obtain rfl := ng f hf h0
      refine ⟨fun f' hf' h' => by rw [ng f' hf' h'], fun β p hp => ?_⟩
      rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun _ => hl, fun h => absurd (h.trans hc) (by rw [cg']; exact lt_irrefl _)⟩
      · exact ⟨fun h => absurd cg' h.ne', fun h => absurd cg' h.ne⟩
    · have ng : ∀ f, Foll w.1.n (plc r α c t f).1 → (pgap r α c Ξ t f ≠ 0 ∨ tgap r α c Ξ t f ≠ 0) → f = g := fun f hf h => by
        rcases who f hf h with h' | rfl
        · exact h'
        · rcases h with h | h
          · exact absurd z1 h
          · exact absurd z2 h
      obtain rfl := ng f hf h0
      refine ⟨fun f' hf' h' => by rw [ng f' hf' h'], fun β p hp => ?_⟩
      rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨fun h => absurd cg h.ne', fun h => absurd cg h.ne⟩
      · exact ⟨fun h => absurd (h.trans_eq cg) hc.asymm, fun _ => quiet' z1⟩

/-- A state that no event can leave stays. -/
theorem zero_stays {i : Fin w.1.n} {t : ℕ} (h0 : pgap r α c Ξ t i = 0)
    (h : ∀ u, t ≤ u → u < T → pgap r α c Ξ u i = 0 → tgap r α c Ξ u i = 0) : ∀ u, t ≤ u → u ≤ T → pgap r α c Ξ u i = 0 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base => exact fun _ => h0
  | succ u hu ih =>
    intro hT
    have hx := ih (by omega)
    have hy := h u hu (by omega) hx
    by_cases hl : r.Looks u i
    · rw [S.still hl i, hx]
    · obtain ⟨β, -, -, x1, -⟩ := S.go hl
      unfold pgap at hx ⊢; unfold tgap at hy
      rw [x1, hx, hy]; ring

/-- **Two callers, equal colours.** -/
theorem two_same {g g' : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g) (hg' : Caller w.1.col (plc r α c s) b' l' g')
    (hne : g ≠ g') (hcol : w.1.col l = w.1.col l') {u : ℕ} (hE : r.EpochsBetween 10 s u) (hT : u ≤ T) : Over r α c u := by
  obtain ⟨a, E₁, E₂⟩ := epochs_add 2 (b := 8) hE
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  have hsT : s ≤ T := by omega
  have solo : ∀ {t}, s ≤ t → t ≤ T → ¬ Caller w.1.col (plc r α c t) b' l' g := fun h1 h2 h =>
    hne ((S.team h1 h2).caller_one S.duo.even (S.duo.lead' 0).1 h (S.same_caller le_rfl hsT h1 h2 hg'))
  have solo' : ∀ {t}, s ≤ t → t ≤ T → ¬ Caller w.1.col (plc r α c t) b l g' := fun h1 h2 h =>
    hne ((S.team h1 h2).caller_one S.duo.even (S.duo.lead 0).1 (S.same_caller le_rfl hsT h1 h2 hg) h)
  have G := S.signs_at hg (solo le_rfl hsT) E₁ (e2.trans hT)
  have G' := S.symm.signs_at hg' (solo' le_rfl hsT) E₁ (e2.trans hT)
  have S₁ := S.mono e1 le_rfl
  have ca := S.same_caller le_rfl hsT e1 (e2.trans hT) hg
  have ca' := S.same_caller le_rfl hsT e1 (e2.trans hT) hg'
  have noB : ∀ {t} {f : Fin w.1.n}, w.1.col f = w.1.col l → ¬ Before w.1.col (plc r α c t) Ξ f := by
    rintro t f hf ⟨β, p, hp, hlt, -⟩
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlt.ne hf.symm
    · exact hlt.ne (hcol.symm.trans hf.symm)
  have F := S₁.pair_at ca ⟨g', ca'.1, ca'.2.1⟩ (fun f hf => .inr fun t h1 h2 => by
      obtain rfl := (S.team e1 (e2.trans hT)).caller_one S.duo.even (S.duo.lead' 0).1 hf ca'
      exact (G' t h1 h2).1) (fun t _ _ _ => noB hg.2.1) (fun t h1 h2 β p hw => by
      rcases S.duo.third hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hw.2.2, .inr rfl⟩
      · exact absurd hw.2.1 (solo (e1.trans h1) h2.le)) E₂ hT u le_rfl hT
  have F' := S₁.symm.pair_at ca' ⟨g, ca.1, ca.2.1⟩ (fun f hf => .inr fun t h1 h2 => by
      obtain rfl := (S.team e1 (e2.trans hT)).caller_one S.duo.even (S.duo.lead 0).1 hf ca
      exact (G t h1 h2).1) (fun t _ _ _ => noB (hg'.2.1.trans hcol.symm)) (fun t h1 h2 β p hw => by
      rcases S.duo.third hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hw.2.1 (solo' (e1.trans h1) h2.le)
      · exact ⟨hw.2.2, .inr rfl⟩) E₂ hT u le_rfl hT
  have h1 : s ≤ u := e1.trans e2
  exact S.over_two h1 hT (S.same_caller le_rfl hsT h1 hT hg) (S.same_caller le_rfl hsT h1 hT hg') hne F F' (G u e2 hT) (G' u e2 hT)
    (.inl hcol)

/-- **Two callers, the colour of `l` first.** -/
theorem two_diff {g g' : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g) (hg' : Caller w.1.col (plc r α c s) b' l' g')
    (hcol : w.1.col l < w.1.col l') {u : ℕ} (hE : r.EpochsBetween 38 s u) (hT : u ≤ T) : ∃ t ≤ T, Over r α c t := by
  have cg : w.1.col g = w.1.col l := hg.2.1
  have cg' : w.1.col g' = w.1.col l' := hg'.2.1
  have hne : g ≠ g' := fun h => hcol.ne (by rw [← cg, ← cg', h])
  obtain ⟨a, E₁, E₂⟩ := epochs_add 2 (b := 36) hE
  obtain ⟨d, E₂, E₃⟩ := epochs_add 8 (b := 28) E₂
  obtain ⟨p₁, E₃, E₄⟩ := epochs_add 10 (b := 18) E₃
  obtain ⟨p₂, E₄, E₅⟩ := epochs_add 10 (b := 8) E₄
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  have e3 := epochs_le E₃
  have e4 := epochs_le E₄
  have e5 := epochs_le E₅
  have hsT : s ≤ T := by omega
  have solo : ∀ {t}, s ≤ t → t ≤ T → ¬ Caller w.1.col (plc r α c t) b' l' g := fun _ _ h => hcol.ne (cg.symm.trans h.2.1)
  have solo' : ∀ {t}, s ≤ t → t ≤ T → ¬ Caller w.1.col (plc r α c t) b l g' := fun _ _ h => hcol.ne (h.2.1.symm.trans cg')
  have G := S.signs_at hg (solo le_rfl hsT) E₁ (by omega)
  have G' := S.symm.signs_at hg' (solo' le_rfl hsT) E₁ (by omega)
  have cal : ∀ {t}, s ≤ t → t ≤ T → Caller w.1.col (plc r α c t) b l g := fun h1 h2 => S.same_caller le_rfl hsT h1 h2 hg
  have cal' : ∀ {t}, s ≤ t → t ≤ T → Caller w.1.col (plc r α c t) b' l' g' := fun h1 h2 => S.same_caller le_rfl hsT h1 h2 hg'
  have one : ∀ {t}, s ≤ t → t ≤ T → ∀ f, Caller w.1.col (plc r α c t) b l f → f = g := fun h1 h2 f hf =>
    (S.team h1 h2).caller_one S.duo.even (S.duo.lead 0).1 hf (cal h1 h2)
  have one' : ∀ {t}, s ≤ t → t ≤ T → ∀ f, Caller w.1.col (plc r α c t) b' l' f → f = g' := fun h1 h2 f hf =>
    (S.team h1 h2).caller_one S.duo.even (S.duo.lead' 0).1 hf (cal' h1 h2)
  have F := (S.mono e1 le_rfl).pair_at (cal e1 (by omega)) ⟨g', (cal' e1 (by omega)).1, cg'⟩ (fun f hf => .inr fun t h1 h2 => by
      obtain rfl := one' e1 (by omega) f hf
      exact (G' t h1 h2).1) (fun t _ _ _ => by
        rintro ⟨β, p, hp, hlt, -⟩
        rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hlt.ne cg.symm
        · exact lt_asymm hcol (hlt.trans_eq cg)) (fun t h1 h2 β p hw => by
      rcases S.duo.third hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hw.2.2, .inr rfl⟩
      · exact absurd hw.2.1 (solo (e1.trans h1) h2.le)) E₂ (by omega)
  -- a window in which it is never the turn of `g'`
  have silent : ∀ {x y}, d ≤ x → r.EpochsBetween 10 x y → y ≤ T →
      (∀ t, x ≤ t → t < y → pgap r α c Ξ t l ≠ 0 ∨ pgap r α c Ξ t g ≠ 0) → Over r α c y := by
    intro x y hx Exy hy hbl
    obtain ⟨x₂, Ea, Eb⟩ := epochs_add 2 (b := 8) Exy
    have ea := epochs_le Ea
    have eb := epochs_le Eb
    have hsx : s ≤ x := by omega
    have hsy : s ≤ y := by omega
    have Z := (S.mono hsx hy).hush (q := l') (cal' hsx (by omega)).1 (fun t h1 h2 => (hbl t h1 h2).imp
        (fun h => ⟨b, l, S.duo.lead t, hcol.trans_eq cg'.symm, h⟩)
        fun h => ⟨g, (cal (hsx.trans h1) (by omega)).1, fun h' => hcol.ne (cg.symm.trans (h'.trans cg')), h⟩)
      (fun t h1 h2 hl => by
        by_contra h0
        obtain ⟨k1, -, k3⟩ := S.off_view (hsx.trans h1) (by omega) (S.duo.lead' t) hl (cal' (hsx.trans h1) (by omega)).1 h0
        rcases hbl t h1 h2 with h | h
        · exact h (k3 b l (S.duo.lead t) S.lead_ll (hcol.le.trans_eq cg'.symm) fun h' => absurd (h'.trans cg') hcol.ne)
        · exact hcol.ne (cg.symm.trans ((k1 g (cal (hsx.trans h1) (by omega)).1 h).trans cg'))) Ea eb
    have Q := (S.mono (hsx.trans ea) hy).symm.quiet_at (cal' (hsx.trans ea) (by omega)) ⟨g, (cal (hsx.trans ea) (by omega)).1, cg⟩
      (fun f hf => .inr fun t h1 h2 => by
        obtain rfl := one (hsx.trans ea) (by omega) f hf
        exact (G t (by omega) (by omega)).1)
      (fun t h1 h2 => by rw [(Z t h1 h2.le).1, mul_zero]; norm_num) Eb le_rfl y le_rfl le_rfl
    obtain ⟨z1, z2⟩ := Z y eb le_rfl
    refine S.over_two hsy hy (cal hsy hy) (cal' hsy hy) hne (F y (by omega) hy) ?_ (G y (by omega) hy) (G' y (by omega) hy)
      (.inr ⟨hcol, .inr ⟨z1, z2⟩⟩)
    rw [z1, z2, mul_zero]
    have H0 := rowOf_le w.1.col Ξ l'
    rcases Q with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · exact .inl ⟨q1, q2, Btw.self _⟩
    · refine .inr ⟨by rw [q1]; exact fun h => by linarith, le_rfl, ⟨by rw [q2]; linarith, by rw [q1, q2], q1.le⟩, .inl ⟨q1, q2⟩⟩
  have F0 : ∀ t, d ≤ t → t ≤ T → pgap r α c Ξ t l = 0 → tgap r α c Ξ t l = 0 ∧
      Btw (dir (plc r α c t) b g * tgap r α c Ξ t g) (dir (plc r α c t) b g * pgap r α c Ξ t g) := fun t h1 h2 h0 => by
    rcases F t h1 h2 with ⟨-, h3, h4⟩ | ⟨h3, -⟩
    · exact ⟨h3, h4⟩
    · exact absurd h0 h3
  by_cases hw₁ : ∀ t, d ≤ t → t < p₁ → pgap r α c Ξ t l ≠ 0
  · exact ⟨p₁, by omega, silent le_rfl E₃ (by omega) fun t h1 h2 => .inl (hw₁ t h1 h2)⟩
  push Not at hw₁
  obtain ⟨t₁, k1, k2, k3⟩ := hw₁
  have L0 := S.zero_stays (i := l) k3 fun u h1 h2 h0 => (F0 u (by omega) h2.le h0).1
  by_cases hw₂ : ∀ t, p₁ ≤ t → t < p₂ → pgap r α c Ξ t g ≠ 0
  · exact ⟨p₂, by omega, silent e3 E₄ (by omega) fun t h1 h2 => .inr (hw₂ t h1 h2)⟩
  push Not at hw₂
  obtain ⟨t₂, m1, m2, m3⟩ := hw₂
  have g0 : ∀ t, t₂ ≤ t → t ≤ T → pgap r α c Ξ t g = 0 → tgap r α c Ξ t g = 0 := fun t h1 h2 h0 => by
    have := (F0 t (by omega) h2 (L0 t (by omega) h2)).2
    rw [h0, mul_zero] at this
    have := this.zero rfl
    rcases dir_or (plc r α c t) b g with h | h <;> rw [h] at this <;> linarith
  have G0 := S.zero_stays (i := g) m3 fun u h1 h2 h0 => g0 u h1 h2.le h0
  have hp2 : s ≤ p₂ := by omega
  have hu : s ≤ u := by omega
  have F' := (S.mono hp2 le_rfl).symm.pair_at (cal' hp2 (by omega)) ⟨g, (cal hp2 (by omega)).1, cg⟩
    (fun f hf => .inr fun t h1 h2 => by
      obtain rfl := one hp2 (by omega) f hf
      exact (G t (by omega) h2).1) (fun t h1 h2 _ => by
        rintro ⟨β, p, hp, hlt, h0⟩
        rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h0 (L0 t (by omega) h2.le)
        · exact hlt.ne cg'.symm) (fun t h1 h2 β p hw => by
      rcases S.duo.third hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd hw.2.1 (solo' (hp2.trans h1) h2.le)
      · exact ⟨hw.2.2, .inr rfl⟩) E₅ hT u le_rfl hT
  have l0 := L0 u (by omega) hT
  have g1 := G0 u (by omega) hT
  exact ⟨u, hT, S.over_two hu hT (cal hu hT) (cal' hu hT) hne (F u (by omega) hT) F' (G u (by omega) hT) (G' u (by omega) hT)
    (.inr ⟨hcol, .inl ⟨⟨l0, (F0 u (by omega) hT l0).1⟩, g1, g0 u (by omega) hT g1⟩⟩)⟩

end Stage

end cases

/-! ## One caller for both leaders, and no caller -/

section rest

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {Ξ : ℝ} {s T : ℕ}

namespace Stage

variable (S : Stage r α c e b b' l l' Ξ s T)

include S

/-- **The end with one caller `g` for both leaders**; `g` stands in the half of `l`. -/
theorem over_one {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c t) b l g)
    (hg' : Caller w.1.col (plc r α c t) b' l' g) (hO : Own b (plc r α c t g).1)
    (hc : (Fixed (pgap r α c Ξ t l) (tgap r α c Ξ t l) (dir (plc r α c t) b g * pgap r α c Ξ t g)
        (dir (plc r α c t) b g * tgap r α c Ξ t g) (Ξ - rowOf w.1.col Ξ l) ∧ pgap r α c Ξ t g ≤ 0 ∧ tgap r α c Ξ t g ≤ 0 ∧
        ((pgap r α c Ξ t l' = 0 ∧ tgap r α c Ξ t l' = 0) ∨
          (pgap r α c Ξ t l' = Ξ - rowOf w.1.col Ξ l' ∧ tgap r α c Ξ t l' = Ξ - rowOf w.1.col Ξ l'))) ∨
      ((pgap r α c Ξ t l = 0 ∧ tgap r α c Ξ t l = 0) ∧
        Fixed (pgap r α c Ξ t l') (tgap r α c Ξ t l') (dir (plc r α c t) b' g * pgap r α c Ξ t g)
          (dir (plc r α c t) b' g * tgap r α c Ξ t g) (Ξ - rowOf w.1.col Ξ l'))) : Over r α c t := by
  have hte := S.team h1 h2
  have L := S.duo.lead t
  have L' := S.duo.lead' t
  have who : ∀ f, Foll w.1.n (plc r α c t f).1 → (pgap r α c Ξ t f ≠ 0 ∨ tgap r α c Ξ t f ≠ 0) → f = g :=
    fun f hf h => (S.off_caller h1 h2 hf h).elim (fun h => hte.caller_one S.duo.even L.1 h hg)
      fun h => hte.caller_one S.duo.even L'.1 h hg'
  have hO' : ¬ Own b' (plc r α c t g).1 := fun h => S.duo.ne (own_unique L.1 L'.1 (hte.onCol hg.1) hO h)
  have d1 : dir (plc r α c t) b g = -1 := by unfold dir; rw [ite_eq_left hO]
  have d2 : dir (plc r α c t) b' g = 1 := by unfold dir; rw [ite_eq_right hO']
  rw [d1, d2] at hc
  have cl : w.1.col l = w.1.col g := hg.2.1.symm
  have cl' : w.1.col l' = w.1.col g := hg'.2.1.symm
  refine S.isOver h1 h2 (fun β p hp => ?_) (fun β p hp => ?_) (fun f hf h0 => ?_) (fun f hf h0 => ?_)
    (fun f hf h0 β p hp ho hcl => ?_) (fun f hf h0 => ?_)
  · rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨g, hg.1, hg.2.1⟩
    · exact ⟨g, hg'.1, hg'.2.1⟩
  · rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hc with ⟨F, -⟩ | ⟨h, -⟩
      · exact F.lead.imp id fun h => h.imp id fun h => ⟨h.1, g, hg, by rw [d1]; exact h.2⟩
      · exact .inl h
    · rcases hc with ⟨-, -, -, h⟩ | ⟨-, F⟩
      · exact h.imp id .inl
      · exact F.lead.imp id fun h => h.imp id fun h => ⟨h.1, g, hg', by rw [d2]; exact h.2⟩
  · obtain rfl := who f hf (.inl h0)
    rcases hc with ⟨F, u0, v0, -⟩ | ⟨hl, F⟩
    · refine ⟨b, l, L, hg, by rw [d1]; have := lt_of_le_of_ne u0 h0; linarith, fun h => F.back (by linarith) (by linarith)⟩
    · rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨b, l, L, hg, by rw [d1]; linarith, fun _ => hl⟩
      · exact ⟨b', l', L', hg', by rw [d2]; linarith, fun h => F.back (by linarith) (by linarith)⟩
  · obtain rfl := who f hf (.inr h0)
    rcases hc with ⟨F, u0, v0, -⟩ | ⟨hl, F⟩
    · have := lt_of_le_of_ne v0 h0
      exact ⟨b, l, L, hg, by rw [d1]; linarith, fun h => F.out (by linarith) (by linarith)⟩
    · rcases lt_or_gt_of_ne h0 with h | h
      · refine ⟨b, l, L, hg, by rw [d1]; linarith, fun hp => ?_⟩
        exfalso
        rcases F with ⟨-, -, k | k⟩ | ⟨-, k, -⟩
        · linarith [k.1]
        · nlinarith [k.1]
        · nlinarith
      · exact ⟨b', l', L', hg', by rw [d2]; linarith, fun h => F.out (by linarith) (by linarith)⟩
  · rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain rfl := hte.caller_one S.duo.even hp.1 hcl hg
      rcases hc with ⟨-, u0, v0, -⟩ | ⟨hl, -⟩
      · rcases h0 with h0 | h0 <;> linarith
      · exact hl
    · obtain rfl := hte.caller_one S.duo.even hp.1 hcl hg'
      exact absurd ho hO'
  · obtain rfl := who f hf h0
    refine ⟨fun f' hf' h' => by rw [who f' hf' h'], fun β p hp => ?_⟩
    have : w.1.col p = w.1.col f := by
      rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cl
      · exact cl'
    exact ⟨fun h => absurd this h.ne, fun h => absurd this h.ne'⟩

/-- **One caller for both leaders.** -/
theorem one_caller {g : Fin w.1.n} (hg : Caller w.1.col (plc r α c s) b l g) (hg' : Caller w.1.col (plc r α c s) b' l' g)
    (hO : Own b (plc r α c s g).1) {u : ℕ} (hE : r.EpochsBetween 21 s u) (hT : u ≤ T) : ∃ t ≤ T, Over r α c t := by
  have cl : w.1.col g = w.1.col l := hg.2.1
  have cl' : w.1.col g = w.1.col l' := hg'.2.1
  obtain ⟨a, E₁, E₂⟩ := epochs_add 3 (b := 18) hE
  obtain ⟨d, E₂, E₃⟩ := epochs_add 10 (b := 8) E₂
  have e1 := epochs_le E₁
  have e2 := epochs_le E₂
  have e3 := epochs_le E₃
  have hsT : s ≤ T := by omega
  have cal : ∀ {t}, s ≤ t → t ≤ T → Caller w.1.col (plc r α c t) b l g := fun h1 h2 => S.same_caller le_rfl hsT h1 h2 hg
  have cal' : ∀ {t}, s ≤ t → t ≤ T → Caller w.1.col (plc r α c t) b' l' g := fun h1 h2 => S.same_caller le_rfl hsT h1 h2 hg'
  have one : ∀ {t}, s ≤ t → t ≤ T → ∀ f, Caller w.1.col (plc r α c t) b l f → f = g := fun h1 h2 f hf =>
    (S.team h1 h2).caller_one S.duo.even (S.duo.lead 0).1 hf (cal h1 h2)
  have one' : ∀ {t}, s ≤ t → t ≤ T → ∀ f, Caller w.1.col (plc r α c t) b' l' f → f = g := fun h1 h2 f hf =>
    (S.team h1 h2).caller_one S.duo.even (S.duo.lead' 0).1 hf (cal' h1 h2)
  have own : ∀ {t}, s ≤ t → t ≤ T → Own b (plc r α c t g).1 := fun h1 h2 => by rw [S.same_own le_rfl hsT h1 h2 hg.1]; exact hO
  have own' : ∀ {t}, s ≤ t → t ≤ T → ¬ Own b' (plc r α c t g).1 := fun {t} h1 h2 h =>
    S.duo.ne (own_unique (S.duo.lead t).1 (S.duo.lead' t).1 ((S.team h1 h2).onCol (cal h1 h2).1) (own h1 h2) h)
  have d1 : ∀ {t}, s ≤ t → t ≤ T → dir (plc r α c t) b g = -1 := fun h1 h2 => by unfold dir; rw [ite_eq_left (own h1 h2)]
  have d2 : ∀ {t}, s ≤ t → t ≤ T → dir (plc r α c t) b' g = 1 := fun h1 h2 => by unfold dir; rw [ite_eq_right (own' h1 h2)]
  have noB : ∀ t, ¬ Before w.1.col (plc r α c t) Ξ g := by
    rintro t ⟨β, p, hp, hlt, -⟩
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hlt.ne cl.symm
    · exact hlt.ne cl'.symm
  have LE := S.lead_at hg ⟨g, hg.1, cl'⟩ (fun f hf => .inl (one' le_rfl hsT f hf)) hsT
  have low := LE.low E₁ (by omega)
  by_cases hw : ∀ t, a ≤ t → t < d → pgap r α c Ξ t l ≠ 0
  · -- `l` is off its row in the whole window
    have hdT : d ≤ T := by omega
    have S₁ := S.mono e1 hdT
    have F := S₁.pair_at (cal e1 (by omega)) ⟨g, (cal e1 (by omega)).1, cl'⟩ (fun f hf => .inl (one' e1 (by omega) f hf))
      (fun t _ _ _ => noB t) (fun t h1 h2 β p _ => ⟨hw t h1 h2, .inl (own e1 (by omega))⟩) (epochs_fewer E₂ (by omega)) le_rfl
      d le_rfl le_rfl
    obtain ⟨x, Ea, Eb⟩ := epochs_add 2 (b := 8) E₂
    have ea := epochs_le Ea
    have eb := epochs_le Eb
    have CE := S₁.callEnv (cal e1 (by omega)) e2 (fun t _ _ _ => noB t)
      (fun t h1 h2 β p _ => ⟨hw t h1 h2, .inl (own e1 (by omega))⟩)
    rw [d1 e1 (by omega)] at CE
    obtain ⟨a₁, G₁, a₂, G₂, h⟩ := Ea
    have h : a₂ ≤ x := h
    have g1 := G₁.1
    have g2 := G₂.1
    have p1 := settle (P := fun t => tgap r α c Ξ t g ≤ pgap r α c Ξ t g) (T := d) G₁ g (by omega) fun t h1 h2 hP => by
      by_cases hl : r.Looks t g
      · have k1 := (CE.look t h1 h2 hl).2.1 (hw t h1 h2)
        rw [S.still hl g]
        have k1 : -1 * pgap r α c Ξ t g ≤ -1 * tgap r α c Ξ (t + 1) g := k1
        linarith
      · obtain ⟨β, b0, b1, x1, x2⟩ := S.go hl
        have hP := hP.resolve_right hl
        unfold pgap tgap at hP ⊢
        rw [x1, x2]
        nlinarith
    have p2 : ∀ t, a₂ ≤ t → t ≤ d → pgap r α c Ξ t g ≤ 0 := settle (P := fun t => pgap r α c Ξ t g ≤ 0) (T := d) G₂ l' (by omega)
        fun t h1 h2 hP => by
      by_cases hl : r.Looks t l'
      · rw [S.still hl g]
        by_contra h0
        push Not at h0
        have hst : s ≤ t := by omega
        have := (S.off_view hst (by omega) (S.duo.lead' t) hl (cal hst (by omega)).1 h0.ne').2.2 b l (S.duo.lead t) S.lead_ll cl.ge
          fun _ => ⟨h0, own hst (by omega), cal hst (by omega)⟩
        exact hw t (by omega) h2 this
      · have hP := hP.resolve_right hl
        by_cases hl' : r.Looks t g
        · rw [S.still hl' g]; exact hP
        · obtain ⟨β, b0, b1, x1, -⟩ := S.go hl'
          have h3 := p1 t (by omega) h2.le
          unfold pgap at hP h3 ⊢; unfold tgap at h3
          rw [x1]
          exact mix_le b0 b1 hP (h3.trans hP)
    have hsx : s ≤ x := by omega
    have Q := (S.mono hsx hdT).symm.quiet_at (cal' hsx (by omega)) ⟨g, (cal hsx (by omega)).1, cl⟩
      (fun f hf => .inl (one hsx (by omega) f hf)) (fun t h1 h2 => by
        rw [d2 (by omega) (by omega), one_mul]
        have := p2 t (by omega) h2.le
        exact fun h => by linarith) Eb le_rfl d le_rfl le_rfl
    have hsd : s ≤ d := by omega
    have u0 := p2 d (by omega) le_rfl
    exact ⟨d, hdT, S.over_one hsd hdT (cal hsd hdT) (cal' hsd hdT) (own hsd hdT)
      (.inl ⟨F, u0, (p1 d (by omega) le_rfl).trans u0, Q⟩)⟩
  · -- `l` is on its row, and stays there
    push Not at hw
    obtain ⟨t₁, k1, k2, k3⟩ := hw
    have low0 : ∀ t, a ≤ t → t ≤ T → pgap r α c Ξ t l = 0 → tgap r α c Ξ t l = 0 := fun t h1 h2 => (low t h1 h2).2.2
    have L0 := S.zero_stays (i := l) k3 fun u h1 h2 => low0 u (by omega) h2.le
    have hsd : s ≤ d := by omega
    have hsu : s ≤ u := by omega
    have F := (S.mono hsd le_rfl).symm.pair_at (cal' hsd (by omega)) ⟨g, (cal hsd (by omega)).1, cl⟩
      (fun f hf => .inl (one hsd (by omega) f hf)) (fun t _ _ _ => noB t) (fun t h1 h2 β p hw => by
        rcases S.duo.third hw.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (L0 t (by omega) h2.le) hw.2.2
        · exact ⟨hw.2.2, .inr rfl⟩) E₃ hT u le_rfl hT
    have l0 := L0 u (by omega) hT
    exact ⟨u, hT, S.over_one hsu hT (cal hsu hT) (cal' hsu hT) (own hsu hT) (.inr ⟨⟨l0, low0 u (by omega) hT l0⟩, F⟩)⟩

/-- A leader whose colour no follower has goes up its base column, and is not below the lowest row. -/
theorem up (hab : ∀ f, Foll w.1.n (plc r α c s f).1 → w.1.col f ≠ w.1.col l) (hab' : ∀ f, Foll w.1.n (plc r α c s f).1 →
    w.1.col f ≠ w.1.col l') {u : ℕ} (hE : r.EpochsBetween 2 s u) (hT : u ≤ T) : ∀ t, u ≤ t → t ≤ T →
      row Ξ (palette w.1.col).card ≤ (plc r α c t l).2 ∧ pgap r α c Ξ t l ≤ tgap r α c Ξ t l ∧
        tgap r α c Ξ t l ≤ Ξ - rowOf w.1.col Ξ l := by
  obtain ⟨a₁, E₁, a₂, E₂, h⟩ := hE
  have h : a₂ ≤ u := h
  have e1 := E₁.1
  have e2 := E₂.1
  have hsT : s ≤ T := by omega
  have zero : ∀ {t}, s ≤ t → t ≤ T → ∀ f, Foll w.1.n (plc r α c t f).1 → pgap r α c Ξ t f = 0 := fun h1 h2 f hf => by
    by_contra h0
    have hf' := S.same_foll h1 h2 le_rfl hsT hf
    rcases S.off_caller h1 h2 hf (.inl h0) with hc | hc
    · exact hab f hf' hc.2.1
    · exact hab' f hf' hc.2.1
  have p1 := settle (P := fun t => pgap r α c Ξ t l ≤ tgap r α c Ξ t l ∧ tgap r α c Ξ t l ≤ Ξ - rowOf w.1.col Ξ l) (T := T) E₁ l
      (by omega) fun t h1 h2 hP => by
    by_cases hl : r.Looks t l
    · obtain ⟨-, -, hT⟩ := S.duo.look hl
      obtain ⟨a, ha, hI⟩ := S.view t h1 h2 b l (S.duo.lead t) hl
      have hhome := (S.home t h1 h2.le b l (S.duo.lead t)).1
      have hte := S.team h1 h2.le
      have top : pgap r α c Ξ t l ≤ Ξ - rowOf w.1.col Ξ l := by
        have : (plc r α c t l).2 ≤ Ξ := by
          rcases home_place hte (fun f hf => S.lead_ne h1 h2.le (S.duo.lead t) hf) hI (S.duo.lead t) hhome with
            ⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, -, h⟩
          · rw [h]; exact Service.row_card_le _ _
          · exact h.le
          · exact h
          · exact h
        unfold pgap gap; linarith
      obtain ⟨f₁, hf₁⟩ := S.exact t h1 h2.le l
      obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := lead_go hte S.duo.even (S.duo.lead t) hT (S.no_home h1 h2.le) (S.no_wait h1 h2.le)
        (fun β p hp => S.inside h1 h2.le hp) ha hI ⟨f₁, hf₁.2.1, hf₁.2.2.1⟩
      have ey : tgap r α c Ξ (t + 1) l = pgap r α c Ξ t l + β * (zt.2 - rowOf w.1.col Ξ l - pgap r α c Ξ t l) := gap_way hz
      have hZ : zt.2 - rowOf w.1.col Ξ l = pgap r α c Ξ t l ∨ zt.2 = Ξ := by
        rcases hc with ⟨-, h⟩ | ⟨-, -, ⟨f, hf, hfu, -⟩ | ⟨-, ⟨h, -⟩ | ⟨h, -⟩⟩⟩
        · exact .inr (by rw [h])
        · exfalso
          have h3 := dir_full.1 hfu
          have h4 : gap w.1.col (plc r α c t) Ξ f = 0 := zero h1 h2.le f hf
          rw [h4, mul_zero] at h3; norm_num at h3
        · exact .inl (by rw [h]; rfl)
        · exact .inr h
      rw [S.still hl l, ey]
      rcases hZ with h | h <;> rw [h]
      · rw [sub_self, mul_zero, add_zero]; exact ⟨le_rfl, top⟩
      · exact ⟨le_mix b0 b1 le_rfl top, mix_le b0 b1 top le_rfl⟩
    · obtain ⟨β, b0, b1, x1, x2⟩ := S.go hl
      have hP := hP.resolve_right hl
      unfold pgap tgap at hP ⊢
      rw [x1, x2]
      exact ⟨mix_le b0 b1 hP.1 le_rfl, hP.2⟩
  have p2 : ∀ t, a₂ ≤ t → t ≤ T → row Ξ (palette w.1.col).card ≤ (plc r α c t l).2 :=
    settle (P := fun t => row Ξ (palette w.1.col).card ≤ (plc r α c t l).2) (T := T) E₂ l' (by omega) fun t h1 h2 hP => by
      have h1' : s ≤ t := by omega
      by_cases hl : r.Looks t l'
      · rw [(S.duo.look hl).2.1]
        obtain ⟨a, ha, hI⟩ := S.view t h1' h2 b' l' (S.duo.lead' t) hl
        have hne := fun f (hf : Foll w.1.n (plc r α c t f).1) => S.lead_ne h1' h2.le (S.duo.lead' t) hf
        have ab : ∀ f, Foll w.1.n (plc r α c t f).1 →
            (if f = l' then a else w.1.col f) ≠ (if l = l' then a else w.1.col l) := fun f hf => by
          rw [ite_eq_right (hne f hf), ite_eq_right S.lead_ll]
          exact hab f (S.same_foll h1' h2.le le_rfl hsT hf)
        rcases home_place (S.team h1' h2.le) hne hI (S.duo.lead t) (S.home t h1' h2.le b l (S.duo.lead t)).1 with
          ⟨-, f, hf, h⟩ | h | ⟨-, -, f, hf, h, -⟩ | ⟨-, h, -⟩
        · exact absurd h (ab f hf)
        · rw [h]; exact Service.row_card_le _ _
        · exact absurd h (ab f hf)
        · exact h
      · have hP := hP.resolve_right hl
        by_cases hl' : r.Looks t l
        · rw [(S.duo.look hl').2.1]; exact hP
        · obtain ⟨β, b0, b1, x1, -⟩ := S.go hl'
          have h3 := (p1 t (by omega) h2.le).1
          unfold pgap tgap at h3
          have : gap w.1.col (plc r α c t) Ξ l ≤ gap w.1.col (plc r α c (t + 1)) Ξ l := by
            rw [x1]; exact le_mix b0 b1 le_rfl h3
          unfold gap at this
          linarith
  exact fun t h1 h2 => ⟨p2 t (by omega) h2, p1 t (by omega) h2⟩

/-- **No follower has the colour of a leader.** -/
theorem no_caller (hab : ∀ f, Foll w.1.n (plc r α c s f).1 → w.1.col f ≠ w.1.col l) (hab' : ∀ f, Foll w.1.n (plc r α c s f).1 →
    w.1.col f ≠ w.1.col l') {u : ℕ} (hE : r.EpochsBetween 2 s u) (hT : u ≤ T) : Over r α c u := by
  have h1 := epochs_le hE
  have U := S.up hab hab' hE hT u le_rfl hT
  have U' := S.symm.up hab' hab hE hT u le_rfl hT
  have hte := S.team h1 hT
  have ab : ∀ {β p}, Leads (plc r α c u) β p → ∀ f, Foll w.1.n (plc r α c u f).1 → w.1.col f ≠ w.1.col p := fun {β p} hp f hf => by
    have hf' := S.same_foll h1 hT le_rfl (h1.trans hT) hf
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab f hf'
    · exact hab' f hf'
  have zero : ∀ f, Foll w.1.n (plc r α c u f).1 → pgap r α c Ξ u f = 0 ∧ tgap r α c Ξ u f = 0 := fun f hf =>
    S.rest u h1 hT f hf fun β p hp hc => ab hp f hf hc.2.1
  have UU : ∀ {β p}, Leads (plc r α c u) β p → row Ξ (palette w.1.col).card ≤ (plc r α c u p).2 ∧
      pgap r α c Ξ u p ≤ tgap r α c Ξ u p ∧ tgap r α c Ξ u p ≤ Ξ - rowOf w.1.col Ξ p := fun {β p} hp => by
    rcases S.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact U
    · exact U'
  have colu : ∀ f, Foll w.1.n (plc r α c u f).1 → (tgt r α c u f).1 = (plc r α c u f).1 := fun f hf => by
    have hi : Inner w.1.n (plc r α c u f).1 := fun β hb hw => hte.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c u) e := fun j => ((S.duo.stay u).2 j).2
    rw [Settle.inner_at S.duo.n5 hc (Settle.same_inner S.duo.n5 (S.duo.cells u) hc hi), Settle.inner_at S.duo.n5 (S.duo.cells u) hi]
  have hF : Finish w.1.col (plc r α c u) (tgt r α c u) Ξ := by
    refine ⟨fun f hf => ⟨colu f hf, S.near u h1 hT f hf⟩, fun f hf h0 => absurd (zero f hf).1 h0, fun f hf h0 => absurd (zero f hf).2 h0,
      fun f hf h0 => ?_, fun β p hp => .inr (.inr (.inr ⟨fun f hf => ?_, .inr ⟨ab hp, ?_⟩⟩)), fun f hf h0 => ?_⟩
    · exfalso
      rcases h0 with h0 | h0
      · exact h0.ne' (zero f hf).1
      · exact h0.ne' (zero f hf).2
    · obtain ⟨z1, z2⟩ := zero f hf
      exact ⟨sub_eq_zero.1 z1, Prod.ext (colu f hf) ((sub_eq_zero.1 z2).trans (sub_eq_zero.1 z1).symm)⟩
    · obtain ⟨-, h2, h3⟩ := UU hp
      obtain ⟨x1, y1⟩ := S.home u h1 hT β p hp
      unfold pgap tgap gap at h2; unfold tgap gap at h3
      exact ⟨x1, y1, by linarith, by linarith⟩
    · exact (h0.elim (fun h => h (zero f hf).1) fun h => h (zero f hf).2).elim
  exact .inl ((Service.clean_iff S.duo.n5 S.duo.two w.2.2.2).2 ⟨(S.duo.stay u).framed, fun β p hp => hte.lead_near hp, Ξ,
    .inr hF, fun β p hp _ _ => (UU hp).1⟩)

omit S in
/-- If some follower has the colour of the leader, one of them is the closest. -/
theorem caller_ex {β : ℝ} {p : Fin w.1.n} (h : ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col p) :
    ∃ g, Caller w.1.col (plc r α c s) β p g := by
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col p)
    (fun f => |(plc r α c s f).1 - β|) ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf, hc⟩⟩
  obtain ⟨-, hg1, hg2⟩ := Finset.mem_filter.1 hg
  exact ⟨g, hg1, hg2, fun f' hf' hc' => hmin f' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf', hc'⟩)⟩

/-- **A stage of 38 epochs contains a time at which the start is over.** -/
theorem ends {u : ℕ} (hE : r.EpochsBetween 38 s u) (hT : u ≤ T) : ∃ t ≤ T, Over r α c t := by
  have hsT := (epochs_le hE).trans hT
  by_cases hc : w.1.col l = w.1.col l'
  · by_cases hp : ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col l
    · obtain ⟨g, hg⟩ := caller_ex (β := b) hp
      obtain ⟨g', hg'⟩ := caller_ex (β := b') (p := l') (by rw [← hc]; exact hp)
      by_cases hgg : g = g'
      · subst hgg
        by_cases hO : Own b (plc r α c s g).1
        · exact S.one_caller hg hg' hO (epochs_fewer hE (by omega)) hT
        · refine S.symm.one_caller hg' hg ?_ (epochs_fewer hE (by omega)) hT
          by_contra hO'
          exact S.duo.ne (not_own_one (S.duo.lead 0).1 (S.duo.lead' 0).1 hO hO')
      · obtain ⟨v, E₁, E₂⟩ := epochs_add 10 (b := 28) hE
        have := epochs_le E₂
        exact ⟨v, by omega, S.two_same hg hg' hgg hc E₁ (by omega)⟩
    · push Not at hp
      obtain ⟨v, E₁, E₂⟩ := epochs_add 2 (b := 36) hE
      have := epochs_le E₂
      exact ⟨v, by omega, S.no_caller hp (by rw [← hc]; exact hp) E₁ (by omega)⟩
  · -- two colours: each leader has a partner, which is a follower
    have hte := S.team le_rfl hsT
    have pr : ∀ {p : Fin w.1.n}, p = l ∨ p = l' → ∃ f, Foll w.1.n (plc r α c s f).1 ∧ w.1.col f = w.1.col p := by
      intro p hp
      obtain ⟨j, hj, hjc⟩ := w.2.2.2 p
      rcases hte.foll_or j with hjf | ⟨β, hβ⟩
      · exact ⟨j, hjf, hjc⟩
      · exfalso
        rcases S.duo.third hβ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hp with rfl | rfl
        · exact hj rfl
        · exact hc hjc
        · exact hc hjc.symm
        · exact hj rfl
    obtain ⟨g, hg⟩ := caller_ex (β := b) (pr (.inl rfl))
    obtain ⟨g', hg'⟩ := caller_ex (β := b') (pr (.inr rfl))
    rcases lt_or_gt_of_ne hc with h | h
    · exact S.two_diff hg hg' h hE hT
    · exact S.symm.two_diff hg' hg h hE hT

end Stage

end rest

/-! ## The leaders arrive, and one `Ξ` -/

section arrival

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ} {Ξ : ℝ}

open SevenSeenInside (NoSignal NoService lev)

theorem lev_gap {n m : ℕ} {col : Fin n → Fin m} {x : Fin n → ℝ × ℝ} {i : Fin n} {Ξ : ℝ} : lev col x i - Ξ = gap col x Ξ i := by
  unfold lev gap rowOf row; ring

/-- A leader of an end base that is not outside is less than `1/3` from its base column. -/
theorem inside_abs {b u : ℝ} (hb : b ≠ 0) (hw : Wide u b) (ho : ¬ Outside b u) : |u - b| < 1 / 3 := by
  unfold Wide at hw
  unfold Outside at ho
  rw [ite_eq_right hb] at hw ho
  rw [not_lt] at ho
  rcases lt_or_gt_of_ne hb with h | h
  · rw [Real.sign_of_neg h] at hw ho
    rw [abs_lt]; constructor <;> linarith [hw.1]
  · rw [Real.sign_of_pos h] at hw ho
    rw [abs_lt]; constructor <;> linarith [hw.1]

/-- **The hypotheses of `SevenSeen.InsideEnds` on a stretch without a view of a service**, with the two leaders named. -/
structure Calm (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n6 : 6 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
    ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ

namespace Calm

variable (C : Calm r α c e b b' l l' s T)

include C

theorem symm : Calm r α c e b' b l' l s T := ⟨C.duo.symm, C.n6, C.near, C.quiet, C.view⟩

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨C.duo.n5, fun j => ?_, C.duo.two, w.2.2.2⟩
  rcases C.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (C.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

/-- **One *Look* brings a leader nearer to its base column**, by `2 δ / (n α)` at least. -/
theorem nearer {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) :
    |(tgt r α c (t + 1) l).1 - b| ≤ max 0 (|(plc r α c t l).1 - b| - 2 * (δ / α) / w.1.n) := by
  have D := C.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  obtain ⟨a, ha, Ξ, hI⟩ := C.view t h1 h2 b l (D.lead t) hl
  have hte := C.team h1 h2.le
  -- a follower exactly on its row
  have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
    obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
    have h6 := C.n6
    obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
    obtain ⟨i1, k1⟩ := (hNK g).1 hg
    obtain ⟨i2, k2⟩ := (hNK g').1 hg'
    rcases SevenSeenInside.one_off D (D.lead t) hI i1 i2 k1 k2 hne with h | h
    · exact ⟨g, (D.inner t i1).foll, by rw [← lev_gap, h, sub_self]⟩
    · exact ⟨g', (D.inner t i2).foll, by rw [← lev_gap, h, sub_self]⟩
  obtain ⟨zt, β, b0, b1, hz, hd, hc⟩ := lead_go hte D.even (D.lead t) hT (C.quiet t h1 h2.le).2 (C.quiet t h1 h2.le).1
    (fun β p hp => (C.near t h1 h2.le β p hp).2) ha hI hex
  have base : zt.1 = b := by
    rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
    · rw [h]
    · exact h
  have e1 : (tgt r α c (t + 1) l).1 - b = (1 - β) * ((plc r α c t l).1 - b) := by
    rw [hz]; unfold partWay; simp only; rw [base]; ring
  by_cases hx : (plc r α c t l).1 = b
  · rw [e1, hx, sub_self, mul_zero, abs_zero]; exact le_max_left _ _
  rcases hd with rfl | hd
  · rw [e1, sub_self, zero_mul, abs_zero]; exact le_max_left _ _
  refine le_max_of_le_right ?_
  have hzt : zt = (b, Ξ) := by
    rcases hc with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hx
  obtain ⟨-, f, hf, hfo, σ, -, -, hσ⟩ := off_ray hI (fun f hf e' => hte.not_foll (D.lead t) (e' ▸ hf)) (D.lead t) hx
  have hw := ray_wide (col := w.1.col) (Ξ := Ξ) D.even (D.lead t).1 hf hfo (hte.onCol hf) hσ
  have hn0 : (0 : ℝ) < w.1.n := by
    have := D.n5
    exact_mod_cast (by omega : 0 < w.1.n)
  have hρ : 0 < δ / α := D.step_pos
  have h3 : Service.sqDist (plc r α c t l) (tgt r α c (t + 1) l) =
      β ^ 2 * (((plc r α c t l).1 - b) ^ 2 + ((plc r α c t l).2 - Ξ) ^ 2) := by
    rw [hz, hzt]; unfold Service.sqDist partWay; simp only; ring
  rw [h3] at hd
  have h4 : (2 * (δ / α)) ^ 2 ≤ (β * w.1.n * |(plc r α c t l).1 - b|) ^ 2 := by
    have h5 := mul_le_mul_of_nonneg_left hw (sq_nonneg β)
    calc (2 * (δ / α)) ^ 2 = 4 * (δ / α) ^ 2 := by ring
      _ ≤ β ^ 2 * (4 * (((plc r α c t l).1 - b) ^ 2 + ((plc r α c t l).2 - Ξ) ^ 2)) := by linarith
      _ ≤ _ := h5
      _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
  have h5 := Service.le_of_sq (mul_nonneg (mul_nonneg b0 hn0.le) (abs_nonneg _)) h4
  have h6 : 2 * (δ / α) / w.1.n ≤ β * |(plc r α c t l).1 - b| := by
    rw [div_le_iff₀ hn0]; linarith
  rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
  linarith

/-- **The leader arrives**: after `size` epochs its place and its target are on its base column, for the rest of the stretch. -/
theorem arrives {N v : ℕ} (hN : 1 / 3 ≤ N * (2 * (δ / α) / w.1.n)) (hE : r.EpochsBetween N s v) :
    ∀ t, v ≤ t → t ≤ T → (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b := by
  intro t h1 h2
  have D := C.duo
  have hn0 : (0 : ℝ) < w.1.n := by
    have := D.n5
    exact_mod_cast (by omega : 0 < w.1.n)
  have hst := (epochs_le hE).trans h1
  have full := SevenOver.epochs_falls (r := r) (i := l) (d := 2 * (δ / α) / w.1.n)
    (div_nonneg (mul_nonneg zero_le_two D.step_pos.le) hn0.le) (X := fun t => |(plc r α c t l).1 - b|)
    (Y := fun t => |(tgt r α c t l).1 - b|) N (epochs_later hE h1)
    (fun u k1 k2 => by
      rcases D.one u l with ⟨β, b0, b1, x1, x2⟩ | ⟨hl, x1, x2, -⟩
      · refine ⟨by simp only [x2]; exact le_rfl, ?_⟩
        have e1 : (plc r α c (u + 1) l).1 - b = (1 - β) * ((plc r α c u l).1 - b) + β * ((tgt r α c u l).1 - b) := by
          rw [x1]; unfold partWay; simp only; ring
        show |(plc r α c (u + 1) l).1 - b| ≤ _
        rw [e1]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        have m1 := le_max_left |(plc r α c u l).1 - b| |(tgt r α c u l).1 - b|
        have m2 := le_max_right |(plc r α c u l).1 - b| |(tgt r α c u l).1 - b|
        nlinarith [mul_le_mul_of_nonneg_left m1 (sub_nonneg.2 b1), mul_le_mul_of_nonneg_left m2 b0]
      · refine ⟨(C.nearer k1 (by omega) hl).trans (max_le (abs_nonneg _) ?_), by simp only [x2]; exact le_max_left _ _⟩
        have : (0 : ℝ) ≤ 2 * (δ / α) / w.1.n := div_nonneg (mul_nonneg zero_le_two D.step_pos.le) hn0.le
        simp only [x1]; linarith)
    (fun u k1 k2 => ⟨fun hl => C.nearer k1 (by omega) hl, fun hc => by
      show |(plc r α c (u + 1) l).1 - b| = |(tgt r α c u l).1 - b|
      rw [show plc r α c (u + 1) l = tgt r α c u l from SevenOver.completes_aims hc]⟩)
  obtain ⟨⟨n1, n2⟩, -⟩ := C.near s le_rfl (hst.trans h2) b l (D.lead s)
  have h0 : max |(plc r α c t l).1 - b| |(tgt r α c t l).1 - b| ≤ 0 := by
    refine full.trans (max_le le_rfl ?_)
    have := max_lt n1 n2
    linarith
  exact ⟨sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_left _ _).trans h0)), sub_eq_zero.1 (abs_nonpos_iff.1 ((le_max_right _ _).trans h0))⟩

/-- **From the arrival to a `Stage`**, if one `Ξ` is given for all places, targets and views from time `v'` on, and the
followers that are not extreme rest on their rows. -/
theorem stage_of {v v' : ℕ} (hv : s ≤ v) (hvv : v ≤ v')
    (h : ∀ t, v ≤ t → t ≤ T → (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b)
    (h' : ∀ t, v ≤ t → t ≤ T → (plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b')
    (hX : NoSignal r α c v T → SevenSeenInside.FinalViews r α c v T →
      (∀ t, v' ≤ t → t ≤ T → ∀ g, Inner w.1.n (plc r α c t g).1 →
        |lev w.1.col (plc r α c t) g - Ξ| ≤ 1 / 4 ∧ |lev w.1.col (tgt r α c t) g - Ξ| ≤ 1 / 4) ∧
      (∀ t, v' ≤ t → t ≤ T → ∀ β p a Ξ', Leads (plc r α c t) β p →
        InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ' → Ξ' = Ξ) ∧
      ∀ g, Inner w.1.n (plc r α c 0 g).1 → ¬ Key r α c b b' l l' g → ∀ t, v' ≤ t → t ≤ T →
        tgt r α c t g = plc r α c t g ∧ lev w.1.col (plc r α c t) g = Ξ) : Stage r α c e b b' l l' Ξ v' T := by
  have D := C.duo
  have home : ∀ t, v ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β :=
    fun t h1 h2 β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h t h1 h2
      · exact h' t h1 h2
  have hB : NoSignal r α c v T := fun t h1 h2 g _ _ β p hp => (home t h1 h2.le β p hp).1
  have hV : SevenSeenInside.FinalViews r α c v T := fun t h1 h2 β p hp hl => by
    obtain ⟨a, -, Ξ, hI⟩ := C.view t (hv.trans h1) h2 β p hp hl
    exact ⟨a, Ξ, hI⟩
  obtain ⟨hnear, hview, hrest⟩ := hX hB hV
  have inn : ∀ {t}, s ≤ t → t ≤ T → ∀ {g}, Foll w.1.n (plc r α c t g).1 → Inner w.1.n (plc r α c t g).1 :=
    fun {t} h1 h2 {g} hg β hb hw => (C.team h1 h2).not_foll ⟨hb, hw⟩ hg
  -- the caller of a leader is extreme
  have key : ∀ {t}, v' ≤ t → t ≤ T → ∀ {g}, ¬ Key r α c b b' l l' g → ∀ β p, Leads (plc r α c t) β p →
      ¬ Caller w.1.col (plc r α c t) β p g := fun {t} h1 h2 {g} hk β p hp hc => by
    have hi := inn (by omega) h2 hc.1
    have conv : ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
        |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β| := fun k hk hkc => by
      have hki := D.inner t hk
      have := hc.2.2 k hki.foll (hkc.trans hc.2.1)
      rwa [← D.column 0 hi, ← D.column 0 hki] at this
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk (.inl ⟨hc.2.1.symm, conv⟩)
    · exact hk (.inr ⟨hc.2.1.symm, conv⟩)
  refine ⟨D, fun t h1 h2 => home t (by omega) h2, fun t h1 h2 g hg => ?_, fun t h1 h2 g hg hno => ?_,
    fun t h1 h2 β p hp hl => ?_, fun t h1 h2 i => ?_⟩
  · obtain ⟨n1, n2⟩ := hnear t (by omega) h2 g (inn (by omega) h2 hg)
    rw [lev_gap] at n1 n2
    exact ⟨n1, n2⟩
  · have hi := inn (by omega) h2 hg
    have hk : ¬ Key r α c b b' l l' g := by
      have conv : ∀ {β p}, Leads (plc r α c t) β p → w.1.col p = w.1.col g → (∀ k, Inner w.1.n (plc r α c 0 k).1 →
          w.1.col k = w.1.col g → |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|) → False := fun {β p} hp hc hmin => by
        refine hno β p hp ⟨hg, hc.symm, fun k hk hkc => ?_⟩
        have hki := inn (by omega) h2 hk
        have := hmin k (D.inner 0 hki) (hkc.trans hc)
        rwa [D.column 0 hi, D.column 0 hki] at this
      rintro (⟨hc, hmin⟩ | ⟨hc, hmin⟩)
      · exact conv (D.lead t) hc hmin
      · exact conv (D.lead' t) hc hmin
    obtain ⟨r1, r2⟩ := hrest g (D.inner 0 hi) hk t (by omega) h2
    have g0 : gap w.1.col (plc r α c t) Ξ g = 0 := by rw [← lev_gap, r2, sub_self]
    exact ⟨g0, by unfold gap at g0 ⊢; rw [r1]; exact g0⟩
  · obtain ⟨a, ha, Ξ', hI⟩ := C.view t (by omega) h2 β p hp hl
    obtain rfl := hview t (by omega) h2.le β p a Ξ' hp hI
    exact ⟨a, ha, hI⟩
  · obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
    have h6 := C.n6
    obtain ⟨f, hf⟩ : (N.erase i).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.pred_card_le_card_erase (s := N) (a := i)
      omega
    obtain ⟨q1, q2⟩ := Finset.mem_erase.1 hf
    obtain ⟨i1, i2⟩ := (hNK f).1 q2
    exact ⟨f, q1, (D.inner t i1).foll, by rw [← lev_gap, (hrest f i1 i2 t h1 h2).2, sub_self], key h1 h2 i2⟩

/-- **From the arrival to one `Ξ`**, `n ≥ 8`: four more epochs give a `Stage`. -/
theorem stage (hn : 8 ≤ w.1.n) {v v' : ℕ} (hv : s ≤ v) (hE : r.EpochsBetween 4 v v') (hT : v' ≤ T)
    (h : ∀ t, v ≤ t → t ≤ T → (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b)
    (h' : ∀ t, v ≤ t → t ≤ T → (plc r α c t l').1 = b' ∧ (tgt r α c t l').1 = b') : ∃ Ξ, Stage r α c e b b' l l' Ξ v' T := by
  have hB : NoSignal r α c v T := fun t h1 h2 g _ _ β p hp => by
    rcases C.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h t h1 h2.le).1
    · exact (h' t h1 h2.le).1
  have hV : SevenSeenInside.FinalViews r α c v T := fun t h1 h2 β p hp hl => by
    obtain ⟨a, -, Ξ, hI⟩ := C.view t (hv.trans h1) h2 β p hp hl
    exact ⟨a, Ξ, hI⟩
  have hvv := epochs_le hE
  obtain ⟨t₁, E₁, t₂, E₂, t₃, E₃, t₄, E₄, h4⟩ := hE
  have h4 : t₄ ≤ v' := h4
  have k3 := E₃.1
  have k4 := E₄.1
  obtain ⟨Ξ, hnear, hview, -, hrest⟩ := SevenSeenInside.one_xi C.duo hn hB hV E₁ E₂ E₃ E₄ (h4.trans hT)
  exact ⟨Ξ, C.stage_of hv hvv h h' fun _ _ => ⟨fun t h1 h2 => hnear t (by omega) h2, fun t h1 h2 => hview t (by omega) h2,
    fun g hg hk t h1 h2 => hrest g hg hk t (by omega) h2⟩⟩

end Calm

/-- The steps of a leader reach its base column within `size` epochs. -/
theorem size_steps (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hα : 0 < α) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) :
    1 / 3 ≤ (SevenStartEnds.size δ w.1 : ℝ) * (2 * (δ / α) / w.1.n) := by
  have hF₀ : IsFrame w.1.n α c (Finset.univ.image (r.posAt 0)) := by rw [start_at hr]; exact hF
  have hb := spacing δ hδ w r hr hn h2 α c 0 (fun u hu => absurd hu (Nat.not_lt_zero u)) hF₀
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  rw [hh] at hb
  have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have c1 := Nat.le_ceil (height w.1 / δ)
  have c2 := Nat.le_ceil (width w.1 / δ)
  rw [div_le_iff₀ hδ] at c1 c2
  have d1 : (0 : ℝ) ≤ ⌈height w.1 / δ⌉₊ * δ := by positivity
  have d2 : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ * δ := by positivity
  have e1 : (SevenStartEnds.size δ w.1 : ℝ) * (2 * (δ / α) / w.1.n) =
      (2 * (⌈height w.1 / δ⌉₊ * δ + ⌈width w.1 / δ⌉₊ * δ)) / (α * w.1.n) := by
    unfold SevenStartEnds.size; push_cast; field_simp
  rw [e1, le_div_iff₀ (by positivity)]
  nlinarith

/-- **From the hypotheses of `SevenSeen.InsideEnds` and `NoService` to `Calm`.** -/
theorem calm_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 6 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) (hN : NoService r α c s T) :
    ∃ e b b' l l', Calm r α c e b b' l l' s T := by
  obtain ⟨e, b, b', l, l', Te, D⟩ := SevenSeenInside.duo_of hδ hr (by omega) ho h2 hF
  have hq : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H :=
    fun t h1 h3 => by
      obtain ⟨g1, g2⟩ := Te.inside_view (hI t h1 h3)
      exact ⟨g1, g2 ho⟩
  refine ⟨e, b, b', l, l', D, hn, fun t h1 h3 β p hp => ?_, hq, fun t h1 h3 β p hp hl => ?_⟩
  · obtain ⟨o1, o2⟩ := hI t h1 h3 β p hp
    have hb := SevenSeen.base_ne (by omega) ho hp.1
    have hp' : Leads (tgt r α c t) β p := Settle.same_lead D.n5 (D.cells t) (fun j => ((D.stay t).2 j).2) hp
    exact ⟨⟨inside_abs hb hp.2 o1, inside_abs hb hp'.2 o2⟩, o1⟩
  · obtain ⟨g1, g2⟩ := hq t h1 h3.le
    have hL : LeadLooks r α c t p := ⟨hl, ⟨β, hp⟩, fun h => g1 (SevenSeen.wait_iff.1 h)⟩
    obtain ⟨a, ha, -, Ξ, h | h⟩ := (hS p t h1 h3 hL).resolve_left fun h => g2 (SevenSeen.home_iff.1 h)
    · exact absurd h (hN t h1 h3 β p hp hl a Ξ)
    · exact ⟨a, ha, Ξ, h⟩

/-- **Item (1): no signal is obeyed once the leaders have arrived**, for even `n ≥ 8`.  The hypotheses are those of
`SevenSeen.InsideEnds` and `NoService`; after `size` epochs places and targets of the leaders are on the base columns, so
`NoSignal` holds on the rest of the stretch. -/
theorem noSignal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {v : ℕ}
    (hE : r.EpochsBetween (SevenStartEnds.size δ w.1) s v) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) (hN : NoService r α c s T) :
    (∀ t, v ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → (plc r α c t l).1 = b ∧ (tgt r α c t l).1 = b) ∧
      NoSignal r α c v T := by
  obtain ⟨e, b, b', l, l', C⟩ := calm_of hδ hr (by omega) ho h2 hF hS hI hN
  have hs := size_steps hδ hr (by omega) h2 (C.duo.stay 0).1 hF
  have home : ∀ t, v ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β :=
    fun t h1 h3 β p hp => by
      rcases C.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact C.arrives hs hE t h1 h3
      · exact C.symm.arrives hs hE t h1 h3
  exact ⟨home, fun t h1 h3 g _ _ β p hp => (home t h1 h3.le β p hp).1⟩

end arrival

/-- **`SevenSeen.InsideEnds` for even `n ≥ 8` and stretches in which no leader sees a service**: `43 · size` epochs contain a
time at which the start is over.  The hypotheses after the epochs are those of `InsideEnds` and `NoService`. -/
theorem over_of_noService : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    SevenSeenInside.NoService r α c s T → ∃ u ≤ T, Over r α c u := by
  refine ⟨43, fun δ hδ w hn ho h2 r hr α c hF s T hE ⟨hS, hI⟩ hN => ?_⟩
  obtain ⟨e, b, b', l, l', C⟩ := calm_of hδ hr (by omega) ho h2 hF hS hI hN
  have hs := size_steps hδ hr (by omega) h2 (C.duo.stay 0).1 hF
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨v, E₁, E₂⟩ := epochs_add (SevenStartEnds.size δ w.1) (b := 42) (epochs_fewer hE (by omega))
  obtain ⟨v', E₂, E₃⟩ := epochs_add 4 (b := 38) E₂
  have h3 := epochs_le E₃
  obtain ⟨Ξ, S⟩ := C.stage hn (epochs_le E₁) E₂ h3 (C.arrives hs E₁) (C.symm.arrives hs E₁)
  exact S.ends E₃ le_rfl


end SevenSeenOver

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
