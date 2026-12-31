module

public import MobilityMatters.Survey.Separation.Async.SevenSmallCallers

/-!
# Seventh revision for `separation/async`: eight robots.  Under own ranks, with two colours and even `n ≥ 8`, late signals are right and held

Hub task 7336, which continues 7325 (`Async/SevenSmallCallers.lean`) and 7320 (`Async/SevenCallerChain.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task 7113),
never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements below are
ours.  No survey row is booked.

| source | Lean (`SevenEightHalves.`) | status |
|---|---|---|
| p. 187, the signals of one half with two no-callers `x`, `y`, `x` closer | `Sees`, `Pair` | DEFINITION (`SevenCallerChain.Sight`, `Track` with two no-callers and the clauses `near`, `wide`, exact `last`) |
| ours: which levels two consecutive views leave | `Pair.up`, `Pair.tops` | PROVED (CONDITIONAL: `Pair`) |
| ours: the farther no-caller is never let go | `Pair.noGo` | PROVED (CONDITIONAL: `Pair`) |
| ours: every reading has the level of the last view | `Pair.level` | PROVED (CONDITIONAL: `Pair`; from the sixth epoch on) |
| ours: signals are held; a leader called back gives no signal | `Pair.held`, `Pair.keeps`, `Pair.right` | PROVED (CONDITIONAL: `Pair`) |
| p. 188, ours: at a last signal under the own rank all no-callers are exactly on their rows | `rows_look`, `rows_of` | PROVED (CONDITIONAL: the premises of one *Look*; `Field`, own rank) |
| p. 187, ours: the signal point of a closer follower is farther from the base column | `wide_of` | PROVED (CONDITIONAL: `Team`) |
| ours: a half is a `Pair` for any two of its no-callers | `pair_of` | PROVED (CONDITIONAL: `Field`, two colours, own ranks in this half) |
| ours: a half with two no-callers is right and held by itself | `right_pair` | PROVED (CONDITIONAL: the same; 13 epochs) |
| ours: both halves are right and held | `both_two`, `held_two`, `stays_two`, `pending_two` | PROVED (CONDITIONAL: `Field`, two colours, own ranks) |
| ours: even `n ≥ 8`, two colours: all late signals are right and held | `held_even` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks on the stretch; 21 epochs) |
| ours: the same teams: after a late last signal no leader leaves its base column | `stays_even` | PROVED (CONDITIONAL: the same; 24 epochs) |
| p. 188, ours: at a late last signal nothing from a signal is pending | `pending_even` | PROVED (CONDITIONAL: the same; 22 epochs) |
| ours: conclusions of `LateRight`, `SomeRight`, `LateStill`, even `n ≥ 8`, two colours | `lateRight_even`, `someRight_even`, `lateStill_even`, `late_even` | PROVED from `LateOwn` (CONDITIONAL: `LateOwn` is OPEN) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no homecoming,
every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside` (`SevenSeen.lean`) on the
stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is not proved here.  "Two
colours" is `(palette w.1.col).card ≤ 2`.  "Own ranks": every last signal of the stretch is an `OwnRank` (`SevenLateClear.lean`), the text of the
open statement `SevenStillSignals.LateOwn`.  A *caller* (`Caller`, `ThreeClean.lean`) is the closest follower of the colour of a leader; a
*no-caller* of a half (`SevenCallerChain.noCallers`) is the caller of neither leader.  The hypothesis `SevenSmallCallers.SomeThree` of
`SevenSmallCallers.held_eight`, `stays_eight`, `pending_eight` and `late_eight` is not needed any more.

## The answer to the questions of the task

1. *Which pairs of levels are left?*  Let the leader see `X`, and let `Y ≠ X` be read before its next *Look*.  Then `X < Y ≤ X + 1/3`, and each
   no-caller that is not the reader was on `X` and is on its row under `Y` (`Pair.tops`).  No chain is left: `Pair.level` gives `Y = X`.  It uses ONE
   half with two no-callers; the other half is not needed.
2. *`held_eight` without `SomeThree`?*  Yes: `held_even`.
3. *`stays_eight`, `pending_eight`, `late_eight` without `SomeThree`?*  Yes: `stays_even`, `pending_even`, `late_even`.

## Why

Let `x` be closer than `y`, let `ρ` be the depth of a row (`3/2` or `5/2`), and let `X < Y` be read on one leg.

* **Not far below** (`Pair.above`).  When `y` was called `x` was on its row, and `x` only falls; so from then on `y ≥ x + ρ x - 5/2`.
* **Exact rows** (`rows_look`).  At a last signal under the own rank a no-caller off its row would call a leader, in a legitimate final phase a
  leader of its own colour; so it would be a caller.
* **The ray** (`Pair.closer`).  A leader at the signal point of `f` that reads a lower level is on the ray of a follower closer than `f`.
* **`y` is never let go** (`Pair.noGo`).  Otherwise `x` falls from its row under `Z` to its row under `X₁ < Z` by an older signal.  Since then `y`
  stands on `X₁`.  If this signal was right, `x` was let go too, under a level at which `y` cannot be seen; if not, `y` was too low.
* **Signals to a caller**: `x` and `y` both fall from `X`; then `y` is below `X - 1` against `Pair.above` (`Pair.both`).
* **Signals to `y`** (`Pair.farther`): `x` was let go, and the leader was on the ray of a closer follower `e` on its row.  `e` has to rise to its row under
  `Y`, so there is a last signal on this leg, and `y` is on its row then (exact rows), against `Pair.above`.
* **Signals to `x`**: `y` falls from `X`, so it was let go, against `Pair.noGo`.
* **Held** (`Pair.held`): if `f ≠ y` is let go, `y` falls by an older signal, so `y` was let go before.

If some half has three no-callers the results of `SevenSmallCallers` apply; else each half has exactly two (`SevenSmallCallers.eight_left`).

## Computed, not proved here

A random search in exact integer arithmetic, 13 CPU-minutes, posted on the task before the proof; `n = 8`, two colours, two no-callers in each half.
Idle starts (place = target): 451,105 signals and 284,753 last signals under the own rank, no wrong rank and no level other than the last view.
Planted starts (a run need not reach them): 985,691 signals, wrong ones only in the first epoch.  Control: the program finds the homecoming of
task 7160.  The search is not exhaustive.

## Not proved here

Three colours or more; `LateOwn`; that `Seen` and `Inside` hold late.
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

namespace SevenEightHalves

open SevenSpan (plc tgt)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLastThenSignal (last_such)
open SevenLateSignals (last_look LeadReads RightSignal Reads)
open SevenHeldSignals (Field field_of Gives HeldUntil)
open SevenHeldService (AllHeld way_on still half_or look_view)
open SevenApartTwo (drift one_way)
open SevenLateClear (OwnRank)
open SevenOwnRank (AllRight own_look)
open SevenRecentMover (caller_of one_caller)
open SevenCallerChain (Call Idle Stands circ_of level_le level_eq same_ray noCallers Rested moves_or idle_moves called_reads epoch_times)

/-! ## One half in numbers -/

section numbers

variable {N : ℕ} {H Q : Finset (Fin N)} {a d ρ κ : Fin N → ℝ} {x y : Fin N}

/-- `SevenCallerChain.Sight` with the order of the service: a leader that is on the ray of `g`, or goes out on it, sees all followers closer than
`g` on their rows. -/
structure Sees (H : Finset (Fin N)) (a d ρ κ h : Fin N → ℝ) (p v p' v' X : ℝ) (g : Fin N) (σ σ' : ℝ) : Prop
    extends SevenCallerChain.Sight H a d ρ h p v p' v' X g σ σ' where
  near : 0 < σ ∨ 0 < σ' → ∀ g' ∈ H, κ g' < κ g → h g' = X - ρ g'

/-- **The events of one half with two no-callers** `x` and `y`, `x` closer than `y`.  This is `SevenCallerChain.Track` with two no-callers in place of
three, and with three facts more: the order of the service (`Sees.near`), the order of the signal points (`wide`: the signal point of a closer follower
is farther from the base column), and `last`: at a last signal under its own rank `x` and `y` are exactly on their rows. -/
structure Pair (H Q : Finset (Fin N)) (a d ρ κ : Fin N → ℝ) (x y : Fin N) (Lk : ℕ → Prop) (Sg Ls : ℕ → Fin N → Prop) (h z : ℕ → Fin N → ℝ)
    (p v p' v' : ℕ → ℝ) (μ : ℕ → ℕ) (T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  apos : ∀ g ∈ H, a g ≠ 0
  sub : Q ⊆ H
  hx : x ∈ Q
  hy : y ∈ Q
  lt : κ x < κ y
  only : ∀ c ∈ Q, c = x ∨ c = y
  wide : ∀ g ∈ H, ∀ g' ∈ H, κ g < κ g' → |a g'| ≤ |a g|
  mono : ∀ i j, i ≤ j → μ i ≤ μ j
  step : ∀ k, μ 0 ≤ k → k < T →
    (Lk k ∧ p (k + 1) = p k ∧ v (k + 1) = v k ∧
      ((∃ X g σ σ', Sees H a d ρ κ (h k) (p k) (v k) (p' (k + 1)) (v' (k + 1)) X g σ σ') ∨ (p k = 0 ∧ p' (k + 1) = 0))) ∨
    (¬ Lk k ∧ p' (k + 1) = p' k ∧ v' (k + 1) = v' k ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (k + 1) = p k + β * (p' k - p k) ∧ v (k + 1) = v k + β * (v' k - v k))
  prev : ∀ n < 12, ∀ j, μ (n + 1) ≤ j → j ≤ T → ∃ u, μ n ≤ u ∧ u < j ∧ Lk u ∧ ∀ k, u < k → k < j → ¬ Lk k
  sig : ∀ k f, μ 0 ≤ k → k < T → Sg k f → f ∈ H ∧ ¬ Lk k ∧ p k ≠ 0 ∧ ∃ Y, Call H a d ρ κ (h k) f Y (p k) (v k) (z (k + 1) f)
  last : ∀ k f, μ 0 ≤ k → k < T → Ls k f → f ∈ H ∧ f ∉ Q ∧ ¬ Lk k ∧ p k = 0 ∧ h (k + 1) f = h k f ∧
    ∃ Ξ, |h k f - (Ξ - ρ f)| ≤ 1 / 4 ∧ ∀ c ∈ Q, h k c = Ξ - ρ c
  fall : ∀ c ∈ Q, ∀ i j, μ 0 ≤ i → i ≤ j → j ≤ T → h j c ≤ h i c
  after : ∀ k f, μ 0 ≤ k → Sg k f → ∀ i j, k < i → i ≤ j → j ≤ T → Idle Sg Ls f (k + 1) j → z (k + 1) f ≤ h j f ∧ h j f ≤ h i f ∧ h i f ≤ h k f
  drift : ∀ k f, μ 0 ≤ k → Ls k f → ∀ i j j', k < i → i ≤ j → j ≤ j' → j' ≤ T → Idle Sg Ls f (k + 1) j' → |h j' f - h i f| ≤ 1 / 2 ∧
    ((h i f ≤ h j f ∧ h j f ≤ h j' f) ∨ (h j' f ≤ h j f ∧ h j f ≤ h i f))
  past : ∀ n < 12, ∀ g ∈ H, ∀ i, μ (n + 1) ≤ i → i ≤ T → (∀ j, i ≤ j → j ≤ T → Idle Sg Ls g i j → h j g = h i g) ∨
    ∃ k, μ n ≤ k ∧ k < i ∧ (Sg k g ∨ Ls k g) ∧ Idle Sg Ls g (k + 1) i

namespace Pair

variable {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ} {p v p' v' : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}
  (S : Pair H Q a d ρ κ x y Lk Sg Ls h z p v p' v' μ T)

include S

/-- On a ray, without a *Look* of the leader. -/
theorem go {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i ≤ j) (jT : j ≤ T) (nl : ∀ k, i ≤ k → k < j → ¬ Lk k) {g : Fin N} {X s σ' : ℝ}
    (o' : On (a g) (d g) X σ' (p' i) (v' i)) (o : On (a g) (d g) X s (p i) (v i)) :
    On (a g) (d g) X σ' (p' j) (v' j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ On (a g) (d g) X (s + β * (σ' - s)) (p j) (v j) := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨o', 0, le_rfl, zero_le_one, by simpa using o⟩
  | succ j ij ih =>
    obtain ⟨i1, β, b0, b1, i2⟩ := ih (by omega) fun k k1 k2 => nl k k1 (by omega)
    obtain ⟨-, x1, x2, γ, c0, c1, y1, y2⟩ := (S.step j (by omega) (by omega)).resolve_left fun hx => nl j ij (Nat.lt_succ_self j) hx.1
    refine ⟨by rw [x1, x2]; exact i1, β + γ * (1 - β), by nlinarith, by nlinarith, ?_⟩
    obtain ⟨e1, e2⟩ := i1
    obtain ⟨e3, e4⟩ := i2
    exact ⟨by rw [y1, e1, e3]; ring, by rw [y2, e2, e4]; ring⟩

/-- The leg after a *Look*. -/
theorem leg {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') :
    On (a g) (d g) X σ' (p' j) (v' j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ On (a g) (d g) X (σ + β * (σ' - σ)) (p j) (v j) := by
  obtain ⟨-, x1, x2, -⟩ := (S.step i h0 (by omega)).resolve_right fun hx => hx.1 hl
  exact S.go (by omega) (show i + 1 ≤ j from ij) jT (fun k k1 k2 => nl k (by omega) k2) V.goal (by rw [x1, x2]; exact V.start)

/-- A leader that is off the base column has a `Sight` at its last *Look*. -/
theorem sight {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) (off : p j ≠ 0) :
    ∃ X g σ σ', Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ' := by
  obtain ⟨-, x1, x2, hx⟩ := (S.step i h0 (by omega)).resolve_right fun hx => hx.1 hl
  refine hx.resolve_right fun ⟨y1, y2⟩ => off ?_
  have hs : ∀ j, i + 1 ≤ j → j ≤ T → (∀ k, i < k → k < j → ¬ Lk k) → p j = 0 ∧ p' j = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ _ => ⟨by rw [x1, y1], y2⟩
    | succ j ij' ih =>
      intro jT nl
      obtain ⟨i1, i2⟩ := ih (by omega) fun k k1 k2 => nl k k1 (by omega)
      obtain ⟨-, z1, -, γ, -, -, z2, -⟩ := (S.step j (by omega) (by omega)).resolve_left fun hx => nl j ij' (Nat.lt_succ_self j) hx.1
      exact ⟨by rw [z2, i1, i2]; ring, by rw [z1, i2]⟩
  exact (hs j ij jT nl).1

theorem noLast {c : Fin N} (hc : c ∈ Q) {k : ℕ} (h0 : μ 0 ≤ k) (hT : k < T) : ¬ Ls k c := fun hx => (S.last k c h0 hT hx).2.1 hc

/-- A no-caller whose height changes without a signal has an older signal. -/
theorem pend {n : ℕ} (hn : n < 12) {c : Fin N} (hc : c ∈ Q) {i j : ℕ} (h1 : μ (n + 1) ≤ i) (ij : i ≤ j) (jT : j ≤ T) (hne : h j c ≠ h i c)
    (ns : ∀ k, i ≤ k → k < j → ¬ Sg k c) : ∃ k, μ n ≤ k ∧ k < i ∧ Sg k c ∧ z (k + 1) c ≤ h j c ∧ ∀ k', k < k' → k' < j → ¬ Sg k' c := by
  have m0 := S.mono 0 n (by omega)
  have m1 := S.mono 0 (n + 1) (by omega)
  have idle : Idle Sg Ls c i j := fun k k1 k2 => ⟨ns k k1 k2, S.noLast hc (by omega) (by omega)⟩
  rcases S.past n hn c (S.sub hc) i h1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
  · exact absurd (hx j ij jT idle) hne
  have k3 := k3.resolve_right (S.noLast hc (by omega) (by omega))
  have all : Idle Sg Ls c (k + 1) j := fun u u1 u2 => (Nat.lt_or_ge u i).elim (fun hu => k4 u u1 hu) fun hu => idle u hu u2
  exact ⟨k, k1, k2, k3, (S.after k c (by omega) k3 j j (by omega) le_rfl jT all).1, fun k' q1 q2 => (all k' q1 q2).1⟩

/-- After a signal to a no-caller that is read under the level of the last view, the leader is at its signal point and stays there. -/
theorem stays {i k j : ℕ} (h1 : μ 0 ≤ i) (ik : i < k) (kj : k ≤ j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ u, i < u → u < j → ¬ Lk u) {g : Fin N}
    {X σ σ' : ℝ} (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {c : Fin N} (hc : c ∈ Q)
    (C : Call H a d ρ κ (h k) c X (p k) (v k) (z (k + 1) c)) : Stands a d p v p' v' c X j := by
  have G := S.geo
  obtain ⟨o', β, b0, b1, o⟩ := S.leg h1 ik (by omega) hl (fun u u1 u2 => nl u u1 (by omega)) V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have e := (level_le G V.mem y0 y1 o C.circ).2.2 rfl
  rw [e] at o
  obtain ⟨rfl, e2⟩ := C.own g V.mem o
  have hs : σ' = 1 := by
    refine le_antisymm V.t1 (not_lt.1 fun hx => ?_)
    have e3 : σ' < σ := by
      by_contra h9
      have h9 := not_lt.1 h9
      nlinarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h9)]
    have := V.back e3
    have := S.fall g hc i k h1 ik.le (by omega)
    linarith [C.less]
  subst hs
  obtain ⟨q1, γ, -, -, q2⟩ := S.go (by omega) kj jT (fun u u1 u2 => nl u (by omega) u2) o' o
  exact ⟨by simpa using q2, q1⟩

/-- **A leader that stands at a signal point leaves it** only at a *Look* that finds the called follower on its row, or that reads a lower level. -/
theorem stand {k j : ℕ} (h0 : μ 0 ≤ k) (kj : k ≤ j) (jT : j ≤ T) {f : Fin N} (hf : f ∈ H) {X : ℝ} (st : Stands a d p v p' v' f X k) :
    (∀ u, k ≤ u → u ≤ j → Stands a d p v p' v' f X u) ∨ ∃ w, k ≤ w ∧ w < j ∧ Lk w ∧ (∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f X u) ∧
      (h w f = X - ρ f ∨ ∃ X₁ g σ σ', Sees H a d ρ κ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g σ σ' ∧ X₁ < X ∧ X ≤ X₁ + 1 / 3) := by
  have G := S.geo
  induction j, kj using Nat.le_induction with
  | base => exact .inl fun u u1 u2 => by obtain rfl := le_antisymm u1 u2; exact st
  | succ j kj ih =>
    rcases ih (by omega) with hs | ⟨w, w1, w2, w3⟩
    swap
    · exact .inr ⟨w, w1, by omega, w3⟩
    obtain ⟨o, o'⟩ := hs j kj le_rfl
    have next : Stands a d p v p' v' f X (j + 1) → ∀ u, k ≤ u → u ≤ j + 1 → Stands a d p v p' v' f X u := fun hn u u1 u2 => by
      rcases u2.eq_or_lt with rfl | u2
      · exact hn
      · exact hs u u1 (Nat.lt_succ_iff.1 u2)
    rcases S.step j (by omega) (by omega) with ⟨x0, x1, x2, x3⟩ | ⟨-, x1, x2, γ, -, -, y1, y2⟩
    · obtain ⟨X₁, g, σ, σ', V⟩ := x3.resolve_right fun hx => S.apos f hf (by have := o.1; rw [hx.1] at this; linarith)
      obtain ⟨c1, c2, c3⟩ := level_le G V.mem V.s0 V.s1 V.start (circ_of G hf o)
      rcases c1.lt_or_eq with c1 | rfl
      · exact .inr ⟨j, kj, Nat.lt_succ_self j, x0, hs, .inr ⟨X₁, g, σ, σ', V, c1, c2⟩⟩
      obtain ⟨e1, rfl⟩ := same_ray G hf V.mem o V.s0 V.start
      by_cases e2 : σ' = 1
      · subst e2
        exact .inl (next ⟨by rw [x1, x2]; exact o, V.goal⟩)
      · exact .inr ⟨j, kj, Nat.lt_succ_self j, x0, hs, .inl (V.back (by rw [e1]; exact lt_of_le_of_ne V.t1 e2))⟩
    · refine .inl (next ⟨?_, by rw [x1, x2]; exact o'⟩)
      obtain ⟨e1, e2⟩ := o
      obtain ⟨e3, e4⟩ := o'
      exact ⟨by rw [y1, e1, e3]; ring, by rw [y2, e2, e4]; ring⟩

/-- A follower without last signals from `i` to `j` is not above its place at the first event. -/
theorem first {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i ≤ j) (jT : j ≤ T) {f : Fin N} (nL : ∀ u, i ≤ u → u < j → ¬ Ls u f) :
    ∃ w, i ≤ w ∧ w ≤ j ∧ h j f ≤ h w f ∧ Idle Sg Ls f i w := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hex : ∃ u, i ≤ u ∧ u < j ∧ Sg u f
  · obtain ⟨u, u1, u2, u3, u4⟩ := last_such hex
    obtain ⟨w, w1, w2, w3, w4⟩ := ih u u2 u1 (by omega) fun x x1 x2 => nL x x1 (by omega)
    have := (S.after u f (by omega) u3 j j u2 le_rfl jT fun x x1 x2 => ⟨u4 x x1 x2, nL x (by omega) x2⟩).2.2
    exact ⟨w, w1, by omega, this.trans w3, w4⟩
  · exact ⟨j, ij, le_rfl, le_rfl, fun x x1 x2 => ⟨fun hx => hex ⟨x, x1, x2, hx⟩, nL x x1 x2⟩⟩

/-- **A follower that is higher without a last signal in between is still on its way up from an older last signal.** -/
theorem rise {n : ℕ} (hn : n < 12) {i j : ℕ} (h1 : μ (n + 1) ≤ i) (ij : i ≤ j) (jT : j ≤ T) {f : Fin N} (hf : f ∈ H)
    (nL : ∀ u, i ≤ u → u < j → ¬ Ls u f) (lt : h i f < h j f) :
    h j f ≤ h i f + 1 / 2 ∧ ∃ v₀, μ n ≤ v₀ ∧ v₀ < i ∧ Ls v₀ f ∧ ∀ x, v₀ ≤ x → x ≤ i → h v₀ f ≤ h x f ∧ h x f ≤ h i f := by
  have m0 := S.mono 0 n (by omega)
  have m1 := S.mono 0 (n + 1) (by omega)
  obtain ⟨w, w1, w2, w3, w4⟩ := S.first (by omega) ij jT nL
  rcases S.past n hn f hf i h1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
  · rw [hx w w1 (by omega) w4] at w3
    linarith
  have all : Idle Sg Ls f (k + 1) w := fun u u1 u2 => (Nat.lt_or_ge u i).elim (fun hu => k4 u u1 hu) fun hu => w4 u hu u2
  rcases k3 with k3 | k3
  · have := (S.after k f (by omega) k3 i w k2 w1 (by omega) all).2.1
    linarith
  obtain ⟨-, -, -, -, e, -⟩ := S.last k f (by omega) (by omega) k3
  have d1 := S.drift k f (by omega) k3 (k + 1) i w (by omega) k2 w1 (by omega) all
  have d2 := (abs_le.1 (S.drift k f (by omega) k3 i i w k2 le_rfl w1 (by omega) all).1).2
  have up : h (k + 1) f ≤ h i f := by rcases d1.2 with d | d <;> linarith
  refine ⟨by linarith, k, k1, k2, k3, fun x x1 x2 => ?_⟩
  rcases x1.eq_or_lt with rfl | x1
  · exact ⟨le_rfl, by linarith⟩
  have d3 := (S.drift k f (by omega) k3 (k + 1) x w (by omega) x1 (by omega) (by omega) all).2
  have d4 := (S.drift k f (by omega) k3 x i w x1 x2 w1 (by omega) all).2
  rw [← e]
  constructor
  · rcases d3 with d | d <;> linarith
  · rcases d4 with d | d <;> linarith

/-! ### Two no-callers: every reading of a leg has one level -/

theorem ne_xy : y ≠ x := fun e => lt_irrefl _ (e ▸ S.lt)

/-- A leader that looks at the signal point of `c` while `c` is not on its row stays there until its next *Look*. -/
theorem stuck {i t : ℕ} (h0 : μ 0 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {c : Fin N} (hc : c ∈ H) (o : On (a c) (d c) X 1 (p i) (v i))
    (hr : h i c ≠ X - ρ c) {Y : ℝ} (cY : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y) : Y = X := by
  obtain ⟨e4, rfl⟩ := same_ray S.geo hc V.mem o V.s0 V.start
  have e5 : σ' = 1 := le_antisymm V.t1 (not_lt.1 fun hx => hr (V.back (by rw [e4]; exact hx)))
  obtain ⟨-, β, -, -, o⟩ := S.leg h0 it tT hl nl V
  rw [e4, e5, sub_self, mul_zero, add_zero] at o
  exact level_eq S.geo V.mem o cY

/-- A second reading on a leg is higher, by `1/3` at most. -/
theorem up {i t : ℕ} (h0 : μ 0 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {Y : ℝ} (cY : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y)
    (hne : Y ≠ X) : X < Y ∧ Y ≤ X + 1 / 3 := by
  obtain ⟨-, β, b0, b1, o⟩ := S.leg h0 it tT hl nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  obtain ⟨c1, c2, -⟩ := level_le S.geo V.mem y0 y1 o cY
  exact ⟨lt_of_le_of_ne c1 (Ne.symm hne), c2⟩

/-- **Who has to fall**: if `X` and then `Y ≠ X` are read on one leg, a no-caller that is on `Y` or on its row at the second time was on `X` at the
first one, and is on its row under `Y`. -/
theorem tops {i t : ℕ} (h0 : μ 0 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {Y : ℝ} (cY : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y)
    (hne : Y ≠ X) {c : Fin N} (hc : c ∈ Q) (ho : h t c = Y ∨ h t c = Y - ρ c) : X < Y ∧ Y ≤ X + 1 / 3 ∧ h i c = X ∧ h t c = Y - ρ c := by
  obtain ⟨lt, le⟩ := S.up h0 it tT hl nl V cY hne
  have r1 := S.geo.row c (S.sub hc)
  have fl := S.fall c hc i t h0 it.le tT
  rcases V.seen c (S.sub hc) with e | e | ⟨e1, -, e3⟩
  · refine ⟨lt, le, e, ho.resolve_left fun e' => ?_⟩
    rw [e, e'] at fl; linarith
  · exfalso
    rcases ho with e' | e' <;> rw [e, e'] at fl <;> linarith
  · exact absurd (S.stuck h0 it tT hl nl V (S.sub hc) e3 e1.ne' cY) hne

/-- After a signal to a no-caller under the level of the last view no other level is read on this leg. -/
theorem again {i u t : ℕ} (h0 : μ 0 ≤ i) (iu : i < u) (ut : u ≤ t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N}
    {X σ σ' : ℝ} (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {c : Fin N} (hc : c ∈ Q)
    (C : Call H a d ρ κ (h u) c X (p u) (v u) (z (u + 1) c)) {Y : ℝ} (cY : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y) : Y = X :=
  level_eq S.geo (S.sub hc) (S.stays h0 iu ut tT hl nl V hc C).1 cY

/-- **The farther no-caller never falls far below the closer one**: when `y` was called, `x` was on its row; the target of `y` is at most `5/2` below
the level. -/
theorem above {t : ℕ} (tT : t ≤ T) (hex : ∃ k, μ 0 ≤ k ∧ k < t ∧ Sg k y) :
    ∃ k, μ 0 ≤ k ∧ k < t ∧ Sg k y ∧ h k x + ρ x - 5 / 2 ≤ h t y := by
  obtain ⟨k, k1, k2, k3, k4⟩ := last_such (P := fun k => Sg k y) hex
  obtain ⟨-, -, -, Y, C⟩ := S.sig k y k1 (by omega) k3
  have e := C.near x (S.sub S.hx) S.lt
  have := (S.after k y k1 k3 t t k2 le_rfl tT fun u u1 u2 => ⟨k4 u u1 u2, S.noLast S.hy (by omega) (by omega)⟩).1
  exact ⟨k, k1, k2, k3, by linarith [C.deep]⟩

/-- **The ray of a closer follower**: a leader at the signal point of `f` under `Z` that is on a ray under a lower level is on the ray of a follower
closer than `f`. -/
theorem closer {g f : Fin N} (hg : g ∈ H) (hf : f ∈ H) {X₁ Z s q r : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (o : On (a g) (d g) X₁ s q r)
    (o' : On (a f) (d f) Z 1 q r) (lt : X₁ < Z) : κ g < κ f := by
  have G := S.geo
  have ns : s ≠ 1 := fun e => by
    rw [e] at o
    exact lt.ne' (level_eq G hg o (circ_of G hf o'))
  by_contra hk
  rcases (not_lt.1 hk).lt_or_eq with hk | hk
  · have w := S.wide f hf g hg hk
    have e : a f = s * a g := by have h1 := o.1; have h2 := o'.1; linarith
    rw [e, abs_mul, abs_of_nonneg s0] at w
    have := abs_pos.2 (S.apos g hg)
    exact ns (le_antisymm s1 (by nlinarith))
  · obtain rfl := G.key f hf g hg hk
    exact ns (mul_right_cancel₀ (S.apos f hf) (o.1.symm.trans o'.1))

/-- A leader at the signal point of `f` under `Z` that reads a lower level sees every follower at rest. -/
theorem seeAway {w : ℕ} {f g : Fin N} (hf : f ∈ H) {X₁ Z s s' : ℝ} (o : On (a f) (d f) Z 1 (p w) (v w))
    (W : Sees H a d ρ κ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g s s') (lt : X₁ < Z) : ∀ c ∈ H, h w c = X₁ ∨ h w c = X₁ - ρ c :=
  fun c hc => by
    rcases W.seen c hc with e | e | ⟨-, -, e⟩
    · exact .inl e
    · exact .inr e
    · exact absurd (level_eq S.geo hc e (circ_of S.geo hf o)) lt.ne'

/-- While the leader is at the signal point of `f`, only `f` is called, under the same level. -/
theorem alone {u : ℕ} (h0 : μ 0 ≤ u) (uT : u < T) {f c : Fin N} (hf : f ∈ H) {Z : ℝ} (o : On (a f) (d f) Z 1 (p u) (v u)) (hx : Sg u c) :
    f = c ∧ Z - ρ c ≤ z (u + 1) c := by
  obtain ⟨-, -, -, Y, C⟩ := S.sig u c h0 uT hx
  obtain rfl := level_eq S.geo hf o C.circ
  exact C.own f hf o

/-- There is no last signal while the leader is at a signal point. -/
theorem noLs {u : ℕ} (h0 : μ 0 ≤ u) (uT : u < T) {f c : Fin N} (hf : f ∈ H) {Z : ℝ} (o : On (a f) (d f) Z 1 (p u) (v u)) : ¬ Ls u c := fun hx => by
  have q := o.1
  rw [(S.last u c h0 uT hx).2.2.2.1] at q
  exact S.apos f hf (by linarith)

/-- A called follower does not go below its row while the leader is at its signal point. -/
theorem floor {k w : ℕ} (h0 : μ 0 ≤ k) (kw : k ≤ w) (wT : w < T) {f : Fin N} (hf : f ∈ H) {Z : ℝ} (hs : Sg k f)
    (st : ∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f Z u) : Z - ρ f ≤ h w f := by
  rcases kw.eq_or_lt with rfl | kw
  · obtain ⟨-, -, -, Y, C⟩ := S.sig k f h0 wT hs
    have := (S.alone h0 wT hf (st k le_rfl le_rfl).1 hs).2
    linarith [C.less]
  obtain ⟨u, u1, u2, u3, u4⟩ := last_such (P := fun u => Sg u f) ⟨k, le_rfl, kw, hs⟩
  have e := (S.alone (by omega) (by omega) hf (st u u1 u2.le).1 u3).2
  exact e.trans (S.after u f (by omega) u3 w w u2 le_rfl wT.le fun c c1 c2 =>
    ⟨u4 c c1 c2, S.noLs (by omega) (by omega) hf (st c (by omega) c2.le).1⟩).1

/-- **A follower on its row under a waiting `x` does not rise.**  Let `e` be at most on its row under `L` while `x` is not below `L`.  If `e` is above
this row later, it obeyed a last signal in between, and at the first one all no-callers were on their rows under some `Ξ ≤ L + 1/4`. -/
theorem low {n : ℕ} (hn : n < 12) {u j : ℕ} (h1 : μ (n + 1) ≤ u) (uj : u ≤ j) (jT : j ≤ T) {e : Fin N} (he : e ∈ H) {L : ℝ}
    (eu : h u e ≤ L - ρ e) (xu : L ≤ h u x) (ej : L - ρ e < h j e) :
    ∃ v₀ Ξ, u ≤ v₀ ∧ v₀ < j ∧ Ls v₀ e ∧ Ξ ≤ L + 1 / 4 ∧ ∀ c ∈ Q, h v₀ c = Ξ - ρ c := by
  have m0 := S.mono 0 n (by omega)
  have m1 := S.mono 0 (n + 1) (by omega)
  have rx := S.geo.row x (S.sub S.hx)
  have key : ∀ j', u ≤ j' → j' ≤ T → (∀ k, u ≤ k → k < j' → ¬ Ls k e) → h j' e ≤ L - ρ e := fun j' a1 a2 a3 => by
    by_contra q
    obtain ⟨-, v₀, v1, v2, v3, v4⟩ := S.rise hn h1 a1 a2 he a3 (by linarith [not_le.1 q])
    obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last v₀ e (by omega) (by omega) v3
    have q1 := (v4 v₀ le_rfl v2.le).2
    have q2 := S.fall x S.hx v₀ u (by omega) v2.le (by omega)
    rw [x2 x S.hx] at q2
    linarith [(abs_le.1 x1).1]
  have hex : ∃ k, u ≤ k ∧ k < j ∧ Ls k e := by
    by_contra hx
    exact absurd (key j uj jT fun k k1 k2 k3 => hx ⟨k, k1, k2, k3⟩) (not_le.2 ej)
  obtain ⟨v1, v2, v3⟩ := Nat.find_spec hex
  have q := key _ v1 (by omega) fun k k1 k2 k3 => Nat.find_min hex k2 ⟨k1, by omega, k3⟩
  obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last _ e (by omega) (by omega) v3
  exact ⟨_, Ξ, v1, v2, v3, by linarith [(abs_le.1 x1).1], x2⟩

/-- **How a leader leaves a signal point** before a later *Look* `i` under `X`: it is still there and `Z = X`; or it found `f` on its row; or it read a
lower level. -/
theorem leave {k i : ℕ} (h0 : μ 0 ≤ k) (ki : k < i) (iT : i < T) {f : Fin N} (hf : f ∈ H) {Z : ℝ} (st : Stands a d p v p' v' f Z k)
    {g : Fin N} {X σ σ' : ℝ} (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') :
    On (a f) (d f) X 1 (p i) (v i) ∨ (∃ w, k ≤ w ∧ w < i ∧ h w f = Z - ρ f) ∨
      ∃ w X₁ g₁ s s', k ≤ w ∧ w ≤ i ∧ (∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f Z u) ∧
        Sees H a d ρ κ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g₁ s s' ∧ X₁ < Z ∧ Z ≤ X₁ + 1 / 3 := by
  rcases S.stand h0 ki.le iT.le hf st with hs | ⟨w, w1, w2, w3, w4, w5 | ⟨X₁, g₁, s, s', W, l1, l2⟩⟩
  · obtain ⟨o, -⟩ := hs i ki.le le_rfl
    obtain ⟨c1, c2, -⟩ := level_le S.geo V.mem V.s0 V.s1 V.start (circ_of S.geo hf o)
    rcases c1.lt_or_eq with c1 | rfl
    · exact .inr (.inr ⟨i, X, g, σ, σ', ki.le, le_rfl, hs, V, c1, c2⟩)
    · exact .inl o
  · exact .inr (.inl ⟨w, w1, w2, w5⟩)
  · exact .inr (.inr ⟨w, X₁, g₁, s, s', w1, w2.le, w4, W, l1, l2⟩)

/-- **The farther no-caller is never let go.**  Let `y` be called under `Z`, and let the leader stay at its signal point until it reads a lower level
`X₁`.  Then `x` would fall from its row under `Z` to its row under `X₁`, from an older signal; but `y` stands still on `X₁` from this signal on, so `x`
was not let go. -/
theorem noGo {k w : ℕ} (h1 : μ 2 ≤ k) (kw : k ≤ w) (wT : w < T) {Z : ℝ} (hs : Sg k y)
    (st : ∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' y Z u) {g₁ : Fin N} {X₁ s s' : ℝ}
    (W : Sees H a d ρ κ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g₁ s s') (lt : X₁ < Z) (le : Z ≤ X₁ + 1 / 3) : False := by
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 2 (by omega)
  have xH := S.sub S.hx
  have yH := S.sub S.hy
  have rx := G.row x xH
  have ry := G.row y yH
  have see := S.seeAway yH (st w kw le_rfl).1 W lt
  have fl := S.floor (by omega) kw wT yH hs st
  have yw : h w y = X₁ := (see y yH).resolve_right fun e => by linarith
  have xk : h k x = Z - ρ x := by
    obtain ⟨-, -, -, Y, C⟩ := S.sig k y (by omega) (by omega) hs
    rw [← level_eq G yH (st k le_rfl kw).1 C.circ]
    exact C.near x xH S.lt
  have f1 := S.fall x S.hx k w (by omega) kw wT.le
  have xw : h w x = X₁ - ρ x := (see x xH).resolve_left fun e => by rw [e, xk] at f1; linarith
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := S.pend (n := 1) (by omega) S.hx h1 kw wT.le (by rw [xw, xk]; intro e; linarith)
    fun u u1 u2 hu => S.ne_xy (S.alone (by omega) (by omega) yH (st u u1 u2.le).1 hu).1
  rw [xw] at j4
  have j1 : μ 1 ≤ j := j1
  obtain ⟨-, -, off, Z', C⟩ := S.sig j x (by omega) (by omega) j3
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev 0 (by omega) j j1 (by omega)
  obtain ⟨X', g, σ, σ', V⟩ := S.sight i1 i2 (by omega) i3 i4 off
  have f2 := S.fall y S.hy j w (by omega) (by omega) wT.le
  rw [yw] at f2
  by_cases hZ : Z' = X'
  swap
  · obtain ⟨-, -, -, e⟩ := S.tops i1 i2 (by omega) i3 i4 V C.circ hZ S.hy (C.others y yH S.ne_xy)
    rw [e] at f2
    linarith [C.deep]
  subst hZ
  have sj := S.stays i1 i2 le_rfl (by omega) i3 i4 V S.hx C
  have own := (C.own x xH sj.1).2
  rcases S.stand (by omega) j2.le (by omega) xH sj with hs' | ⟨w', w1, w2, -, w4, w5 | ⟨X₂, g₂, s₂, s₂', W', l1, -⟩⟩
  · have := level_eq G xH (hs' k j2.le le_rfl).1 (circ_of G yH (st k le_rfl kw).1)
    linarith
  · have := S.fall x S.hx w' k (by omega) w2.le (by omega)
    rw [w5, xk] at this
    linarith
  · have := S.fall y S.hy w' w (by omega) (by omega) wT.le
    rw [yw] at this
    rcases S.seeAway xH (w4 w' w1 le_rfl).1 W' l1 y yH with e | e <;> rw [e] at this <;> linarith

/-- **`x` and `y` do not both wait on `X`** when a higher level is read on the same leg and `y` is not called in between. -/
theorem both {i t : ℕ} (h1 : μ 1 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) {X Y : ℝ} (le : Y ≤ X + 1 / 3) (xi : h i x = X)
    (yi : h i y = X) (yt : h t y = Y - ρ y) (lt : X < Y) (qy : ∀ u, i < u → u < t → ¬ Sg u y) : False := by
  have m0 := S.mono 0 1 (by omega)
  have rx := S.geo.row x (S.sub S.hx)
  have ry := S.geo.row y (S.sub S.hy)
  have qy' : ∀ u, i ≤ u → u < t → ¬ Sg u y := fun u u1 u2 hu => by
    rcases u1.eq_or_lt with rfl | u1
    · exact (S.sig _ y (by omega) (by omega) hu).2.1 hl
    · exact qy u u1 u2 hu
  obtain ⟨k, k1, k2, k3, -⟩ := S.pend (n := 0) (by omega) S.hy h1 it.le tT (by rw [yi, yt]; intro e; linarith) qy'
  obtain ⟨k', q1, q2, q3, q4⟩ := S.above tT ⟨k, k1, by omega, k3⟩
  have := S.fall x S.hx k' i q1 (not_lt.1 fun hk => qy' k' hk.le q2 q3) (by omega)
  linarith

/-- **No signal to `y` under another level**: `farther` is the step in which `x` falls from `X`, all closer followers are on their rows under `Y`, and
neither `x` nor `y` is called on this leg. -/
theorem farther {i t : ℕ} (h1 : μ 3 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {Y : ℝ} (cY : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y)
    (hn : ∀ g ∈ H, κ g < κ y → h t g = Y - ρ g) (qt : ∀ u, i < u → u < t → ¬ Sg u x ∧ ¬ Sg u y) : Y = X := by
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 2 (by omega)
  have m2 := S.mono 2 3 (by omega)
  have xH := S.sub S.hx
  have yH := S.sub S.hy
  have rx := G.row x xH
  have ry := G.row y yH
  by_contra hne
  have xt := hn x xH S.lt
  obtain ⟨lt, le, xi, -⟩ := S.tops (by omega) it tT hl nl V cY hne S.hx (.inr xt)
  have yi : h i y = X ∨ h i y = X - ρ y := by
    rcases V.seen y yH with e | e | ⟨e1, -, e3⟩
    · exact .inl e
    · exact .inr e
    · exact absurd (S.stuck (by omega) it tT hl nl V yH e3 e1.ne' cY) hne
  have qt' : ∀ c ∈ Q, ∀ u, i ≤ u → u < t → ¬ Sg u c := fun c hc u u1 u2 hu => by
    rcases u1.eq_or_lt with rfl | u1
    · exact (S.sig _ c (by omega) (by omega) hu).2.1 hl
    · rcases S.only c hc with rfl | rfl
      · exact (qt u u1 u2).1 hu
      · exact (qt u u1 u2).2 hu
  -- `y`, once called, is not much below `X`
  have yl : ∀ j, i ≤ j → j ≤ t → (∃ k, μ 0 ≤ k ∧ k < j ∧ Sg k y) → X - 1 ≤ h j y := fun j j1 j2 hex => by
    obtain ⟨k, k1, k2, k3, k4⟩ := S.above (by omega) hex
    have := S.fall x S.hx k i k1 (not_lt.1 fun hk => qt' y S.hy k hk.le (by omega) k3) (by omega)
    linarith
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := S.pend (n := 2) (by omega) S.hx h1 it.le tT (by rw [xt, xi]; intro e; linarith) (qt' x S.hx)
  rw [xt] at k4
  have k1 : μ 2 ≤ k := k1
  obtain ⟨-, -, off, Z, C⟩ := S.sig k x (by omega) (by omega) k3
  obtain ⟨i', i1, i2, i3, i4⟩ := S.prev 1 (by omega) k k1 (by omega)
  have i1 : μ 1 ≤ i' := i1
  obtain ⟨X', g', s, s', V'⟩ := S.sight (by omega) i2 (by omega) i3 i4 off
  by_cases hZ : Z = X'
  swap
  · -- `x` was called under another level than the last view: then `y` is on its row, and too low
    obtain ⟨-, y0, y1, y2⟩ := S.tops (by omega) i2 (by omega) i3 i4 V' C.circ hZ S.hy (C.others y yH S.ne_xy)
    have y3 := S.fall y S.hy k i (by omega) k2.le (by omega)
    rw [y2] at y3
    have ex : ∃ j, μ 0 ≤ j ∧ j < i ∧ Sg j y := by
      by_contra hno
      obtain ⟨j, j1, j2, j3, -⟩ := S.pend (n := 0) (by omega) S.hy i1 i2.le (by omega) (by rw [y1, y2]; intro e; linarith)
        fun u u1 u2 hu => hno ⟨u, by omega, by omega, hu⟩
      exact hno ⟨j, j1, by omega, j3⟩
    have := yl i le_rfl it.le ex
    rcases yi with e | e <;> rw [e] at this y3 <;> linarith [C.deep]
  subst hZ
  have st := S.stays (by omega) i2 le_rfl (by omega) i3 i4 V' S.hx C
  have own := (C.own x xH st.1).2
  rcases S.leave (by omega) k2 (by omega) xH st V with o | ⟨w, w1, w2, w3⟩ | ⟨w, X₁, e, s₁, s₁', w1, w2, w4, W, l1, l2⟩
  · exact hne (S.stuck (by omega) it tT hl nl V xH o (by rw [xi]; intro e; linarith) cY)
  · have := S.fall x S.hx w i (by omega) w2.le (by omega)
    rw [w3, xi] at this
    linarith
  -- `x` was let go: the leader was on the ray of a closer follower `e`, which was on its row
  have ow := (w4 w w1 le_rfl).1
  have ec := S.closer W.mem xH W.s0 W.s1 W.start ow l1
  have eH := W.mem
  have re := G.row e eH
  have see := S.seeAway xH ow W l1
  have fx := S.floor (by omega) w1 (by omega) xH k3 w4
  have xw : h w x = X₁ := (see x xH).resolve_right fun q => by linarith
  have ek := C.near e eH ec
  have ew : h w e = X₁ - ρ e := (see e eH).resolve_left fun q => by
    have := (S.rise (n := 1) (by omega) k1 w1 (by omega) eH (fun u u1 u2 => S.noLs (by omega) (by omega) xH (w4 u u1 u2.le).1)
      (by rw [ek, q]; linarith)).1
    rw [q, ek] at this
    linarith
  have xi' := S.fall x S.hx w i (by omega) w2 (by omega)
  rw [xi, xw] at xi'
  have ei : h i e = X - ρ e := by
    have a1 : h i e ≤ X₁ - ρ e := not_lt.1 fun hlt => by
      obtain ⟨j, Ξ, j1, j2, -, j4, j5⟩ := S.low (n := 1) (by omega) (show μ 2 ≤ w by omega) w2 (by omega) eH ew.le xw.ge hlt
      have := S.fall x S.hx j i (by omega) j2.le (by omega)
      rw [j5 x S.hx, xi] at this
      linarith
    rcases V.seen e eH with q | q | ⟨q, -, o⟩
    · linarith
    · exact q
    · exact absurd (S.stuck (by omega) it tT hl nl V eH o q.ne' cY) hne
  have et := hn e eH (ec.trans S.lt)
  obtain ⟨j, Ξ, j1, j2, -, j4, j5⟩ := S.low (n := 2) (by omega) h1 it.le tT eH ei.le xi.ge (by rw [et]; linarith)
  have yj := j5 y S.hy
  by_cases ex : ∃ k, μ 0 ≤ k ∧ k < j ∧ Sg k y
  · have := yl j j1 j2.le ex
    linarith
  · -- `y` was never called: then the leader read one level only while it was at the signal point of `x`
    have cst : h w y = h k y := by
      by_contra q
      obtain ⟨u, q1, q2, q3, -⟩ := S.pend (n := 0) (by omega) S.hy (show μ 1 ≤ k by omega) w1 (by omega) q
        fun u u1 u2 hu => ex ⟨u, by omega, by omega, hu⟩
      exact ex ⟨u, q1, by omega, q3⟩
    rcases C.others y yH S.ne_xy with q | q <;> rcases see y yH with q' | q' <;> rw [q, q'] at cst <;> linarith

/-- Signals to `x` and `y` on one leg: to `y` always under the level of the last view, to `x` if it was on this level at the last view. -/
theorem calls {i : ℕ} (h1 : μ 3 ≤ i) (hl : Lk i) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') : ∀ t, i < t → t < T → (∀ k, i < k → k < t → ¬ Lk k) → ∀ Y,
      (Call H a d ρ κ (h t) y Y (p t) (v t) (z (t + 1) y) → Y = X) ∧
      (h i x = X → Call H a d ρ κ (h t) x Y (p t) (v t) (z (t + 1) x) → Y = X) := by
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 3 (by omega)
  have xH := S.sub S.hx
  have yH := S.sub S.hy
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro it tT nl Y
  have qt : h i x = X → Y ≠ X → (p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y) → ∀ u, i < u → u < t → ¬ Sg u x ∧ ¬ Sg u y :=
    fun xi hne cY u u1 u2 => by
      have I := ih u u2 u1 (by omega) fun k k1 k2 => nl k k1 (by omega)
      refine ⟨fun hu => ?_, fun hu => ?_⟩
      · obtain ⟨-, -, -, Y', C⟩ := S.sig u x (by omega) (by omega) hu
        obtain rfl := (I Y').2 xi C
        exact hne (S.again (by omega) u1 u2.le tT.le hl nl V S.hx C cY)
      · obtain ⟨-, -, -, Y', C⟩ := S.sig u y (by omega) (by omega) hu
        obtain rfl := (I Y').1 C
        exact hne (S.again (by omega) u1 u2.le tT.le hl nl V S.hy C cY)
  refine ⟨fun C => ?_, fun xi C => ?_⟩
  · by_contra hne
    obtain ⟨-, -, xi, -⟩ := S.tops (by omega) it tT.le hl nl V C.circ hne S.hx (.inr (C.near x xH S.lt))
    exact hne (S.farther h1 it tT.le hl nl V C.circ C.near (qt xi hne C.circ))
  · by_contra hne
    obtain ⟨lt, le, yi, yt⟩ := S.tops (by omega) it tT.le hl nl V C.circ hne S.hy (C.others y yH S.ne_xy)
    exact S.both (by omega) it tT.le hl le xi yi yt lt fun u u1 u2 => (qt xi hne C.circ u u1 u2).2

/-- **Every reading of a leg has the level of the last view of the leader**, five epochs after the start.  The reading at the time `t` is that of a
signal to `f`, or of a *Look* at the signal point of `f`. -/
theorem level {i t : ℕ} (h1 : μ 5 ≤ i) (it : i < t) (tT : t ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {f : Fin N} {Y : ℝ}
    (cY : p t ^ 2 + (Y - v t) ^ 2 = 1 / 9 ∧ v t < Y) (ho : ∀ c ∈ Q, c ≠ f → h t c = Y ∨ h t c = Y - ρ c)
    (hn : ∀ g ∈ H, κ g < κ f → h t g = Y - ρ g) : Y = X := by
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 3 (by omega)
  have m2 := S.mono 3 4 (by omega)
  have m3 := S.mono 4 5 (by omega)
  have xH := S.sub S.hx
  have yH := S.sub S.hy
  have rx := G.row x xH
  have ry := G.row y yH
  by_contra hne
  have qy : ∀ u, i < u → u < t → ¬ Sg u y := fun u u1 u2 hu => by
    obtain ⟨-, -, -, Y', C⟩ := S.sig u y (by omega) (by omega) hu
    obtain rfl := (S.calls (by omega) hl V u u1 (by omega) (fun k k1 k2 => nl k k1 (by omega)) Y').1 C
    exact hne (S.again (by omega) u1 u2.le tT hl nl V S.hy C cY)
  by_cases hfy : f = y
  · subst hfy
    obtain ⟨-, -, xi, -⟩ := S.tops (by omega) it tT hl nl V cY hne S.hx (.inr (hn x xH S.lt))
    refine hne (S.farther (by omega) it tT hl nl V cY hn fun u u1 u2 => ⟨fun hu => ?_, qy u u1 u2⟩)
    obtain ⟨-, -, -, Y', C⟩ := S.sig u x (by omega) (by omega) hu
    obtain rfl := (S.calls (by omega) hl V u u1 (by omega) (fun k k1 k2 => nl k k1 (by omega)) Y').2 xi C
    exact hne (S.again (by omega) u1 u2.le tT hl nl V S.hx C cY)
  obtain ⟨lt, le, yi, yt⟩ := S.tops (by omega) it tT hl nl V cY hne S.hy (ho y S.hy (Ne.symm hfy))
  by_cases hfx : f = x
  swap
  · obtain ⟨-, -, xi, -⟩ := S.tops (by omega) it tT hl nl V cY hne S.hx (ho x S.hx (Ne.symm hfx))
    exact S.both (by omega) it tT hl le xi yi yt lt qy
  -- a signal to `x`: then `y` was let go
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := S.pend (n := 4) (by omega) S.hy h1 it.le tT (by rw [yi, yt]; intro e; linarith) fun u u1 u2 hu => by
    rcases u1.eq_or_lt with rfl | u1
    · exact (S.sig _ y (by omega) (by omega) hu).2.1 hl
    · exact qy u u1 u2 hu
  rw [yt] at k4
  have k1 : μ 4 ≤ k := k1
  have m5 := S.mono 2 4 (by omega)
  obtain ⟨-, -, off, Z, C⟩ := S.sig k y (by omega) (by omega) k3
  obtain ⟨i', i1, i2, i3, i4⟩ := S.prev 3 (by omega) k k1 (by omega)
  obtain ⟨X', g', s, s', V'⟩ := S.sight (by omega) i2 (by omega) i3 i4 off
  obtain rfl := (S.calls i1 i3 V' k i2 (by omega) i4 Z).1 C
  have st := S.stays (by omega) i2 le_rfl (by omega) i3 i4 V' S.hy C
  have own := (C.own y yH st.1).2
  rcases S.leave (by omega) k2 (by omega) yH st V with o | ⟨w, w1, w2, w3⟩ | ⟨w, X₁, g₁, s₁, s₁', w1, w2, w4, W, l1, l2⟩
  · exact hne (S.stuck (by omega) it tT hl nl V yH o (by rw [yi]; intro e; linarith) cY)
  · have := S.fall y S.hy w i (by omega) w2.le (by omega)
    rw [w3, yi] at this
    linarith
  · exact S.noGo (by omega) w1 (by omega) k3 w4 W l1 l2

/-- **The leader does not leave a signal point for a lower level.** -/
theorem held {k w : ℕ} (h1 : μ 5 ≤ k) (kw : k ≤ w) (wT : w < T) {f : Fin N} (hf : f ∈ H) {Z : ℝ} (hs : Sg k f)
    (st : ∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f Z u) {g₁ : Fin N} {X₁ s s' : ℝ}
    (W : Sees H a d ρ κ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g₁ s s') (lt : X₁ < Z) (le : Z ≤ X₁ + 1 / 3) : False := by
  have G := S.geo
  have m0 := S.mono 0 2 (by omega)
  have m1 := S.mono 2 3 (by omega)
  have m2 := S.mono 3 4 (by omega)
  have m3 := S.mono 4 5 (by omega)
  have yH := S.sub S.hy
  have ry := G.row y yH
  by_cases hfy : f = y
  · subst hfy
    exact S.noGo (by omega) kw wT hs st W lt le
  have yk : h k y = Z ∨ h k y = Z - ρ y := by
    obtain ⟨-, -, -, Y, C⟩ := S.sig k f (by omega) (by omega) hs
    rw [← level_eq G hf (st k le_rfl kw).1 C.circ]
    exact C.others y yH (Ne.symm hfy)
  have ne : h w y ≠ h k y := fun e => by
    rcases yk with q | q <;> rcases S.seeAway hf (st w kw le_rfl).1 W lt y yH with q' | q' <;> rw [q, q'] at e <;> linarith
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := S.pend (n := 4) (by omega) S.hy h1 kw wT.le ne
    fun u u1 u2 hu => hfy (S.alone (by omega) (by omega) hf (st u u1 u2.le).1 hu).1
  have j1 : μ 4 ≤ j := j1
  obtain ⟨-, -, off, Z', C⟩ := S.sig j y (by omega) (by omega) j3
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev 3 (by omega) j j1 (by omega)
  obtain ⟨X, g, σ, σ', V⟩ := S.sight (by omega) i2 (by omega) i3 i4 off
  obtain rfl := (S.calls i1 i3 V j i2 (by omega) i4 Z').1 C
  have sj := S.stays (by omega) i2 le_rfl (by omega) i3 i4 V S.hy C
  have own := (C.own y yH sj.1).2
  rcases S.stand (by omega) j2.le (by omega) yH sj with hs' | ⟨w', w1, w2, -, w4, w5 | ⟨X₂, g₂, s₂, s₂', W', l1, l2⟩⟩
  · have o := (hs' k j2.le le_rfl).1
    have o' := (st k le_rfl kw).1
    have e := level_eq G yH o (circ_of G hf o')
    subst e
    exact hfy (same_ray G yH hf o zero_le_one o').2
  · have f1 := S.fall y S.hy w' k (by omega) w2.le (by omega)
    have f2 := S.fall y S.hy k w (by omega) kw wT.le
    exact ne (by linarith)
  · exact S.noGo (by omega) w1 (by omega) j3 w4 W' l1 l2

/-- **A signal is held** until a *Look* of the leader finds the called follower on its row. -/
theorem keeps {k j : ℕ} (h1 : μ 5 ≤ k) (kj : k ≤ j) (jT : j ≤ T) {X : ℝ} {f : Fin N} (hf : f ∈ H) (hs : Sg k f)
    (st : Stands a d p v p' v' f X k) : Stands a d p v p' v' f X j ∨ ∃ w, k ≤ w ∧ w < j ∧ Lk w ∧ h w f = X - ρ f := by
  have m0 := S.mono 0 5 (by omega)
  rcases S.stand (by omega) kj jT hf st with hs' | ⟨w, w1, w2, w3, w4, w5⟩
  · exact .inl (hs' j kj le_rfl)
  · refine .inr ⟨w, w1, w2, w3, w5.resolve_right ?_⟩
    rintro ⟨X₁, g₁, s, s', V₁, l1, l2⟩
    exact S.held h1 w1 (by omega) hf hs w4 V₁ l1 l2

/-- Others than `c` are not seen on their way while the leader is at the signal point of `c`. -/
theorem seen_rest {i : ℕ} {g : Fin N} {X σ σ' : ℝ} (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {c : Fin N}
    (hc : c ∈ H) (o : On (a c) (d c) X 1 (p i) (v i)) : ∀ g ∈ Q, g ≠ c → h i g = X ∨ h i g = X - ρ g := fun g' hg hgc => by
  rcases V.seen g' (S.sub hg) with e | e | ⟨-, -, e⟩
  · exact .inl e
  · exact .inr e
  · exact absurd (same_ray S.geo hc (S.sub hg) o zero_le_one e).2 hgc

/-- **On the way to the signal point of `c` the level does not change.** -/
theorem came {i j : ℕ} (h1 : μ 5 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {Y : ℝ} {c : Fin N} (hc : c ∈ H)
    (o : On (a c) (d c) Y 1 (p j) (v j)) {t' : ℝ} (V' : Sees H a d ρ κ (h j) (p j) (v j) (p' (j + 1)) (v' (j + 1)) Y c 1 t') :
    X = Y ∧ g = c ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ σ + β * (σ' - σ) = 1 := by
  have G := S.geo
  have m0 := S.mono 0 5 (by omega)
  obtain rfl := S.level h1 ij jT hl nl V (circ_of G hc o) (f := c) (S.seen_rest V' hc o) (V'.near (.inl one_pos))
  obtain ⟨-, β, b0, b1, o'⟩ := S.leg (by omega) ij jT hl nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  obtain ⟨e1, e2⟩ := same_ray G hc V.mem o y0 o'
  exact ⟨rfl, e2, β, b0, b1, e1⟩

/-- What a signal to a no-caller looks like, two epochs after the start. -/
theorem right_free {n : ℕ} (h4 : 4 ≤ n) (hn : n < 11) {k : ℕ} (h1 : μ (n + 2) ≤ k) (kT : k < T) {c : Fin N} (hc : c ∈ Q) (hx : Sg k c) :
    ∃ i Y g σ σ', μ (n + 1) ≤ i ∧ i < k ∧ Lk i ∧ (∀ u, i < u → u < k → ¬ Lk u) ∧
      Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) Y g σ σ' ∧ Call H a d ρ κ (h k) c Y (p k) (v k) (z (k + 1) c) ∧
      Stands a d p v p' v' c Y k ∧ Y - ρ c ≤ z (k + 1) c := by
  have m1 := S.mono 0 (n + 1) (by omega)
  have m2 := S.mono 5 (n + 1) (by omega)
  have m3 := S.mono 0 (n + 2) (by omega)
  obtain ⟨-, -, off, Y, C⟩ := S.sig k c (by omega) kT hx
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 1) (by omega) k h1 kT.le
  obtain ⟨X, g, σ, σ', V⟩ := S.sight (by omega) i2 kT.le i3 i4 off
  obtain rfl := S.level (by omega) i2 kT.le i3 i4 V C.circ (fun g hg => C.others g (S.sub hg)) C.near
  have st := S.stays (by omega) i2 le_rfl kT.le i3 i4 V hc C
  exact ⟨i, Y, g, σ, σ', i1, i2, i3, i4, V, C, st, (C.own c (S.sub hc) st.1).2⟩

/-- What is known at every signal: it is read under the level of the last view, on the ray of the called follower; the leader stands at the signal
point, or it has been called back at the last *Look* and has not moved yet. -/
theorem taken {n : ℕ} (h4 : 4 ≤ n) (hn : n < 11) {t : ℕ} (h1 : μ (n + 2) ≤ t) (tT : t < T) {f : Fin N} (hx : Sg t f) :
    ∃ i X σ σ', μ (n + 1) ≤ i ∧ i < t ∧ Lk i ∧ (∀ u, i < u → u < t → ¬ Lk u) ∧
      Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X f σ σ' ∧ Call H a d ρ κ (h t) f X (p t) (v t) (z (t + 1) f) ∧
      X - ρ f ≤ z (t + 1) f ∧ (Stands a d p v p' v' f X t ∨ (σ = 1 ∧ h i f = X - ρ f ∧ ∀ u, i ≤ u → u < t → ¬ Ls u f)) := by
  have G := S.geo
  have m1 := S.mono 0 (n + 1) (by omega)
  have m2 := S.mono 5 (n + 1) (by omega)
  have m3 := S.mono 0 (n + 2) (by omega)
  obtain ⟨hf, -, off, X, C⟩ := S.sig t f (by omega) tT hx
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 1) (by omega) t h1 tT.le
  obtain ⟨X₀, g, σ, σ', V⟩ := S.sight (by omega) i2 tT.le i3 i4 off
  obtain rfl := S.level (by omega) i2 tT.le i3 i4 V C.circ (fun g hg => C.others g (S.sub hg)) C.near
  obtain ⟨o', β, b0, b1, o⟩ := S.leg (by omega) i2 tT.le i3 i4 V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have e := (level_le G V.mem y0 y1 o C.circ).2.2 rfl
  have o1 := o
  rw [e] at o1
  obtain ⟨rfl, e2⟩ := C.own g V.mem o1
  refine ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e2, ?_⟩
  by_cases hs : σ' = 1
  · subst hs
    exact .inl ⟨o1, o'⟩
  have hs : σ' < 1 := lt_of_le_of_ne V.t1 hs
  have b2 : β = 0 := by
    by_contra h9
    have : 0 < β := lt_of_le_of_ne b0 (Ne.symm h9)
    nlinarith [mul_pos this (sub_pos.2 hs), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  have s1 : σ = 1 := by rw [b2] at e; linarith
  refine .inr ⟨s1, V.back (by rw [s1]; exact hs), fun u u1 u2 hu => ?_⟩
  obtain ⟨-, -, nlu, pu, -⟩ := S.last u g (by omega) (by omega) hu
  have u1 : i < u := lt_of_le_of_ne u1 fun e => nlu (e ▸ i3)
  obtain ⟨q', γ, g0, g1, q⟩ := S.leg (by omega) u1 (by omega) i3 (fun x x1 x2 => i4 x x1 (by omega)) V
  have q0 : σ + γ * (σ' - σ) = 0 := (mul_eq_zero.1 (q.1.symm.trans pu)).resolve_right (S.apos g V.mem)
  rw [q0] at q
  obtain ⟨-, δ, d0, d1, r⟩ := S.go (by omega) u2.le tT.le (fun x x1 x2 => i4 x (by omega) x2) q' q
  have := mul_right_cancel₀ (S.apos g V.mem) (r.1.symm.trans o1.1)
  nlinarith [mul_nonneg d0 (sub_nonneg.2 V.t1)]

/-- **Before a leader is called back**: a leader at the signal point of `f` under `X`, with `f` at most on its row since its last signal at the time
`v₀`, has gone out at a *Look* before `v₀`, at which `f` was on `X`. -/
theorem origin {v₀ : ℕ} (h1 : μ 9 ≤ v₀) {f : Fin N} (hv : Ls v₀ f) {X : ℝ} : ∀ i, v₀ < i → i < T → Lk i →
    (∀ x, v₀ ≤ x → x ≤ i → h x f ≤ X - ρ f) → (∃ σ', Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X f 1 σ') →
    ∃ i₁, μ 8 ≤ i₁ ∧ i₁ < v₀ ∧ Lk i₁ ∧ h i₁ f = X ∧ (∀ c ∈ Q, h i₁ c = X ∨ h i₁ c = X - ρ c) ∧ ∀ x, i₁ ≤ x → x ≤ v₀ → p x = 0 := by
  have G := S.geo
  have m0 := S.mono 0 8 (by omega)
  have m1 := S.mono 5 8 (by omega)
  have m2 := S.mono 8 9 (by omega)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rintro vi iT hl low ⟨σ', V⟩
  have hf := V.mem
  have af := S.apos f hf
  have rf := G.row f hf
  obtain ⟨-, -, nlv, pv, -⟩ := S.last v₀ f (by omega) (by omega) hv
  obtain ⟨j, j1, j2, j3, j4⟩ := S.prev 8 (by omega) i (show μ 9 ≤ i by omega) iT.le
  obtain ⟨X₁, g, s, s', W⟩ := S.sight (by omega) j2 iT.le j3 j4 fun hp => af (by have := V.start.1; rw [hp] at this; linarith)
  obtain ⟨rfl, rfl, β, b0, b1, e⟩ := S.came (by omega) j2 iT.le j3 j4 W hf V.start V
  rcases lt_trichotomy j v₀ with hj | rfl | hj
  · obtain ⟨q', γ, g0, g1, q⟩ := S.leg (by omega) hj (by omega) j3 (fun x x1 x2 => j4 x x1 (by omega)) W
    have q0 : s + γ * (s' - s) = 0 := (mul_eq_zero.1 (q.1.symm.trans pv)).resolve_right af
    rw [q0] at q
    obtain ⟨-, δ, d0, d1, r⟩ := S.go (by omega) vi.le iT.le (fun x x1 x2 => j4 x (by omega) x2) q' q
    have r1 := mul_right_cancel₀ af (r.1.symm.trans V.start.1)
    have s1 : s' = 1 := le_antisymm W.t1 (by nlinarith [mul_nonneg (sub_nonneg.2 d1) W.t0])
    subst s1
    have s0 : s = 0 := le_antisymm (by nlinarith [mul_nonneg g0 (sub_nonneg.2 W.s1)]) W.s0
    subst s0
    have pj : p j = 0 := by rw [W.start.1, zero_mul]
    have no : ∀ c ∈ H, h j c = X₁ ∨ h j c = X₁ - ρ c := fun c hc => by
      rcases W.seen c hc with e | e | ⟨-, -, e⟩
      · exact .inl e
      · exact .inr e
      · exact absurd (by have := e.1; rw [pj] at this; linarith) (S.apos c hc)
    refine ⟨j, j1, hj, j3, (no _ hf).resolve_right (W.out zero_lt_one), fun c hc => no c (S.sub hc), fun x x1 x2 => ?_⟩
    rcases x1.eq_or_lt with rfl | x1
    · exact pj
    obtain ⟨y', ε, e0, e1, y⟩ := S.leg (by omega) x1 (by omega) j3 (fun u u1 u2 => j4 u u1 (by omega)) W
    obtain ⟨-, ζ, z0, z1, y2⟩ := S.go (by omega) x2 (by omega) (fun u u1 u2 => j4 u (by omega) (by omega)) y' y
    have y3 := (mul_eq_zero.1 (y2.1.symm.trans pv)).resolve_right af
    have y4 : ε = 0 := le_antisymm (by nlinarith [mul_nonneg z0 (sub_nonneg.2 e1)]) e0
    rw [y.1, y4]
    ring
  · exact absurd j3 nlv
  · have l1 := low j hj.le j2.le
    have l2 : h j g = X₁ - ρ g := by
      rcases W.seen g hf with e | e | ⟨e, -, -⟩
      · linarith
      · exact e
      · linarith
    have l3 : s' ≤ s := not_lt.1 fun hx => W.out hx l2
    have s1 : s = 1 := le_antisymm W.s1 (by nlinarith [mul_nonneg b0 (sub_nonneg.2 l3)])
    subst s1
    exact ih j j2 hj (by omega) j3 (fun x x1 x2 => low x x1 (by omega)) ⟨s', W⟩

/-- **Every signal is given by a leader that stands at the signal point**, eleven epochs after the start. -/
theorem right {t : ℕ} (h1 : μ 11 ≤ t) (tT : t < T) {f : Fin N} (hx : Sg t f) :
    ∃ i X σ σ', μ 10 ≤ i ∧ i < t ∧ Lk i ∧ (∀ u, i < u → u < t → ¬ Lk u) ∧
      Sees H a d ρ κ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X f σ σ' ∧ Call H a d ρ κ (h t) f X (p t) (v t) (z (t + 1) f) ∧
      X - ρ f ≤ z (t + 1) f ∧ Stands a d p v p' v' f X t := by
  have G := S.geo
  have m0 := S.mono 0 5 (by omega)
  have m5 := S.mono 5 6 (by omega)
  have m6 := S.mono 6 7 (by omega)
  have m7 := S.mono 7 8 (by omega)
  have m8 := S.mono 8 9 (by omega)
  have m9 := S.mono 9 10 (by omega)
  obtain ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st | ⟨rfl, e2, e3⟩⟩ := S.taken (n := 9) (by omega) (by omega) h1 tT hx
  · exact ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st⟩
  exfalso
  have i1 : μ 10 ≤ i := i1
  have hf := V.mem
  have rf := G.row f hf
  obtain ⟨-, v₀, v1, v2, v3, v4⟩ := S.rise (n := 9) (by omega) i1 i2.le tT.le hf e3 (by linarith [C.less])
  obtain ⟨j, j1, j2, j3, j4, j5, j6⟩ := S.origin v1 v3 i v2 (by omega) i3 (fun x x1 x2 => by
    have := (v4 x x1 x2).2; linarith) ⟨σ', V⟩
  have low : h v₀ f ≤ X - ρ f := by have := (v4 v₀ le_rfl v2.le).2; linarith
  have quiet : ∀ g, ∀ x, j ≤ x → x < v₀ → ¬ Sg x g := fun g x x1 x2 hx =>
    (S.sig x g (by omega) (by omega) hx).2.2.1 (j6 x x1 x2.le)
  obtain ⟨c, hc⟩ : ∃ c, c ∈ Q := ⟨_, S.hx⟩
  have rc := G.row c (S.sub hc)
  -- the no-caller `c` stands still from `j` to `v₀`
  have cst : h v₀ c = h j c := by
    by_contra hne
    obtain ⟨k, k1, k2, k3, k4, -⟩ := S.pend (n := 7) (by omega) hc j1 j2.le (by omega) hne (quiet c)
    obtain ⟨u, Y, g, s, s', u1, u2, u3, u4, W, C', su, u5⟩ := S.right_free (n := 5) (by omega) (by omega) k1 (by omega) hc k3
    have u1 : μ 6 ≤ u := u1
    rcases S.keeps (by omega) k2.le (by omega) (S.sub hc) k3 su with hs | ⟨w, w1, w2, -, w4⟩
    · exact S.apos c (S.sub hc) (by have := hs.1.1; rw [j6 j le_rfl j2.le] at this; linarith)
    · have f1 := S.fall c hc w j (by omega) w2.le (by omega)
      have f2 := S.fall c hc j v₀ (by omega) j2.le (by omega)
      exact hne (by linarith)
  rcases j5 c hc with ec | ec
  · -- `c` is on `X`: then `f` was above its row at the last signal
    obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last v₀ f (by omega) (by omega) v3
    have x1 := abs_le.1 x1
    have x2 := x2 c hc
    rw [cst, ec] at x2
    linarith [x1.1]
  · -- `c` is on its row: then `f` was far below `X` at the first last signal after `j`
    obtain ⟨v₁, w1, w2, w3, w4⟩ : ∃ v₁, j ≤ v₁ ∧ v₁ ≤ v₀ ∧ Ls v₁ f ∧ ∀ x, j ≤ x → x < v₁ → ¬ Ls x f := by
      have hex : ∃ x, j ≤ x ∧ Ls x f := ⟨v₀, j2.le, v3⟩
      exact ⟨Nat.find hex, (Nat.find_spec hex).1, Nat.find_min' hex ⟨j2.le, v3⟩, (Nat.find_spec hex).2,
        fun x x1 x2 hx => Nat.find_min hex x2 ⟨x1, hx⟩⟩
    have idle : Idle Sg Ls f j v₁ := fun x x1 x2 => ⟨quiet f x x1 (by omega), w4 x x1 x2⟩
    have high : X - 1 / 2 ≤ h v₁ f := by
      rcases S.past 7 (by omega) f hf j j1 (by omega) with hx | ⟨k, k1, k2, k3, k4⟩
      · rw [hx v₁ w1 (by omega) idle, j4]
        linarith
      have all : Idle Sg Ls f (k + 1) v₁ := fun u u1 u2 => (Nat.lt_or_ge u j).elim (fun hu => k4 u u1 hu) fun hu => idle u hu u2
      rcases k3 with k3 | k3
      · have af := S.after k f (by omega) k3 j v₁ k2 w1 (by omega) all
        obtain ⟨u, Y, s, s', u1, u2, u3, u4, W, C', u5, su | ⟨-, u6, u7⟩⟩ := S.taken (n := 5) (by omega) (by omega) k1 (by omega) k3
        · have u1 : μ 6 ≤ u := u1
          rcases S.keeps (by omega) k2.le (by omega) hf k3 su with hs | ⟨w, q1, q2, -, q4⟩
          · exact absurd (by have := hs.1.1; rw [j6 j le_rfl j2.le] at this; linarith) (S.apos f hf)
          · rcases q1.eq_or_lt with rfl | q1
            · linarith [C'.less]
            · have := (S.after k f (by omega) k3 w j q1 q2.le (by omega) k4).2.1
              linarith
        · have u1 : μ 6 ≤ u := u1
          have : h k f ≤ Y - ρ f + 1 / 2 := by
            by_cases hlt : h u f < h k f
            · have := (S.rise (n := 5) (by omega) u1 u2.le (by omega) hf u7 hlt).1
              linarith
            · linarith
          linarith
      · have := (abs_le.1 (S.drift k f (by omega) k3 j j v₁ k2 le_rfl w1 (by omega) all).1).1
        linarith
    have ec' : h v₁ c = X - ρ c := by
      have f1 := S.fall c hc j v₁ (by omega) w1 (by omega)
      have f2 := S.fall c hc v₁ v₀ (by omega) w2 (by omega)
      linarith
    obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last v₁ f (by omega) (by omega) w3
    have x1 := abs_le.1 x1
    have x2 := x2 c hc
    rw [ec'] at x2
    linarith [x1.2]

end Pair

end numbers

/-! ## One *Look* -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ Ξ₀ b : ℝ} {z : ℝ × ℝ}

/-- **At a last signal under the own rank every other follower that is the caller of no leader is exactly on its row**: off its row it would give
a last signal to some leader, and in a legitimate final phase this leader has its colour, so it would be the caller of this leader.  Even `n ≥ 8`; no
waiting view, no homecoming, all leaders on their base columns. -/
theorem rows_look (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) (hld : ∀ b, Base n b → ∃ p, Leads x b p)
    (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β)
    (L : SevenLateClear.LastReads col x i z Ξ₀ (rk (palette col) (col i))) : ∃ Ξ, |(x i).2 - (Ξ - below col i)| ≤ 1 / 4 ∧
      ∀ g, Foll n (x g).1 → g ≠ i → (∀ b p, Leads x b p → ¬ Caller col x b p g) → (x g).2 = Ξ - below col g := by
  obtain ⟨Q, k, Ξ, β, t, hQ, hk, hR, hLg, -, -, -, -, -⟩ := own_look h hn hW hH hi hT hz hon
  have hu : ∀ b, Base n b → ¬ Wide (x i).1 b := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := fun {g} hg =>
    Finset.mem_insert_of_mem (hQ.mem hg)
  have self : ((((x i).1, 0) : ℝ × ℝ), k) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := Finset.mem_insert_self _ _
  have offg : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = (x g).2 - (Ξ + (x i).2 - below col g) := fun g => by
    unfold off row below; simp only; ring
  have offi : off (palette col) Ξ ((((x i).1, 0) : ℝ × ℝ), k) = -row Ξ (rk (palette col) k) := by unfold off; simp only; ring
  -- the colour that `i` takes is its own
  obtain ⟨β₀, hβ, hno⟩ : ∃ β₀, Base n β₀ ∧ ¬ Own β₀ (x i).1 := by
    by_contra hx
    push Not at hx
    have b1 : Base n (half n) := (base_even hn).2 (.inl rfl)
    have b2 : Base n (-half n) := (base_even hn).2 (.inr rfl)
    have h9 : (8 : ℝ) ≤ n := by exact_mod_cast h8
    have h0 : half n = ((n : ℝ) - 1) / 2 := rfl
    linarith [own_unique b1 b2 (h.onCol hi) (hx _ b1) (hx _ b2)]
  obtain ⟨Ξ₁, k₁, K, g, g1, g2, g3⟩ := SevenStillSignals.takes_right h hW hH hi hT hz hon hn hβ (SevenLateSignals.half_three h hn h8 hβ)
    fun g hg => by
      obtain ⟨a1, a2⟩ := mem_half.1 hg
      exact ⟨a1, a2, fun e' => hno (e' ▸ a2)⟩
  have K' := SevenStillSignals.takes_own K ⟨g, g1, g2, g3⟩ L
  have a2 := (hR.1.1.2.1 _ self hi).1
  rw [offi, abs_neg] at a2
  obtain rfl : k = col i := by
    have a1 := (hR.1.1.2.1 _ (mem g2) g1).1
    rw [offg, g3] at a1
    have a1 := abs_le.1 a1
    have a2 := abs_le.1 a2
    have a3 := abs_le.1 K'.own
    unfold row at a2
    refine rk_inj hk (mem_palette _ _) ?_
    have e1 : rk (palette col) k < rk (palette col) (col i) + 1 := by
      have : (rk (palette col) k : ℝ) < rk (palette col) (col i) + 1 := by linarith
      exact_mod_cast this
    have e2 : rk (palette col) (col i) < rk (palette col) k + 1 := by
      have : (rk (palette col) (col i) : ℝ) < rk (palette col) k + 1 := by linarith
      exact_mod_cast this
    omega
  refine ⟨Ξ + (x i).2, ?_, fun g hg hgi hc => ?_⟩
  · have e1 : (x i).2 - (Ξ + (x i).2 - below col i) = -row Ξ (rk (palette col) (col i)) := by unfold row below; ring
    rw [e1, abs_neg]
    exact a2
  · by_contra h0
    obtain ⟨b, hC⟩ := (hR.1.1.2.1 _ (mem hgi) hg).2 (by rw [offg]; exact sub_ne_zero.2 h0)
    obtain ⟨p, hp⟩ := hld b hC.1
    have hpi : p ≠ i := fun e' => hu b hp.1 (e' ▸ hp.2)
    have ec : col p = col g := hLg _ (mem hgi) hg b hC _ (mem hpi) (h.lead_near hp)
    refine hc b p hp ⟨hg, ec.symm, fun j f1 f2 => ?_⟩
    by_cases hj : j = i
    · subst hj
      exact hC.2.1 _ self f1 (f2.trans ec)
    · exact hC.2.1 _ (mem hj) f1 (f2.trans ec)

/-- **The signal point of a closer follower is farther from the base column** (p. 187): its angle against the horizontal is smaller. -/
theorem wide_of (h : Team x col e) (hb : Base n b) {g g' : Fin n} (hg : g ∈ halfOf x b) (hg' : g' ∈ halfOf x b)
    (hlt : far x b g < far x b g') : |sigA col x b g'| ≤ |sigA col x b g| := by
  have key : ∀ g ∈ halfOf x b, ∃ i : ℕ, 1 ≤ i ∧ 2 * i < n ∧ far x b g = i ∧
      |sigA col x b g| = Real.cos (theta n (palette col).card i (rk (palette col) (col g))) / 3 := fun g hg => by
    obtain ⟨f1, f2⟩ := mem_half.1 hg
    obtain ⟨i, s, i1, i2, hs, hu⟩ := col_offset hb (h.onCol f1) f2 f1
    have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    obtain ⟨t1, t2⟩ := theta_mem i1 i2 (rk_pos (mem_palette col g)) (rk_le _ _)
    have c0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], t2⟩).le
    refine ⟨i, i1, i2, ?_, ?_⟩
    · unfold far
      rw [hu, add_sub_cancel_left, abs_mul, abs_of_nonneg i0]
      rcases hs with rfl | rfl <;> norm_num
    · unfold sigA signalFor
      rw [hu, sig_eval _ _ _ _ _ i1 hs]
      simp only
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (div_nonneg c0 (by norm_num : (0 : ℝ) ≤ 3))]
      rcases hs with rfl | rfl <;> norm_num
  obtain ⟨i, i1, i2, i3, i4⟩ := key g hg
  obtain ⟨j, j1, j2, j3, j4⟩ := key g' hg'
  rw [i3, j3] at hlt
  have ij : i + 1 ≤ j := by exact_mod_cast hlt
  have ij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast ij
  obtain ⟨t1, -⟩ := theta_mem i1 i2 (rk_pos (mem_palette col g)) (rk_le _ _)
  obtain ⟨-, t2⟩ := theta_mem j1 j2 (rk_pos (mem_palette col g')) (rk_le _ _)
  have le : theta n (palette col).card i (rk (palette col) (col g)) ≤ theta n (palette col).card j (rk (palette col) (col g')) := by
    unfold theta
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg Real.pi_pos.le (by positivity))
    have k1 : (rk (palette col) (col g) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    have k2 : (0 : ℝ) ≤ rk (palette col) (col g') := Nat.cast_nonneg _
    have k3 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right ij' k3]
  rw [i4, j4]
  have := Real.cos_le_cos_of_nonneg_of_le_pi t1.le (by linarith [Real.pi_pos]) le
  linarith

end look

/-! ## A half with two no-callers in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- `rows_look` in a run: the no-callers of the half of `b` are exactly on their rows. -/
theorem rows_of (F : Field r α c e b b' l l' s T) {u : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) {i : Fin w.1.n}
    (L : LastSignal r α c u i) (O : OwnRank r α c u i) : ∃ Ξ, |(plc r α c u i).2 - (Ξ - below w.1.col i)| ≤ 1 / 4 ∧
      ∀ g ∈ noCallers r α c b b' l l' s, g ≠ i → (plc r α c u g).2 = Ξ - below w.1.col g := by
  have D := F.duo
  have h₀ := F.team le_rfl (h1.trans h2)
  have h := F.team h1 h2
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  obtain ⟨Ξ, O⟩ := O
  obtain ⟨Ξ', a1, a2⟩ := rows_look h D.even F.n8 (fun β hβ => by
    have hb := (D.lead u).1
    have hb' := (D.lead' u).1
    have hne := D.ne
    rw [base_even D.even] at hb hb' hβ
    by_cases h : β = b
    · exact ⟨l, h ▸ D.lead u⟩
    · have : β = b' := by
        rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rcases hβ with hβ | hβ <;>
          first | exact absurd (hb.trans hb'.symm) hne | exact absurd (hβ.trans hb.symm) h | exact hβ.trans hb'.symm
      exact ⟨l', this ▸ D.lead' u⟩) q1 q2 L.1 (D.look L.2.1.1).2.2 L.2.1.2 L.2.2 O
  refine ⟨Ξ', a1, fun g hg hgi => ?_⟩
  obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hg
  refine a2 g ((same_half h₀ h).1 g1).1 hgi fun β p hp hC => ?_
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact g2 (h.same_caller h₀ hC)
  · exact g3 (h.same_caller h₀ hC)

/-- `SevenCallerChain.sight_of` with the order of the service. -/
theorem sees_of (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) :
    (∃ X g σ σ', LeadReads w.1.col (plc r α c k) l X ∧ Sees (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b)
      (sigD w.1.col (plc r α c s) b) (below w.1.col) (far (plc r α c s) b) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b)
      (plc r α c k l).2 ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 X g σ σ') ∨
    ((plc r α c k l).1 - b = 0 ∧ (tgt r α c (k + 1) l).1 - b = 0) := by
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have hk := F.team h1 h2.le
  have eH : ∀ g, g ∈ halfOf (plc r α c s) b ↔ g ∈ halfOf (plc r α c k) b := fun g => (same_half h₀ hk).trans mem_half.symm
  have eA : ∀ g ∈ halfOf (plc r α c s) b, sigA w.1.col (plc r α c k) b g = sigA w.1.col (plc r α c s) b g := fun g hg => by
    unfold sigA; rw [h₀.same_signal hk (mem_half.1 hg).1]
  have eD : ∀ g ∈ halfOf (plc r α c s) b, sigD w.1.col (plc r α c k) b g = sigD w.1.col (plc r α c s) b g := fun g hg => by
    unfold sigD; rw [h₀.same_signal hk (mem_half.1 hg).1]
  have eF : ∀ g ∈ halfOf (plc r α c s) b, far (plc r α c k) b g = far (plc r α c s) b g := fun g hg => by
    unfold far; rw [h₀.same_abs hk (mem_half.1 hg).1]
  refine (look_view F h1 h2 hq).imp_left ?_
  rintro ⟨X, hX, V, g, hg, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, c3⟩
  have hg := (eH g).2 hg
  rw [eA g hg, eD g hg] at o1 o2
  refine ⟨X, g, σ, σ', hX, ⟨hg, s0, s1, t0, t1, o1, o2, fun x hx => ?_, c1, c2⟩, fun h x hx lt => ?_⟩
  · have := V x ((eH x).1 hx)
    rwa [eA x hx, eD x hx] at this
  · exact c3 h x ((eH x).1 hx) (by rw [eF x hx, eF g hg]; exact lt)

/-- **A half with own ranks is a `Pair`** for any two of its no-callers, `x` closer than `y`. -/
theorem pair_of (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    {x y : Fin w.1.n} (hx₀ : x ∈ noCallers r α c b b' l l' s)
    (hy₀ : y ∈ noCallers r α c b b' l l' s) (hxy : far (plc r α c s) b x < far (plc r α c s) b y) {m : ℕ} (E : r.Epoch s m) {μ : ℕ → ℕ} (m0 : m ≤ μ 0)
    (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 12, r.Epoch (μ n) (μ (n + 1))) (h12 : μ 12 ≤ T) :
    Pair (halfOf (plc r α c s) b) {x, y} (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
      (below w.1.col) (far (plc r α c s) b) x y (fun k => r.Looks k l) (SevenCallerChain.Called r α c b s) (Rested r α c b s) (fun k g => (plc r α c k g).2)
      (fun k g => (tgt r α c k g).2) (fun k => (plc r α c k l).1 - b) (fun k => (plc r α c k l).2) (fun k => (tgt r α c k l).1 - b)
      (fun k => (tgt r α c k l).2) μ T := by
  have D := F.duo
  have sm := E.1
  have mT : μ 0 ≤ T := (mono 0 12 (by omega)).trans h12
  have sT : s ≤ T := by omega
  have h₀ := F.team le_rfl sT
  have sub : noCallers r α c b b' l l' s ⊆ halfOf (plc r α c s) b := Finset.filter_subset _ _
  have two : ∀ {g}, g ∈ ({x, y} : Finset (Fin w.1.n)) → g ∈ noCallers r α c b b' l l' s := fun {g} hg => by
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hx₀
    · exact Finset.mem_singleton.1 hg ▸ hy₀
  have ownr : ∀ k f, s ≤ k → k < T → Rested r α c b s k f → OwnRank r α c k f := fun k f k1 k2 hx =>
    hO k f k1 k2 ((same_half h₀ (F.team k1 k2.le)).1 hx.1).2 hx.2
  have noQ : ∀ k f, s ≤ k → k < T → Rested r α c b s k f → f ∉ noCallers r α c b b' l l' s := fun k f k1 k2 hx hf => by
    have h9 := (Finset.mem_filter.1 hf).2
    rcases caller_of F k1 k2.le le_rfl sT hx.2 (ownr k f k1 k2 hx) with h | h
    · exact h9.1 h
    · exact h9.2 h
  refine ⟨geo_of h₀ D.even (by have := F.n8; omega) (D.lead s).1,
    fun g hg => SevenHeldSignals.sigA_ne h₀ (D.lead s).1 (mem_half.1 hg).1 (mem_half.1 hg).2,
    fun g hg => sub (two hg), Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hxy,
    fun g hg => (Finset.mem_insert.1 hg).imp_right Finset.mem_singleton.1, fun g hg g' hg' lt => wide_of h₀ (D.lead s).1 hg hg' lt, mono, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- step
    intro k k1 k2
    by_cases hl : r.Looks k l
    · have e1 := (D.look hl).2.1
      refine .inl ⟨hl, by simp only [e1], by simp only [e1], ?_⟩
      exact (sees_of F (by omega) k2 hl).imp_left fun ⟨X, g, σ, σ', _, V⟩ => ⟨X, g, σ, σ', V⟩
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.one k l).resolve_right fun hx => hl hx.1
      exact .inr ⟨hl, by simp only [x2], by simp only [x2], β, b0, b1, by simp only [x1]; unfold partWay; ring, by simp only [x1]; rfl⟩
  · -- prev
    intro n hn j j1 j2
    obtain ⟨u, u1, u2, u3⟩ := Sys.look_in (Es n hn) l
    exact last_look ⟨u, u1, by omega, u3⟩
  · -- sig
    intro k f k1 k2 hx
    obtain ⟨a1, a2, Y, -, -, C⟩ := called_reads F hK (by omega) k2 hx
    exact ⟨hx.1, a1, a2, Y, C⟩
  · -- last
    intro k f k1 k2 hx
    have hk := F.team (show s ≤ k by omega) k2.le
    obtain ⟨Ξ, K, K'⟩ := rows_of F (show s ≤ k by omega) k2.le hx.2 (ownr k f (by omega) k2 hx)
    have nf := noQ k f (by omega) k2 hx
    exact ⟨hx.1, fun h => nf (two h), fun hl => hk.not_foll (D.lead k) (looks_same hx.2.2.1.1 hl ▸ hx.2.1),
      sub_eq_zero.2 (hx.2.2.2 b l (D.lead k)), by simp only [(D.look hx.2.2.1.1).2.1], Ξ, K, fun g hg => K' g (two hg) fun e' => nf (e' ▸ two hg)⟩
  · -- fall
    intro g hg i j i1 ij jT
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      refine le_trans ?_ (ih (by omega))
      have hj := F.team (show s ≤ j by omega) (show j ≤ T by omega)
      have fg := ((same_half h₀ hj).1 (sub (two hg))).1
      have dn : (tgt r α c j g).2 ≤ (plc r α c j g).2 := not_lt.1 fun hr => by
        obtain ⟨v, v1, v2, v3, -⟩ := SevenApartTwo.rise_last F E (by omega) (show j ≤ T by omega) fg hr
        exact noQ v g v1 (by omega) ⟨sub (two hg), v3⟩ (two hg)
      rcases D.one j g with ⟨β, b0, -, x1, -⟩ | ⟨-, -, x1, -⟩
      · simp only [x1]
        unfold partWay
        simp only
        nlinarith [mul_nonneg b0 (sub_nonneg.2 dn)]
      · simp only [x1]; exact le_rfl
  · -- after
    intro k f k1 hx i j i1 ij jT hi
    have nm := idle_moves F hx.1 (show s ≤ k + 1 by omega) jT hi
    have e1 : (plc r α c (k + 1) f).2 = (plc r α c k f).2 := by rw [(D.look hx.2.1.1).2.1]
    obtain ⟨-, -, Y, _, -, C⟩ := called_reads F hK (by omega) (by omega) hx
    have le := C.less
    obtain ⟨⟨β, b0, b1, d⟩, -⟩ := drift D (show k + 1 ≤ j by omega) nm
    rw [e1] at d
    have o := one_way D (show k + 1 ≤ i from i1) ij nm
    rw [e1] at o
    have q1 := mul_nonneg b0 (sub_nonneg.2 le.le)
    have q2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 le.le)
    refine ⟨by nlinarith, ?_, ?_⟩ <;> rcases o with o | o <;> nlinarith
  · -- drift
    intro k f k1 hx i j j' i1 ij jj jT hi
    have nm := idle_moves F hx.1 (show s ≤ k + 1 by omega) jT hi
    obtain ⟨Ξ, q, K⟩ := SevenApartTwo.takes_at F (show s ≤ k by omega) (by omega) hx.2
    have q1 := abs_le.1 (SevenApartTwo.band F hx.2.2.1.1 K (show k < j' by omega) fun x x1 x2 => nm x x1 x2)
    have q2 := abs_le.1 (SevenApartTwo.band F hx.2.2.1.1 K i1 fun x x1 x2 => nm x x1 (by omega))
    exact ⟨abs_le.2 ⟨by linarith [q1.1, q2.2], by linarith [q1.2, q2.1]⟩, one_way D ij jj fun x x1 x2 => nm x (by omega) x2⟩
  · -- past
    intro n hn g hg i i1 i2
    obtain ⟨u₀, u1, u2, u3⟩ := Sys.look_in (Es n hn) g
    obtain ⟨u, v1, v2, v3, v4⟩ := last_look (k := i) ⟨u₀, u1, by omega, u3⟩
    have a0 := mono 0 n (by omega)
    by_cases hM : Moves r α c u g
    · right
      have fg := ((same_half h₀ (F.team (show s ≤ u by omega) (by omega))).1 hg).1
      refine ⟨u, v1, v2, moves_or fg hg hM, fun x x1 x2 => ⟨fun h => v4 x x1 x2 h.2.1.1, fun h => v4 x x1 x2 h.2.2.1.1⟩⟩
    · left
      intro j ij jT hi
      have nm := idle_moves F hg (show s ≤ i by omega) jT hi
      have e1 := (D.look v3).2.1
      have rest : tgt r α c (u + 1) g = plc r α c (u + 1) g := by
        rw [e1]
        by_contra h
        exact hM ⟨v3, h⟩
      have y1 := (still D (show u + 1 ≤ i from v2) rest fun x x1 x2 h => v4 x x1 x2 h.1).1
      have y2 := (still D (show u + 1 ≤ j by omega) rest fun x x1 x2 h =>
        (Nat.lt_or_ge x i).elim (fun hx => v4 x x1 hx h.1) fun hx => nm x hx x2 h).1
      simp only [y1, y2]

/-- **Every signal of such a half is right and held**, from the eleventh epoch on: two colours, own ranks in this half, two no-callers in it. -/
theorem right_pair (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 2 ≤ (noCallers r α c b b' l l' s).card) {m : ℕ} (E : r.Epoch s m) {μ : ℕ → ℕ} (m0 : m ≤ μ 0)
    (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 12, r.Epoch (μ n) (μ (n + 1))) (h12 : μ 12 ≤ T) {t : ℕ} (h1 : μ 11 ≤ t) (h2 : t < T)
    {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∧
      ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hne⟩ := Finset.one_lt_card.1 hQ
  obtain ⟨x₁, y₁, hx₁, hy₁, hlt⟩ : ∃ x y, x ∈ noCallers r α c b b' l l' s ∧ y ∈ noCallers r α c b b' l l' s ∧
      far (plc r α c s) b x < far (plc r α c s) b y := by
    have h₀ := F.team le_rfl (show s ≤ T by have := E.1; have := mono 0 12 (by omega); omega)
    have G := geo_of h₀ F.duo.even (by have := F.n8; omega) (F.duo.lead s).1
    rcases lt_trichotomy (far (plc r α c s) b x₀) (far (plc r α c s) b y₀) with h | h | h
    · exact ⟨x₀, y₀, hx₀, hy₀, h⟩
    · exact absurd (G.key x₀ (Finset.mem_filter.1 hx₀).1 y₀ (Finset.mem_filter.1 hy₀).1 h) hne
    · exact ⟨y₀, x₀, hy₀, hx₀, h⟩
  have S := pair_of F hK hO hx₁ hy₁ hlt E m0 mono Es h12
  have D := F.duo
  have sm := E.1
  have a0 := mono 0 10 (by omega)
  have a1 := mono 5 10 (by omega)
  have a2 := mono 0 11 (by omega)
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have ht := F.team (show s ≤ t by omega) h2.le
  have hx : SevenCallerChain.Called r α c b s t f := ⟨(same_half h₀ ht).2 ⟨hf, ho⟩, hM, hoff⟩
  obtain ⟨-, -, Y, j, Rd, C'⟩ := called_reads F hK (by omega) h2 hx
  obtain ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st⟩ := S.right h1 h2 hx
  have st' := st
  obtain rfl := S.level (by omega) i2 h2.le i3 i4 V C'.circ (fun c hc => C'.others c (S.sub hc)) C'.near
  obtain ⟨o1, o2⟩ := st
  have na := S.apos f hx.1
  obtain ⟨Z, g, x, x', hZ, W⟩ := (sees_of F (show s ≤ i by omega) (by omega) i3).resolve_right fun ⟨y1, y2⟩ => by
    have z1 := (mul_eq_zero.1 (V.start.1.symm.trans y1)).resolve_right na
    have z2 := (mul_eq_zero.1 (V.goal.1.symm.trans y2)).resolve_right na
    obtain ⟨-, β, -, -, o⟩ := S.leg (by omega) i2 h2.le i3 i4 V
    refine na ?_
    have := o1.1.symm.trans o.1
    rw [z1, z2] at this
    linarith
  obtain rfl := S.level (by omega) i2 h2.le i3 i4 W C'.circ (fun c hc => C'.others c (S.sub hc)) C'.near
  have f1 := (mem_half.1 hx.1).1
  rw [on_iff, onWay_one, ← h₀.same_signal ht f1] at o1 o2
  have hk : j = rk (palette w.1.col) (w.1.col f) :=
    (ht.way_decode (Ξ := Y) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by rw [onWay_one, ← o1]; exact Rd.point)).2.2
  subst hk
  have stay : ∀ t', t ≤ t' → (∀ k, t ≤ k → k < t' → ¬ r.Looks k l) → plc r α c t' l = signalFor w.1.col (plc r α c t) b Y f :=
    fun t' t1 hn' => by
      obtain ⟨-, γ, -, -, h⟩ := way_on D (i := l) t1 hn'
      rw [h, o1, o2]
      exact SevenSeenInside.way_rest _ _
  refine ⟨⟨Y, i, i2, i3, i4, hZ, Rd, e1, stay⟩, Y, ⟨hM.1, hf, Rd, e1, C.less.le, stay⟩, fun t' t1 t2 => ?_⟩
  refine (S.keeps ((mono 5 11 (by omega)).trans h1) t1 t2 hx.1 hx st').imp (fun h => ?_) fun ⟨u, u1, u2, u3, u4⟩ => ⟨u, u1, u2, u3, u4⟩
  have := h.1
  rw [on_iff, onWay_one, ← h₀.same_signal ht f1] at this
  exact this

/-- **Both halves are right and held **, twenty-one epochs after `s`: two colours, own ranks.  If some half has three
no-callers this is `SevenSmallCallers.both_from`; otherwise both halves have exactly two (`eight_left`), and each one is right by itself (`right_pair`). -/
theorem both_two (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {m t : ℕ} (E : r.EpochsBetween 21 s m)
    (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∧
      ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  by_cases hQ : 3 ≤ (noCallers r α c b b' l l' s).card ∨ 3 ≤ (noCallers r α c b' b l' l s).card
  · exact SevenSmallCallers.both_from F hK hO hQ E h1 h2 hf ho hM hoff
  obtain ⟨-, q, -⟩ := SevenSmallCallers.eight_left F ((epochs_le E).trans (h1.trans h2.le)) hQ
  obtain ⟨m₁, E₁, E₂⟩ := epochs_add 13 (b := 8) E
  have := epochs_le E₂
  obtain ⟨m₀, E₀, E₁⟩ := E₁
  obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E₁
  have u5 := u3 11 12 (by omega)
  exact right_pair F hK (fun u g a1 a2 _ => hO u g a1 a2) q.ge E₀ u1.ge u3 u4 (show μ 12 ≤ T by have := show μ 12 ≤ m₁ from u2; omega)
    (show μ 11 ≤ t from u5.trans (u2.trans (by omega))) h2 hf ho hM hoff

/-- **All late signals are right and held**. -/
theorem held_two (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {m : ℕ} (E : r.EpochsBetween 21 s m) :
    AllHeld r α c m T ∧ AllRight r α c m T := by
  have key : ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) → ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧
        RightSignal r α c b l t f ∧ ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := fun t f h1 h3 hf hM hoff => by
    rcases half_or (t := t) F (plc r α c t f).1 with h | h
    · exact ⟨b, l, F.duo.lead t, h, both_two F hK hO E h1 h3 hf h hM hoff⟩
    · exact ⟨b', l', F.duo.lead' t, h, both_two F.symm hK hO E h1 h3 hf h hM hoff⟩
  refine ⟨fun t f h1 h3 hf hM hoff => ?_, fun t f h1 h3 hf hM hoff => ?_⟩
  · obtain ⟨b, l, a1, a2, -, Ξ, a3, a4⟩ := key t f h1 h3 hf hM hoff
    exact ⟨b, l, Ξ, a1, a2, a3, a4⟩
  · obtain ⟨b, l, a1, a2, a3, -⟩ := key t f h1 h3 hf hM hoff
    exact ⟨b, l, a1, a2, a3⟩

/-- **After a late last signal no leader leaves its base column**. -/
theorem stays_two (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {m : ℕ} (E : r.EpochsBetween 24 s m)
    {t t' : ℕ} {g : Fin w.1.n} (h1 : m ≤ t) (h3 : t ≤ t') (h4 : t' ≤ T) (hL : LastSignal r α c t g) :
    ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨m₀, E₀, E'⟩ := epochs_add 21 (b := 3) E
  have a0 := epochs_le E₀
  rcases h3.eq_or_lt with rfl | h3
  · exact hL.2.2
  have H := (held_two F hK hO E₀).1
  obtain ⟨m₁, E₁, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₂, E₂, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₃, E₃, E', -⟩ := Sys.split_epoch E'
  have a2 := epochs_le E'
  have S : SevenStillSignals.Still r α c e b b' l l' m₀ T := ⟨F.mono a0 le_rfl, H, fun u i c1 c2 hu => hO u i (by omega) c2 hu⟩
  exact fun β p hp => S.stays E₁ E₂ E₃ (by omega) (by omega) hL t' h3.le h4 β p hp

/-- **What is pending at a late last signal**, in either half: a follower rests, or it is on its way from an older LAST signal.  Nothing comes
from a signal. -/
theorem pending_two (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {m : ℕ} (E : r.EpochsBetween 22 s m)
    {t : ℕ} {i : Fin w.1.n} (h1 : m ≤ t) (h2 : t ≤ T) (hL : LastSignal r α c t i) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c t g).1) : tgt r α c t g = plc r α c t g ∨
      ∃ u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < t → ¬ r.Looks j g := by
  obtain ⟨m₀, E₀, E'⟩ := epochs_add 21 (b := 1) E
  have a0 := epochs_le E₀
  obtain ⟨m₁, E₁, E', -⟩ := Sys.split_epoch E'
  have a2 := epochs_le E'
  have H := (held_two F hK hO E₀).1
  exact (SevenHeldService.event_clear (F.mono a0 le_rfl) H E₁ (by omega) h2 (.inr ⟨i, hL⟩) hg).imp_right
    fun ⟨u, u1, u2⟩ => ⟨u, by omega, u2⟩

end runs

/-! ## In every run -/

/-- **Under own ranks every late signal is right and held**, for even `n ≥ 8` and two colours: the conclusions of
`SevenLateSignals.LateRight` and `SevenHeldSignals.LateHeld` with `C = 21`. -/
theorem held_even {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 21 s m)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) :
    AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  exact held_two F hK hO E

/-- **After a late last signal no leader leaves its base column**, for even `n ≥ 8` and two colours. -/
theorem stays_even {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 24 s m)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {t t' : ℕ} {g : Fin w.1.n} (h1 : m ≤ t) (h5 : t ≤ t') (h4 : t' ≤ T) (hL : LastSignal r α c t g) :
    ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  exact stays_two F hK hO E h1 h5 h4 hL

/-- **At a late last signal nothing from a signal is pending**, for even `n ≥ 8` and two colours. -/
theorem pending_even {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 22 s m)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g)
    {t : ℕ} {i g : Fin w.1.n} (h1 : m ≤ t) (h4 : t ≤ T) (hL : LastSignal r α c t i) (hg : Foll w.1.n (plc r α c t g).1) :
    tgt r α c t g = plc r α c t g ∨ ∃ u, s ≤ u ∧ u < t ∧ LastSignal r α c u g ∧ ∀ j, u < j → j < t → ¬ r.Looks j g := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho h2 hF hyp.1 hyp.2
  exact pending_two F hK hO E h1 h4 hL hg

/-- **The conclusion of `LateRight` for even `n ≥ 8` and two colours, from `LateOwn` alone** (open).  The conclusion of
`SevenTwoLifts.LateRecent` for these teams is a special case. -/
theorem lateRight_even (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + 21, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  exact (held_even hδ hn ho hc hK hr hF E₂ ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩
    (fun u g b1 b2 hL => h δ hδ w (by omega) ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL)).2 t f a1 a2 hf hM hoff

/-- **The conclusion of `SevenSameHalf.SomeRight` for even `n ≥ 8` and two colours, from `LateOwn`** (open): after any number `C'` of epochs
there are seven epochs in a row in which every signal is right. -/
theorem someRight_even (hO : SevenStillSignals.LateOwn) : ∀ C' : ℕ, ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∃ s₀ s₁ s₂, r.EpochsBetween C' s s₀ ∧ s₀ ≤ s₁ ∧ r.EpochsBetween 7 s₁ s₂ ∧ s₂ ≤ m ∧ AllRight r α c s₁ s₂ := by
  obtain ⟨C, h⟩ := lateRight_even hO
  intro C'
  refine ⟨C' + (C + 7), fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp => ?_⟩
  obtain ⟨s₀, E₁, E₂⟩ := epochs_add C' hE
  obtain ⟨s₁, E₂, E₃⟩ := epochs_add C E₂
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  have c3 := epochs_le E₃
  exact ⟨s₀, s₁, m, E₁, c2, E₃, le_rfl, fun t f a1 a2 hf hM hoff => h δ hδ w hn ho hK hc r hr α c hF s₀ s₁ T E₂ (by omega)
    ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩ t f a1 (by omega) hf hM hoff⟩

/-- **The conclusion of `SevenHeldService.LateStill` for even `n ≥ 8` and two colours, from `LateOwn` alone** (open): no signal comes after a
late last signal. -/
theorem lateStill_even (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t t' g f, m ≤ t → t ≤ t' → t' < T → LastSignal r α c t g → Foll w.1.n (plc r α c t' f).1 → Moves r α c t' f →
      ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + 24, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp t t' g f a1 a2 a3 hL _ _ => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  exact stays_even hδ hn ho hc hK hr hF E₂ ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩
    (fun u g b1 b2 hL => h δ hδ w (by omega) ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL) a1 a2 a3.le hL

/-- **`SevenSmallCallers.late_eight` without `SomeThree`**: for even `n ≥ 8` and two colours the conclusions of `LateRight` and `LateStill` together,
from `LateOwn` alone (open).  Late signals are right, and no leader leaves its base column after a late last signal. -/
theorem late_even (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    AllRight r α c m T ∧ ∀ t t' g, m ≤ t → t ≤ t' → t' ≤ T → LastSignal r α c t g →
      ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + (21 + 3), fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  obtain ⟨m', E₃, E₄⟩ := epochs_add 21 E₂
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  have c3 := epochs_le E₄
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr hn ho hc hF hyp.1 hyp.2
  have own : ∀ u g, s' ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g := fun u g b1 b2 hL =>
    h δ hδ w hn ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL
  have F' := F.mono c1 (le_refl T)
  exact ⟨fun t f a1 a2 => (held_two F' hK own E₃).2 t f (by omega) a2, fun t t' g a1 a2 a3 hL => stays_two F' hK own E₂ a1 a2 a3 hL⟩

end SevenEightHalves

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
