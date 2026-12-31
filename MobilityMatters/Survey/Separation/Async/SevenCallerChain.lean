module

public import MobilityMatters.Survey.Separation.Async.SevenRecentMover

/-!
# Seventh revision for `separation/async`: a half with callers.  Under own ranks, with two colours and even `n ≥ 12`, late signals are right and held

Hub task 7320, which continues 7308 (`Async/SevenRecentMover.lean`, `Async/SevenRecentSignal.lean`, `Async/SevenRecentCaller.lean`).  Source:
[Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals
and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"**
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of
this form; all statements below are ours.  No survey row is booked.

| source | Lean (`SevenCallerChain.`) | status |
|---|---|---|
| p. 187, the signals, in numbers: the events of one half as sequences | `Track` | DEFINITION (`Sight`: what a leader sees; `Call`: a signal) |
| ours: every signal is read under the level of the last view of the leader | `Track.level` | PROVED (CONDITIONAL: `Track`) |
| ours: a leader does not leave a signal point for a lower level | `Track.held`, `Track.keeps` | PROVED (CONDITIONAL: `Track`; five epochs) |
| ours: a leader that is called back gives no signal any more | `Track.right` (with `Track.rise`, `Track.origin`) | PROVED (CONDITIONAL: `Track`; eleven epochs) |
| ours: a half with three no-callers is a `Track` | `track_of` | PROVED (CONDITIONAL: `Field`, two colours, own ranks in this half) |
| ours: every late signal of such a half is right and held | `right_half`, `right_from` | PROVED (CONDITIONAL: the same) |
| ours: even `n ≥ 12`: every half has three no-callers | `half_five`, `three_noCallers` | PROVED (CONDITIONAL: `Field`) |
| ours: even `n ≥ 12`, two colours: all late signals are right and held | `held_twelve` | PROVED (CONDITIONAL: `Seen`, `Inside`, own ranks on the stretch; 13 epochs) |
| ours: the same teams: after a late last signal no leader leaves its base column | `stays_twelve` | PROVED (CONDITIONAL: the same; 16 epochs) |
| ours: the conclusions of `LateRight`, `SomeRight`, `LateStill` for these teams | `lateRight_twelve`, `someRight_twelve`, `lateStill_twelve` | PROVED from `LateOwn` (CONDITIONAL: `LateOwn` is OPEN) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no homecoming,
every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside` (`SevenSeen.lean`) on the
stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is not proved here.  "Two
colours" is `(palette w.1.col).card ≤ 2`.  "Own ranks": every last signal in question is an `OwnRank` (`SevenLateClear.lean`), the text of the open
statement `SevenStillSignals.LateOwn` on this stretch.  A *caller* (`Caller`, `ThreeClean.lean`) is the closest follower of the colour of a leader;
a *no-caller* of a half (`noCallers`) is the caller of neither leader.  "Right" is `RightSignal` (`SevenLateSignals.lean`), "held" is `HeldUntil`
(`SevenHeldSignals.lean`).

## The answer to the three questions of the task, for these teams

1. *What is pending, and where does it come from?*  Late in the stretch every signal is right and held, so nothing pending at a last signal comes
   from a signal that was wrong or let go.
2. *Does the chain go on?*  No: `stays_twelve` says that a late last signal is followed by no signal at all.  Last signals in every eight epochs
   with something pending at each, and signals between them, do not exist in these teams.
3. *Consequence:* the conclusions of `LateRight` (and with it the one of `SevenTwoLifts.LateRecent`), `SevenSameHalf.SomeRight` and `LateStill` hold
   for these teams under `LateOwn` alone.

## Why

Under its own rank only a caller obeys a last signal (`SevenRecentMover.caller_of`).  So a no-caller never rises, and each of its moves is a signal.

* **The level** (`Track.core`, `Track.level`).  Let a leader read `X` at its last *Look*, and let a signal be read under `Y ≠ X`; then `Y > X`.
  Every no-caller but the called one was on `X` and is on its row under `Y`, so it is falling from an older signal.  At that signal every closer
  follower was on its row; so of two such no-callers neither is closer than the other one, which is impossible.
* **Let go** (`Track.loose`, `Track.held`).  Let a leader leave the signal point of `f` because it reads a lower level.  Then every other no-caller
  was falling from a signal under a higher level.  Take two of them, and the older one of their two signals.  Going back from the younger one,
  *Look* by *Look*, the leader was at the same signal point under the same level already at the time of the older one, or it left it, and `loose`
  applies once more: a contradiction either way.
* **Called back** (`Track.rise`, `Track.origin`, `Track.right`).  Let a leader find `f` on its row, and let `f` obey a signal before the leader
  moves.  Then `f` rose, so it was on its way up from a last signal at a time `v₀`.  Going back from there the leader left its base column at a
  *Look* before `v₀` that saw `f` on the level `X`.  A no-caller `c` stood still from this *Look* to `v₀`.  If `c` was on `X`, then `f` was above
  its row already at `v₀`.  If `c` was on its row, then `f` obeyed a last signal while it was near `X`, but its reader was within `1/4` of its own
  row.

## Computed, not proved here

A random search in exact arithmetic (about 12 CPU-minutes, posted on the task before the proof).  Idle starts: `n = 12` with two colours, 369,830
signals and 138,580 last signals, no signal wrong; `n = 8`, two colours, near the start of task 7160, none wrong.  Planted starts: `n = 12` and `n =
10`, two colours, between 692 and 3101 signals under a wrong rank per run, all in epoch 0, none in the epochs 1 to 5.  No last signal under an own
rank moved a no-caller.  Control: the homecoming of task 7160 was found by the same program for `n = 6` and `n = 8`.  The search is random and not
exhaustive.

## Not proved here

* Halves with fewer than three no-callers: for `n = 8` a half with a caller, for `n = 10` a half with both callers.  (`right_from` covers each half
  with three no-callers, also for `n = 8` and `n = 10`.)
* Three colours or more: `Call.deep` asks that a row is at most `5/2` below its level.
* `LateOwn`, and that `Seen` and `Inside` hold late.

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

namespace SevenCallerChain

open SevenSpan (plc tgt)
open SevenNoSink (looks_same Moves)
open SevenSeenService
open SevenLastThenSignal (last_such)
open SevenLateSignals (last_look gate_both obeyed_of LeadReads RightSignal Reads)
open SevenHeldSignals (Field field_of Gives HeldUntil)
open SevenHeldService (AllHeld OnSignal way_on still foll_at abs_at tgt_col rest_or look_view half_or)
open SevenApartTwo (drift one_way)
open SevenLateClear (LastReads OwnRank)
open SevenOwnRank (AllRight)
open SevenRecentMover (caller_of one_caller)

/-! ## One half in numbers -/

section numbers

variable {N : ℕ} {H Q : Finset (Fin N)} {a d ρ κ : Fin N → ℝ}

/-- **What a leader sees and does**, with its witnesses: this is `SevenSeenService.View` with the level `X`, the follower `g` whose ray it is on, and
the fractions `σ`, `σ'` of place and target on this ray. -/
structure Sight (H : Finset (Fin N)) (a d ρ h : Fin N → ℝ) (p v p' v' X : ℝ) (g : Fin N) (σ σ' : ℝ) : Prop where
  mem : g ∈ H
  s0 : 0 ≤ σ
  s1 : σ ≤ 1
  t0 : 0 ≤ σ'
  t1 : σ' ≤ 1
  start : On (a g) (d g) X σ p v
  goal : On (a g) (d g) X σ' p' v'
  seen : ∀ c ∈ H, Seen1 (a c) (d c) (ρ c) X (h c) p v
  out : σ < σ' → h g ≠ X - ρ g
  back : σ' < σ → h g = X - ρ g

/-- **A signal to `f`**, read under the level `Y` at the place `(p, v)` of the leader; the new target of `f` has the height `z'`. -/
structure Call (H : Finset (Fin N)) (a d ρ κ h : Fin N → ℝ) (f : Fin N) (Y p v z' : ℝ) : Prop where
  others : ∀ g ∈ H, g ≠ f → h g = Y ∨ h g = Y - ρ g
  near : ∀ g ∈ H, κ g < κ f → h g = Y - ρ g
  circ : p ^ 2 + (Y - v) ^ 2 = 1 / 9 ∧ v < Y
  top : h f ≤ Y
  deep : Y - 5 / 2 ≤ z'
  less : z' < h f
  own : ∀ g ∈ H, On (a g) (d g) Y 1 p v → g = f ∧ Y - ρ f ≤ z'

/-- `g` gets no target, neither by a signal nor by a last signal, from `i` until `j`. -/
def Idle (Sg Ls : ℕ → Fin N → Prop) (g : Fin N) (i j : ℕ) : Prop := ∀ k, i ≤ k → k < j → ¬ Sg k g ∧ ¬ Ls k g

/-- **The events of one half in which last signals may be obeyed**, from the time `μ 0` to `T`.  `H` are the followers, `Q` those that obey no last
signal, three at least; `Lk` are the *Looks* of the leader, `Sg` the signals, `Ls` the last signals; `h`, `z` are the heights of places and targets,
`(p, v)` and `(p', v')` place and target of the leader; `μ` cuts the time into epochs, of which twelve are used. -/
structure Track (H Q : Finset (Fin N)) (a d ρ κ : Fin N → ℝ) (Lk : ℕ → Prop) (Sg Ls : ℕ → Fin N → Prop) (h z : ℕ → Fin N → ℝ)
    (p v p' v' : ℕ → ℝ) (μ : ℕ → ℕ) (T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  apos : ∀ g ∈ H, a g ≠ 0
  sub : Q ⊆ H
  three : 3 ≤ Q.card
  mono : ∀ i j, i ≤ j → μ i ≤ μ j
  step : ∀ k, μ 0 ≤ k → k < T →
    (Lk k ∧ p (k + 1) = p k ∧ v (k + 1) = v k ∧
      ((∃ X g σ σ', Sight H a d ρ (h k) (p k) (v k) (p' (k + 1)) (v' (k + 1)) X g σ σ') ∨ (p k = 0 ∧ p' (k + 1) = 0))) ∨
    (¬ Lk k ∧ p' (k + 1) = p' k ∧ v' (k + 1) = v' k ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (k + 1) = p k + β * (p' k - p k) ∧ v (k + 1) = v k + β * (v' k - v k))
  prev : ∀ n < 12, ∀ j, μ (n + 1) ≤ j → j ≤ T → ∃ u, μ n ≤ u ∧ u < j ∧ Lk u ∧ ∀ k, u < k → k < j → ¬ Lk k
  sig : ∀ k f, μ 0 ≤ k → k < T → Sg k f → f ∈ H ∧ ¬ Lk k ∧ p k ≠ 0 ∧ ∃ Y, Call H a d ρ κ (h k) f Y (p k) (v k) (z (k + 1) f)
  last : ∀ k f, μ 0 ≤ k → k < T → Ls k f → f ∈ H ∧ f ∉ Q ∧ ¬ Lk k ∧ p k = 0 ∧ h (k + 1) f = h k f ∧
    ∃ Ξ, |h k f - (Ξ - ρ f)| ≤ 1 / 4 ∧ ∀ c ∈ Q, |h k c - (Ξ - ρ c)| ≤ 1 / 4
  fall : ∀ c ∈ Q, ∀ i j, μ 0 ≤ i → i ≤ j → j ≤ T → h j c ≤ h i c
  after : ∀ k f, μ 0 ≤ k → Sg k f → ∀ i j, k < i → i ≤ j → j ≤ T → Idle Sg Ls f (k + 1) j → z (k + 1) f ≤ h j f ∧ h j f ≤ h i f ∧ h i f ≤ h k f
  drift : ∀ k f, μ 0 ≤ k → Ls k f → ∀ i j j', k < i → i ≤ j → j ≤ j' → j' ≤ T → Idle Sg Ls f (k + 1) j' → |h j' f - h i f| ≤ 1 / 2 ∧
    ((h i f ≤ h j f ∧ h j f ≤ h j' f) ∨ (h j' f ≤ h j f ∧ h j f ≤ h i f))
  past : ∀ n < 12, ∀ g ∈ H, ∀ i, μ (n + 1) ≤ i → i ≤ T → (∀ j, i ≤ j → j ≤ T → Idle Sg Ls g i j → h j g = h i g) ∨
    ∃ k, μ n ≤ k ∧ k < i ∧ (Sg k g ∨ Ls k g) ∧ Idle Sg Ls g (k + 1) i

/-- The leader stands at the signal point of `f` under `X`, and its target is there. -/
def Stands (a d : Fin N → ℝ) (p v p' v' : ℕ → ℝ) (f : Fin N) (X : ℝ) (k : ℕ) : Prop :=
  On (a f) (d f) X 1 (p k) (v k) ∧ On (a f) (d f) X 1 (p' k) (v' k)

section geo

variable (G : Geo H a d ρ κ) {g g' : Fin N} {X Y s p v : ℝ}

include G

theorem circ_of (hg : g ∈ H) (o : On (a g) (d g) X 1 p v) : p ^ 2 + (X - v) ^ 2 = 1 / 9 ∧ v < X := by
  obtain ⟨o1, o2⟩ := o
  have := G.pos g hg
  exact ⟨by rw [o1, o2]; linear_combination G.norm g hg, by linarith⟩

theorem level_le (hg : g ∈ H) (s0 : 0 ≤ s) (s1 : s ≤ 1) (o : On (a g) (d g) X s p v) (c : p ^ 2 + (Y - v) ^ 2 = 1 / 9 ∧ v < Y) :
    X ≤ Y ∧ Y ≤ X + 1 / 3 ∧ (Y = X → s = 1) := by
  obtain ⟨c1, c2, c3⟩ := G.circle (Ξ' := Y) (A := p) (D := Y - v) hg s0 s1 o (by linarith [c.2]) c.1 rfl (by ring)
  exact ⟨c1, c2, fun e => (c3 e).1⟩

theorem level_eq (hg : g ∈ H) (o : On (a g) (d g) X 1 p v) (c : p ^ 2 + (Y - v) ^ 2 = 1 / 9 ∧ v < Y) : Y = X :=
  G.at_point (A := p) (D := Y - v) hg o (by linarith [c.2]) c.1 rfl (by ring)

theorem same_ray (hg : g ∈ H) (hg' : g' ∈ H) (o : On (a g) (d g) X 1 p v) (s0 : 0 ≤ s) (o' : On (a g') (d g') X s p v) : s = 1 ∧ g' = g := by
  obtain ⟨h1, h2⟩ := G.ray hg hg' one_pos s0 o o'
  exact ⟨h1.symm, h2.symm⟩

end geo

namespace Track

variable {Lk : ℕ → Prop} {Sg Ls : ℕ → Fin N → Prop} {h z : ℕ → Fin N → ℝ} {p v p' v' : ℕ → ℝ} {μ : ℕ → ℕ} {T : ℕ}
  (S : Track H Q a d ρ κ Lk Sg Ls h z p v p' v' μ T)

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
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') :
    On (a g) (d g) X σ' (p' j) (v' j) ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ On (a g) (d g) X (σ + β * (σ' - σ)) (p j) (v j) := by
  obtain ⟨-, x1, x2, -⟩ := (S.step i h0 (by omega)).resolve_right fun hx => hx.1 hl
  exact S.go (by omega) (show i + 1 ≤ j from ij) jT (fun k k1 k2 => nl k (by omega) k2) V.goal (by rw [x1, x2]; exact V.start)

/-- A leader that is off the base column has a `Sight` at its last *Look*. -/
theorem sight {i j : ℕ} (h0 : μ 0 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) (off : p j ≠ 0) :
    ∃ X g σ σ', Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ' := by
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

/-- **Two readings of one leg have one level.**  The leader reads `X` at the time `i` and does not look again until `j`; at the time `j` it is at
distance `1/3` from `(0, Y)`, and all no-callers but `f` are on `Y` or on their rows under `Y`, without a signal in between.  Then `Y = X`.  For else
each of two such no-callers was on top when the other one was called. -/
theorem core {i j : ℕ} (h1 : μ 1 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {Y : ℝ} (cY : p j ^ 2 + (Y - v j) ^ 2 = 1 / 9 ∧ v j < Y)
    {f : Fin N} (ho : ∀ c ∈ Q, c ≠ f → h j c = Y ∨ h j c = Y - ρ c) (ns : ∀ c ∈ Q, c ≠ f → ∀ k, i < k → k < j → ¬ Sg k c) : Y = X := by
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  by_contra hne
  obtain ⟨-, β, b0, b1, o⟩ := S.leg (by omega) ij jT hl nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  have y1 : σ + β * (σ' - σ) ≤ 1 := by nlinarith [mul_nonneg b0 (sub_nonneg.2 V.t1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 V.s1)]
  obtain ⟨c1, c2, -⟩ := level_le G V.mem y0 y1 o cY
  have lt : X < Y := lt_of_le_of_ne c1 (Ne.symm hne)
  have W : ∀ c ∈ Q, c ≠ f → h i c = X ∧ h j c = Y - ρ c := fun c hc hcf => by
    have r1 := G.row c (S.sub hc)
    have fl := S.fall c hc i j (by omega) ij.le jT
    rcases V.seen c (S.sub hc) with e | e | ⟨e1, -, e3⟩
    · refine ⟨e, (ho c hc hcf).resolve_left fun e' => ?_⟩
      rw [e, e'] at fl; linarith
    · exfalso
      rcases ho c hc hcf with e' | e' <;> rw [e, e'] at fl <;> linarith
    · exfalso
      obtain ⟨e4, rfl⟩ := same_ray G (S.sub hc) V.mem e3 V.s0 V.start
      have e5 : σ' = 1 := le_antisymm V.t1 (not_lt.1 fun hx => e1.ne' (V.back (by rw [e4]; exact hx)))
      rw [e4, e5, sub_self, mul_zero, add_zero] at o
      exact hne (level_eq G V.mem o cY)
  have key : ∀ c ∈ Q, c ≠ f → ∀ c' ∈ Q, c' ≠ f → c' ≠ c → ¬ κ c' < κ c := fun c hc hcf c' hc' hcf' hcc hk => by
    obtain ⟨w1, w2⟩ := W c hc hcf
    obtain ⟨k, k1, k2, k3, k4, -⟩ := S.pend (n := 0) (by omega) hc h1 ij.le jT (by
      rw [w1, w2]; have := G.row c (S.sub hc); intro e; linarith) fun k k1 k2 hx => by
        rcases k1.eq_or_lt with rfl | k1
        · exact (S.sig _ c (by omega) (by omega) hx).2.1 hl
        · exact ns c hc hcf k k1 k2 hx
    obtain ⟨-, -, -, Y', C⟩ := S.sig k c k1 (by omega) k3
    have := C.near c' (S.sub hc') hk
    have fl := S.fall c' hc' k i k1 k2.le (by omega)
    rw [(W c' hc' hcf').1, this] at fl
    rw [w2] at k4
    linarith [C.deep, G.row c (S.sub hc), G.row c' (S.sub hc')]
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (show 1 < (Q.erase f).card by
    have := Finset.pred_card_le_card_erase (s := Q) (a := f); have := S.three; omega)
  rw [Finset.mem_erase] at hc hc'
  rcases lt_trichotomy (κ c) (κ c') with hk | hk | hk
  · exact key c' hc'.2 hc'.1 c hc.2 hc.1 hcc hk
  · exact hcc (G.key c (S.sub hc.2) c' (S.sub hc'.2) hk)
  · exact key c hc.2 hc.1 c' hc'.2 hc'.1 (Ne.symm hcc) hk

/-- After a signal to a no-caller that is read under the level of the last view, the leader is at its signal point and stays there. -/
theorem stays {i k j : ℕ} (h1 : μ 0 ≤ i) (ik : i < k) (kj : k ≤ j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ u, i < u → u < j → ¬ Lk u) {g : Fin N}
    {X σ σ' : ℝ} (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {c : Fin N} (hc : c ∈ Q)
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

/-- **Every signal is read under the level of the last view of the leader.** -/
theorem level {i t : ℕ} (h1 : μ 1 ≤ i) (it : i < t) (tT : t < T) (hl : Lk i) (nl : ∀ k, i < k → k < t → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {f : Fin N} {Y : ℝ}
    (C : Call H a d ρ κ (h t) f Y (p t) (v t) (z (t + 1) f)) : Y = X := by
  have m0 := S.mono 0 1 (by omega)
  induction t using Nat.strong_induction_on generalizing f Y with
  | _ t ih =>
  by_contra hne
  refine hne (S.core h1 it tT.le hl nl V C.circ (f := f) (fun c hc hcf => C.others c (S.sub hc) hcf) fun c hc _ k k1 k2 hx => ?_)
  obtain ⟨-, -, -, Y', C'⟩ := S.sig k c (by omega) (by omega) hx
  obtain rfl := ih k k2 k1 (by omega) (fun u u1 u2 => nl u u1 (by omega)) C'
  exact hne (level_eq S.geo (S.sub hc) (S.stays (by omega) k1 k2.le tT.le hl nl V hc C').1 C.circ)

/-- What a signal to a no-caller looks like, two epochs after the start. -/
theorem right_free {n : ℕ} (hn : n < 11) {k : ℕ} (h1 : μ (n + 2) ≤ k) (kT : k < T) {c : Fin N} (hc : c ∈ Q) (hx : Sg k c) :
    ∃ i Y g σ σ', μ (n + 1) ≤ i ∧ i < k ∧ Lk i ∧ (∀ u, i < u → u < k → ¬ Lk u) ∧
      Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) Y g σ σ' ∧ Call H a d ρ κ (h k) c Y (p k) (v k) (z (k + 1) c) ∧
      Stands a d p v p' v' c Y k ∧ Y - ρ c ≤ z (k + 1) c := by
  have m1 := S.mono 0 (n + 1) (by omega)
  have m2 := S.mono 1 (n + 1) (by omega)
  have m3 := S.mono 0 (n + 2) (by omega)
  obtain ⟨-, -, off, Y, C⟩ := S.sig k c (by omega) kT hx
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 1) (by omega) k h1 kT.le
  obtain ⟨X, g, σ, σ', V⟩ := S.sight (by omega) i2 kT.le i3 i4 off
  obtain rfl := S.level (by omega) i2 kT i3 i4 V C
  have st := S.stays (by omega) i2 le_rfl kT.le i3 i4 V hc C
  exact ⟨i, Y, g, σ, σ', i1, i2, i3, i4, V, C, st, (C.own c (S.sub hc) st.1).2⟩

/-- **A leader that stands at a signal point leaves it** only at a *Look* that finds the called follower on its row, or that reads a lower level. -/
theorem stand {k j : ℕ} (h0 : μ 0 ≤ k) (kj : k ≤ j) (jT : j ≤ T) {f : Fin N} (hf : f ∈ H) {X : ℝ} (st : Stands a d p v p' v' f X k) :
    (∀ u, k ≤ u → u ≤ j → Stands a d p v p' v' f X u) ∨ ∃ w, k ≤ w ∧ w < j ∧ Lk w ∧ (∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f X u) ∧
      (h w f = X - ρ f ∨ ∃ X₁ g σ σ', Sight H a d ρ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g σ σ' ∧ X₁ < X ∧ X ≤ X₁ + 1 / 3) := by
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

/-- **What the leader needs to leave a signal point too early.**  Let `f` be called at the time `k` under `X`, and let the leader stand at its signal
point until it reads a lower level `X₁` at the time `w`.  Then every no-caller `c` but `f` is at `X₁` at the time `w`, was at `X` at the last
*Look* `i` before `k`, and was on its way then, from a signal at a time `u`. -/
theorem loose {n : ℕ} (hn : n < 9) {i k w : ℕ} (h1 : μ (n + 3) ≤ i) (ik : i < k) (kw : k ≤ w) (wT : w < T) (hl : Lk i)
    (nl : ∀ u, i < u → u < k → ¬ Lk u) {g : Fin N} {X σ σ' : ℝ}
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {f : Fin N} (hf : f ∈ H)
    (st : ∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f X u) {g₁ : Fin N} {X₁ σ₁ σ₁' : ℝ}
    (V₁ : Sight H a d ρ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g₁ σ₁ σ₁') (lt : X₁ < X) (le : X ≤ X₁ + 1 / 3) :
    ∀ c ∈ Q, c ≠ f → h w c = X₁ ∧ h i c = X ∧ ∃ u Y, μ (n + 2) ≤ u ∧ u < i ∧ Sg u c ∧ z (u + 1) c ≤ X₁ ∧
      Call H a d ρ κ (h u) c Y (p u) (v u) (z (u + 1) c) ∧ Stands a d p v p' v' c Y u ∧ Y - ρ c ≤ z (u + 1) c ∧
      (∀ u', u < u' → u' < w → ¬ Sg u' c) ∧ ∃ i' g' s s', μ (n + 1) ≤ i' ∧ i' < u ∧ Lk i' ∧ (∀ u', i' < u' → u' < u → ¬ Lk u') ∧
        Sight H a d ρ (h i') (p i') (v i') (p' (i' + 1)) (v' (i' + 1)) Y g' s s' := by
  have G := S.geo
  have m0 := S.mono 0 (n + 1) (by omega)
  have m1 := S.mono 1 (n + 3) (by omega)
  have m2 := S.mono (n + 1) (n + 2) (by omega)
  have m3 := S.mono (n + 2) (n + 3) (by omega)
  obtain ⟨ok, -⟩ := st k le_rfl kw
  obtain ⟨ow, -⟩ := st w kw le_rfl
  have ns : ∀ c ∈ Q, c ≠ f → ∀ u, i ≤ u → u < w → ¬ Sg u c := fun c hc hcf u u1 u2 hx => by
    obtain ⟨-, nlu, -, Y, C⟩ := S.sig u c (by omega) (by omega) hx
    have u1 : i < u := lt_of_le_of_ne u1 fun e => nlu (e ▸ hl)
    rcases Nat.lt_or_ge u k with hu | hu
    · obtain rfl := S.level (by omega) u1 (by omega) hl (fun u' q1 q2 => nl u' q1 (by omega)) V C
      exact hcf (same_ray G hf (S.sub hc) ok zero_le_one (S.stays (by omega) u1 hu.le (by omega) hl nl V hc C).1).2
    · have o := (st u hu u2.le).1
      obtain rfl := level_eq G hf o C.circ
      exact hcf (C.own f hf o).1.symm
  have sw : ∀ c ∈ Q, h w c = X₁ ∨ h w c = X₁ - ρ c := fun c hc => by
    rcases V₁.seen c (S.sub hc) with e | e | ⟨-, -, e⟩
    · exact .inl e
    · exact .inr e
    · exact absurd (level_eq G (S.sub hc) e (circ_of G hf ow)) lt.ne'
  have si : ∀ c ∈ Q, c ≠ f → h i c = X ∨ h i c = X - ρ c := fun c hc hcf => by
    rcases V.seen c (S.sub hc) with e | e | ⟨e1, -, e3⟩
    · exact .inl e
    · exact .inr e
    · exfalso
      obtain ⟨e4, rfl⟩ := same_ray G (S.sub hc) V.mem e3 V.s0 V.start
      have e5 : σ' = 1 := le_antisymm V.t1 (not_lt.1 fun hx => e1.ne' (V.back (by rw [e4]; exact hx)))
      obtain ⟨-, β, -, -, o⟩ := S.leg (by omega) ik (by omega) hl nl V
      rw [e4, e5, sub_self, mul_zero, add_zero] at o
      exact hcf (same_ray G hf V.mem ok zero_le_one o).2
  -- the older signal
  have old : ∀ c ∈ Q, c ≠ f → ∃ u Y, μ (n + 2) ≤ u ∧ u < i ∧ Sg u c ∧ z (u + 1) c ≤ h w c ∧
      Call H a d ρ κ (h u) c Y (p u) (v u) (z (u + 1) c) ∧ Stands a d p v p' v' c Y u ∧ Y - ρ c ≤ z (u + 1) c ∧
      (∀ u', u < u' → u' < w → ¬ Sg u' c) ∧ ∃ i' g' s s', μ (n + 1) ≤ i' ∧ i' < u ∧ Lk i' ∧ (∀ u', i' < u' → u' < u → ¬ Lk u') ∧
        Sight H a d ρ (h i') (p i') (v i') (p' (i' + 1)) (v' (i' + 1)) Y g' s s' := fun c hc hcf => by
    have r1 := G.row c (S.sub hc)
    have fl := S.fall c hc i w (by omega) (by omega) wT.le
    obtain ⟨u, u1, u2, u3, u4, u5⟩ := S.pend (n := n + 2) (by omega) hc h1 (show i ≤ w by omega) wT.le (fun e => by
      rcases sw c hc with e1 | e1 <;> rcases si c hc hcf with e2 | e2 <;> rw [e1, e2] at e fl <;> linarith) (ns c hc hcf)
    obtain ⟨i', Y, g', s, s', q1, q2, q3, q4, V', C, st', q5⟩ := S.right_free (n := n) (by omega) u1 (by omega) hc u3
    exact ⟨u, Y, u1, u2, u3, u4, C, st', q5, u5, i', g', s, s', q1, q2, q3, q4, V'⟩
  -- nobody has gone below its row
  have ovr : ∀ c ∈ Q, c ≠ f → h w c = X₁ - ρ c → ∀ c' ∈ Q, c' ≠ f → c' ≠ c → ¬ κ c' < κ c ∧ h w c' = X₁ - ρ c' := by
    intro c hc hcf hv c' hc' hcf' hcc
    obtain ⟨u, Y, u1, u2, -, u4, C, -, u6, -⟩ := old c hc hcf
    have r1 := G.row c' (S.sub hc')
    have f1 := S.fall c' hc' u i (by omega) u2.le (by omega)
    have f2 := S.fall c' hc' i w (by omega) (by omega) wT.le
    have hY : Y < X := by rw [hv] at u4; linarith
    have e1 : h i c' = X - ρ c' := (si c' hc' hcf').resolve_left fun e => by
      rcases C.others c' (S.sub hc') hcc with e' | e' <;> rw [e, e'] at f1 <;> linarith
    refine ⟨fun hk => ?_, (sw c' hc').resolve_left fun e => by rw [e, e1] at f2; linarith⟩
    rw [e1, C.near c' (S.sub hc') hk] at f1
    linarith
  intro c hc hcf
  have top : h w c = X₁ := (sw c hc).resolve_right fun hv => by
    obtain ⟨c', hc', hne⟩ := Finset.exists_mem_ne (show 1 < (Q.erase f).card by
      have := Finset.pred_card_le_card_erase (s := Q) (a := f); have := S.three; omega) c
    rw [Finset.mem_erase] at hc'
    obtain ⟨k1, hv'⟩ := ovr c hc hcf hv c' hc'.2 hc'.1 hne
    obtain ⟨k2, -⟩ := ovr c' hc'.2 hc'.1 hv' c hc hcf (Ne.symm hne)
    exact hne (G.key c' (S.sub hc'.2) c (S.sub hc) (le_antisymm (not_lt.1 k2) (not_lt.1 k1)))
  obtain ⟨u, Y, u1, u2, u3, u4, q⟩ := old c hc hcf
  refine ⟨top, (si c hc hcf).resolve_right fun e => ?_, u, Y, u1, u2, u3, by rw [← top]; exact u4, q⟩
  have fl := S.fall c hc i w (by omega) (by omega) wT.le
  rw [top, e] at fl
  linarith [G.row c (S.sub hc)]

/-- Others than `c` are not seen on their way while the leader is at the signal point of `c`. -/
theorem seen_rest {i : ℕ} {g : Fin N} {X σ σ' : ℝ} (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {c : Fin N}
    (hc : c ∈ H) (o : On (a c) (d c) X 1 (p i) (v i)) : ∀ g ∈ Q, g ≠ c → h i g = X ∨ h i g = X - ρ g := fun g' hg hgc => by
  rcases V.seen g' (S.sub hg) with e | e | ⟨-, -, e⟩
  · exact .inl e
  · exact .inr e
  · exact absurd (same_ray S.geo hc (S.sub hg) o zero_le_one e).2 hgc

/-- **On the way to the signal point of `c` the level does not change**: `core` when the leader is at the signal point of `c` under `Y` at the
time `j`. -/
theorem came {i j : ℕ} (h1 : μ 1 ≤ i) (ij : i < j) (jT : j ≤ T) (hl : Lk i) (nl : ∀ k, i < k → k < j → ¬ Lk k) {g : Fin N} {X σ σ' : ℝ}
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {Y : ℝ} {c : Fin N} (hc : c ∈ H)
    (o : On (a c) (d c) Y 1 (p j) (v j)) (ho : ∀ g ∈ Q, g ≠ c → h j g = Y ∨ h j g = Y - ρ g) :
    X = Y ∧ g = c ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ σ + β * (σ' - σ) = 1 := by
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have e := S.core h1 ij jT hl nl V (circ_of G hc o) (f := c) ho fun g' hg hgc k k1 k2 hx => by
    obtain ⟨-, -, -, Y', C⟩ := S.sig k g' (by omega) (by omega) hx
    obtain rfl := S.level h1 k1 (by omega) hl (fun u u1 u2 => nl u u1 (by omega)) V C
    have o' := (S.stays (by omega) k1 k2.le jT hl nl V hg C).1
    obtain rfl := level_eq G (S.sub hg) o' (circ_of G hc o)
    exact hgc (same_ray G hc (S.sub hg) o zero_le_one o').2
  subst e
  obtain ⟨-, β, b0, b1, o'⟩ := S.leg (by omega) ij jT hl nl V
  have y0 : 0 ≤ σ + β * (σ' - σ) := by nlinarith [mul_nonneg b0 V.t0, mul_nonneg (sub_nonneg.2 b1) V.s0]
  obtain ⟨e1, e2⟩ := same_ray G hc V.mem o y0 o'
  exact ⟨rfl, e2, β, b0, b1, e1⟩

/-- **The leader does not leave a signal point for a lower level.** -/
theorem held {i k w : ℕ} (h1 : μ 5 ≤ i) (ik : i < k) (kw : k ≤ w) (wT : w < T) (hl : Lk i)
    (nl : ∀ u, i < u → u < k → ¬ Lk u) {g : Fin N} {X σ σ' : ℝ}
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {f : Fin N} (hf : f ∈ H)
    (st : ∀ u, k ≤ u → u ≤ w → Stands a d p v p' v' f X u) {g₁ : Fin N} {X₁ σ₁ σ₁' : ℝ}
    (V₁ : Sight H a d ρ (h w) (p w) (v w) (p' (w + 1)) (v' (w + 1)) X₁ g₁ σ₁ σ₁') (lt : X₁ < X) (le : X ≤ X₁ + 1 / 3) : False := by
  have G := S.geo
  have m0 := S.mono 0 1 (by omega)
  have m1 := S.mono 1 3 (by omega)
  have m3 := S.mono 3 4 (by omega)
  have m4 := S.mono 4 5 (by omega)
  have L := S.loose (n := 2) (by omega) h1 ik kw wT hl nl V hf st V₁ lt le
  simp only [Nat.reduceAdd] at L
  -- two no-callers, `c'` closer than `c`
  have main : ∀ c ∈ Q, c ≠ f → ∀ c' ∈ Q, c' ≠ f → κ c' < κ c → False := by
    intro c hc hcf c' hc' hcf' hk
    have hcc : c' ≠ c := fun e => lt_irrefl _ (e ▸ hk)
    obtain ⟨-, t1, u, Y, u1, u2, u3, u4, C, su, u5, u6, i₁, g₁, s₁, s₁', i1, i2, i3, i4, V'⟩ := L c hc hcf
    obtain ⟨-, t2, u', Y', v1, v2, v3, v4, C', sv, v5, -, -⟩ := L c' hc' hcf'
    have r1 := G.row c (S.sub hc)
    have r2 := G.row c' (S.sub hc')
    have e1 := C.near c' (S.sub hc') hk
    have f1 := S.fall c' hc' u i (by omega) u2.le (by omega)
    have f2 := S.fall c hc u' i (by omega) v2.le (by omega)
    rw [t2, e1] at f1
    have lY : Y' < Y := by linarith
    have e2 : h u' c = Y' := (C'.others c (S.sub hc) (Ne.symm hcc)).resolve_right fun e => by
      rw [t1, e] at f2; linarith
    rcases lt_trichotomy u u' with hu | rfl | hu
    · -- `c` was called first
      rcases S.stand (by omega) hu.le (by omega) (S.sub hc) su with hs | ⟨w₁, w1, w2, w3, w4, w5⟩
      · exact lY.ne (level_eq G (S.sub hc) (hs u' hu.le le_rfl).1 C'.circ)
      rcases w5 with w5 | ⟨X₂, g₂, s₂, s₂', V₂, l1, l2⟩
      · have := S.fall c hc w₁ i (by omega) (by omega) (by omega)
        rw [t1, w5] at this
        linarith
      · have := (S.loose (n := 0) (by omega) i1 i2 w1 (by omega) i3 i4 V' (S.sub hc) w4 V₂ l1 l2 c' hc' hcc).1
        have f3 := S.fall c' hc' u w₁ (by omega) w1 (by omega)
        rw [this, e1] at f3
        linarith
    · exact lY.ne (level_eq G (S.sub hc) su.1 C'.circ)
    · -- `c'` was called first
      have back : ∀ j, u' < j → j ≤ u → On (a c) (d c) Y 1 (p j) (v j) → (∀ g ∈ Q, g ≠ c → h j g = Y ∨ h j g = Y - ρ g) → False := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ih =>
        intro j1 j2 o ho
        obtain ⟨i₂, q1, q2, q3, q4⟩ := S.prev 3 (by omega) j (show μ 4 ≤ j by omega) (by omega)
        obtain ⟨X₂, g₂, s₂, s₂', V₂⟩ := S.sight (by omega) q2 (by omega) q3 q4 fun hp => S.apos c (S.sub hc) (by
          have := o.1; rw [hp] at this; linarith)
        obtain ⟨rfl, -, -⟩ := S.came (by omega) q2 (by omega) q3 q4 V₂ (S.sub hc) o ho
        rcases lt_trichotomy i₂ u' with hi | rfl | hi
        · exact lY.ne (S.level (by omega) hi (by omega) q3 (fun k k1 k2 => q4 k k1 (by omega)) V₂ C')
        · exact (S.sig _ c' (by omega) (by omega) v3).2.1 q3
        · have f3 := S.fall c hc u' i₂ (by omega) hi.le (by omega)
          have f4 := S.fall c hc i₂ u (by omega) (by omega) (by omega)
          rw [e2] at f3
          have := C.less
          rcases V₂.seen c (S.sub hc) with e | e | ⟨-, -, e⟩
          · linarith
          · linarith
          · exact ih i₂ q2 hi (by omega) e (S.seen_rest V₂ (S.sub hc) e)
      exact back u hu le_rfl su.1 fun g hg hgc => C.others g (S.sub hg) hgc
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (show 1 < (Q.erase f).card by
    have := Finset.pred_card_le_card_erase (s := Q) (a := f); have := S.three; omega)
  rw [Finset.mem_erase] at hc hc'
  rcases lt_trichotomy (κ c) (κ c') with hk | hk | hk
  · exact main c' hc'.2 hc'.1 c hc.2 hc.1 hk
  · exact hcc (G.key c (S.sub hc.2) c' (S.sub hc'.2) hk)
  · exact main c hc.2 hc.1 c' hc'.2 hc'.1 hk

/-- **A signal is held** until a *Look* of the leader finds the called follower on its row. -/
theorem keeps {i k j : ℕ} (h1 : μ 5 ≤ i) (ik : i < k) (kj : k ≤ j) (jT : j ≤ T) (hl : Lk i)
    (nl : ∀ u, i < u → u < k → ¬ Lk u) {g : Fin N} {X σ σ' : ℝ}
    (V : Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X g σ σ') {f : Fin N} (hf : f ∈ H)
    (st : Stands a d p v p' v' f X k) : Stands a d p v p' v' f X j ∨ ∃ w, k ≤ w ∧ w < j ∧ Lk w ∧ h w f = X - ρ f := by
  have m0 := S.mono 0 5 (by omega)
  rcases S.stand (by omega) kj jT hf st with hs | ⟨w, w1, w2, w3, w4, w5⟩
  · exact .inl (hs j kj le_rfl)
  · refine .inr ⟨w, w1, w2, w3, w5.resolve_right ?_⟩
    rintro ⟨X₁, g₁, s, s', V₁, l1, l2⟩
    exact S.held h1 ik w1 (by omega) hl nl V hf w4 V₁ l1 l2

/-- What is known at every signal: it is read under the level of the last view, on the ray of the called follower; the leader stands at the signal
point, or it has been called back at the last *Look* and has not moved yet. -/
theorem taken {n : ℕ} (hn : n < 11) {t : ℕ} (h1 : μ (n + 2) ≤ t) (tT : t < T) {f : Fin N} (hx : Sg t f) :
    ∃ i X σ σ', μ (n + 1) ≤ i ∧ i < t ∧ Lk i ∧ (∀ u, i < u → u < t → ¬ Lk u) ∧
      Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X f σ σ' ∧ Call H a d ρ κ (h t) f X (p t) (v t) (z (t + 1) f) ∧
      X - ρ f ≤ z (t + 1) f ∧ (Stands a d p v p' v' f X t ∨ (σ = 1 ∧ h i f = X - ρ f ∧ ∀ u, i ≤ u → u < t → ¬ Ls u f)) := by
  have G := S.geo
  have m1 := S.mono 0 (n + 1) (by omega)
  have m2 := S.mono 1 (n + 1) (by omega)
  have m3 := S.mono 0 (n + 2) (by omega)
  obtain ⟨hf, -, off, X, C⟩ := S.sig t f (by omega) tT hx
  obtain ⟨i, i1, i2, i3, i4⟩ := S.prev (n + 1) (by omega) t h1 tT.le
  obtain ⟨X₀, g, σ, σ', V⟩ := S.sight (by omega) i2 tT.le i3 i4 off
  obtain rfl := S.level (by omega) i2 tT i3 i4 V C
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

/-- **Before a leader is called back**: a leader at the signal point of `f` under `X`, with `f` at most on its row since its last signal at the time
`v₀`, has gone out at a *Look* before `v₀`, at which `f` was on `X`. -/
theorem origin {v₀ : ℕ} (h1 : μ 9 ≤ v₀) {f : Fin N} (hv : Ls v₀ f) {X : ℝ} : ∀ i, v₀ < i → i < T → Lk i →
    (∀ x, v₀ ≤ x → x ≤ i → h x f ≤ X - ρ f) → (∃ σ', Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X f 1 σ') →
    ∃ i₁, μ 8 ≤ i₁ ∧ i₁ < v₀ ∧ Lk i₁ ∧ h i₁ f = X ∧ (∀ c ∈ Q, h i₁ c = X ∨ h i₁ c = X - ρ c) ∧ ∀ x, i₁ ≤ x → x ≤ v₀ → p x = 0 := by
  have G := S.geo
  have m0 := S.mono 0 8 (by omega)
  have m1 := S.mono 1 8 (by omega)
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
  obtain ⟨rfl, rfl, β, b0, b1, e⟩ := S.came (by omega) j2 iT.le j3 j4 W hf V.start (S.seen_rest V hf V.start)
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
      Sight H a d ρ (h i) (p i) (v i) (p' (i + 1)) (v' (i + 1)) X f σ σ' ∧ Call H a d ρ κ (h t) f X (p t) (v t) (z (t + 1) f) ∧
      X - ρ f ≤ z (t + 1) f ∧ Stands a d p v p' v' f X t := by
  have G := S.geo
  have m0 := S.mono 0 5 (by omega)
  have m5 := S.mono 5 6 (by omega)
  have m6 := S.mono 6 7 (by omega)
  have m7 := S.mono 7 8 (by omega)
  have m8 := S.mono 8 9 (by omega)
  have m9 := S.mono 9 10 (by omega)
  obtain ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st | ⟨rfl, e2, e3⟩⟩ := S.taken (n := 9) (by omega) h1 tT hx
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
  obtain ⟨c, hc⟩ : Q.Nonempty := Finset.card_pos.1 (by have := S.three; omega)
  have rc := G.row c (S.sub hc)
  -- the no-caller `c` stands still from `j` to `v₀`
  have cst : h v₀ c = h j c := by
    by_contra hne
    obtain ⟨k, k1, k2, k3, k4, -⟩ := S.pend (n := 7) (by omega) hc j1 j2.le (by omega) hne (quiet c)
    obtain ⟨u, Y, g, s, s', u1, u2, u3, u4, W, C', su, u5⟩ := S.right_free (n := 5) (by omega) k1 (by omega) hc k3
    have u1 : μ 6 ≤ u := u1
    rcases S.keeps (by omega) u2 k2.le (by omega) u3 u4 W (S.sub hc) su with hs | ⟨w, w1, w2, -, w4⟩
    · exact S.apos c (S.sub hc) (by have := hs.1.1; rw [j6 j le_rfl j2.le] at this; linarith)
    · have f1 := S.fall c hc w j (by omega) w2.le (by omega)
      have f2 := S.fall c hc j v₀ (by omega) j2.le (by omega)
      exact hne (by linarith)
  rcases j5 c hc with ec | ec
  · -- `c` is on `X`: then `f` was above its row at the last signal
    obtain ⟨-, -, -, -, -, Ξ, x1, x2⟩ := S.last v₀ f (by omega) (by omega) v3
    have x1 := abs_le.1 x1
    have x2 := abs_le.1 (x2 c hc)
    rw [cst, ec] at x2
    linarith [x1.1, x2.2]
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
        obtain ⟨u, Y, s, s', u1, u2, u3, u4, W, C', u5, su | ⟨-, u6, u7⟩⟩ := S.taken (n := 5) (by omega) k1 (by omega) k3
        · have u1 : μ 6 ≤ u := u1
          rcases S.keeps (by omega) u2 k2.le (by omega) u3 u4 W hf su with hs | ⟨w, q1, q2, -, q4⟩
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
    have x2 := abs_le.1 (x2 c hc)
    rw [ec'] at x2
    linarith [x1.2, x2.1]

end Track

end numbers

/-! ## Size of a half -/

/-- **A half has five followers**, even `n ≥ 12`. -/
theorem half_five {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b : ℝ} (h : Team x col e) (ho : ¬ Odd n)
    (hn : 12 ≤ n) (hb : Base n b) : 5 ≤ (halfOf x b).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∃ g : Fin 5 → ℕ, Function.Injective g ∧ ∀ j, g j < n ∧ ¬ Base n ((g j : ℝ) - half n) ∧ Own b ((g j : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨fun j => n - 6 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = n - 6 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : n ≤ y + 6 := by omega
      have a2 : y + 2 ≤ n := by omega
      have a1 : (n : ℝ) ≤ y + 6 := by exact_mod_cast a1
      have a2 : (y : ℝ) + 2 ≤ n := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine ⟨fun j => 1 + j, fun j j' h1 => Fin.ext (by simp only at h1; omega), fun j => ?_⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 1 + (j : ℕ) := ⟨_, rfl⟩
      have hj := j.isLt
      have a1 : 1 ≤ y := by omega
      have a2 : y ≤ 5 := by omega
      have a1 : (1 : ℝ) ≤ y := by exact_mod_cast a1
      have a2 : (y : ℝ) ≤ 5 := by exact_mod_cast a2
      simp only [← hy]
      refine ⟨by omega, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  obtain ⟨g, hg, hi⟩ := key
  choose f hf ef using fun j => h.foll_at (hi j).1 (hi j).2.1
  have inj : Function.Injective f := fun j j' h1 => hg (by
    have := (ef j).symm.trans ((congrArg (fun y => (x y).1) h1).trans (ef j'))
    exact_mod_cast (by linarith : (g j : ℝ) = g j'))
  have := Finset.card_le_card (show Finset.univ.image f ⊆ halfOf x b from fun y hy => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact mem_half.2 ⟨hf j, by rw [ef j]; exact (hi j).2.2⟩)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at this

/-! ## One half of a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **The no-callers of a half**: the followers served from `b` that are the caller of neither leader, for the places at the time `s`. -/
def noCallers (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s : ℕ) : Finset (Fin w.1.n) :=
  (halfOf (plc r α c s) b).filter fun g => ¬ Caller w.1.col (plc r α c s) b l g ∧ ¬ Caller w.1.col (plc r α c s) b' l' g

/-- The follower `g` of the half of `b` obeys a signal at the time `k`: it gets a new target while a leader is off its base column. -/
def Called (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (s k : ℕ) (g : Fin w.1.n) : Prop :=
  g ∈ halfOf (plc r α c s) b ∧ Moves r α c k g ∧ ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β

/-- The follower `g` of the half of `b` obeys a last signal at the time `k`. -/
def Rested (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (s k : ℕ) (g : Fin w.1.n) : Prop :=
  g ∈ halfOf (plc r α c s) b ∧ LastSignal r α c k g

theorem moves_or {k : ℕ} {g : Fin w.1.n} (hg : Foll w.1.n (plc r α c k g).1) (hf : g ∈ halfOf (plc r α c s) b) (hM : Moves r α c k g) :
    Called r α c b s k g ∨ Rested r α c b s k g := by
  by_cases h : ∃ β p, Leads (plc r α c k) β p ∧ (plc r α c k p).1 ≠ β
  · exact .inl ⟨hf, hM, h⟩
  · push Not at h
    exact .inr ⟨hf, hg, hM, h⟩

theorem idle_moves (F : Field r α c e b b' l l' s T) {g : Fin w.1.n} (hf : g ∈ halfOf (plc r α c s) b) {i j : ℕ} (h1 : s ≤ i) (h2 : j ≤ T)
    (h : Idle (Called r α c b s) (Rested r α c b s) g i j) : ∀ k, i ≤ k → k < j → ¬ Moves r α c k g := fun k k1 k2 hM => by
  have := foll_at F le_rfl (show s ≤ T by omega) (show s ≤ k by omega) (by omega) (mem_half.1 hf).1
  rcases moves_or this hf hM with hx | hx
  · exact (h k k1 k2).1 hx
  · exact (h k k1 k2).2 hx

theorem reads_out {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} (h : Team x col e) {β Ξ : ℝ} {q i : Fin n}
    {k : ℕ} (hi : Foll n (x i).1) (Rd : Reads col x β Ξ q i k) : (x q).1 ≠ β := fun h0 => by
  obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form Rd.lead.1 (h.onCol hi) Rd.own hi Rd.k1 Rd.k2
  have h9 : (x q).1 = β + σ * a := congrArg Prod.fst (Rd.point.trans (hs Ξ))
  rcases hσ with rfl | rfl <;> linarith

/-- A signal in a half, in the words of `Reads` and of `Call`. -/
theorem called_reads (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) {f : Fin w.1.n}
    (hx : Called r α c b s k f) : ¬ r.Looks k l ∧ (plc r α c k l).1 - b ≠ 0 ∧ ∃ Y j, Reads w.1.col (plc r α c k) b Y l f j ∧
      Call (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col) (far (plc r α c s) b)
        (fun g => (plc r α c k g).2) f Y ((plc r α c k l).1 - b) (plc r α c k l).2 (tgt r α c (k + 1) f).2 := by
  obtain ⟨hf, hM, hof⟩ := hx
  have D := F.duo
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have hk := F.team h1 h2.le
  obtain ⟨hg, hgo⟩ := (same_half h₀ hk).1 hf
  obtain ⟨q1, q2⟩ := F.quiet k h1 h2.le
  obtain ⟨b₁, l₁, Y, j, Rd, r1, r2⟩ := gate_both hk (by have := F.n8; omega) D.even q1 q2 hg (D.look hM.1).2.2 hM.2 hof
  obtain rfl := own_unique (D.lead k).1 Rd.lead.1 (hk.onCol hg) hgo Rd.own
  obtain rfl := hk.lead_one (D.lead k) Rd.lead
  obtain ⟨A, B, W, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := obeyed_of h₀ hk hg Rd r1 r2
  refine ⟨fun hl => hk.not_foll (D.lead k) (looks_same hM.1 hl ▸ hg), sub_ne_zero.2 (reads_out hk hg Rd), Y, j, Rd, ⟨o5,
    fun g g1 g2 => ?_, ⟨by rw [o3, o4]; linarith, by linarith⟩, o7, ?_, ?_, fun g g1 g2 => ?_⟩⟩
  · obtain ⟨g3, g4⟩ := (same_half h₀ hk).1 g1
    refine Rd.clear g g3 g4 ?_
    unfold far at g2
    rwa [h₀.same_abs hk (mem_half.1 g1).1, h₀.same_abs hk (mem_half.1 hf).1]
  · have : (j : ℝ) ≤ 2 := by exact_mod_cast Rd.k2.trans hK
    unfold row at r1
    linarith
  · refine lt_of_le_of_ne o9 fun h9 => hM.2 (Prod.ext ?_ h9)
    exact tgt_col F (k + 1) h1 h2.le hg
  · obtain ⟨e1, e2⟩ := o6 g g1 (by have := g2.1; linarith) (by have := g2.2; linarith)
    exact ⟨e1, by rw [← e2]; exact o8⟩

/-- **What a leader sees**, for the tables of the time `s`. -/
theorem sight_of (F : Field r α c e b b' l l' s T) {k : ℕ} (h1 : s ≤ k) (h2 : k < T) (hq : r.Looks k l) :
    (∃ X g σ σ', LeadReads w.1.col (plc r α c k) l X ∧ Sight (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b)
      (sigD w.1.col (plc r α c s) b) (below w.1.col) (fun g => (plc r α c k g).2) ((plc r α c k l).1 - b) (plc r α c k l).2
      ((tgt r α c (k + 1) l).1 - b) (tgt r α c (k + 1) l).2 X g σ σ') ∨
    ((plc r α c k l).1 - b = 0 ∧ (tgt r α c (k + 1) l).1 - b = 0) := by
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have hk := F.team h1 h2.le
  have eH : ∀ g, g ∈ halfOf (plc r α c s) b ↔ g ∈ halfOf (plc r α c k) b := fun g => (same_half h₀ hk).trans mem_half.symm
  have eA : ∀ g ∈ halfOf (plc r α c s) b, sigA w.1.col (plc r α c k) b g = sigA w.1.col (plc r α c s) b g := fun g hg => by
    unfold sigA; rw [h₀.same_signal hk (mem_half.1 hg).1]
  have eD : ∀ g ∈ halfOf (plc r α c s) b, sigD w.1.col (plc r α c k) b g = sigD w.1.col (plc r α c s) b g := fun g hg => by
    unfold sigD; rw [h₀.same_signal hk (mem_half.1 hg).1]
  refine (look_view F h1 h2 hq).imp_left ?_
  rintro ⟨X, hX, V, g, hg, σ, σ', s0, s1, t0, t1, o1, o2, c1, c2, -⟩
  have hg := (eH g).2 hg
  rw [eA g hg, eD g hg] at o1 o2
  refine ⟨X, g, σ, σ', hX, hg, s0, s1, t0, t1, o1, o2, fun x hx => ?_, c1, c2⟩
  have := V x ((eH x).1 hx)
  rwa [eA x hx, eD x hx] at this

/-- **A half with own ranks and three no-callers is a `Track`.** -/
theorem track_of (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) {m : ℕ} (E : r.Epoch s m) {μ : ℕ → ℕ} (m0 : m ≤ μ 0)
    (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 12, r.Epoch (μ n) (μ (n + 1))) (h12 : μ 12 ≤ T) :
    Track (halfOf (plc r α c s) b) (noCallers r α c b b' l l' s) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
      (below w.1.col) (far (plc r α c s) b) (fun k => r.Looks k l) (Called r α c b s) (Rested r α c b s) (fun k g => (plc r α c k g).2)
      (fun k g => (tgt r α c k g).2) (fun k => (plc r α c k l).1 - b) (fun k => (plc r α c k l).2) (fun k => (tgt r α c k l).1 - b)
      (fun k => (tgt r α c k l).2) μ T := by
  have D := F.duo
  have sm := E.1
  have mT : μ 0 ≤ T := (mono 0 12 (by omega)).trans h12
  have sT : s ≤ T := by omega
  have h₀ := F.team le_rfl sT
  have sub : noCallers r α c b b' l l' s ⊆ halfOf (plc r α c s) b := Finset.filter_subset _ _
  have ownr : ∀ k f, s ≤ k → k < T → Rested r α c b s k f → OwnRank r α c k f := fun k f k1 k2 hx =>
    hO k f k1 k2 ((same_half h₀ (F.team k1 k2.le)).1 hx.1).2 hx.2
  have noQ : ∀ k f, s ≤ k → k < T → Rested r α c b s k f → f ∉ noCallers r α c b b' l l' s := fun k f k1 k2 hx hf => by
    have h9 := (Finset.mem_filter.1 hf).2
    rcases caller_of F k1 k2.le le_rfl sT hx.2 (ownr k f k1 k2 hx) with h | h
    · exact h9.1 h
    · exact h9.2 h
  refine ⟨geo_of h₀ D.even (by have := F.n8; omega) (D.lead s).1,
    fun g hg => SevenHeldSignals.sigA_ne h₀ (D.lead s).1 (mem_half.1 hg).1 (mem_half.1 hg).2,
    sub, hQ, mono, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- step
    intro k k1 k2
    by_cases hl : r.Looks k l
    · have e1 := (D.look hl).2.1
      refine .inl ⟨hl, by simp only [e1], by simp only [e1], ?_⟩
      exact (sight_of F (by omega) k2 hl).imp_left fun ⟨X, g, σ, σ', _, V⟩ => ⟨X, g, σ, σ', V⟩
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
    obtain ⟨Ξ, K⟩ := ownr k f (by omega) k2 hx
    refine ⟨hx.1, noQ k f (by omega) k2 hx, fun hl => hk.not_foll (D.lead k) (looks_same hx.2.2.1.1 hl ▸ hx.2.1),
      sub_eq_zero.2 (hx.2.2.2 b l (D.lead k)), by simp only [(D.look hx.2.2.1.1).2.1], Ξ, K.own, fun g hg => ?_⟩
    exact K.near g ((same_half h₀ hk).1 (sub hg)).1 fun e' => noQ k f (by omega) k2 hx (e' ▸ hg)
  · -- fall
    intro g hg i j i1 ij jT
    induction j, ij using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      refine le_trans ?_ (ih (by omega))
      have hj := F.team (show s ≤ j by omega) (show j ≤ T by omega)
      have fg := ((same_half h₀ hj).1 (sub hg)).1
      have dn : (tgt r α c j g).2 ≤ (plc r α c j g).2 := not_lt.1 fun hr => by
        obtain ⟨v, v1, v2, v3, -⟩ := SevenApartTwo.rise_last F E (by omega) (show j ≤ T by omega) fg hr
        exact noQ v g v1 (by omega) ⟨sub hg, v3⟩ hg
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

/-- **Every signal of such a half is right and held**, from the eleventh epoch on: two colours, own ranks in this half, three no-callers in it. -/
theorem right_half (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) {m : ℕ} (E : r.Epoch s m) {μ : ℕ → ℕ} (m0 : m ≤ μ 0)
    (mono : ∀ i j, i ≤ j → μ i ≤ μ j) (Es : ∀ n < 12, r.Epoch (μ n) (μ (n + 1))) (h12 : μ 12 ≤ T) {t : ℕ} (h1 : μ 11 ≤ t) (h2 : t < T)
    {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∧
      ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  have S := track_of F hK hO hQ E m0 mono Es h12
  have D := F.duo
  have sm := E.1
  have a0 := mono 0 10 (by omega)
  have a1 := mono 1 10 (by omega)
  have a2 := mono 0 11 (by omega)
  have h₀ := F.team le_rfl (show s ≤ T by omega)
  have ht := F.team (show s ≤ t by omega) h2.le
  have hx : Called r α c b s t f := ⟨(same_half h₀ ht).2 ⟨hf, ho⟩, hM, hoff⟩
  obtain ⟨-, -, Y, j, Rd, C'⟩ := called_reads F hK (by omega) h2 hx
  obtain ⟨i, X, σ, σ', i1, i2, i3, i4, V, C, e1, st⟩ := S.right h1 h2 hx
  have st' := st
  obtain rfl := S.level (by omega) i2 h2 i3 i4 V C'
  obtain ⟨o1, o2⟩ := st
  have na := S.apos f hx.1
  obtain ⟨Z, g, x, x', hZ, W⟩ := (sight_of F (show s ≤ i by omega) (by omega) i3).resolve_right fun ⟨y1, y2⟩ => by
    have z1 := (mul_eq_zero.1 (V.start.1.symm.trans y1)).resolve_right na
    have z2 := (mul_eq_zero.1 (V.goal.1.symm.trans y2)).resolve_right na
    obtain ⟨-, β, -, -, o⟩ := S.leg (by omega) i2 h2.le i3 i4 V
    refine na ?_
    have := o1.1.symm.trans o.1
    rw [z1, z2] at this
    linarith
  obtain rfl := S.level (by omega) i2 h2 i3 i4 W C'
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
  refine (S.keeps ((mono 5 10 (by omega)).trans i1) i2 t1 t2 i3 i4 V hx.1 st').imp (fun h => ?_) fun ⟨u, u1, u2, u3, u4⟩ => ⟨u, u1, u2, u3, u4⟩
  have := h.1
  rw [on_iff, onWay_one, ← h₀.same_signal ht f1] at this
  exact this

/-- Epochs in a row, as a sequence of times. -/
theorem epoch_times : ∀ {k u t : ℕ}, r.EpochsBetween k u t → ∃ μ : ℕ → ℕ, μ 0 = u ∧ μ k ≤ t ∧ (∀ i j, i ≤ j → μ i ≤ μ j) ∧
    ∀ n < k, r.Epoch (μ n) (μ (n + 1))
  | 0, u, t, h => ⟨fun _ => u, rfl, h, fun _ _ _ => le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  | k + 1, u, t, h => by
    obtain ⟨v, E, h⟩ := h
    obtain ⟨μ, h1, h2, h3, h4⟩ := epoch_times h
    refine ⟨fun n => Nat.casesOn n u μ, rfl, h2, fun i j ij => ?_, fun n hn => ?_⟩
    · rcases i with _ | i <;> rcases j with _ | j
      · exact le_rfl
      · exact E.1.trans (h1 ▸ h3 0 j (Nat.zero_le j))
      · omega
      · exact h3 i j (by omega)
    · rcases n with _ | n
      · change r.Epoch u (μ 0)
        rw [h1]; exact E
      · exact h4 n (by omega)

/-- A half with five followers has three no-callers. -/
theorem three_noCallers (F : Field r α c e b b' l l' s T) (sT : s ≤ T) (hn : 12 ≤ w.1.n) : 3 ≤ (noCallers r α c b b' l l' s).card := by
  have D := F.duo
  have h₀ := F.team le_rfl sT
  have five := half_five h₀ D.even hn (D.lead s).1
  have one : ((halfOf (plc r α c s) b).filter fun g => Caller w.1.col (plc r α c s) b l g).card ≤ 1 :=
    Finset.card_le_one.2 fun x hx y hy => one_caller h₀ D.even (D.lead s).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  have one' : ((halfOf (plc r α c s) b).filter fun g => Caller w.1.col (plc r α c s) b' l' g).card ≤ 1 :=
    Finset.card_le_one.2 fun x hx y hy => one_caller h₀ D.even (D.lead' s).1 (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
  have all : halfOf (plc r α c s) b ⊆ noCallers r α c b b' l l' s ∪
      ((halfOf (plc r α c s) b).filter (fun g => Caller w.1.col (plc r α c s) b l g) ∪
        (halfOf (plc r α c s) b).filter fun g => Caller w.1.col (plc r α c s) b' l' g) := fun g hg => by
    unfold noCallers
    simp only [Finset.mem_union, Finset.mem_filter, hg, true_and]
    tauto
  have := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le ((halfOf (plc r α c s) b).filter fun g => Caller w.1.col (plc r α c s) b l g)
    ((halfOf (plc r α c s) b).filter fun g => Caller w.1.col (plc r α c s) b' l' g)
  omega

/-- `right_half` with the epochs counted from `s`: thirteen of them. -/
theorem right_from (F : Field r α c e b b' l l' s T) (hK : (palette w.1.col).card ≤ 2)
    (hO : ∀ u g, s ≤ u → u < T → Own b (plc r α c u g).1 → LastSignal r α c u g → OwnRank r α c u g)
    (hQ : 3 ≤ (noCallers r α c b b' l l' s).card) {m t : ℕ} (E : r.EpochsBetween 13 s m) (h1 : m ≤ t) (h2 : t < T) {f : Fin w.1.n}
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f ∧
      ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := by
  obtain ⟨m₀, E₀, E⟩ := E
  obtain ⟨μ, u1, u2, u3, u4⟩ := epoch_times E
  have u5 := u3 11 12 (by omega)
  exact right_half F hK hO hQ E₀ u1.ge u3 u4 (show μ 12 ≤ T from u2.trans (h1.trans h2.le)) (u5.trans (u2.trans h1)) h2 hf ho hM hoff

end runs

/-! ## In every run -/

/-- **Under own ranks every late signal is right and held**, for even `n ≥ 12` and two colours: with last signals in any number, wherever something is
pending.  These are the conclusions of `SevenLateSignals.LateRight` and `SevenHeldSignals.LateHeld` with `C = 13`, for these teams and with own ranks
from `s` on as a hypothesis. -/
theorem held_twelve {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 13 s m) (mT : m ≤ T)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) :
    AllHeld r α c m T ∧ AllRight r α c m T := by
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  have sT : s ≤ T := (epochs_le E).trans mT
  have key : ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) → ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧
        RightSignal r α c b l t f ∧ ∃ Ξ, Gives r α c b l t f Ξ ∧ HeldUntil r α c b l f Ξ t T := fun t f h1 h3 hf hM hoff => by
    rcases half_or (t := t) F (plc r α c t f).1 with h | h
    · exact ⟨b, l, F.duo.lead t, h,
        right_from F hK (fun u g a1 a2 _ => hO u g a1 a2) (three_noCallers F sT hn) E h1 h3 hf h hM hoff⟩
    · exact ⟨b', l', F.duo.lead' t, h,
        right_from F.symm hK (fun u g a1 a2 _ => hO u g a1 a2) (three_noCallers F.symm sT hn) E h1 h3 hf h hM hoff⟩
  refine ⟨fun t f h1 h3 hf hM hoff => ?_, fun t f h1 h3 hf hM hoff => ?_⟩
  · obtain ⟨b, l, a1, a2, -, Ξ, a3, a4⟩ := key t f h1 h3 hf hM hoff
    exact ⟨b, l, Ξ, a1, a2, a3, a4⟩
  · obtain ⟨b, l, a1, a2, a3, -⟩ := key t f h1 h3 hf hM hoff
    exact ⟨b, l, a1, a2, a3⟩

/-- **After a late last signal no leader leaves its base column any more**, for even `n ≥ 12`, two colours and own ranks, sixteen epochs after
`s`.  So there are no last signals in every eight epochs with something pending at each and a signal after it: the chain of the task does not
exist here. -/
theorem stays_twelve {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 12 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hK : (palette w.1.col).card ≤ 2) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s m T : ℕ} (E : r.EpochsBetween 16 s m)
    (hyp : (∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) {t t' : ℕ} {g : Fin w.1.n} (h1 : m ≤ t)
    (h3 : t ≤ t') (h4 : t' ≤ T) (hL : LastSignal r α c t g) : ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨m₀, E₀, E'⟩ := epochs_add 13 (b := 3) E
  have a0 := epochs_le E₀
  have a1 := epochs_le E'
  rcases h3.eq_or_lt with rfl | h3
  · exact hL.2.2
  have H := (held_twelve hδ hn ho h2 hK hr hF E₀ (by omega) hyp hO).1
  obtain ⟨e, b, b', l, l', F⟩ := field_of hδ hr (by omega) ho h2 hF hyp.1 hyp.2
  obtain ⟨m₁, E₁, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₂, E₂, E', -⟩ := Sys.split_epoch E'
  obtain ⟨m₃, E₃, E', -⟩ := Sys.split_epoch E'
  have a2 := epochs_le E'
  have S : SevenStillSignals.Still r α c e b b' l l' m₀ T := ⟨F.mono a0 le_rfl, H, fun u i c1 c2 hu => hO u i (by omega) c2 hu⟩
  exact fun β p hp => S.stays E₁ E₂ E₃ (by omega) (by omega) hL t' h3.le h4 β p hp

/-- **The conclusion of `LateRight` for even `n ≥ 12` and two colours, from `LateOwn` alone** (open).  The conclusion of
`SevenTwoLifts.LateRecent` for these teams is a special case. -/
theorem lateRight_twelve (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 12 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → Moves r α c t f →
      (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
      ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + 13, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp t f a1 a2 hf hM hoff => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  exact (held_twelve hδ hn ho hc hK hr hF E₂ hmT ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩
    (fun u g b1 b2 hL => h δ hδ w (by omega) ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL)).2 t f a1 a2 hf hM hoff

/-- **The conclusion of `SevenSameHalf.SomeRight` for even `n ≥ 12` and two colours, from `LateOwn`** (open): after any number `C'` of epochs
there are seven epochs in a row in which every signal is right. -/
theorem someRight_twelve (hO : SevenStillSignals.LateOwn) : ∀ C' : ℕ, ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 12 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∃ s₀ s₁ s₂, r.EpochsBetween C' s s₀ ∧ s₀ ≤ s₁ ∧ r.EpochsBetween 7 s₁ s₂ ∧ s₂ ≤ m ∧ AllRight r α c s₁ s₂ := by
  obtain ⟨C, h⟩ := lateRight_twelve hO
  intro C'
  refine ⟨C' + (C + 7), fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp => ?_⟩
  obtain ⟨s₀, E₁, E₂⟩ := epochs_add C' hE
  obtain ⟨s₁, E₂, E₃⟩ := epochs_add C E₂
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  have c3 := epochs_le E₃
  exact ⟨s₀, s₁, m, E₁, c2, E₃, le_rfl, fun t f a1 a2 hf hM hoff => h δ hδ w hn ho hK hc r hr α c hF s₀ s₁ T E₂ (by omega)
    ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩ t f a1 (by omega) hf hM hoff⟩

/-- **The conclusion of `SevenHeldService.LateStill` for even `n ≥ 12` and two colours, from `LateOwn` alone** (open): no signal comes after a
late last signal. -/
theorem lateStill_twelve (hO : SevenStillSignals.LateOwn) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 12 ≤ w.1.n → ¬ Odd w.1.n →
    (palette w.1.col).card ≤ 2 → (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk,
    EAdmitted (axesAt δ) w.1 r → ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ∀ t t' g f, m ≤ t → t ≤ t' → t' < T → LastSignal r α c t g → Foll w.1.n (plc r α c t' f).1 → Moves r α c t' f →
      ∀ β p, Leads (plc r α c t') β p → (plc r α c t' p).1 = β := by
  obtain ⟨C, h⟩ := hO
  refine ⟨C + 16, fun δ hδ w hn ho hK hc r hr α c hF s m T hE hmT hyp t t' g f a1 a2 a3 hL _ _ => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have c1 := epochs_le E₁
  have c2 := epochs_le E₂
  exact stays_twelve hδ hn ho hc hK hr hF E₂ ⟨fun l t b1 b2 => hyp.1 l t (by omega) b2, fun t b1 b2 => hyp.2 t (by omega) b2⟩
    (fun u g b1 b2 hL => h δ hδ w (by omega) ho hc r hr α c hF s s' T E₁ (by omega) hyp u g b1 b2 hL) a1 a2 a3.le hL

end SevenCallerChain

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
