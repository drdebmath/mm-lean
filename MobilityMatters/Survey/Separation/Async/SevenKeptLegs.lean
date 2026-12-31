module

public import MobilityMatters.Survey.Separation.Async.SevenOddLasts

@[expose] public section

/-!
# Seventh revision for `separation/async`: legs on which all others change their heights, odd `n ≥ 7`

Hub task 7264, which continues 7251 (`Async/SevenOddLasts.lean`), items 1 and 2 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenOddLasts.LateKept` stays OPEN**: this file neither proves nor refutes it.  A *leg* goes from a *Look* of the leader to any time
up to its next *Look*.  `LateKept` asks for fifteen epochs in which on each leg some other follower keeps its height (`Kept`).  This
file says what a leg without that property looks like, if it starts at `u` and ends at `t` with the leader off the middle column, and
at `t` a follower `f` moves on a signal, or the leader looks at the signal point of `f`.

`X` is the reading of the leader at `u`: each follower is on `X`, on its row under `X`, or between them (`Fits`).  `Y` is the reading
of `f` at `t`.

| source | Lean | status |
|---|---|---|
| ours: the start is over, or fifteen epochs in a row are `Kept` | `SevenOddLasts.LateKept` | **OPEN**, not used here |
| pp. 187-188: the shape of such a leg that ends with a signal | `SevenKeptLegs.signal_leg` | PROVED (CONDITIONAL: `Part`, `Leg`, off the middle column at `u` and `t`, 3 epochs before `u`) |
| pp. 187-188: the same, ending with a *Look* at a signal point | `SevenKeptLegs.look_leg` | PROVED (CONDITIONAL: the same) |
| p. 188: who rises obeyed a last signal before the leg | `SevenKeptLegs.riser_run` | PROVED (CONDITIONAL: the same, 1 epoch) |
| pp. 187-188: who falls by more than `1/4` obeyed a signal of a service | `SevenKeptLegs.faller_run` | PROVED (CONDITIONAL: the same, 1 epoch) |
| p. 188: two rise from their rows, so nobody was on `X` | `SevenKeptLegs.two_rows` | PROVED (CONDITIONAL: the same, 2 epochs) |
| ours: the kinds of such legs that end with a signal | `SevenKeptLegs.signal_kinds` | PROVED (CONDITIONAL: the same, 3 epochs) |
| ours: such legs stop | none | NOT STATED |

The hypotheses are about a stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenOddLate.Part`: an admitted run in a frame, odd `n ≥ 7`, two colours; the leader is less than `1/3` from the middle column,
  place and target, and each of its *Looks* sees a homecoming, a service or a final phase.  `SevenOddLate.part_of` gives it from
  `Seen` and `Inside`, the hypotheses of `InsideEnds`.
* `SevenOddLasts.Leg`: `u` is the last *Look* of the leader before `t`.
* In `signal_leg`, `signal_kinds` and inside `look_leg`: no follower but the leader and `f` has at `t` its height of the time `u`.
* `Track`, the run in numbers, is built from `Part` alone (`track`).  Unlike `SevenOddLasts.Trek` it asks nothing of the legs.

## Why

1. **Shape** (`signal_leg`).  `X ≤ Y ≤ X + 5/12`.  Each other follower rose from `X` to `Y`, or from its row under `X` to that under
   `Y`, or fell from `X` to its row under `Y`.  If the leg ends with a *Look* with the reading `X'` (`look_leg`), then
   `X' ≤ X ≤ X' + 5/12` and all others fell.
2. **Signals** (`riser_run`, `faller_run`).  The leader is off the middle column on the whole leg, so no last signal is obeyed on it,
   and all targets above a place are older.
3. **What a fall uses up** (`Track.chain`).  Let `i` fall from `X` to its row while a closer `g` was on `X`.  If the signal of `i` had
   been read rightly, `g` was on its row then.  But while `i` is on its way every last signal reads its height, which keeps `g` low.
   So the signal of `i` was `Misread` (its reading was above that of the leader), or came on a leg from the middle column (`FromMid`).
4. **Who can rise** (`Track.two_up`).  If `i` rises from its row, every last signal obeyed after that of `i` reads `i`, and gives
   targets at least `1` below `X`.  So with a second such follower nobody is on `X`.
5. **Together** (`signal_kinds`).  At most two followers have one distance.  So three that fall use up a signal as in 3.  Otherwise at
   least `n - 4` rise by at most `1/4`: all others from their rows, or all of these but at most one from `X`.

## What is left (a flat list)

1. `LateKept`.  The signal used up in 3 is earlier, but nothing here bounds how often this happens: a misread signal can use up an
   earlier one.  No quantity that only falls was found.
2. The kind in which at least `n - 5` followers rise from `X` to `Y` on one leg: neither excluded nor shown to occur.
3. The kind in which all others rise from their rows, and `f` alone was perhaps not on its row: the same.
4. Legs that start on the middle column, and times on a leg at which no signal is obeyed and the leader does not look.  `Kept` speaks
   of these too.

## Search: evidence, not a proof

Done before the proof (first note of task 7264).  Exact arithmetic (integer vectors over a basis of a real cyclotomic field), sampled
and not exhaustive, 9 runs, about 12 CPU-minutes; `(n, colours) = (7, 2), (7, 3), (9, 2)`, and `(5, 2)` as a control.

* For `n ≥ 7`, from planted states: 570 signals at which all others had changed their heights, 285 of them with a wrong rank.  At all
  of them all others had fallen by more than `3/4`.  *Looks* off the middle column of this kind: 1091.  All are in epoch 0, later
  epochs had none, and nobody rose.  So the kinds of items 2 and 3 were not met.
* One run started from idle frames, `(7, 2)`: it reached homecomings, but no service and no signal, so it says nothing here.
* The start of task 7160 needs two leaders, so it is no control for odd `n` and was not run.  The control `n = 5` had 74 such signals.
* Clean states were not expanded; `(7, 4)` and `(9, 3)` were not run.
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

namespace SevenKeptLegs

open SevenSpan (plc tgt)
open SevenNoSink (Moves looks_same)
open SevenSeenOdd (foll_ne mix_mem)
open SevenSeenService (On Seen1 Obeyed SeesFinal LastSignal halfOf mem_half sigA sigD below far same_half on_iff)
open SevenSeenService.Sys (split_epoch look_in)
open SevenOddService (Geo)
open SevenOddLate (Aim See Part sigA_ne)
open SevenOddRest (side mid_target last_such)
open SevenOddLasts (Lifted Leg Kept trek)

/-! ## The events as sequences of numbers -/

section numbers

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R lam : ℝ} {s T : ℕ}

/-- **The events of the leader `q` and its followers `H`** from `s` to `T`, with last signals and with nothing asked of the legs.
`h`, `z` are the heights of places and targets of the followers, `(p, v)` and `(p', v')` place and target of the leader. -/
structure Track (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R lam : ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  look : ∀ t, s ≤ t → t < T → r.Looks t q → p (t + 1) = p t ∧ v (t + 1) = v t ∧
    (∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g) ∧
    ((p t = 0 ∧ p' (t + 1) = 0) ∨ ∃ X, SevenOddRest.Sight H a d ρ κ (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)))
  go : ∀ t, s ≤ t → t < T → ¬ r.Looks t q → ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧
    v (t + 1) = v t + β * (v' t - v t) ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t
  foll : ∀ t, s ≤ t → t < T → ∀ g ∈ H,
    (¬ r.Looks t g ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g) ∨
    (r.Looks t g ∧ h (t + 1) g = h t g ∧ (z (t + 1) g = h t g ∨
      (p t ≠ 0 ∧ ∃ Y, Obeyed H a d ρ (h t) g Y (p t) (v t) (z (t + 1) g)) ∨
      (p t = 0 ∧ Lifted H ρ (h t) R lam g (z (t + 1) g))))

namespace Track

variable (S : Track r H q a d ρ κ h z p v p' v' R lam s T)

/-- The leader has the reading `X` at its *Look* at the time `u`. -/
abbrev Sees (H : Finset (Fin w.1.n)) (a d ρ κ : Fin w.1.n → ℝ) (h : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (u : ℕ) (X : ℝ) :
    Prop := SevenOddRest.Sight H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1))

/-- **The follower `c` obeys a signal of a service** at the time `k`, under the reading `Z`. -/
def Heeds (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (a d ρ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v : ℕ → ℝ) (k : ℕ) (c : Fin w.1.n) (Z : ℝ) : Prop :=
  r.Looks k c ∧ p k ≠ 0 ∧ Obeyed H a d ρ (h k) c Z (p k) (v k) (z (k + 1) c)

include S

theorem seg {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k q) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p t = p u + β * (p' u - p u) ∧ v t = v u + β * (v' u - v u) ∧ p' t = p' u ∧ v' t = v' u := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨0, le_rfl, zero_le_one, by ring, by ring, rfl, rfl⟩
  | succ t ut ih =>
    obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := ih (by omega) fun k h1 h2 => hn k h1 (by omega)
    obtain ⟨β', b0', b1', x1, x2, x3, x4⟩ := S.go t (by omega) (by omega) (hn t ut (by omega))
    refine ⟨β + β' * (1 - β), by nlinarith, by nlinarith, ?_, ?_, x3.trans e3, x4.trans e4⟩
    · rw [x1, e1, e3]; ring
    · rw [x2, e2, e4]; ring

/-- On a leg the leader is on the way from its place at the start to its new target. -/
theorem leg {u t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p t = p u + β * (p' (u + 1) - p u) ∧ v t = v u + β * (v' (u + 1) - v u) ∧
      p' t = p' (u + 1) ∧ v' t = v' (u + 1) := by
  have := I.2.1
  obtain ⟨β, b0, b1, e1, e2, e3, e4⟩ := S.seg (u := u + 1) (by omega) I.2.1 ht fun k k1 k2 => I.2.2 k (by omega) k2
  obtain ⟨x1, x2, -⟩ := S.look u hu (by omega) I.1
  rw [x1] at e1
  rw [x2] at e2
  exact ⟨β, b0, b1, e1, e2, e3, e4⟩

/-- A leader off the middle column is on a leg with a reading. -/
theorem sees {u t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) (hp : p t ≠ 0) : ∃ X, Sees H a d ρ κ h p v p' v' u X := by
  have := I.2.1
  refine (S.look u hu (by omega) I.1).2.2.2.resolve_left fun ⟨k1, k2⟩ => hp ?_
  obtain ⟨β, -, -, e1, -⟩ := S.leg hu ht I
  rw [e1, k1, k2]; ring

/-- **A leg that starts and ends off the middle column never meets it.** -/
theorem off {u k t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h0 : p u ≠ 0) (hp : p t ≠ 0) (h1 : u ≤ k) (h2 : k ≤ t) :
    p k ≠ 0 := by
  rcases h1.eq_or_lt with rfl | h1
  · exact h0
  intro hk
  obtain ⟨X, V⟩ := S.sees hu ht I hp
  obtain ⟨β, b0, b1, e1, -, e3, -⟩ := S.leg hu (by omega) (I.cut h1 h2)
  obtain ⟨γ, -, -, f1, -⟩ := S.seg (u := k) (by omega) h2 ht fun j j1 j2 => I.2.2 j (by omega) j2
  have hs := side V.see.aim
  rw [hk] at e1
  have e4 : 0 = (1 - β) * p u ^ 2 + β * (p u * p' (u + 1)) := by linear_combination p u * e1
  have sq : 0 < p u ^ 2 := by positivity
  have n1 := mul_nonneg b0 hs
  have hβ : β = 1 := by
    by_contra hne
    have : 0 < 1 - β := sub_pos.2 (lt_of_le_of_ne b1 hne)
    nlinarith [mul_pos this sq]
  rw [hβ] at e1
  have : p' (u + 1) = 0 := by linarith
  exact hp (by rw [f1, e3, this, hk]; ring)

/-- After one epoch no target is more than `1/4` above its place. -/
theorem up {u : ℕ} (E : r.Epoch s u) (hu : u ≤ T) : ∀ t, u ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g + 1 / 4 := by
  intro t h1 h2 g hg
  refine SevenSeenOver.settle (P := fun t => z t g ≤ h t g + 1 / 4) E g hu (fun t t1 t2 hP => ?_) t h1 h2
  show z (t + 1) g ≤ h (t + 1) g + 1 / 4
  rcases S.foll t t1 t2 g hg with ⟨hl, β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩⟩ | ⟨-, I⟩⟩
  · have := hP.resolve_right hl
    rw [e1, e2]; nlinarith
  · rw [e1, e2]; linarith
  · rw [e1]; linarith
  · rw [e1]; have := (abs_le.1 I.small).2; linarith

/-- **While the leader is off the middle column no follower passes above its place and target.** -/
theorem cap {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) (ho : ∀ k, u ≤ k → k < t → p k ≠ 0) {g : Fin w.1.n} (hg : g ∈ H)
    {B : ℝ} (h1 : h u g ≤ B) (h2 : z u g ≤ B) : h t g ≤ B ∧ z t g ≤ B := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun k k1 k2 => ho k k1 (by omega)
    rcases S.foll t (by omega) (by omega) g hg with ⟨-, β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩⟩ | ⟨h0, -⟩⟩
    · rw [e1, e2]; exact ⟨by nlinarith, i2⟩
    · rw [e1, e2]; exact ⟨i1, i1⟩
    · rw [e1]; exact ⟨i1, hz.trans i1⟩
    · exact absurd h0 (ho t ut (by omega))

/-- A follower that does not look glides towards its target. -/
theorem glide {u t : ℕ} (hu : s ≤ u) (ut : u ≤ t) (ht : t ≤ T) {g : Fin w.1.n} (hg : g ∈ H)
    (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k g) : z t g = z u g ∧ ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ h t g = h u g + γ * (z u g - h u g) := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨rfl, 0, le_rfl, zero_le_one, by ring⟩
  | succ t ut ih =>
    obtain ⟨j1, γ, g0, g1, j2⟩ := ih (by omega) fun k k1 k2 => hn k k1 (by omega)
    rcases S.foll t (by omega) (by omega) g hg with ⟨-, β, b0, b1, e1, e2⟩ | ⟨hl, -⟩
    · refine ⟨e2.trans j1, γ + β * (1 - γ), by nlinarith, by nlinarith, ?_⟩
      rw [e1, j1, j2]; ring
    · exact absurd hl (hn t ut (by omega))

/-- **A pending move comes from the last *Look* of its follower.** -/
theorem source {s₀ s₁ u : ℕ} (h0 : s ≤ s₀) (E : r.Epoch s₀ s₁) (hu : s₁ ≤ u) (ht : u ≤ T) {c : Fin w.1.n} (hc : c ∈ H) :
    ∃ k, s₀ ≤ k ∧ k < u ∧ r.Looks k c ∧ (∀ j, k < j → j < u → ¬ r.Looks j c) ∧ h (k + 1) c = h k c ∧
      ∀ j, k < j → j ≤ u → z j c = z (k + 1) c ∧ ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ h j c = h k c + γ * (z (k + 1) c - h k c) := by
  obtain ⟨k₀, k1, k2, k3⟩ := look_in E c
  obtain ⟨k, k4, k5, k6, k7⟩ := last_such (P := fun k => r.Looks k c) (k := u) ⟨k₀, k1, by omega, k3⟩
  have e : h (k + 1) c = h k c := by
    rcases S.foll k (by omega) (by omega) c hc with ⟨hx, -⟩ | ⟨-, e1, -⟩
    · exact absurd k6 hx
    · exact e1
  refine ⟨k, k4, k5, k6, k7, e, fun j j1 j2 => ?_⟩
  have := S.glide (u := k + 1) (t := j) (by omega) j1 (by omega) hc fun i i1 i2 => k7 i (by omega) (by omega)
  rwa [e] at this

/-- **Who rises on a leg off the middle column has a last signal pending from before the leg**, with a target at least as high as it
comes on the leg. -/
theorem riser {s₀ s₁ u t : ℕ} (h0 : s ≤ s₀) (E : r.Epoch s₀ s₁) (hu : s₁ ≤ u) (ut : u ≤ t) (ht : t ≤ T)
    (ho : ∀ k, u ≤ k → k < t → p k ≠ 0) {c : Fin w.1.n} (hc : c ∈ H) (hr : h u c < h t c) :
    ∃ k, s₀ ≤ k ∧ k < u ∧ r.Looks k c ∧ p k = 0 ∧ Lifted H ρ (h k) R lam c (z (k + 1) c) ∧ h t c ≤ z (k + 1) c ∧ h k c ≤ h u c ∧
      ∀ j, k < j → j < u → ¬ r.Looks j c := by
  have e0 := E.1
  have hz : h u c < z u c := by
    by_contra hx
    exact absurd (S.cap (by omega) ut ht ho hc le_rfl (not_lt.1 hx)).1 (not_le.2 hr)
  obtain ⟨k, k1, k2, k3, k4, -, k6⟩ := S.source h0 E hu (by omega) hc
  obtain ⟨j1, γ, g0, g1, j2⟩ := k6 u k2 le_rfl
  rw [j1] at hz
  have hk : h k c < z (k + 1) c := by
    by_contra hx
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (not_lt.1 hx))]
  have hL : p k = 0 ∧ Lifted H ρ (h k) R lam c (z (k + 1) c) := by
    rcases S.foll k (by omega) (by omega) c hc with ⟨hx, -⟩ | ⟨-, -, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hy⟩⟩ | hL⟩
    · exact absurd k3 hx
    · exact absurd e2 hk.ne'
    · exact absurd hy (not_le.2 hk)
    · exact hL
  refine ⟨k, k1, k2, k3, hL.1, hL.2, ?_, by rw [j2]; nlinarith, k4⟩
  exact (S.cap (by omega) ut ht ho hc hz.le j1.le).1

/-- **Who falls by more than `1/4` on a leg off the middle column obeys a signal on it, or has one pending from before.** -/
theorem faller {s₀ s₁ u t : ℕ} (h0 : s ≤ s₀) (E : r.Epoch s₀ s₁) (hu : s₁ ≤ u) (ut : u ≤ t) (ht : t ≤ T)
    (ho : ∀ k, u ≤ k → k < t → p k ≠ 0) {c : Fin w.1.n} (hc : c ∈ H) (hr : h t c < h u c - 1 / 4) :
    (∃ k Z, u ≤ k ∧ k < t ∧ Heeds r H a d ρ h z p v k c Z ∧ z (k + 1) c ≠ h k c) ∨
    ∃ k Z, s₀ ≤ k ∧ k < u ∧ Heeds r H a d ρ h z p v k c Z ∧ z (k + 1) c ≤ h t c ∧
      (∀ j, k < j → j < u → ¬ r.Looks j c) ∧ ∀ j, k ≤ j → j ≤ u → h u c ≤ h j c ∧ h j c ≤ h k c := by
  have e0 := E.1
  by_cases hs : ∃ k Z, u ≤ k ∧ k < t ∧ Heeds r H a d ρ h z p v k c Z ∧ z (k + 1) c ≠ h k c
  · exact .inl hs
  right
  push Not at hs
  -- the target at the start of the leg is low
  have low : ∀ B : ℝ, B ≤ h u c → B ≤ z u c → B ≤ h t c ∧ B ≤ z t c := by
    intro B b1 b2
    clear hr
    induction t, ut using Nat.le_induction with
    | base => exact ⟨b1, b2⟩
    | succ t ut ih =>
      obtain ⟨i1, i2⟩ := ih (by omega) (fun k k1 k2 => ho k k1 (by omega)) fun k Z k1 k2 => hs k Z k1 (by omega)
      rcases S.foll t (by omega) (by omega) c hc with ⟨-, β, c0, c1, e1, e2⟩ | ⟨hl, e1, e2 | ⟨hp, Y, O⟩ | ⟨hp, -⟩⟩
      · rw [e1, e2]; exact ⟨by nlinarith, i2⟩
      · rw [e1, e2]; exact ⟨i1, i1⟩
      · rw [e1, hs t Y ut (by omega) ⟨hl, hp, O⟩]; exact ⟨i1, i1⟩
      · exact absurd hp (ho t ut (by omega))
  have hz : z u c < h u c := by
    by_contra hx
    have := (low _ le_rfl (not_lt.1 hx)).1
    linarith
  have hzt := (low _ hz.le le_rfl).1
  obtain ⟨k, k1, k2, k3, k4, -, k6⟩ := S.source h0 E hu (by omega) hc
  obtain ⟨j1, γ, g0, g1, j2⟩ := k6 u k2 le_rfl
  rw [j1] at hz hzt
  have hk : z (k + 1) c < h k c := by
    by_contra hx
    nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 (not_lt.1 hx))]
  have huk : h u c ≤ h k c := by rw [j2]; nlinarith
  have hO : p k ≠ 0 ∧ ∃ Z, Obeyed H a d ρ (h k) c Z (p k) (v k) (z (k + 1) c) := by
    rcases S.foll k (by omega) (by omega) c hc with ⟨hx, -⟩ | ⟨-, -, e2 | hO | ⟨-, I⟩⟩
    · exact absurd k3 hx
    · exact absurd e2 hk.ne
    · exact hO
    · have := (abs_le.1 I.small).1; linarith
  obtain ⟨hp, Z, O⟩ := hO
  refine ⟨k, Z, k1, k2, ⟨k3, hp, O⟩, hzt, k4, fun j i1 i2 => ?_⟩
  rcases i1.eq_or_lt with rfl | i1
  · exact ⟨huk, le_rfl⟩
  obtain ⟨m1, θ, t0, t1, m2⟩ := k6 j i1 i2
  refine ⟨?_, by rw [m2]; nlinarith⟩
  obtain ⟨-, η, n0, n1, n2⟩ := S.glide (u := j) (t := u) (by omega) i2 (by omega) hc fun i a1 a2 => k4 i (by omega) a2
  rw [m1] at n2
  have : z (k + 1) c ≤ h j c := by rw [m2]; nlinarith [mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hk.le)]
  rw [n2]; nlinarith

/-- **The shape of a leg that ends with a signal**, for the followers other than `f`, which obeys it. -/
theorem signal_shape {s₁ u t : ℕ} (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h0 : p u ≠ 0) (hp : p t ≠ 0)
    {X : ℝ} (V : Sees H a d ρ κ h p v p' v' u X) {f : Fin w.1.n} {Y x : ℝ} (O : Obeyed H a d ρ (h t) f Y (p t) (v t) x) :
    X ≤ Y ∧ Y ≤ X + 5 / 12 ∧ ∀ c ∈ H, c ≠ f → (Y = X ∧ h t c = h u c) ∨ (h u c = X ∧ h t c = Y) ∨
      (h u c = X - ρ c ∧ h t c = Y - ρ c) ∨ (h u c = X ∧ h t c = Y - ρ c) ∨
      (Y = X ∧ X - ρ c < h u c ∧ h u c < X ∧ On (a c) (d c) X 1 (p u) (v u)) := by
  have G := S.geo
  have e0 := E.1
  have ut := I.2.1
  obtain ⟨β, b0, b1, e1, e2, -⟩ := S.leg (by omega) ht I
  obtain ⟨A, D, W, hD, hn, hA, hv, ho, -⟩ := O
  rw [e1] at hA
  rw [e2] at hv
  obtain ⟨c1, c2⟩ := (V.see.aim.seg b0 b1).circle G hD hn hA hv
  refine ⟨c1, c2, fun c hc hcf => ?_⟩
  have hρ := G.row c hc
  have hup := (S.cap (by omega) ut.le ht (fun k k1 k2 => S.off (by omega) ht I h0 hp k1 k2.le) hc (B := h u c + 1 / 4) (by linarith)
    (S.up E (by omega) u hu (by omega) c hc)).1
  rcases V.see.fit c hc with h2 | h2 | ⟨h2, h3, h4⟩
  · rcases ho c hc hcf with h1 | h1
    · exact .inr (.inl ⟨h2, h1⟩)
    · exact .inr (.inr (.inr (.inl ⟨h2, h1⟩)))
  · rcases ho c hc hcf with h1 | h1
    · exfalso; linarith
    · exact .inr (.inr (.inl ⟨h2, h1⟩))
  · have h5 := V.see.stay c hc h4 h2.ne'
    have : Y = X := G.at_point hc (p := p u + β * (p' (u + 1) - p u)) (v := v u + β * (v' (u + 1) - v u))
      ⟨by rw [h4.1, h5.1]; ring, by rw [h4.2, h5.2]; ring⟩ hD hn hA hv
    exact .inr (.inr (.inr (.inr ⟨this, h2, h3, h4⟩)))

/-- **The shape of a leg that ends with a *Look* at the signal point of `f`**: the new reading is not above the old one. -/
theorem look_shape {s₁ u t : ℕ} (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r q u t) (h0 : p u ≠ 0) (hp : p t ≠ 0)
    {X X' : ℝ} (V : Sees H a d ρ κ h p v p' v' u X) (V' : Sees H a d ρ κ h p v p' v' t X') {f : Fin w.1.n} (hf : f ∈ H)
    (o : On (a f) (d f) X 1 (p t) (v t)) :
    X' ≤ X ∧ X ≤ X' + 5 / 12 ∧ ∀ c ∈ H, c ≠ f → (h u c = X ∧ h t c = X') ∨
      (h u c = X - ρ c ∧ h t c = X' - ρ c) ∨ (h u c = X ∧ h t c = X' - ρ c) := by
  have G := S.geo
  have e0 := E.1
  have ut := I.2.1
  obtain ⟨β, b0, b1, e1, e2, -⟩ := S.leg (by omega) ht I
  obtain ⟨c1, c2⟩ := V'.see.aim.circle G (Y := X) (G.pos f hf) (G.norm f hf) (by rw [o.1, one_mul]) (by rw [o.2, one_mul])
  refine ⟨c1, c2, fun c hc hcf => ?_⟩
  have hρ := G.row c hc
  have hup := (S.cap (by omega) ut.le ht (fun k k1 k2 => S.off (by omega) ht I h0 hp k1 k2.le) hc (B := h u c + 1 / 4) (by linarith)
    (S.up E (by omega) u hu (by omega) c hc)).1
  have h2 : h u c = X ∨ h u c = X - ρ c := by
    rcases V.see.fit c hc with h2 | h2 | ⟨h2, h3, h4⟩
    · exact .inl h2
    · exact .inr h2
    · exfalso
      have h5 := V.see.stay c hc h4 h2.ne'
      exact hcf (G.ray hc hf one_pos zero_le_one (p := p t) (v := v t)
        ⟨by rw [e1, h4.1, h5.1]; ring, by rw [e2, h4.2, h5.2]; ring⟩ o).2
  have h1 : h t c = X' ∨ h t c = X' - ρ c := by
    rcases V'.see.fit c hc with h2 | h2 | ⟨-, -, h4⟩
    · exact .inl h2
    · exact .inr h2
    · exfalso
      obtain rfl := G.at_point hf o (G.pos c hc) (G.norm c hc) (by rw [h4.1, one_mul]) (by rw [h4.2, one_mul])
      exact hcf (G.ray hc hf one_pos zero_le_one h4 o).2
  rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1
  · exact .inl ⟨h2, h1⟩
  · exact .inr (.inr ⟨h2, h1⟩)
  · exfalso; linarith
  · exact .inr (.inl ⟨h2, h1⟩)

/-- **While `c` is on its way down, no other follower climbs to its height.**  `c` does not look between `k` and `u`, and is between
`X` and `X + 5/12`.  A last signal reads all others, so also `c`, and gives rows in steps of one. -/
theorem no_climb {k u : ℕ} {X : ℝ} (hk : s ≤ k) (ku : k ≤ u) (hu : u ≤ T) {c g : Fin w.1.n} (hc : c ∈ H) (hg : g ∈ H)
    (hgc : c ≠ g) (hh : ∀ j, k ≤ j → j ≤ u → X ≤ h j c ∧ h j c ≤ X + 5 / 12) (h1 : h k g ≤ X - 1 / 3) (h2 : z k g ≤ X - 1 / 3) :
    h u g ≤ X - 1 / 3 ∧ z u g ≤ X - 1 / 3 := by
  induction u, ku using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ u ku ih =>
    obtain ⟨i1, i2⟩ := ih (by omega) fun j j1 j2 => hh j j1 (by omega)
    rcases S.foll u (by omega) (by omega) g hg with ⟨-, β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩⟩ | ⟨-, L⟩⟩
    · rw [e1, e2]; exact ⟨by nlinarith, i2⟩
    · rw [e1, e2]; exact ⟨i1, i1⟩
    · rw [e1]; exact ⟨i1, hz.trans i1⟩
    · rw [e1]
      refine ⟨i1, ?_⟩
      obtain ⟨Ξ, ρ', β, e, l1, -, ⟨l3, l4⟩, -, -, l7, b0, b1, l8, l9⟩ := L
      have a1 := l1 c hc hgc
      have a2 := hh u ku (by omega)
      have hx : ρ c + 1 ≤ ρ' := by
        rcases l7 c hc with h | h
        · linarith [a1.1, a1.2, a2.1, a2.2]
        · rcases le_abs.1 h with h | h
          · linarith
          · linarith [a1.1, a1.2, a2.1, a2.2]
      have he : e ≤ 0 := by rcases l9 with ⟨rfl, -⟩ | rfl <;> norm_num
      have hy : Ξ + e ≤ X - 1 / 3 + ρ' := by linarith [a1.1, a2.2]
      rw [l8]; nlinarith

/-- **What a leg uses up.**  On a leg from `u` off the middle column, `c` falls from `X` to at most `X + 5/12` less the depth of its
row, without a signal on the leg; a closer follower `g` was on `X` at `u`.  Then the last signal of `c`, obeyed before `u`, was wrong:
its reading `Z` was above the reading `X'` of the leader; or the leader began that earlier leg on the middle column. -/
theorem chain {s₁ s₂ s₃ u t : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ut : u ≤ t)
    (ht : t ≤ T) (ho : ∀ k, u ≤ k → k < t → p k ≠ 0) {X : ℝ} {c g : Fin w.1.n} (hc : c ∈ H) (hg : g ∈ H) (hκ : κ g < κ c)
    (hcX : h u c = X) (hgX : h u g = X) (hct : h t c ≤ X + 5 / 12 - ρ c)
    (hno : ∀ k Z, u ≤ k → k < t → Heeds r H a d ρ h z p v k c Z → z (k + 1) c = h k c) :
    ∃ u' k X' Z, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < u ∧ Leg r q u' k ∧ Sees H a d ρ κ h p v p' v' u' X' ∧
      Heeds r H a d ρ h z p v k c Z ∧ z (k + 1) c ≤ h t c ∧ X' ≤ Z ∧ Z ≤ X' + 5 / 12 ∧ (p u' = 0 ∨ X' < Z) ∧ z (k + 1) c < h k c := by
  have G := S.geo
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have hρ := G.row c hc
  obtain ⟨k, Z, k1, k2, k3, k4, -, k6⟩ := (S.faller (by omega) E₃ hu ut ht ho hc (by rw [hcX]; linarith)).resolve_left
    fun ⟨k, Z, a1, a2, a3, a4⟩ => a4 (hno k Z a1 a2 a3)
  obtain ⟨j, j1, j2, j3⟩ := look_in E₂ q
  obtain ⟨u', u1, I⟩ := Leg.exists (t := k) ⟨j, j1, by omega, j3⟩
  obtain ⟨X', V⟩ := S.sees (by omega) (by omega) I k3.2.1
  obtain ⟨β, b0, b1, f1, f2, f3, f4⟩ := S.leg (by omega) (by omega) I
  have O := k3.2.2
  rw [f1, f2] at O
  have hZ : X' ≤ Z ∧ Z ≤ X' + 5 / 12 := by
    obtain ⟨A, D, W, hD, hn, hA, hv, -⟩ := O
    exact (V.see.aim.seg b0 b1).circle G hD hn hA hv
  refine ⟨u', k, X', Z, u1, k1, k2, I, V, k3, k4, hZ.1, hZ.2, ?_, by
    have := (k6 k le_rfl k2.le).1
    rw [hcX] at this; linarith⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hle⟩ := hcon
  obtain rfl := le_antisymm hle hZ.1
  have ukk := I.2.1
  obtain ⟨g1, g2, -, -⟩ := V.see.right G b0 b1 O
  have hgc : g ≠ c := by rintro rfl; exact lt_irrefl _ hκ
  have hρg := G.row g hg
  -- the closer one is on its row at that signal
  have row : h k g = Z - ρ g := by
    have r1 := V.order c hc β b0 b1 g1 g hg hκ
    have r2 := (S.cap (by omega) ukk.le (by omega) (fun j a1 a2 => S.off (by omega) (by omega) I h0 k3.2.1 a1 a2.le) hg
      (B := h u' g + 1 / 4) (by linarith) (S.up E₁ (by omega) u' u1 (by omega) g hg)).1
    obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := O
    exact (h7 g hg hgc).resolve_left fun h => by linarith
  have top : h k c ≤ Z := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h9, -⟩ := O
    exact h9
  have hZX : Z ≤ X + 5 / 12 := by linarith
  have hz := S.up E₁ (by omega) k (by omega) (by omega) g hg
  have := (S.no_climb (X := X) (by omega) k2.le (by omega) hc hg (Ne.symm hgc) (fun j a1 a2 => by
    have := k6 j a1 a2
    rw [hcX] at this
    exact ⟨this.1, by linarith [this.2]⟩) (by linarith) (by linarith)).1
  linarith

/-- **Two followers with a last signal pending keep all others off the top.**  `i` looked last at `k`, obeyed a last signal, and is on its
row under `X` at `u`, still on its way up; `i'` obeys a last signal at a time `k'` between.  Both read the others, `i'` reads `i`, and so
does every follower that obeys a last signal after that.  So at `u` all followers are at least `1` below `X`. -/
theorem two_up {s₁ k k' u : ℕ} {X : ℝ} (E : r.Epoch s s₁) (hk : s₁ ≤ k') (kk : k < k') (ku : k' < u) (hu : u ≤ T) (hks : s ≤ k)
    {i i' : Fin w.1.n} (hi : i ∈ H) (hi' : i' ∈ H) (hne : i ≠ i') (hX : h u i = X - ρ i) (hz : h u i < z (k + 1) i)
    (hn : ∀ j, k < j → j < u → ¬ r.Looks j i) (L : Lifted H ρ (h k') R lam i' (z (k' + 1) i')) : ∀ j ∈ H, h u j ≤ X - 1 := by
  have G := S.geo
  have e0 := E.1
  have low : ∀ m, k < m → m ≤ u → h m i + ρ i ≤ X := by
    intro m m1 m2
    obtain ⟨a1, -⟩ := S.glide (u := k + 1) (t := m) (by omega) m1 (by omega) hi fun j j1 j2 => hn j (by omega) (by omega)
    obtain ⟨-, γ, g0, g1, a2⟩ := S.glide (u := m) (t := u) (by omega) m2 hu hi fun j j1 j2 => hn j (by omega) j2
    by_contra hx
    push Not at hx
    rw [a1] at a2
    have b1 : h u i < h m i := by linarith
    have b2 : z (k + 1) i < h m i ∨ h m i ≤ z (k + 1) i := lt_or_ge _ _
    rcases b2 with b2 | b2
    · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 b2.le)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.2 b2)]
  have base : ∀ j ∈ H, h k' j ≤ X - 5 / 4 := by
    intro j hj
    obtain ⟨Ξ, ρ', β, e, l1, -, ⟨-, l4⟩, l5, -⟩ := L
    have a1 := (l1 i hi hne).1
    have a2 := low k' kk ku.le
    by_cases hji : j = i'
    · subst hji; linarith
    · have := (l1 j hj hji).2
      have := G.row j hj
      linarith
  intro j hj
  by_cases hji : j = i
  · subst hji
    have := G.row j hj
    linarith
  have key : ∀ m, k' ≤ m → m ≤ u → h m j ≤ X - 1 ∧ z m j ≤ X - 1 := by
    intro m m1
    induction m, m1 using Nat.le_induction with
    | base =>
      intro _
      have b1 := base j hj
      have b2 := S.up E (by omega) k' hk (by omega) j hj
      exact ⟨by linarith, by linarith⟩
    | succ m m1 ih =>
      intro m2
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases S.foll m (by omega) (by omega) j hj with
        ⟨-, β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨-, Y, ⟨A, D, W, -, -, -, -, -, -, -, -, hy⟩⟩ | ⟨-, L'⟩⟩
      · rw [e1, e2]; exact ⟨by nlinarith, i2⟩
      · rw [e1, e2]; exact ⟨i1, i1⟩
      · rw [e1]; exact ⟨i1, hy.trans i1⟩
      · rw [e1]
        refine ⟨i1, ?_⟩
        obtain ⟨Ξ, ρ', β, e, l1, -, -, l5, -, -, b0, b1, l8, l9⟩ := L'
        have a1 := (l1 i hi (Ne.symm hji)).1
        have a2 := low m (by omega) (by omega)
        have he : e ≤ 0 := by rcases l9 with ⟨rfl, -⟩ | rfl <;> norm_num
        have hy : Ξ + e - ρ' ≤ X - 1 := by linarith
        rw [l8]
        nlinarith [mul_nonneg b0 (sub_nonneg.2 hy), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)]
  exact (key u ku.le le_rfl).1

/-- On a leg on which all signals are read under the reading `X` of the leg, a follower that was on `X` obeys one only if the leader
stays at its signal point until the end of the leg. -/
theorem stays_at {u k t : ℕ} (hu : s ≤ u) (ht : t ≤ T) (I : Leg r q u t) {X : ℝ} (V : Sees H a d ρ κ h p v p' v' u X)
    (h1 : u < k) (h2 : k ≤ t) {c : Fin w.1.n} (hc : c ∈ H) (hX : h u c = X) (O : Heeds r H a d ρ h z p v k c X) :
    On (a c) (d c) X 1 (p t) (v t) := by
  have G := S.geo
  have hρ := G.row c hc
  obtain ⟨β, b0, b1, f1, f2, f3, f4⟩ := S.leg hu (by omega) (I.cut h1 h2)
  have O' := O.2.2
  rw [f1, f2] at O'
  obtain ⟨g1, -, -, g4⟩ := V.see.right G b0 b1 O'
  have g5 := g4.resolve_right fun h => by linarith
  rw [← f1, ← f2] at g1
  rw [← f3, ← f4] at g5
  obtain ⟨γ, -, -, m1, m2, -⟩ := S.seg (u := k) (by omega) h2 ht fun j j1 j2 => I.2.2 j (by omega) j2
  exact ⟨by rw [m1, g1.1, g5.1]; ring, by rw [m2, g1.2, g5.2]; ring⟩

end Track

end numbers

/-! ## The runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **The events of a stretch are those of `Track`.** -/
theorem track (P : Part r α c e l s T) (hsT : s ≤ T) :
    Track r (halfOf (plc r α c s) 0) l (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2)
      ((palette w.1.col).card + 1 / 2) (below w.1.col l) s T := by
  have D := P.solo
  have h₀ := P.team le_rfl hsT
  have ne : ∀ g ∈ halfOf (plc r α c s) 0, g ≠ l := fun g hg => (foll_ne h₀ D.odd (D.lead s)).1 (mem_half.1 hg).1
  refine ⟨P.geo hsT, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun t h1 h2 hl => ?_, fun t h1 h2 hl => ?_,
    fun t h1 h2 g hg => ?_⟩
  · obtain ⟨-, x2, -⟩ := D.look hl
    refine ⟨by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩, ?_⟩
    · obtain ⟨-, -, -, -, x3⟩ := (D.team.one t g).resolve_right fun h => ne g hg (looks_same h hl)
      simp only [x3]
    by_cases hv : (plc r α c t l).1 ≠ 0 ∨ ¬ SeesFinal r α c t l
    · exact .inr (SevenOddRest.sight P h1 h2 hl hv)
    · push Not at hv
      obtain ⟨hx, hF⟩ := hv
      have := mid_target P h1 h2 hl hx hF
      exact .inl ⟨by simp only [hx, sub_zero], by simp only [this, sub_zero]⟩
  · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t l).resolve_right hl
    refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
    · simp only [x1]; unfold partWay; simp only; ring
    · simp only [x1]; unfold partWay; simp only
  · -- one step alone is always `Kept`
    have h := P.team h1 h2.le
    have eH : halfOf (plc r α c t) 0 = halfOf (plc r α c s) 0 := by
      ext j; rw [same_half h₀ h, mem_half]
    have K : Kept r α c l t (t + 1) := fun u v a1 a2 a3 hu _ _ f _ => by
      obtain rfl : u = t := by omega
      obtain rfl : v = u + 1 := by omega
      obtain ⟨k, k1, k2, -⟩ := SevenSeenOdd.spare h D.odd (D.lead u) D.n7 (fun _ => False) f fun _ _ _ _ _ _ x => x.elim
      exact ⟨k, k1, k2, by rw [(D.look hu).2.1]⟩
    have F := (trek (P.mono h1 (by omega) : Part r α c e l t (t + 1)) (by omega) K).foll t le_rfl (by omega) g (by rw [eH]; exact hg)
    rcases F with F | ⟨hl, e1, e2 | ⟨hp, -⟩ | ⟨hp, L⟩⟩
    · exact .inl F
    · exact .inr ⟨hl, e1, .inl e2⟩
    · by_cases hm : tgt r α c (t + 1) g = plc r α c t g
      · exact .inr ⟨hl, e1, .inl (by simp only [hm])⟩
      · obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P h1 h2 (ne g hg) ⟨hl, hm⟩ (by simpa using hp)
        exact .inr ⟨hl, e1, .inr (.inl ⟨hp, Y, O⟩)⟩
    · rw [eH] at L
      exact .inr ⟨hl, e1, .inr (.inr ⟨hp, L⟩)⟩

/-- **`X` is a reading of the places at the time `u`**: each follower is on `X`, on its row, or between them. -/
def Fits (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u : ℕ) (X : ℝ) : Prop :=
  ∀ j, j ≠ l → (plc r α c u j).2 = X ∨ (plc r α c u j).2 = rowOf w.1.col X j ∨
    (rowOf w.1.col X j < (plc r α c u j).2 ∧ (plc r α c u j).2 < X)

/-- **A misread signal.**  The follower `g` moves on a signal at the time `k`, on the leg of the leader that starts at `u`.  The leader
saw the reading `X` at `u`, and `g` reads a higher `Z` from the others. -/
def Misread (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u k : ℕ) (g : Fin w.1.n) : Prop :=
  Leg r l u k ∧ Moves r α c k g ∧ (plc r α c k l).1 ≠ 0 ∧ ∃ X Z, X < Z ∧ Z ≤ X + 5 / 12 ∧ Fits r α c l u X ∧
    ∀ j, j ≠ l → j ≠ g → (plc r α c k j).2 = Z ∨ (plc r α c k j).2 = rowOf w.1.col Z j

/-- **A leg from the middle column** on which the follower `g` moves on a signal at the time `k`. -/
def FromMid (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (u k : ℕ) (g : Fin w.1.n) : Prop :=
  Leg r l u k ∧ Moves r α c k g ∧ (plc r α c k l).1 ≠ 0 ∧ (plc r α c u l).1 = 0

section leg

variable (P : Part r α c e l s T) {s₁ s₂ s₃ u t : ℕ}

include P

/-- A reading in numbers is a reading of the places. -/
theorem fits_of (hu : s ≤ u) (hT : u ≤ T) {X p v p' v' : ℝ} (V : SevenOddRest.Sight (halfOf (plc r α c s) 0)
    (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col) (far (plc r α c s) 0)
    (fun g => (plc r α c u g).2) X p v p' v') : Fits r α c l u X := fun j hj => by
  rcases V.see.fit j (P.mem hu hT hj) with h | h | ⟨h1, h2, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h1, h2⟩)

/-- **Who rises on a leg off the middle column obeyed a last signal before the leg**, and did not look again before it. -/
theorem riser_run (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {g : Fin w.1.n} (hg : g ≠ l) (hr : (plc r α c u g).2 < (plc r α c t g).2) :
    ∃ k, s ≤ k ∧ k < u ∧ LastSignal r α c k g ∧ (plc r α c t g).2 ≤ (tgt r α c (k + 1) g).2 ∧
      (plc r α c t g).2 ≤ (plc r α c u g).2 + 1 / 4 ∧ ∀ j, k < j → j < u → ¬ r.Looks j g := by
  have e0 := E.1
  have ut := I.2.1
  have S := track P (by omega)
  have gH := P.mem (show s ≤ u by omega) (by omega) hg
  have ho := fun k (k1 : u ≤ k) (k2 : k < t) => S.off (by omega) ht I (by simpa using h0) (by simpa using hp) k1 k2.le
  obtain ⟨k, k1, k2, k3, k4, L, k5, k6, k7⟩ := S.riser le_rfl E hu ut.le ht ho gH hr
  have := (S.cap (by omega) ut.le ht ho gH (B := (plc r α c u g).2 + 1 / 4) (by linarith)
    (S.up E (by omega) u hu (by omega) g gH)).1
  refine ⟨k, k1, k2, ⟨(foll_ne (P.team k1 (by omega)) P.solo.odd (P.solo.lead k)).2 hg, ⟨k3, fun hx => ?_⟩, fun β b hb => ?_⟩, k5,
    this, k7⟩
  · have hx' : (tgt r α c (k + 1) g).2 = (plc r α c k g).2 := congrArg Prod.snd hx
    have k5' : (plc r α c t g).2 ≤ (tgt r α c (k + 1) g).2 := k5
    have k6' : (plc r α c k g).2 ≤ (plc r α c u g).2 := k6
    linarith
  · obtain rfl := (base_odd P.solo.odd).1 hb.1
    obtain rfl := (P.team k1 (by omega)).lead_one hb (P.solo.lead k)
    simpa using k4

/-- The common part of the next two theorems: a fall to the row uses up a misread signal or a leg from the middle column. -/
theorem used (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t ≤ T) (I : Leg r l u t)
    (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0) {X : ℝ}
    (V : SevenOddRest.Sight (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (far (plc r α c s) 0) (fun g => (plc r α c u g).2) X ((plc r α c u l).1 - 0) (plc r α c u l).2 ((tgt r α c (u + 1) l).1 - 0)
      (tgt r α c (u + 1) l).2) {i g : Fin w.1.n} (hi : i ≠ l) (hg : g ≠ l) (hκ : |(plc r α c u g).1| < |(plc r α c u i).1|)
    (hiX : (plc r α c u i).2 = X) (hgX : (plc r α c u g).2 = X) (hit : (plc r α c t i).2 ≤ X + 5 / 12 - below w.1.col i)
    (hat : ¬ On (sigA w.1.col (plc r α c s) 0 i) (sigD w.1.col (plc r α c s) 0 i) X 1 ((plc r α c t l).1 - 0) (plc r α c t l).2) :
    ∃ u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ (Misread r α c l u' k i ∨ FromMid r α c l u' k i) := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  have S := track P (by omega)
  have iH := P.mem (show s ≤ u by omega) (by omega) hi
  have gH := P.mem (show s ≤ u by omega) (by omega) hg
  have h₀ := P.team le_rfl (show s ≤ T by omega)
  have h := P.team (show s ≤ u by omega) (show u ≤ T by omega)
  have ho := fun k (k1 : u ≤ k) (k2 : k < t) => S.off (by omega) ht I (by simpa using h0) (by simpa using hp) k1 k2.le
  have mk : ∀ {k u' X' Z}, s ≤ u' → k < T → Leg r l u' k → Fits r α c l u' X' → (tgt r α c (k + 1) i).2 ≠ (plc r α c k i).2 →
      Track.Heeds r (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
        (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2) k i Z →
      X' < Z → Z ≤ X' + 5 / 12 → Misread r α c l u' k i := by
    intro k u' X' Z a1 a2 a3 a4 a5 ⟨a6, a7, O⟩ a8 a9
    have := a3.2.1
    refine ⟨a3, ⟨a6, fun hx => a5 (congrArg Prod.snd hx)⟩, by simpa using a7, X', Z, a8, a9, a4, fun j hj hji => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := O
    exact h7 j (P.mem (show s ≤ k by omega) a2.le hj) hji
  by_cases hs : ∃ k Z, u ≤ k ∧ k < t ∧ Track.Heeds r (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0)
      (sigD w.1.col (plc r α c s) 0) (below w.1.col) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
      (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2) k i Z ∧ (tgt r α c (k + 1) i).2 ≠ (plc r α c k i).2
  · obtain ⟨k, Z, k1, k2, k3, k4⟩ := hs
    have huk : u < k := by
      rcases k1.eq_or_lt with rfl | k1
      · exact absurd (looks_same k3.1 I.1) hi
      · exact k1
    have I' := I.cut huk k2.le
    obtain ⟨β, b0, b1, f1, f2, -⟩ := S.leg (by omega) (by omega) I'
    have O := k3.2.2
    beta_reduce at O f1 f2
    rw [f1, f2] at O
    have hZ : X ≤ Z ∧ Z ≤ X + 5 / 12 := by
      obtain ⟨A, D, W, hD, hn, hA, hv, -⟩ := O
      exact (V.see.aim.seg b0 b1).circle S.geo hD hn hA hv
    refine ⟨u, k, by omega, by omega, k2, .inl (mk (by omega) (by omega) I' (fits_of P (by omega) (by omega) V) k4 k3
      (lt_of_le_of_ne hZ.1 ?_) hZ.2)⟩
    rintro rfl
    exact hat (S.stays_at (by omega) ht I V huk k2.le iH hiX k3)
  · push Not at hs
    have hκ' : far (plc r α c s) 0 g < far (plc r α c s) 0 i := by
      have a1 := h₀.same_abs h (mem_half.1 gH).1
      have a2 := h₀.same_abs h (mem_half.1 iH).1
      unfold SevenSeenService.far
      rw [sub_zero, sub_zero, ← a1, ← a2]
      exact hκ
    obtain ⟨u', k, X', Z, k1, k2, k3, I', V', k4, -, -, k5, k6, k7⟩ := S.chain E₁ E₂ E₃ hu ut.le ht ho iH gH hκ' hiX hgX hit hs
    refine ⟨u', k, k1, k2, by omega, ?_⟩
    rcases k6 with k6 | k6
    · exact .inr ⟨I', ⟨k4.1, fun hx => k7.ne (congrArg Prod.snd hx)⟩, by simpa using k4.2.1, by simpa using k6⟩
    · have := I'.2.1
      exact .inl (mk (by omega) (by omega) I' (fits_of P (by omega) (by omega) V') k7.ne k4 k6 k5)

/-- **A leg on which all others changed their heights, ending with a signal.**  From `u` to `t` the leader is off the middle column,
the follower `f` moves on a signal at `t`, and no other follower has at `t` its height of the time `u`.  With `X` the reading of the
leader and `Y` that of `f`: `X ≤ Y ≤ X + 5/12`, and each other follower rose from `X` to `Y`, or from its row under `X` to that under
`Y`, or fell from `X` to its row under `Y`.  Such a fall of `i`, if a closer `g` was on `X`, uses up a misread signal of `i`, or a
signal of `i` on a leg from the middle column, obeyed later than two epochs after `s`. -/
theorem signal_leg (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t < T) (I : Leg r l u t)
    (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0) {f : Fin w.1.n} (hf : f ≠ l) (hm : Moves r α c t f)
    (hN : ∀ j, j ≠ l → j ≠ f → (plc r α c t j).2 ≠ (plc r α c u j).2) :
    ∃ X Y, X ≤ Y ∧ Y ≤ X + 5 / 12 ∧ Fits r α c l u X ∧
      (∀ i, i ≠ l → i ≠ f → ((plc r α c u i).2 = X ∧ (plc r α c t i).2 = Y ∧ X < Y) ∨
        ((plc r α c u i).2 = rowOf w.1.col X i ∧ (plc r α c t i).2 = rowOf w.1.col Y i ∧ X < Y) ∨
        ((plc r α c u i).2 = X ∧ (plc r α c t i).2 = rowOf w.1.col Y i)) ∧
      ∀ i g, i ≠ l → i ≠ f → g ≠ l → (plc r α c u i).2 = X → (plc r α c t i).2 = rowOf w.1.col Y i → (plc r α c u g).2 = X →
        |(plc r α c u g).1| < |(plc r α c u i).1| →
        ∃ u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ (Misread r α c l u' k i ∨ FromMid r α c l u' k i) := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  have S := track P (by omega)
  have G := S.geo
  obtain ⟨X, V⟩ := S.sees (by omega) ht.le I (by simpa using hp)
  obtain ⟨Y, O, -⟩ := SevenOddRest.obeyed P (by omega) ht hf hm hp
  obtain ⟨c1, c2, sh⟩ := S.signal_shape E₁ (by omega) ht.le I (by simpa using h0) (by simpa using hp) V O
  -- the leader is not at the signal point of another follower under `X`
  have hat : ∀ i, i ≠ l → i ≠ f → ¬ On (sigA w.1.col (plc r α c s) 0 i) (sigD w.1.col (plc r α c s) 0 i) X 1
      ((plc r α c t l).1 - 0) (plc r α c t l).2 := fun i hi hif o => by
    obtain ⟨A, D, W, hD, hn, hA, hv, -, hd, -⟩ := O
    have iH := P.mem (show s ≤ t by omega) ht.le hi
    obtain rfl := G.at_point iH o hD hn hA hv
    exact hif (hd i iH (by linarith [o.1]) (by linarith [o.2])).1
  refine ⟨X, Y, c1, c2, fits_of P (by omega) (by omega) V, fun i hi hif => ?_, fun i g hi hif hg h1 h2 h3 h4 => ?_⟩
  · have ne := hN i hi hif
    have iH := P.mem (show s ≤ t by omega) ht.le hi
    have lt : (Y ≠ X) → X < Y := fun h => lt_of_le_of_ne c1 (Ne.symm h)
    rcases sh i iH hif with ⟨-, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | ⟨-, h1, h2, h3⟩
    · exact absurd h ne
    · refine .inl ⟨h1, h2, lt ?_⟩
      rintro rfl; exact ne (h2.trans h1.symm)
    · refine .inr (.inl ⟨h1, h2, lt ?_⟩)
      rintro rfl; exact ne (h2.trans h1.symm)
    · exact .inr (.inr h)
    · exfalso
      obtain ⟨y1, y2⟩ := V.see.stay i iH h3 h1.ne'
      obtain ⟨y3, y4⟩ := h3
      obtain ⟨β, -, -, e1, e2, -⟩ := S.leg (by omega) ht.le I
      beta_reduce at y1 y2 y3 y4 e1 e2
      exact hat i hi hif ⟨by rw [e1, y3, y1]; ring, by rw [e2, y4, y2]; ring⟩
  · refine used P E₁ E₂ E₃ hu ht.le I h0 hp V hi hg h4 h1 h3 ?_ (hat i hi hif)
    rw [h2, SevenSeenService.row_at]; linarith

/-- **A leg on which all others changed their heights, ending with a *Look* at a signal point.**  From `u` to `t` the leader is off
the middle column; `X` is its reading at `u`.  If it looks at `t` at the signal point of `f` under `X`, its new reading `X'` is at
most `X` and at least `X - 5/12`, and each other follower fell: from `X` to `X'`, or from its row under `X` to that under `X'`, or from
`X` to its row under `X'`.  Such a fall to the row uses up what `signal_leg` says. -/
theorem look_leg (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t < T) (I : Leg r l u t)
    (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0) (hl : r.Looks t l) :
    ∃ X X', Fits r α c l u X ∧ Fits r α c l t X' ∧ ∀ f, f ≠ l → plc r α c t l = signalFor w.1.col (plc r α c t) 0 X f →
      (∀ j, j ≠ l → j ≠ f → (plc r α c t j).2 ≠ (plc r α c u j).2) → X' ≤ X ∧ X ≤ X' + 5 / 12 ∧
      (∀ i, i ≠ l → i ≠ f → ((plc r α c u i).2 = X ∧ (plc r α c t i).2 = X' ∧ X' < X) ∨
        ((plc r α c u i).2 = rowOf w.1.col X i ∧ (plc r α c t i).2 = rowOf w.1.col X' i ∧ X' < X) ∨
        ((plc r α c u i).2 = X ∧ (plc r α c t i).2 = rowOf w.1.col X' i)) ∧
      ∀ i g, i ≠ l → i ≠ f → g ≠ l → (plc r α c u i).2 = X → (plc r α c t i).2 = rowOf w.1.col X' i → (plc r α c u g).2 = X →
        |(plc r α c u g).1| < |(plc r α c u i).1| →
        ∃ u' k, s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ (Misread r α c l u' k i ∨ FromMid r α c l u' k i) := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  have S := track P (by omega)
  have G := S.geo
  obtain ⟨X, V⟩ := S.sees (by omega) ht.le I (by simpa using hp)
  obtain ⟨X', V'⟩ := (S.look t (by omega) ht hl).2.2.2.resolve_left fun h => hp (by simpa using h.1)
  refine ⟨X, X', fits_of P (by omega) (by omega) V, fits_of P (by omega) ht.le V', fun f hf hs hN => ?_⟩
  have fH := P.mem (show s ≤ t by omega) ht.le hf
  have o := (P.on_at (show s ≤ t by omega) ht.le hf (Ξ := X)).2 hs
  obtain ⟨c1, c2, sh⟩ := S.look_shape E₁ (by omega) ht.le I (by simpa using h0) (by simpa using hp) V V' fH o
  refine ⟨c1, c2, fun i hi hif => ?_, fun i g hi hif hg h1 h2 h3 h4 => ?_⟩
  · have ne := hN i hi hif
    have lt : (X' ≠ X) → X' < X := fun h => lt_of_le_of_ne c1 h
    rcases sh i (P.mem (show s ≤ t by omega) ht.le hi) hif with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · refine .inl ⟨h1, h2, lt ?_⟩
      rintro rfl; exact ne (h2.trans h1.symm)
    · refine .inr (.inl ⟨h1, h2, lt ?_⟩)
      rintro rfl; exact ne (h2.trans h1.symm)
    · exact .inr (.inr h)
  · refine used P E₁ E₂ E₃ hu ht.le I h0 hp V hi hg h4 h1 h3 ?_ fun o' => ?_
    · rw [h2, SevenSeenService.row_at]; linarith
    · exact hif (G.ray (P.mem (show s ≤ t by omega) ht.le hi) fH one_pos zero_le_one o' o).2

/-- **Who falls by more than `1/4` on a leg off the middle column obeyed a signal of a service**, on the leg or before it, with the leader
off the middle column. -/
theorem faller_run (E : r.Epoch s s₁) (hu : s₁ ≤ u) (ht : t ≤ T) (I : Leg r l u t) (h0 : (plc r α c u l).1 ≠ 0)
    (hp : (plc r α c t l).1 ≠ 0) {g : Fin w.1.n} (hg : g ≠ l) (hr : (plc r α c t g).2 < (plc r α c u g).2 - 1 / 4) :
    ∃ k, s ≤ k ∧ k < t ∧ Moves r α c k g ∧ (plc r α c k l).1 ≠ 0 ∧ (tgt r α c (k + 1) g).2 < (plc r α c k g).2 := by
  have e0 := E.1
  have ut := I.2.1
  have S := track P (by omega)
  have gH := P.mem (show s ≤ u by omega) (by omega) hg
  have ho := fun k (k1 : u ≤ k) (k2 : k < t) => S.off (by omega) ht I (by simpa using h0) (by simpa using hp) k1 k2.le
  rcases S.faller le_rfl E hu ut.le ht ho gH hr with ⟨k, Z, k1, k2, k3, k4⟩ | ⟨k, Z, k1, k2, k3, k4, -, k6⟩
  · obtain ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩ := k3.2.2
    exact ⟨k, by omega, k2, ⟨k3.1, fun hx => k4 (congrArg Prod.snd hx)⟩, by simpa using k3.2.1, lt_of_le_of_ne hz k4⟩
  · have a1 : (tgt r α c (k + 1) g).2 ≤ (plc r α c t g).2 := k4
    have a2 : (plc r α c u g).2 ≤ (plc r α c k g).2 := (k6 k le_rfl k2.le).1
    have a3 : (tgt r α c (k + 1) g).2 < (plc r α c k g).2 := by linarith
    exact ⟨k, k1, by omega, ⟨k3.1, fun hx => a3.ne (congrArg Prod.snd hx)⟩, by simpa using k3.2.1, a3⟩

/-- **Two followers that rise from their rows on one leg**: then at the start of the leg no follower was on `X`, all were at least `1`
below it. -/
theorem two_rows (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (hu : s₂ ≤ u) (ht : t ≤ T) (I : Leg r l u t)
    (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0) {X : ℝ} {i i' : Fin w.1.n} (hi : i ≠ l) (hi' : i' ≠ l) (hne : i ≠ i')
    (hX : (plc r α c u i).2 = rowOf w.1.col X i) (hX' : (plc r α c u i').2 = rowOf w.1.col X i')
    (hr : (plc r α c u i).2 < (plc r α c t i).2) (hr' : (plc r α c u i').2 < (plc r α c t i').2) :
    ∀ j, j ≠ l → (plc r α c u j).2 ≤ X - 1 := by
  have x1 := E₁.1
  have x2 := E₂.1
  have ut := I.2.1
  have S := track P (by omega)
  have ho := fun k (k1 : u ≤ k) (k2 : k < t) => S.off (by omega) ht I (by simpa using h0) (by simpa using hp) k1 k2.le
  have mem := fun {j : Fin w.1.n} (hj : j ≠ l) => P.mem (show s ≤ u by omega) (by omega) hj
  obtain ⟨k, k1, k2, k3, -, L, k5, -, k7⟩ := S.riser x1 E₂ hu ut.le ht ho (mem hi) hr
  obtain ⟨k', k1', k2', k3', -, L', k5', -, k7'⟩ := S.riser x1 E₂ hu ut.le ht ho (mem hi') hr'
  rw [SevenSeenService.row_at] at hX hX'
  intro j hj
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact S.two_up E₁ k1' hk k2' (by omega) (by omega) (mem hi) (mem hi') hne hX (lt_of_lt_of_le hr k5) k7 L' j (mem hj)
  · exact absurd (looks_same k3 k3') hne
  · exact S.two_up E₁ k1 hk k2 (by omega) (by omega) (mem hi') (mem hi) hne.symm hX' (lt_of_lt_of_le hr' k5') k7' L j (mem hj)

/-- **The kinds of legs on which all others changed their heights, ending with a signal** (the hypotheses are those of `signal_leg`).
Either a misread signal, or a signal on a leg from the middle column, was obeyed before, later than two epochs after `s`.  Or at least
`n - 4` followers `Q` rise, each on a last signal obeyed before the leg, with no *Look* since; and then either no follower was on `X`
at the start, and all others rise from their rows under `X` to those under `Y`, or all of `Q` but at most one rise from `X` to `Y`. -/
theorem signal_kinds (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hu : s₃ ≤ u) (ht : t < T) (I : Leg r l u t)
    (h0 : (plc r α c u l).1 ≠ 0) (hp : (plc r α c t l).1 ≠ 0) {f : Fin w.1.n} (hf : f ≠ l) (hm : Moves r α c t f)
    (hN : ∀ j, j ≠ l → j ≠ f → (plc r α c t j).2 ≠ (plc r α c u j).2) :
    (∃ i u' k, i ≠ l ∧ i ≠ f ∧ s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ (Misread r α c l u' k i ∨ FromMid r α c l u' k i)) ∨
    ∃ X Y, X < Y ∧ Y ≤ X + 1 / 4 ∧ Fits r α c l u X ∧ ∃ Q : Finset (Fin w.1.n), w.1.n ≤ Q.card + 4 ∧
      (∀ g ∈ Q, g ≠ l ∧ g ≠ f ∧ (plc r α c u g).2 < (plc r α c t g).2 ∧ ∃ k, s ≤ k ∧ k < u ∧ LastSignal r α c k g ∧
        (plc r α c t g).2 ≤ (tgt r α c (k + 1) g).2 ∧ ∀ j, k < j → j < u → ¬ r.Looks j g) ∧
      (((∀ j, j ≠ l → (plc r α c u j).2 ≤ X - 1) ∧
          ∀ i, i ≠ l → i ≠ f → (plc r α c u i).2 = rowOf w.1.col X i ∧ (plc r α c t i).2 = rowOf w.1.col Y i) ∨
        ∃ q, ∀ i ∈ Q, i ≠ q → (plc r α c u i).2 = X ∧ (plc r α c t i).2 = Y) := by
  have x1 := E₁.1
  have x2 := E₂.1
  have x3 := E₃.1
  have ut := I.2.1
  have n7 := P.solo.n7
  have hT := P.team (show s ≤ u by omega) (show u ≤ T by omega)
  obtain ⟨X, Y, c1, c2, hF, sh, hU⟩ := signal_leg P E₁ E₂ E₃ hu ht I h0 hp hf hm hN
  by_cases hC : ∃ i u' k, i ≠ l ∧ i ≠ f ∧ s₁ ≤ u' ∧ s₂ ≤ k ∧ k < t ∧ (Misread r α c l u' k i ∨ FromMid r α c l u' k i)
  · exact .inl hC
  right
  set A : Finset (Fin w.1.n) := (Finset.univ.erase l).erase f with hA
  have mA : ∀ {j}, j ∈ A ↔ j ≠ l ∧ j ≠ f := fun {j} => by simp [hA, and_comm]
  have cA : A.card + 2 = w.1.n := by
    have a1 : (Finset.univ.erase l).card + 1 = w.1.n := by
      rw [Finset.card_erase_add_one (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
    have a2 : A.card + 1 = (Finset.univ.erase l).card :=
      Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hf, Finset.mem_univ f⟩)
    omega
  set Q := A.filter fun j => (plc r α c u j).2 < (plc r α c t j).2 with hQ
  set F := A.filter fun j => ¬ (plc r α c u j).2 < (plc r α c t j).2 with hFF
  have cQ : Q.card + F.card = A.card := Finset.card_filter_add_card_filter_not _
  have row := fun (Z : ℝ) (j : Fin w.1.n) => SevenSeenService.row_at (col := w.1.col) (Ξ := Z) (g := j)
  -- who does not rise falls from `X` to its row
  have fall : ∀ j ∈ F, j ≠ l ∧ j ≠ f ∧ (plc r α c u j).2 = X ∧ (plc r α c t j).2 = rowOf w.1.col Y j := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
    obtain ⟨j3, j4⟩ := mA.1 j1
    refine ⟨j3, j4, ?_⟩
    rcases sh j j3 j4 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
    · exact absurd (by rw [h1, h2]; exact h3) j2
    · refine absurd ?_ j2
      rw [h1, h2, row, row]; linarith
    · exact h
  -- all of them are at one distance
  have same : ∀ i ∈ F, ∀ g ∈ F, |(plc r α c u g).1| ≤ |(plc r α c u i).1| := by
    intro i hi g hg
    by_contra hx
    push Not at hx
    obtain ⟨g1, g2, g3, g4⟩ := fall g hg
    obtain ⟨i1, -, i3, -⟩ := fall i hi
    obtain ⟨u', k, y⟩ := hU g i g1 g2 i1 g3 g4 i3 hx
    exact hC ⟨g, u', k, g1, g2, y⟩
  have cF : F.card ≤ 2 := by
    by_contra hx
    push Not at hx
    obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := Finset.two_lt_card_iff.1 hx
    have fo := fun {j} (hj : j ∈ F) => (foll_ne hT P.solo.odd (P.solo.lead u)).2 (fall j hj).1
    have e1 := abs_eq_abs.1 (le_antisymm (same a ha b hb) (same b hb a ha))
    have e2 := abs_eq_abs.1 (le_antisymm (same a ha d hd) (same d hd a ha))
    have n1 : (plc r α c u b).1 ≠ (plc r α c u a).1 := fun h => ab (hT.foll_inj (fo ha) (fo hb) h.symm)
    have n2 : (plc r α c u d).1 ≠ (plc r α c u a).1 := fun h => ad (hT.foll_inj (fo ha) (fo hd) h.symm)
    exact bd (hT.foll_inj (fo hb) (fo hd) ((e1.resolve_left n1).trans (e2.resolve_left n2).symm))
  have up : ∀ g ∈ Q, g ≠ l ∧ g ≠ f ∧ (plc r α c u g).2 < (plc r α c t g).2 := fun g hg =>
    ⟨(mA.1 (Finset.mem_filter.1 hg).1).1, (mA.1 (Finset.mem_filter.1 hg).1).2, (Finset.mem_filter.1 hg).2⟩
  have rises : ∀ g ∈ Q, ((plc r α c u g).2 = X ∧ (plc r α c t g).2 = Y ∧ X < Y) ∨
      ((plc r α c u g).2 = rowOf w.1.col X g ∧ (plc r α c t g).2 = rowOf w.1.col Y g ∧ X < Y) := by
    intro g hg
    obtain ⟨g1, g2, g3⟩ := up g hg
    rcases sh g g1 g2 with h | h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr h
    · exfalso
      have := (track P (by omega)).geo.row g (P.mem (show s ≤ u by omega) (by omega) g1)
      rw [h1, h2, row] at g3
      linarith
  obtain ⟨g₀, hg₀⟩ : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hXY : X < Y ∧ Y ≤ X + 1 / 4 := by
    obtain ⟨g1, g2, g3⟩ := up g₀ hg₀
    obtain ⟨-, -, -, -, -, h5, -⟩ := riser_run P E₁ (by omega) ht.le I h0 hp g1 g3
    rcases rises g₀ hg₀ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2] at h5; exact ⟨h3, h5⟩
    · rw [h1, h2, row, row] at h5; exact ⟨h3, by linarith⟩
  refine ⟨X, Y, hXY.1, hXY.2, hF, Q, by omega, fun g hg => ?_, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := up g hg
    obtain ⟨k, k1, k2, k3, k4, -, k6⟩ := riser_run P E₁ (by omega) ht.le I h0 hp g1 g3
    exact ⟨g1, g2, g3, k, k1, k2, k3, k4, k6⟩
  by_cases hW : ∃ i ∈ Q, ∃ i' ∈ Q, i ≠ i' ∧ (plc r α c u i).2 = rowOf w.1.col X i ∧ (plc r α c u i').2 = rowOf w.1.col X i'
  · obtain ⟨i, hi, i', hi', hne, e1, e2⟩ := hW
    have low := two_rows P E₁ E₂ (by omega) ht.le I h0 hp (up i hi).1 (up i' hi').1 hne e1 e2 (up i hi).2.2 (up i' hi').2.2
    refine .inl ⟨low, fun j hj hjf => ?_⟩
    have := low j hj
    rcases sh j hj hjf with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩
    · linarith
    · exact ⟨h1, h2⟩
    · linarith
  · right
    by_cases hq : ∃ q ∈ Q, (plc r α c u q).2 = rowOf w.1.col X q
    · obtain ⟨q, hq, eq⟩ := hq
      refine ⟨q, fun i hi hiq => ?_⟩
      rcases rises i hi with ⟨h1, h2, -⟩ | ⟨h1, -⟩
      · exact ⟨h1, h2⟩
      · exact absurd ⟨i, hi, q, hq, hiq, h1, eq⟩ hW
    · refine ⟨g₀, fun i hi _ => ?_⟩
      rcases rises i hi with ⟨h1, h2, -⟩ | ⟨h1, -⟩
      · exact ⟨h1, h2⟩
      · exact absurd ⟨i, hi, h1⟩ hq

end leg

end runs

end SevenKeptLegs

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
