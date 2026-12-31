module

public import MobilityMatters.Survey.Separation.Async.SevenSeenOver

@[expose] public section

/-!
# Seventh revision for `separation/async`: stretches in which a leader sees a service, even `n ≥ 8`

Hub task 7209, which continues 7203 (`Async/SevenSeenOver.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation
of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never
the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN**, also for even `n ≥ 8`.  Proved is its conclusion for even `n ≥ 8` and stretches in which
the services come before the final phase (`ServiceFirst`), with `68 · size` epochs and any number of services.
Task 7223 changed this file: the part on services now asks for two followers of each leader (`n ≥ 6`), not three, with larger
constants; the result for `n = 6` is in `Async/SevenSixService.lean`.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: the same for even `n ≥ 8`, services first | `SevenSeenService.over_of_serviceFirst` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, `ServiceFirst`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: services only, a clean state after 25 epochs | `SevenSeenService.Busy.clean` | PROVED (CONDITIONAL: `Busy`, so even `n ≥ 6`) |
| ours: services first, the start is over or every view after 25 epochs is a final phase | `SevenSeenService.over_or_final` | PROVED (CONDITIONAL: `n ≥ 6`, `n` even, `ServiceFirst`, `Seen`, `Inside`) |
| ours: every view is a final phase, `43 · size` epochs | `SevenSeenService.over_of_final` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, every leader that looks sees a final phase, `Seen`, `Inside`) |
| ours: `NoService` gives `ServiceFirst` | `SevenSeenService.serviceFirst_of_noService` | PROVED (CONDITIONAL: `n ≥ 6`, `n` even, `NoService`, `Seen`, `Inside`) |
| pp. 187-188: one *Look* of a leader that sees a service and no final phase | `SevenSeenService.lead_look` | PROVED, one *Look* |
| pp. 187-188: one *Look* of a follower, a signal decoded | `SevenSeenService.foll_look` | PROVED, one *Look* |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `ServiceFirst`: after a *Look* of a leader that sees a final phase, and after a last signal that moves a follower, every
  leader that looks sees a final phase.  A view can be both a service and a final phase (a finished row); it counts as final.

`Busy` is a stretch in which every view of a leader is a service and not a final phase, and no last signal moves a follower.
`Sys` is what `Busy` says about one leader and its followers, in numbers (`Busy.sys`).  Both are used only inside this file.

## Why

Take one leader `q`, its followers `H` (two or more for even `n ≥ 6`) and only the *Looks* of `q`.

1. **The circle** (`Geo.circle`).  Between two *Looks* `q` is on a ray below `(b, Ξ)`, in the disc of radius `1/3`.  A signal is
   obeyed at distance exactly `1/3`, so its reading `Ξ'` satisfies `Ξ ≤ Ξ' ≤ Ξ + 1/3`; if `Ξ' = Ξ`, it is the signal for the
   follower of the ray with its true rank, and `q` holds it (`OnLeg.right`).
2. **A follower seen on its row is seen there at every later *Look*** (`OnLeg.keeps`): followers only go down, and the rows are
   `3/2` or more below `Ξ`.
3. **A signal with `Ξ' ≠ Ξ`** is only obeyed when all other followers `c` of `H` are far below `Ξ`.  Then within four epochs `c`
   is seen on its row, or `q` holds the signal point of `c`, all readings are the same, and the half is in a service
   (`Sys.wrong_next`, with `View.held`, `Sys.held_step`).
4. **The cases.**  Two followers on their rows: no signal has another reading (`Sys.two_right`, 4 epochs).  One: the same, or a
   second one is seen on its row (`Sys.one_right`, 9 epochs).  None: only the closest follower gets signals, or one is seen on
   its row (`Sys.none_right`, 10 epochs).  If no signal has another reading, one follower rests and fixes `Ξ`; if one has, 3.
5. **One reading for three epochs** gives a service, places and targets (`Sys.half_of_const`), and this stays
   (`Sys.half_step`).  The next view of `q` shows that both halves have the same `Ξ`, so the state is clean (`Busy.clean`).

If a leader still sees a service that is not a final phase after 25 epochs, `ServiceFirst` makes the first 25 epochs `Busy`.
If not, every later view is a final phase, and the proof of `SevenSeenOver.over_of_noService` applies (`over_of_final`).

## What is left for `InsideEnds` (a flat list)

1. Even `n ≥ 8`: a view of a final phase, or a last signal, and later a view of a service that is not a final phase
   (`ServiceFirst` fails).  Expected by hand, not proved: this needs two followers of one half with old low targets at the
   same time.  It is enough to show `ServiceFirst` from some multiple of `size` epochs on.
2. `n = 6`: the same as item 1; services first is done in `Async/SevenSixService.lean`.
3. Odd `n`: `SevenMixed.Duo` does not cover one leader on the middle column.

## Search for item 1: weak evidence, not a proof

**Superseded for `n = 6` and `n = 8`**: the exact searches of tasks 7222 and 7223 (`Async/SevenServiceFirst.lean`,
`Async/SevenSixService.lean`) do find such services from planted starts, all after a trigger in the first epoch.

The rules of the C++ transcription of task 7206 with a new driver, about 15 CPU-minutes, `long double` with tolerance `10⁻¹¹`,
**not exact arithmetic**.  Random planted starts with old targets for leaders and followers, which a run need not reach;
stops are taken on `Ξ`, on rows and at signal points.  For `n = 6, 8, 10`, two or three colours, no service was found after a
final phase or a last signal, neither from the start on nor
after a warm-up of one, two or four epochs (not every combination was run).
Control: for `n = 5` the same program finds such a service in the first epoch, from two or more old low targets; after a warm-up
of two epochs it finds none.  For even `n` no control found one.  The start `SevenPhi.bad_run` and the fault of task 7160
were **not** used as a start or as a control.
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

namespace SevenSeenService

open Settle (Cells facts_of)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)

/-! ## One half as sequences of numbers -/

section half

/-- **The half of one leader**: `H` are its followers.  Counted from the base, the signal point for `g` under `Ξ` is
`(a g, Ξ - d g)`; the row of `g` is `ρ g` below `Ξ`; `κ g` is the distance of its column to the base. -/
structure Geo {N : ℕ} (H : Finset (Fin N)) (a d ρ κ : Fin N → ℝ) : Prop where
  norm : ∀ g ∈ H, a g ^ 2 + d g ^ 2 = 1 / 9
  pos : ∀ g ∈ H, 0 < d g
  row : ∀ g ∈ H, 3 / 2 ≤ ρ g
  inj : ∀ g ∈ H, ∀ g' ∈ H, a g = a g' → d g = d g' → g = g'
  key : ∀ g ∈ H, ∀ g' ∈ H, κ g = κ g' → g = g'
  two : 2 ≤ H.card

/-- The point `(p, v)` is at the fraction `s` of the way from `(0, Ξ)` to the signal point `(A, Ξ - D)`. -/
def On (A D Ξ s p v : ℝ) : Prop := p = s * A ∧ v = Ξ - s * D

/-- A follower with height `h` is on `Ξ`, on its row, or between them while the leader at `(p, v)` is at its signal point. -/
def Seen1 (A D R Ξ h p v : ℝ) : Prop := h = Ξ ∨ h = Ξ - R ∨ (Ξ - R < h ∧ h < Ξ ∧ On A D Ξ 1 p v)

/-- **The leader sees a service** under `Ξ`, and gets the target `(p', v')`. -/
def View {N : ℕ} (H : Finset (Fin N)) (a d ρ κ h : Fin N → ℝ) (Ξ p v p' v' : ℝ) : Prop :=
  (∀ g ∈ H, Seen1 (a g) (d g) (ρ g) Ξ (h g) p v) ∧
  ∃ g ∈ H, ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ On (a g) (d g) Ξ s p v ∧ On (a g) (d g) Ξ s' p' v' ∧
    (s < s' → h g ≠ Ξ - ρ g) ∧ (s' < s → h g = Ξ - ρ g) ∧ (0 < s ∨ 0 < s' → ∀ g' ∈ H, κ g' < κ g → h g' = Ξ - ρ g')

/-- **The follower `f` obeys a signal** under `Ξ` and gets the target height `z'`; the row it is sent to is `W` below `Ξ`. -/
def Obeyed {N : ℕ} (H : Finset (Fin N)) (a d ρ h : Fin N → ℝ) (f : Fin N) (Ξ p v z' : ℝ) : Prop :=
  ∃ A D W : ℝ, 0 < D ∧ A ^ 2 + D ^ 2 = 1 / 9 ∧ p = A ∧ v = Ξ - D ∧ (∀ g ∈ H, g ≠ f → h g = Ξ ∨ h g = Ξ - ρ g) ∧
    (∀ g ∈ H, a g = A → d g = D → g = f ∧ W = ρ f) ∧ h f ≤ Ξ ∧ Ξ - W ≤ z' ∧ z' ≤ h f

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **The events of one half** from time `s` to `T`: `h`, `z` are the heights of places and targets of the followers, `(p, v)`
and `(p', v')` place and target of the leader `q`. -/
structure Sys (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  step : ∀ t, s ≤ t → t < T →
    (r.Looks t q ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ (∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g) ∧
      ∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))) ∨
    (¬ r.Looks t q ∧ ∃ f ∈ H, r.Looks t f ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t ∧
      (∀ g ∈ H, h (t + 1) g = h t g ∧ (g ≠ f → ¬ r.Looks t g ∧ z (t + 1) g = z t g)) ∧
      (z (t + 1) f = h t f ∨ ∃ Ξ, Obeyed H a d ρ (h t) f Ξ (p t) (v t) (z (t + 1) f))) ∨
    (¬ r.Looks t q ∧ (∀ g ∈ H, ¬ r.Looks t g) ∧
      (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧ v (t + 1) = v t + β * (v' t - v t) ∧
        p' (t + 1) = p' t ∧ v' (t + 1) = v' t) ∧
      ∀ g ∈ H, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g)

section geo

variable {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h : Fin N → ℝ} {Ξ Ξ' p v p' v' z' : ℝ}

/-- Two rays to signal points meet only in the base. -/
theorem Geo.ray (G : Geo H a d ρ κ) {g g' : Fin N} (hg : g ∈ H) (hg' : g' ∈ H) {s s' : ℝ} (h0 : 0 < s) (h0' : 0 ≤ s')
    (h1 : On (a g) (d g) Ξ s p v) (h2 : On (a g') (d g') Ξ s' p v) : s = s' ∧ g = g' := by
  have e1 : s * a g = s' * a g' := h1.1.symm.trans h2.1
  have e2 : s * d g = s' * d g' := by linarith [h1.2, h2.2]
  have es : s = s' := by
    have : (s - s') * (s + s') = 0 := by
      linear_combination 9 * (s * a g + s' * a g') * e1 + 9 * (s * d g + s' * d g') * e2 - 9 * s ^ 2 * G.norm g hg +
        9 * s' ^ 2 * G.norm g' hg'
    rcases mul_eq_zero.1 this with k | k <;> linarith
  subst es
  exact ⟨rfl, G.inj g hg g' hg' (mul_left_cancel₀ h0.ne' e1) (mul_left_cancel₀ h0.ne' e2)⟩

theorem Geo.le (G : Geo H a d ρ κ) {g : Fin N} (hg : g ∈ H) : d g ≤ 1 / 3 := by
  nlinarith [G.norm g hg, G.pos g hg, sq_nonneg (a g)]

/-- On a ray the height is at most `1/3` below `Ξ`. -/
theorem Geo.band (G : Geo H a d ρ κ) {g : Fin N} (hg : g ∈ H) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (h1 : On (a g) (d g) Ξ s p v) : v ≤ Ξ ∧ Ξ - 1 / 3 ≤ v := by
  have := G.le hg
  have := G.pos g hg
  rw [h1.2]
  constructor <;> nlinarith

/-- **The circle**: a point of a ray under `Ξ` that is at distance `1/3` below `(0, Ξ')` has `Ξ ≤ Ξ' ≤ Ξ + 1/3`. -/
theorem Geo.circle (G : Geo H a d ρ κ) {g : Fin N} (hg : g ∈ H) {s A D : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (h1 : On (a g) (d g) Ξ s p v) (hD : 0 < D) (hn : A ^ 2 + D ^ 2 = 1 / 9) (hp : p = A) (hv : v = Ξ' - D) :
    Ξ ≤ Ξ' ∧ Ξ' ≤ Ξ + 1 / 3 ∧ (Ξ' = Ξ → s = 1 ∧ a g = A ∧ d g = D) := by
  obtain ⟨e1, e2⟩ := h1
  have n1 := G.norm g hg
  have n2 := G.pos g hg
  have sd : 0 ≤ s * d g := mul_nonneg s0 n2.le
  have hA : A = s * a g := hp.symm.trans e1
  have key : (s * d g) ^ 2 ≤ D ^ 2 := by
    have : D ^ 2 = 1 / 9 - s ^ 2 * a g ^ 2 := by rw [← hn, hA]; ring
    rw [this]; nlinarith
  have hle : s * d g ≤ D := by nlinarith
  have hD3 : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
  refine ⟨by linarith, by linarith, fun h => ?_⟩
  have hd : D = s * d g := by linarith
  have hs : s = 1 := by
    have : s ^ 2 = 1 := by rw [hA, hd] at hn; nlinarith
    nlinarith
  subst hs
  exact ⟨rfl, by linarith, by linarith⟩

theorem Geo.other (G : Geo H a d ρ κ) (f : Fin N) : ∃ c ∈ H, c ≠ f :=
  Finset.exists_mem_ne (by have := G.two; omega) f

/-- **At a signal point** under `Ξ` the leader is `1/3` away from `(0, Ξ)`, so every signal is read under `Ξ`. -/
theorem Geo.at_point (G : Geo H a d ρ κ) {g : Fin N} (hg : g ∈ H) {A D : ℝ} (h1 : On (a g) (d g) Ξ 1 p v) (hD : 0 < D)
    (hn : A ^ 2 + D ^ 2 = 1 / 9) (hp : p = A) (hv : v = Ξ' - D) : Ξ' = Ξ := by
  obtain ⟨e1, e2⟩ := h1
  have n1 := G.norm g hg
  have n2 := G.pos g hg
  have hA : A = a g := by linarith
  have : (D - d g) * (D + d g) = 0 := by rw [hA] at hn; linear_combination hn - n1
  rcases mul_eq_zero.1 this with k | k <;> linarith

/-- The closest follower. -/
theorem Geo.first (G : Geo H a d ρ κ) : ∃ f ∈ H, ∀ g ∈ H, g ≠ f → κ f < κ g := by
  obtain ⟨f, hf, h⟩ := H.exists_min_image κ (Finset.card_pos.1 (by have := G.two; omega))
  exact ⟨f, hf, fun g hg hne => lt_of_le_of_ne (h g hg) fun e => hne (G.key g hg f hf e.symm)⟩

/-- **The leader is on a ray** under `Ξ`, place and target, and no follower of its half is above `Ξ`. -/
def OnLeg (H : Finset (Fin N)) (a d ρ : Fin N → ℝ) (Q : Fin N → Prop) (h : Fin N → ℝ) (p v p' v' Ξ : ℝ) : Prop :=
  (∀ g ∈ H, h g ≤ Ξ) ∧ ∃ g ∈ H, ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ On (a g) (d g) Ξ s p v ∧
    On (a g) (d g) Ξ s' p' v' ∧ (s' < s → h g ≤ Ξ - ρ g) ∧ (0 < s ∨ 0 < s' → Q g)

variable {Q : Fin N → Prop}

theorem Seen1.le {A D R Ξ x p v : ℝ} (h : Seen1 A D R Ξ x p v) (hR : 3 / 2 ≤ R) : x ≤ Ξ := by
  rcases h with h | h | h
  · exact h.le
  · linarith
  · exact h.2.1.le

theorem View.leg (G : Geo H a d ρ κ) (V : View H a d ρ κ h Ξ p v p' v')
    (hQ : ∀ g ∈ H, (∀ g' ∈ H, κ g' < κ g → h g' = Ξ - ρ g') → Q g) : OnLeg H a d ρ Q h p v p' v' Ξ := by
  obtain ⟨V1, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, c2, c3⟩ := V
  exact ⟨fun f hf => (V1 f hf).le (G.row f hf), g, hg, s, s', s0, s1, s0', s1', e1, e2, fun hh => (c2 hh).le, fun hh => hQ g hg (c3 hh)⟩

/-- The next reading is at most `1/3` away. -/
theorem OnLeg.gap (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) {g : Fin N} (hg : g ∈ H) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : s ≤ 1) (h1 : On (a g) (d g) Ξ' s p v) : Ξ ≤ Ξ' + 1 / 3 ∧ Ξ' ≤ Ξ + 1 / 3 := by
  obtain ⟨-, g', hg', s', -, s0', s1', -, -, e1, -⟩ := L
  have b1 := G.band hg s0 s1 h1
  have b2 := G.band hg' s0' s1' e1
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

theorem OnLeg.gap' (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) {x y : ℝ} (V : View H a d ρ κ h Ξ' p v x y) :
    Ξ ≤ Ξ' + 1 / 3 ∧ Ξ' ≤ Ξ + 1 / 3 := by
  obtain ⟨-, g, hg, s, -, s0, s1, -, -, e1, -⟩ := V
  exact L.gap G hg s0 s1 e1

/-- **Who is on its row is seen there at the next *Look***. -/
theorem OnLeg.keeps (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) {x y : ℝ} (V : View H a d ρ κ h Ξ' p v x y)
    {c : Fin N} (hc : c ∈ H) (hr : h c ≤ Ξ - ρ c) : h c = Ξ' - ρ c := by
  have h1 := L.gap' G V
  have h2 := G.row c hc
  rcases V.1 c hc with h | h | ⟨h3, -, h4, h5⟩
  · linarith [h1.1]
  · exact h
  · obtain ⟨-, g', hg', s', -, s0', s1', -, -, e1, -⟩ := L
    have := (G.circle hg' s0' s1' e1 (G.pos c hc) (G.norm c hc) (by rw [h4, one_mul]) (by rw [h5, one_mul])).1
    linarith

/-- **A signal under the reading of the leg** is for the follower of the ray, and the leader holds it. -/
theorem OnLeg.right (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) {f : Fin N}
    (O : Obeyed H a d ρ h f Ξ p v z') : Q f ∧ Ξ - ρ f ≤ z' ∧ z' ≤ h f ∧ h f ≤ Ξ ∧
      (z' = h f ∨ (On (a f) (d f) Ξ 1 p v ∧ On (a f) (d f) Ξ 1 p' v')) := by
  obtain ⟨A, D, W, hD, hn, hp, hv, -, hd, hf, z1, z2⟩ := O
  obtain ⟨-, g, hg, s, s', s0, s1, s0', s1', e1, e2, c, hQ⟩ := L
  obtain ⟨hs, ha, hd'⟩ := (G.circle hg s0 s1 e1 hD hn hp hv).2.2 rfl
  obtain ⟨rfl, rfl⟩ := hd g hg ha hd'
  subst hs
  refine ⟨hQ (.inl one_pos), z1, z2, hf, ?_⟩
  rcases s1'.eq_or_lt with rfl | hlt
  · exact .inr ⟨e1, e2⟩
  · exact .inl (le_antisymm z2 ((c hlt).trans z1))

/-- A leg to a certain follower is a leg. -/
theorem OnLeg.any (L : OnLeg H a d ρ Q h p v p' v' Ξ) : OnLeg H a d ρ (fun _ => True) h p v p' v' Ξ := by
  obtain ⟨L1, g, hg, s, s', s0, s1, s0', s1', e1, e2, c, -⟩ := L
  exact ⟨L1, g, hg, s, s', s0, s1, s0', s1', e1, e2, c, fun _ => trivial⟩

/-- **The leader holds the signal point** of `c` under `Y`, place and target, and `c` is far below `Y`. -/
def Held (a d h : Fin N → ℝ) (c : Fin N) (Y p v p' v' : ℝ) : Prop :=
  On (a c) (d c) Y 1 p v ∧ On (a c) (d c) Y 1 p' v' ∧ h c ≤ Y - 5 / 6

/-- **A *Look* at the signal point of `c`**, if `c` is far below and not seen on its row: the same reading, and the leader stays. -/
theorem View.held (G : Geo H a d ρ κ) {c : Fin N} (hc : c ∈ H) {Y x y : ℝ} (e : On (a c) (d c) Y 1 p v) (hl : h c ≤ Y - 5 / 6)
    (V : View H a d ρ κ h Ξ p v x y) (hno : h c ≠ Ξ - ρ c) : Ξ = Y ∧ On (a c) (d c) Y 1 x y := by
  obtain ⟨V1, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, c2, -⟩ := V
  have b1 := G.band hg s0 s1 e1
  have b2 := G.band hc zero_le_one le_rfl e
  have hY : On (a c) (d c) Ξ 1 p v := by
    rcases V1 c hc with h | h | h
    · exfalso; linarith [b1.1, b1.2, b2.1, b2.2]
    · exact absurd h hno
    · exact h.2.2
  have eY : Ξ = Y := by linarith [hY.2, e.2]
  subst eY
  obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 hY e1
  subst es
  refine ⟨rfl, ?_⟩
  rcases s1'.eq_or_lt with rfl | hlt
  · exact e2
  · exact absurd (c2 hlt) hno

/-- **A signal under any other reading**: all other followers of the half are far below `Ξ`. -/
theorem OnLeg.wrong (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) {f : Fin N}
    (O : Obeyed H a d ρ h f Ξ' p v z') : Ξ ≤ Ξ' ∧ (Ξ' ≠ Ξ → ∀ g ∈ H, g ≠ f → h g ≤ Ξ - 7 / 6 ∧ h g = Ξ' - ρ g) := by
  obtain ⟨A, D, W, hD, hn, hp, hv, ho, -⟩ := O
  obtain ⟨L1, g, hg, s, s', s0, s1, s0', s1', e1, -⟩ := L
  obtain ⟨c1, c2, -⟩ := G.circle hg s0 s1 e1 hD hn hp hv
  refine ⟨c1, fun hne k hk hkf => ?_⟩
  have h1 := lt_of_le_of_ne c1 (Ne.symm hne)
  have h2 := L1 k hk
  have h3 := G.row k hk
  rcases ho k hk hkf with h | h
  · linarith
  · exact ⟨by linarith, h⟩

/-- If another follower is on its row, its height gives the reading of a signal. -/
theorem OnLeg.reads (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) {f c : Fin N}
    (O : Obeyed H a d ρ h f Ξ' p v z') (hc : c ∈ H) (hcf : c ≠ f) (hr : h c ≤ Ξ - ρ c) : Ξ' = h c + ρ c ∧ Ξ' = Ξ := by
  have h1 := (L.wrong G O).1
  obtain ⟨A, D, W, -, -, -, -, ho, -⟩ := O
  have h3 := G.row c hc
  rcases ho c hc hcf with h | h
  · linarith
  · exact ⟨by linarith, by linarith⟩

/-- **The half is in a service** under `Ξ`, places and targets. -/
def InHalf (H : Finset (Fin N)) (a d ρ κ h z : Fin N → ℝ) (p v p' v' Ξ : ℝ) : Prop :=
  (∀ g ∈ H, (z g = h g ∧ (h g = Ξ ∨ h g = Ξ - ρ g)) ∨
    (Ξ - ρ g ≤ z g ∧ z g ≤ h g ∧ h g ≤ Ξ ∧ On (a g) (d g) Ξ 1 p v ∧ On (a g) (d g) Ξ 1 p' v')) ∧
  ∃ g ∈ H, ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧ On (a g) (d g) Ξ s p v ∧ On (a g) (d g) Ξ s' p' v' ∧
    (s < s' → h g ≠ Ξ - ρ g) ∧ (s' < s → h g = Ξ - ρ g) ∧ (0 < s ∨ 0 < s' → ∀ g' ∈ H, κ g' < κ g → h g' = Ξ - ρ g')

theorem InHalf.leg (G : Geo H a d ρ κ) {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ) :
    OnLeg H a d ρ (fun _ => True) h p v p' v' Ξ := by
  obtain ⟨I1, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, c2, -⟩ := I
  refine ⟨fun f hf => ?_, g, hg, s, s', s0, s1, s0', s1', e1, e2, fun hh => (c2 hh).le, fun _ => trivial⟩
  have := G.row f hf
  rcases I1 f hf with ⟨-, h | h⟩ | h
  · exact h.le
  · linarith
  · exact h.2.2.1

/-- The leader is at the signal point of a follower, or all followers of the half wait on `Ξ` or on their rows. -/
theorem InHalf.rest {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ) :
    (∃ g ∈ H, On (a g) (d g) Ξ 1 p v) ∨ ∀ c ∈ H, h c = Ξ ∨ h c = Ξ - ρ c := by
  by_cases hx : ∃ g ∈ H, On (a g) (d g) Ξ 1 p v
  · exact .inl hx
  · refine .inr fun c hc => ?_
    rcases I.1 c hc with h | h
    · exact h.2
    · exact absurd ⟨c, hc, h.2.2.2.1⟩ hx

/-- **A half in a service has one reading.** -/
theorem InHalf.reading (G : Geo H a d ρ κ) {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ)
    (V : ∀ g ∈ H, Seen1 (a g) (d g) (ρ g) Ξ' (h g) p v) (R : ∃ g ∈ H, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ On (a g) (d g) Ξ' s p v) :
    Ξ' = Ξ := by
  obtain ⟨g, hg, s, s0, s1, e1⟩ := R
  obtain ⟨b1, b2⟩ := (I.leg G).gap G hg s0 s1 e1
  have fin : ∀ c ∈ H, (h c = Ξ ∨ h c = Ξ - ρ c) → (h c = Ξ' ∨ h c = Ξ' - ρ c) → Ξ' = Ξ := fun c hc h1 h2 => by
    have := G.row c hc
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  rcases I.rest with ⟨f, hf, h1⟩ | hr
  · -- the leader is at a signal point: another follower waits, or the leader is at its signal point too
    obtain ⟨c, hc, c1⟩ := G.other f
    have c2 : h c = Ξ ∨ h c = Ξ - ρ c := by
      rcases I.1 c hc with h | h
      · exact h.2
      · exact absurd (G.ray hc hf one_pos zero_le_one h.2.2.2.1 h1).2 c1
    rcases V c hc with h | h | h
    · exact fin c hc c2 (.inl h)
    · exact fin c hc c2 (.inr h)
    · exact G.at_point hf h1 (G.pos c hc) (G.norm c hc) (by rw [h.2.2.1, one_mul]) (by rw [h.2.2.2, one_mul])
  by_cases hx : ∃ g ∈ H, On (a g) (d g) Ξ' 1 p v
  · obtain ⟨f, hf, h1⟩ := hx
    obtain ⟨c, hc, c1⟩ := G.other f
    rcases V c hc with h | h | h
    · exact fin c hc (hr c hc) (.inl h)
    · exact fin c hc (hr c hc) (.inr h)
    · exact absurd (G.ray hc hf one_pos zero_le_one h.2.2 h1).2 c1
  · rcases V g hg with h | h | h
    · exact fin g hg (hr g hg) (.inl h)
    · exact fin g hg (hr g hg) (.inr h)
    · exact absurd ⟨g, hg, h.2.2⟩ hx

/-- **A *Look* of the leader** under `Ξ`, when every pending follower is held: the half is in a service. -/
theorem View.half (G : Geo H a d ρ κ) {z : Fin N → ℝ} {p₀ v₀ : ℝ} (V : View H a d ρ κ h Ξ p v p' v')
    (hA : ∀ g ∈ H, z g = h g ∨ (Ξ - ρ g ≤ z g ∧ z g ≤ h g ∧ On (a g) (d g) Ξ 1 p v ∧ On (a g) (d g) Ξ 1 p₀ v₀)) :
    InHalf H a d ρ κ h z p v p' v' Ξ := by
  obtain ⟨V1, g, hg, s, s', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩ := V
  refine ⟨fun f hf => ?_, g, hg, s, s', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩
  have hle := (V1 f hf).le (G.row f hf)
  -- the leader stays at the signal point of a follower that is not on its row
  have hold : On (a f) (d f) Ξ 1 p v → h f ≠ Ξ - ρ f → On (a f) (d f) Ξ 1 p' v' := fun h1 h2 => by
    obtain ⟨es, rfl⟩ := G.ray hf hg one_pos s0 h1 e1
    subst es
    rcases s1'.eq_or_lt with rfl | hlt
    · exact e2
    · exact absurd (c2 hlt) h2
  by_cases hr : h f = Ξ - ρ f
  · refine .inl ⟨?_, .inr hr⟩
    rcases hA f hf with h | h
    · exact h
    · exact le_antisymm h.2.1 (hr.le.trans h.1)
  rcases hA f hf with h | h
  · rcases V1 f hf with h' | h' | h'
    · exact .inl ⟨h, .inl h'⟩
    · exact absurd h' hr
    · exact .inr ⟨by rw [h]; exact h'.1.le, h.le, hle, h'.2.2, hold h'.2.2 hr⟩
  · exact .inr ⟨h.1, h.2.1, hle, h.2.2.1, hold h.2.2.1 hr⟩

end geo

/-! ## The half in a run -/

section runs

variable {H : Finset (Fin w.1.n)} {q : Fin w.1.n} {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ}
  {s T : ℕ} {Q : Fin w.1.n → Prop} {Ξ : ℝ}

namespace Sys

theorem mono (S : Sys r H q a d ρ κ h z p v p' v' s T) {s' T' : ℕ} (h1 : s ≤ s') (h2 : T' ≤ T) :
    Sys r H q a d ρ κ h z p v p' v' s' T' := ⟨S.geo, S.out, fun t a b => S.step t (h1.trans a) (by omega)⟩

/-- An invariant that starts at `u` holds from there on. -/
theorem run {P : ℕ → Prop} {u T : ℕ} (h0 : P u) (h1 : ∀ t, u ≤ t → t < T → P t → P (t + 1)) : ∀ t, u ≤ t → t ≤ T → P t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t ht ih => exact fun hT => h1 t ht (by omega) (ih (by omega))

variable (S : Sys r H q a d ρ κ h z p v p' v' s T)

include S

/-- After one epoch every target of a follower is at or below its place. -/
theorem down {u : ℕ} (hE : r.Epoch s u) (hu : u ≤ T) : ∀ t, u ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g := by
  intro t h1 h2 g hg
  refine SevenSeenOver.settle (P := fun t => z t g ≤ h t g) hE g hu (fun t a b hP => ?_) t h1 h2
  rcases S.step t a b with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, hz⟩ | ⟨-, hn, -, hh⟩
  · rcases hP with hP | hP
    · rw [(hh g hg).1, (hh g hg).2]; exact hP
    · exact absurd (looks_same hP hq ▸ hg) S.out
  · by_cases hgf : g = f
    · subst hgf
      show z (t + 1) g ≤ h (t + 1) g
      rw [(hh g hg).1]
      rcases hz with hz | ⟨Ξ, A, D, W, -, -, -, -, -, -, -, -, hz⟩
      · exact hz.le
      · exact hz
    · obtain ⟨e1, e2⟩ := hh g hg
      obtain ⟨e2, e3⟩ := e2 hgf
      show z (t + 1) g ≤ h (t + 1) g
      rw [e1, e3]; exact hP.resolve_right e2
  · obtain ⟨β, b0, b1, e1, e2⟩ := hh g hg
    have := hP.resolve_right (hn g hg)
    show z (t + 1) g ≤ h (t + 1) g
    rw [e1, e2]; nlinarith

/-- A follower does not go up. -/
theorem low {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hd : ∀ g ∈ H, z t g ≤ h t g) : ∀ g ∈ H, h (t + 1) g ≤ h t g := by
  intro g hg
  rcases S.step t h1 h2 with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, hz⟩ | ⟨-, hn, -, hh⟩
  · exact (hh g hg).1.le
  · exact (hh g hg).1.le
  · obtain ⟨β, b0, b1, e1, e2⟩ := hh g hg
    have := hd g hg
    rw [e1]; nlinarith

/-- **A leg goes on** until the next *Look* of the leader. -/
theorem leg_step {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hd : ∀ g ∈ H, z t g ≤ h t g) (hq : ¬ r.Looks t q)
    (L : OnLeg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Ξ) :
    OnLeg H a d ρ Q (h (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) Ξ := by
  have hl := S.low h1 h2 hd
  obtain ⟨L1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c, hQ⟩ := L
  refine ⟨fun f hf => (hl f hf).trans (L1 f hf), ?_⟩
  rcases S.step t h1 h2 with ⟨hq', -⟩ | ⟨-, f, hf, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, b0, b1, d1, d2, d3, d4⟩, -⟩
  · exact absurd hq' hq
  · exact ⟨g, hg, σ, σ', s0, s1, s0', s1', by rw [d1, d2]; exact e1, by rw [d3, d4]; exact e2,
      fun hh => (hl g hg).trans (c hh), hQ⟩
  · refine ⟨g, hg, σ + β * (σ' - σ), σ', by nlinarith, by nlinarith, s0', s1', ⟨?_, ?_⟩, by rw [d3, d4]; exact e2,
      fun hh => (hl g hg).trans (c ?_), fun hh => hQ ?_⟩
    · rw [d1, e1.1, e2.1]; ring
    · rw [d2, e1.2, e2.2]; ring
    · by_contra hc; push Not at hc; nlinarith
    · rcases hh with hh | hh
      · by_contra hc; push Not at hc
        have a1 : σ = 0 := le_antisymm hc.1 s0
        have a2 : σ' = 0 := le_antisymm hc.2 s0'
        rw [a1, a2] at hh; simp at hh
      · exact .inr hh

/-- After a *Look* of the leader it is on a ray, and the followers are where they were. -/
theorem view_leg {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t q) (V : View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)))
    (hQ : ∀ g ∈ H, (∀ g' ∈ H, κ g' < κ g → h t g' = Ξ - ρ g') → Q g) :
    OnLeg H a d ρ Q (h (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) Ξ ∧ ∀ g ∈ H, h (t + 1) g = h t g := by
  rcases S.step t h1 h2 with ⟨-, d1, d2, hh, -⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
  · obtain ⟨J1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c, hQ⟩ := V.leg S.geo hQ
    rw [d1, d2]
    exact ⟨⟨fun f hf => by rw [(hh f hf).1]; exact J1 f hf, g, hg, σ, σ', s0, s1, s0', s1', e1, e2,
      by rw [(hh g hg).1]; exact c, hQ⟩, fun g hg => (hh g hg).1⟩
  · exact absurd hq hq'
  · exact absurd hq hq'

theorem view_ex {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t q) :
    ∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)) := by
  rcases S.step t h1 h2 with ⟨-, -, -, -, V⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
  · exact V
  · exact absurd hq hq'
  · exact absurd hq hq'

/-- **A half in a service stays in it**, with one reading for ever. -/
theorem half_step {t : ℕ} (h1 : s ≤ t) (h2 : t < T)
    (I : InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) Ξ) :
    InHalf H a d ρ κ (h (t + 1)) (z (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) Ξ := by
  have G := S.geo
  have L := I.leg G
  -- the parts depend only on the values at the followers of the half
  have same : ∀ {x x' y y' : Fin w.1.n → ℝ} {p v p' v' : ℝ}, (∀ g ∈ H, x' g = x g ∧ y' g = y g) →
      InHalf H a d ρ κ x y p v p' v' Ξ → InHalf H a d ρ κ x' y' p v p' v' Ξ := by
    rintro x x' y y' p v p' v' e ⟨J1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩
    exact ⟨fun f hf => by rw [(e f hf).1, (e f hf).2]; exact J1 f hf, g, hg, σ, σ', s0, s1, s0', s1', e1, e2,
      by rw [(e g hg).1]; exact c1, by rw [(e g hg).1]; exact c2, fun hh f hf hlt => by rw [(e f hf).1]; exact c3 hh f hf hlt⟩
  rcases S.step t h1 h2 with ⟨-, d1, d2, hh, Ξ', V⟩ | ⟨-, f, hf, -, d1, d2, d3, d4, hh, hz⟩ |
    ⟨-, -, ⟨β, b0, b1, d1, d2, d3, d4⟩, hh⟩
  · -- a *Look* of the leader
    obtain rfl : Ξ' = Ξ := by
      obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := id V
      exact I.reading G V1 ⟨g, hg, σ, s0, s1, e1⟩
    rw [d1, d2]
    exact same hh (V.half G fun g hg => (I.1 g hg).imp And.left fun h => ⟨h.1, h.2.1, h.2.2.2⟩)
  · -- a *Look* of a follower
    rw [d1, d2, d3, d4]
    have key : (z (t + 1) f = h t f ∧ (h t f = Ξ ∨ h t f = Ξ - ρ f)) ∨ (Ξ - ρ f ≤ z (t + 1) f ∧ z (t + 1) f ≤ h t f ∧
        h t f ≤ Ξ ∧ On (a f) (d f) Ξ 1 (p t) (v t) ∧ On (a f) (d f) Ξ 1 (p' t) (v' t)) := by
      have old := I.1 f hf
      have stay : z (t + 1) f = h t f → _ := fun hz => show (z (t + 1) f = h t f ∧ (h t f = Ξ ∨ h t f = Ξ - ρ f)) ∨
          (Ξ - ρ f ≤ z (t + 1) f ∧ z (t + 1) f ≤ h t f ∧ h t f ≤ Ξ ∧ On (a f) (d f) Ξ 1 (p t) (v t) ∧
            On (a f) (d f) Ξ 1 (p' t) (v' t)) by
        rcases old with h | h
        · exact .inl ⟨hz, h.2⟩
        · exact .inr ⟨by rw [hz]; exact h.1.trans h.2.1, hz.le, h.2.2⟩
      rcases hz with hz | ⟨Ξ', O⟩
      · exact stay hz
      obtain rfl : Ξ' = Ξ := by
        rcases I.rest with ⟨g, hg, h1⟩ | hr
        · obtain ⟨A, D, W, hD, hn, hp, hv, -⟩ := O
          exact G.at_point hg h1 hD hn hp hv
        obtain ⟨c, hc, hcf⟩ := G.other f
        by_contra hne
        have h3 := (L.wrong G O).2 hne c hc hcf
        rcases hr c hc with h | h
        · linarith [h3.1]
        · exact hne (by linarith [h3.2])
      obtain ⟨-, r1, r2, r3, r4⟩ := L.right G O
      rcases r4 with r4 | r4
      · exact stay r4
      · exact .inr ⟨r1, r2, r3, r4⟩
    obtain ⟨I1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩ := I
    refine ⟨fun k hk => ?_, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, by rw [(hh g hg).1]; exact c1,
      by rw [(hh g hg).1]; exact c2, fun hx k hk hlt => by rw [(hh k hk).1]; exact c3 hx k hk hlt⟩
    by_cases hkf : k = f
    · subst hkf; rw [(hh k hk).1]; exact key
    · rw [(hh k hk).1, ((hh k hk).2 hkf).2]; exact I1 k hk
  · -- moves
    by_cases hm : ∃ g ∈ H, z t g ≠ h t g
    · -- a follower is on its way: the leader holds its signal
      obtain ⟨g, hg, hne⟩ := hm
      obtain ⟨I1, g₀, hg₀, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩ := I
      obtain ⟨r1, r2, r3, r4, r5⟩ := (I1 g hg).resolve_left fun h => hne h.1
      obtain ⟨es, eg⟩ := G.ray hg hg₀ one_pos s0 r4 e1
      subst es; subst eg
      have p1 : p (t + 1) = p t := by rw [d1, r4.1, r5.1]; ring
      have p2 : v (t + 1) = v t := by rw [d2, r4.2, r5.2]; ring
      have ot : ∀ k ∈ H, k ≠ g → z t k = h t k ∧ h (t + 1) k = h t k := fun k hk hkg => by
        have : z t k = h t k := by
          rcases I1 k hk with h | h
          · exact h.1
          · exact absurd (G.ray hk hg one_pos zero_le_one h.2.2.2.1 r4).2 hkg
        obtain ⟨β', -, -, a1, -⟩ := hh k hk
        exact ⟨this, by rw [a1, this]; ring⟩
      rw [p1, p2, d3, d4]
      refine ⟨fun k hk => ?_, g, hg, 1, 1, s0, s1, s0, s1, r4, r5, fun hx => absurd hx (lt_irrefl _),
        fun hx => absurd hx (lt_irrefl _), fun _ k hk hlt => ?_⟩
      · obtain ⟨β', b0', b1', a1, a2⟩ := hh k hk
        by_cases hkg : k = g
        · subst hkg
          refine .inr ⟨by rw [a2]; exact r1, ?_, ?_, r4, r5⟩
          · rw [a1, a2]; nlinarith
          · rw [a1]; nlinarith
        · rw [(ot k hk hkg).2, a2]; exact I1 k hk
      · rw [(ot k hk (by rintro rfl; exact lt_irrefl _ hlt)).2]; exact c3 (.inl one_pos) k hk hlt
    · -- only the leader moves
      push Not at hm
      have hh' : ∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g := fun g hg => by
        obtain ⟨β', -, -, a1, a2⟩ := hh g hg
        exact ⟨by rw [a1, hm g hg]; ring, a2⟩
      refine same hh' ?_
      rw [d3, d4]
      obtain ⟨I1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩ := I
      by_cases hs : σ = σ'
      · subst hs
        have p1 : p (t + 1) = p t := by rw [d1, e1.1, e2.1]; ring
        have p2 : v (t + 1) = v t := by rw [d2, e1.2, e2.2]; ring
        rw [p1, p2]
        exact ⟨I1, g, hg, σ, σ, s0, s1, s0', s1', e1, e2, c1, c2, c3⟩
      refine ⟨fun k hk => ?_, g, hg, σ + β * (σ' - σ), σ', by nlinarith, by nlinarith, s0', s1', ⟨?_, ?_⟩, e2,
        fun hx => c1 ?_, fun hx => c2 ?_, fun hx => c3 ?_⟩
      · rcases I1 k hk with h | h
        · exact .inl h
        · exfalso
          obtain ⟨es, eg⟩ := G.ray hk hg one_pos s0 h.2.2.2.1 e1
          subst es; subst eg
          exact hs (G.ray hk hk one_pos s0' h.2.2.2.2 e2).1
      · rw [d1, e1.1, e2.1]; ring
      · rw [d2, e1.2, e2.2]; ring
      · by_contra hc; push Not at hc; nlinarith
      · by_contra hc; push Not at hc; nlinarith
      · rcases hx with hx | hx
        · by_contra hc; push Not at hc
          have a1 : σ = 0 := le_antisymm hc.1 s0
          have a2 : σ' = 0 := le_antisymm hc.2 s0'
          exact hs (a1.trans a2.symm)
        · exact .inr hx

omit S in
theorem split_epoch {k s T : ℕ} (hE : r.EpochsBetween (k + 1) s T) :
    ∃ u, r.Epoch s u ∧ r.EpochsBetween k u T ∧ u ≤ T := by
  obtain ⟨u, h1, h2⟩ := hE
  exact ⟨u, h1, h2, epochs_le h2⟩

omit S in
theorem look_in {u u' : ℕ} (hE : r.Epoch u u') (i : Fin w.1.n) : ∃ t, u ≤ t ∧ t < u' ∧ r.Looks t i := by
  by_contra hno
  push Not at hno
  exact SevenSeenOver.settle (P := fun _ => False) hE i le_rfl
    (fun t a b h => h.elim id fun h => hno t a b h) u' le_rfl le_rfl

variable (hd : ∀ t, s ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g)

include hd

/-- **One reading for three epochs is enough**: if all views and all signals from `u` to `m` have the reading `X`, then the
half is in a service under `X` at time `m`. -/
theorem half_of_const {u m : ℕ} {X : ℝ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.EpochsBetween 3 u m)
    (cV : ∀ t, u ≤ t → t < m → r.Looks t q → ∀ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)) → Ξ = X)
    (cO : ∀ t, u ≤ t → t < m → ∀ f ∈ H, r.Looks t f → ∀ Ξ x, Obeyed H a d ρ (h t) f Ξ (p t) (v t) x → Ξ = X) :
    InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X := by
  have G := S.geo
  obtain ⟨u1, E1, hE, l1⟩ := split_epoch hE
  obtain ⟨u2, E2, hE, l2⟩ := split_epoch hE
  obtain ⟨u3, E3, hE, l3⟩ := split_epoch hE
  have a1 := E1.1
  have a2 := E2.1
  have a3 := E3.1
  have leg : ∀ t, u1 ≤ t → t ≤ m → OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) X :=
    SevenSeenOver.settle E1 q l1 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V⟩ := S.view_ex (by omega) (by omega) hq
        obtain rfl := cV t b1 b2 hq _ V
        exact (S.view_leg (by omega) (by omega) hq V fun _ _ _ => trivial).1
      · exact S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq (hP.resolve_right hq)
  -- every pending follower is held
  have held : ∀ g ∈ H, ∀ t, u2 ≤ t → t ≤ m → z t g = h t g ∨ (X - ρ g ≤ z t g ∧ z t g ≤ h t g ∧
      On (a g) (d g) X 1 (p t) (v t) ∧ On (a g) (d g) X 1 (p' t) (v' t)) := by
    intro g hg
    refine SevenSeenOver.settle E2 g l2 fun t b1 b2 hP => ?_
    rcases S.step t (by omega) (by omega) with ⟨hq, d1, d2, hh, Ξ, V⟩ | ⟨-, f, hf, hl, d1, d2, d3, d4, hh, hz⟩ |
      ⟨-, hn, ⟨β, b0, b1, d1, d2, d3, d4⟩, hh⟩
    · have hP := hP.resolve_right fun hx => S.out (looks_same hx hq ▸ hg)
      obtain rfl := cV t (by omega) b2 hq _ V
      have := (V.half G (z := fun k => if k = g then z t g else h t k) (p₀ := p' t) (v₀ := v' t) fun k hk => by
        by_cases hkg : k = g
        · subst hkg; simpa using hP
        · exact .inl (by simp [hkg])).1 g hg
      simp only [ite_true] at this
      rw [(hh g hg).1, (hh g hg).2, d1, d2]
      exact this.imp And.left fun h => ⟨h.1, h.2.1, h.2.2.2⟩
    · rw [(hh g hg).1, d1, d2, d3, d4]
      by_cases hgf : g = f
      · subst hgf
        rcases hz with hz | ⟨Ξ, O⟩
        · exact .inl hz
        · obtain rfl := cO t (by omega) b2 _ hf hl _ _ O
          obtain ⟨-, r1, r2, r3, r4⟩ := (leg t b1 b2.le).right G O
          exact r4.imp id fun h => ⟨r1, r2, h⟩
      · rw [((hh g hg).2 hgf).2]
        exact hP.resolve_right ((hh g hg).2 hgf).1
    · obtain ⟨β', b0', b1', c1, c2⟩ := hh g hg
      rcases hP.resolve_right (hn g hg) with h | h
      · exact .inl (by rw [c1, c2, h]; ring)
      · have p1 : p (t + 1) = p t := by rw [d1, h.2.2.1.1, h.2.2.2.1]; ring
        have p2 : v (t + 1) = v t := by rw [d2, h.2.2.1.2, h.2.2.2.2]; ring
        rw [p1, p2, d3, d4, c1, c2]
        exact .inr ⟨h.1, by nlinarith [h.2.1], h.2.2⟩
  refine SevenSeenOver.settle (P := fun t => InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) X) E3 q l3
    (fun t b1 b2 hP => ?_) m l3 le_rfl
  by_cases hq : r.Looks t q
  · rcases S.step t (by omega) (by omega) with ⟨-, d1, d2, hh, Ξ, V⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
    · obtain rfl := cV t (by omega) b2 hq _ V
      have := V.half G fun g hg => held g hg t b1 b2.le
      rw [d1, d2]
      obtain ⟨J1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩ := this
      exact ⟨fun f hf => by rw [(hh f hf).1, (hh f hf).2]; exact J1 f hf, g, hg, σ, σ', s0, s1, s0', s1', e1, e2,
        by rw [(hh g hg).1]; exact c1, by rw [(hh g hg).1]; exact c2,
        fun hx f hf hlt => by rw [(hh f hf).1]; exact c3 hx f hf hlt⟩
    · exact absurd hq hq'
    · exact absurd hq hq'
  · exact S.half_step (by omega) (by omega) (hP.resolve_right hq)

omit hd in
/-- **The leader goes on holding a signal point** as long as it does not see the follower on its row. -/
theorem held_step {t : ℕ} {c : Fin w.1.n} {Y : ℝ} (hc : c ∈ H) (h1 : s ≤ t) (h2 : t < T) (hd : ∀ g ∈ H, z t g ≤ h t g)
    (I : Held a d (h t) c Y (p t) (v t) (p' t) (v' t))
    (hno : r.Looks t q → ∀ Y', View H a d ρ κ (h t) Y' (p t) (v t) (p' (t + 1)) (v' (t + 1)) → h t c ≠ Y' - ρ c) :
    Held a d (h (t + 1)) c Y (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) := by
  have hl := (S.low h1 h2 hd c hc).trans I.2.2
  obtain ⟨e1, e2, e3⟩ := I
  rcases S.step t h1 h2 with ⟨hq, d1, d2, -, Y', V⟩ | ⟨-, f, -, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, -, -, d1, d2, d3, d4⟩, -⟩
  · exact ⟨by rw [d1, d2]; exact e1, (V.held S.geo hc e1 e3 (hno hq Y' V)).2, hl⟩
  · exact ⟨by rw [d1, d2]; exact e1, by rw [d3, d4]; exact e2, hl⟩
  · have p1 : p (t + 1) = p t := by rw [d1, e1.1, e2.1]; ring
    have p2 : v (t + 1) = v t := by rw [d2, e1.2, e2.2]; ring
    exact ⟨by rw [p1, p2]; exact e1, by rw [d3, d4]; exact e2, hl⟩

/-- **A signal under another reading than that of the leg**: within the four epochs from `u` to `m` the leader sees any other
follower `c` on its row, or the half is in a service at time `m`. -/
theorem wrong_next {t u m : ℕ} {f c : Fin w.1.n} {Ξ' x : ℝ} (h1 : s ≤ t) (hm : m ≤ T) (tu : t < u) (hE : r.EpochsBetween 4 u m)
    (L : OnLeg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Ξ) (hq : ¬ r.Looks t q) (hc : c ∈ H) (hcf : c ≠ f)
    (O : Obeyed H a d ρ (h t) f Ξ' (p t) (v t) x) (hne : Ξ' ≠ Ξ) :
    (∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X) ∨
      ∃ t', t < t' ∧ t' < m ∧ r.Looks t' q ∧ ∃ Y, View H a d ρ κ (h t') Y (p t') (v t') (p' (t' + 1)) (v' (t' + 1)) ∧
        h t' c = Y - ρ c := by
  have G := S.geo
  have W := ((L.wrong G O).2 hne c hc hcf).1
  by_cases hex : ∃ t', t < t' ∧ t' < m ∧ r.Looks t' q ∧ ∃ Y, View H a d ρ κ (h t') Y (p t') (v t') (p' (t' + 1)) (v' (t' + 1)) ∧
      h t' c = Y - ρ c
  · exact .inr hex
  left
  have hno : ∀ t', t < t' → t' < m → r.Looks t' q → ∀ Y,
      View H a d ρ κ (h t') Y (p t') (v t') (p' (t' + 1)) (v' (t' + 1)) → h t' c ≠ Y - ρ c := fun t' a1 a2 hl Y V e =>
    hex ⟨t', a1, a2, hl, Y, V, e⟩
  obtain ⟨u1, E1, E3, l1⟩ := split_epoch hE
  obtain ⟨t₀, b1, b2, hl⟩ := look_in E1 q
  -- before the next *Look* the leg goes on; from then on the signal point is held
  have inv : ∀ t', t + 1 ≤ t' → t' ≤ m → (OnLeg H a d ρ Q (h t') (p t') (v t') (p' t') (v' t') Ξ ∧ h t' c ≤ Ξ - 7 / 6 ∧ t' ≤ t₀) ∨
      ∃ Y, Held a d (h t') c Y (p t') (v t') (p' t') (v' t') := by
    refine run (.inl ⟨S.leg_step h1 (by omega) (hd t h1 (by omega)) hq L,
      (S.low h1 (by omega) (hd t h1 (by omega)) c hc).trans W, by omega⟩) fun t' a1 a2 hP => ?_
    have hdt := hd t' (by omega) (by omega)
    have hlow := S.low (by omega) (by omega) hdt c hc
    rcases hP with ⟨L', W', a3⟩ | ⟨Y, I⟩
    · by_cases hq' : r.Looks t' q
      · right
        obtain ⟨Y, V⟩ := S.view_ex (by omega) (by omega) hq'
        have g1 := L'.gap' G V
        have hr := hno t' (by omega) a2 hq' Y V
        have hY : On (a c) (d c) Y 1 (p t') (v t') := by
          rcases V.1 c hc with h | h | h
          · linarith [g1.1]
          · exact absurd h hr
          · exact h.2.2
        have hlo : h t' c ≤ Y - 5 / 6 := by linarith [g1.1]
        have e2 := (V.held G hc hY hlo hr).2
        rcases S.step t' (by omega) (by omega) with ⟨-, d1, d2, -, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
        · exact ⟨Y, by rw [d1, d2]; exact hY, e2, hlow.trans hlo⟩
        · exact absurd hq' hq''
        · exact absurd hq' hq''
      · refine .inl ⟨S.leg_step (by omega) (by omega) hdt hq' L', hlow.trans W', ?_⟩
        rcases a3.eq_or_lt with rfl | a3
        · exact absurd hl hq'
        · omega
    · exact .inr ⟨Y, S.held_step hc (by omega) (by omega) hdt I (hno t' (by omega) a2)⟩
  obtain ⟨Y, I⟩ := (inv u1 (by omega) l1).resolve_left fun hx => by omega
  have hold := run (P := fun t' => Held a d (h t') c Y (p t') (v t') (p' t') (v' t')) I fun t' a1 a2 I' =>
    S.held_step hc (by omega) (show t' < T by omega) (hd t' (by omega) (by omega)) I' (hno t' (by omega) a2)
  refine ⟨Y, S.half_of_const hd (by omega) hm E3 (fun t' a1 a2 hl' Y' V => ?_) fun t' a1 a2 f' _ _ Y' x' O' => ?_⟩
  · obtain ⟨e1, -, e3⟩ := hold t' a1 a2.le
    exact (V.held G hc e1 e3 (hno t' (by omega) a2 hl' Y' V)).1
  · obtain ⟨A, D, W', hD, hn, hp, hv, -⟩ := O'
    exact G.at_point hc (hold t' a1 a2.le).1 hD hn hp hv

/-- Followers that are on their rows at a *Look* are seen there at all later ones. -/
theorem rows_stay {C : Fin w.1.n → Prop} (hC : ∀ c, C c → c ∈ H) {u : ℕ} (hu : s ≤ u)
    (h0 : ∃ Ξ, OnLeg H a d ρ (fun _ => True) (h u) (p u) (v u) (p' u) (v' u) Ξ ∧ ∀ c, C c → h u c ≤ Ξ - ρ c) :
    ∀ t, u ≤ t → t ≤ T → ∃ Ξ, OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Ξ ∧
      ∀ c, C c → h t c ≤ Ξ - ρ c := by
  have G := S.geo
  refine run h0 fun t a1 a2 ⟨Ξ, L, hc⟩ => ?_
  by_cases hq : r.Looks t q
  · obtain ⟨Y, V⟩ := S.view_ex (by omega) a2 hq
    obtain ⟨L', hh⟩ := S.view_leg (Q := fun _ => True) (by omega) a2 hq V fun _ _ _ => trivial
    exact ⟨Y, L', fun c hcc => by rw [hh c (hC c hcc)]; exact (L.keeps G V (hC c hcc) (hc c hcc)).le⟩
  · exact ⟨Ξ, S.leg_step (by omega) a2 (hd t (by omega) a2.le) hq L, fun c hcc =>
      (S.low (by omega) a2 (hd t (by omega) a2.le) c (hC c hcc)).trans (hc c hcc)⟩

omit hd in
/-- A follower that gets no lower target rests after one epoch, and its height does not change any more. -/
theorem rests {c : Fin w.1.n} (hc : c ∈ H) {u u' m : ℕ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.Epoch u u') (hu' : u' ≤ m)
    (hn : ∀ t, u ≤ t → t < m → r.Looks t c → ∀ Ξ x, Obeyed H a d ρ (h t) c Ξ (p t) (v t) x → x = h t c) :
    ∀ t, u' ≤ t → t ≤ m → z t c = h t c ∧ h t c = h u' c := by
  have uu := hE.1
  have rest : ∀ t, u' ≤ t → t ≤ m → z t c = h t c := by
    refine SevenSeenOver.settle hE c hu' fun t a1 a2 hP => ?_
    rcases S.step t (by omega) (by omega) with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, hz⟩ | ⟨-, hn', -, hh⟩
    · rw [(hh c hc).1, (hh c hc).2]
      exact hP.resolve_right fun hx => S.out (looks_same hx hq ▸ hc)
    · rw [(hh c hc).1]
      by_cases hcf : c = f
      · subst hcf
        rcases hz with hz | ⟨Ξ, O⟩
        · exact hz
        · exact hn t a1 a2 hl _ _ O
      · rw [((hh c hc).2 hcf).2]; exact hP.resolve_right ((hh c hc).2 hcf).1
    · obtain ⟨β, -, -, e1, e2⟩ := hh c hc
      rw [e1, e2, hP.resolve_right (hn' c hc)]; ring
  have same : ∀ t, u' ≤ t → t ≤ m → h t c = h u' c := by
    refine run rfl fun t a1 a2 hP => ?_
    rcases S.step t (by omega) (by omega) with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, hz⟩ | ⟨-, hn', -, hh⟩
    · rw [(hh c hc).1]; exact hP
    · rw [(hh c hc).1]; exact hP
    · obtain ⟨β, -, -, e1, e2⟩ := hh c hc
      rw [e1, rest t a1 a2.le, hP]; ring
  exact fun t a1 a2 => ⟨rest t a1 a2, same t a1 a2⟩

/-- **Two followers on their rows**: four epochs. -/
theorem two_right {c c' : Fin w.1.n} (hc : c ∈ H) (hc' : c' ∈ H) (hne : c ≠ c') {u m : ℕ} (hu : s ≤ u) (hm : m ≤ T)
    (hE : r.EpochsBetween 4 u m)
    (h0 : ∃ Ξ, OnLeg H a d ρ (fun _ => True) (h u) (p u) (v u) (p' u) (v' u) Ξ ∧ ∀ k, (k = c ∨ k = c') → h u k ≤ Ξ - ρ k) :
    ∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X := by
  have G := S.geo
  have hC : ∀ k, (k = c ∨ k = c') → k ∈ H := by rintro k (rfl | rfl) <;> assumption
  have R := S.rows_stay hd hC hu h0
  obtain ⟨u1, E1, hE, l1⟩ := split_epoch hE
  have uu := E1.1
  -- every signal has the reading of the other one of the two
  have reads : ∀ t, u ≤ t → t ≤ T → ∀ f Ξ x, Obeyed H a d ρ (h t) f Ξ (p t) (v t) x → ∀ k, (k = c ∨ k = c') → k ≠ f →
      Ξ = h t k + ρ k := fun t a1 a2 f Ξ x O k hk hkf => by
    obtain ⟨Y, L, hY⟩ := R t a1 a2
    exact (L.reads G O (hC k hk) hkf (hY k hk)).1
  have still : ∀ k, (k = c ∨ k = c') → ∀ t, u ≤ t → t < m → r.Looks t k → ∀ Ξ x,
      Obeyed H a d ρ (h t) k Ξ (p t) (v t) x → x = h t k := by
    intro k hk t a1 a2 _ Ξ x O
    obtain ⟨Y, L, hY⟩ := R t a1 (by omega)
    obtain ⟨k', hk', hkk⟩ : ∃ k', (k' = c ∨ k' = c') ∧ k' ≠ k := by
      rcases hk with rfl | rfl
      · exact ⟨c', .inr rfl, hne.symm⟩
      · exact ⟨c, .inl rfl, hne⟩
    obtain rfl := (L.reads G O (hC k' hk') hkk (hY k' hk')).2
    obtain ⟨-, r1, r2, -, -⟩ := L.right G O
    linarith [hY k hk]
  have rc := S.rests hc hu hm E1 l1 (still c (.inl rfl))
  have rc' := S.rests hc' hu hm E1 l1 (still c' (.inr rfl))
  have views : ∀ t, u1 ≤ t → t < m → ∀ Ξ x y, View H a d ρ κ (h t) Ξ (p t) (v t) x y →
      Ξ = h u1 c + ρ c ∧ Ξ = h u1 c' + ρ c' := fun t a1 a2 Ξ x y V => by
    obtain ⟨Y, L, hY⟩ := R t (by omega) (by omega)
    have e1 := L.keeps G V hc (hY c (.inl rfl))
    have e2 := L.keeps G V hc' (hY c' (.inr rfl))
    rw [(rc t a1 a2.le).2] at e1
    rw [(rc' t a1 a2.le).2] at e2
    exact ⟨by linarith, by linarith⟩
  have eq : h u1 c + ρ c = h u1 c' + ρ c' := by
    obtain ⟨u2, E2, -, l2⟩ := split_epoch hE
    obtain ⟨t, b1, b2, hl⟩ := look_in E2 q
    obtain ⟨Y, V⟩ := S.view_ex (by omega) (by omega) hl
    obtain ⟨x1, x2⟩ := views t b1 (by omega) _ _ _ V
    exact x1.symm.trans x2
  refine ⟨h u1 c + ρ c, S.half_of_const hd (by omega) hm hE (fun t a1 a2 _ Ξ V => (views t a1 a2 Ξ _ _ V).1)
    fun t a1 a2 f hf _ Ξ x O => ?_⟩
  by_cases hcf : c = f
  · have := reads t (by omega) (by omega) f Ξ x O c' (.inr rfl) (fun e => hne (hcf.trans e.symm))
    rw [this, (rc' t a1 a2.le).2, eq]
  · have := reads t (by omega) (by omega) f Ξ x O c (.inl rfl) hcf
    rw [this, (rc t a1 a2.le).2]

/-- **One follower on its row**: within nine epochs the half is in a service, or a second one is seen on its row. -/
theorem one_right {c : Fin w.1.n} (hc : c ∈ H) {u m : ℕ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.EpochsBetween 9 u m)
    (h0 : ∃ Ξ, OnLeg H a d ρ (fun _ => True) (h u) (p u) (v u) (p' u) (v' u) Ξ ∧ h u c ≤ Ξ - ρ c) :
    (∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X) ∨
      ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧ ∃ g ∈ H, g ≠ c ∧ h t g = Y - ρ g := by
  have G := S.geo
  by_cases hno : ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧
      ∃ g ∈ H, g ≠ c ∧ h t g = Y - ρ g
  · exact .inr hno
  left
  have R := S.rows_stay hd (C := fun k => k = c) (fun k hk => hk ▸ hc) hu
    (by obtain ⟨Ξ, L, h⟩ := h0; exact ⟨Ξ, L, fun k hk => hk ▸ h⟩)
  obtain ⟨n1, E5, E6⟩ := epochs_add 5 (b := 4) hE
  have nm := epochs_le E6
  obtain ⟨u1, E1, E5, l1⟩ := split_epoch E5
  obtain ⟨u2, E2, E3, l2⟩ := split_epoch E5
  have uu := E1.1
  have uu' := E2.1
  -- a signal for `c` has the reading of the leg, or the half is in a service at time `m`
  by_cases hw : ∃ t Ξ Y x, u ≤ t ∧ t < n1 ∧ ¬ r.Looks t q ∧ OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Y ∧
      Obeyed H a d ρ (h t) c Ξ (p t) (v t) x ∧ Ξ ≠ Y
  · obtain ⟨t, Ξ, Y, x, a1, a2, hq, L, O, hne⟩ := hw
    obtain ⟨g, hg, hgc⟩ := G.other c
    rcases S.wrong_next hd (by omega) hm a2 E6 L hq hg hgc O hne with h | ⟨t', b1, b2, hl, Y', V, h⟩
    · exact h
    · exact absurd ⟨t', by omega, b2, hl, Y', V, g, hg, hgc, h⟩ hno
  have own : ∀ t, u ≤ t → t < n1 → ∀ Ξ Y x, ¬ r.Looks t q → OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Y →
      Obeyed H a d ρ (h t) c Ξ (p t) (v t) x → Ξ = Y := fun t a1 a2 Ξ Y x hq L O => by
    by_contra hne
    exact hw ⟨t, Ξ, Y, x, a1, a2, hq, L, O, hne⟩
  have rc := S.rests hc hu (show n1 ≤ T by omega) E1 l1 fun t a1 a2 hl Ξ x O => by
    obtain ⟨Y, L, hY⟩ := R t a1 (by omega)
    obtain rfl := own t a1 a2 Ξ Y x (fun hx => S.out (looks_same hl hx ▸ hc)) L O
    obtain ⟨-, r1, r2, -, -⟩ := L.right G O
    linarith [hY c rfl]
  have views : ∀ t, u1 ≤ t → t < n1 → ∀ Ξ x y, View H a d ρ κ (h t) Ξ (p t) (v t) x y → Ξ = h u1 c + ρ c :=
    fun t a1 a2 Ξ x y V => by
      obtain ⟨Y, L, hY⟩ := R t (by omega) (by omega)
      have e1 := L.keeps G V hc (hY c rfl)
      rw [(rc t a1 a2.le).2] at e1
      linarith
  have leg : ∀ t, u2 ≤ t → t ≤ n1 → OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) (h u1 c + ρ c) :=
    SevenSeenOver.settle E2 q l2 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V⟩ := S.view_ex (by omega) (by omega) hq
        rw [← views t b1 b2 _ _ _ V]
        exact (S.view_leg (by omega) (by omega) hq V fun _ _ _ => trivial).1
      · exact S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq (hP.resolve_right hq)
  have I := S.half_of_const hd (by omega) (show n1 ≤ T by omega) E3 (fun t a1 a2 _ Ξ V => views t (by omega) a2 Ξ _ _ V)
    fun t a1 a2 f hf hl Ξ x O => ?_
  · exact ⟨_, run (P := fun t => InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) _) I
      (fun t a1 a2 J => S.half_step (by omega) (by omega) J) m (by omega) le_rfl⟩
  · have hq : ¬ r.Looks t q := fun hx => S.out (looks_same hl hx ▸ hf)
    by_cases hcf : c = f
    · subst hcf; exact own t (by omega) a2 _ _ x hq (leg t a1 a2.le) O
    · obtain ⟨Y, L, hY⟩ := R t (by omega) (by omega)
      rw [(L.reads G O hc hcf (hY c rfl)).1, (rc t (by omega) a2.le).2]

/-- **No follower on its row**: within ten epochs the half is in a service, or one is seen on its row. -/
theorem none_right {u m : ℕ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.EpochsBetween 10 u m) :
    (∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X) ∨
      ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧
        ∃ g ∈ H, h t g = Y - ρ g := by
  have G := S.geo
  by_cases hno : ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧
        ∃ g ∈ H, h t g = Y - ρ g
  · exact .inr hno
  left
  obtain ⟨f₁, hf₁, first⟩ := G.first
  obtain ⟨n1, E6, E7⟩ := epochs_add 6 (b := 4) hE
  obtain ⟨u1, E1, E6, l1⟩ := split_epoch E6
  obtain ⟨u2, E2, E6, l2⟩ := split_epoch E6
  obtain ⟨u3, E3, E6, l3⟩ := split_epoch E6
  have k1 := E1.1
  have k2 := E2.1
  have k3 := E3.1
  have k7 := epochs_le E7
  have solo : ∀ g ∈ H, ∀ x : Fin w.1.n → ℝ, (∀ g' ∈ H, κ g' < κ g → x g' = 0) → (x f₁ ≠ 0) → g = f₁ := fun g hg x hx h0 => by
    by_contra hne
    exact h0 (hx f₁ hf₁ (first g hg hne))
  -- all legs go to the closest follower
  have legs : ∀ t, u1 ≤ t → t ≤ n1 → ∃ Ξ, OnLeg H a d ρ (fun g => g = f₁) (h t) (p t) (v t) (p' t) (v' t) Ξ :=
    SevenSeenOver.settle E1 q l1 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V⟩ := S.view_ex (by omega) (by omega) hq
        refine ⟨Ξ, (S.view_leg (by omega) (by omega) hq V fun g hg hx => ?_).1⟩
        exact solo g hg (fun k => h t k - (Ξ - ρ k)) (fun k hk hlt => sub_eq_zero.2 (hx k hk hlt))
          fun e => hno ⟨t, b1, by omega, hq, Ξ, V, f₁, hf₁, sub_eq_zero.1 e⟩
      · obtain ⟨Ξ, L⟩ := hP.resolve_right hq
        exact ⟨Ξ, S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq L⟩
  by_cases hw : ∃ t f Ξ Y x, u1 ≤ t ∧ t < n1 ∧ ¬ r.Looks t q ∧ OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Y ∧
      Obeyed H a d ρ (h t) f Ξ (p t) (v t) x ∧ Ξ ≠ Y
  · obtain ⟨t, f, Ξ, Y, x, a1, a2, hq, L, O, hne⟩ := hw
    obtain ⟨g, hg, hgf⟩ := G.other f
    rcases S.wrong_next hd (by omega) hm a2 E7 L hq hg hgf O hne with h | ⟨t', b1, b2, hl, Y', V, h⟩
    · exact h
    · exact absurd ⟨t', by omega, b2, hl, Y', V, g, hg, h⟩ hno
  have own : ∀ t, u1 ≤ t → t < n1 → ∀ f Ξ Y x, ¬ r.Looks t q →
      OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Y →
      Obeyed H a d ρ (h t) f Ξ (p t) (v t) x → Ξ = Y := fun t a1 a2 f Ξ Y x hq L O => by
    by_contra hne
    exact hw ⟨t, f, Ξ, Y, x, a1, a2, hq, L, O, hne⟩
  obtain ⟨c, hc, hcf⟩ := G.other f₁
  have rc := S.rests hc (by omega) (show n1 ≤ T by omega) E2 l2 fun t a1 a2 hl Ξ x O => by
    exfalso
    obtain ⟨Y, L⟩ := legs t a1 a2.le
    obtain rfl := own t a1 a2 c Ξ Y x (fun hx => S.out (looks_same hl hx ▸ hc)) L.any O
    exact hcf (L.right G O).1
  have views : ∀ t, u2 ≤ t → t < n1 → r.Looks t q → ∀ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)) →
      Ξ = h u2 c := fun t a1 a2 hl Ξ V => by
    have e := (rc t a1 a2.le).2
    rcases V.1 c hc with h' | h' | h'
    · rw [← e, h']
    · exact absurd ⟨t, by omega, by omega, hl, Ξ, V, c, hc, h'⟩ hno
    · exfalso
      obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, -, -, c3⟩ := id V
      obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 h'.2.2 e1
      exact hcf (solo c hc (fun k => h t k - (Ξ - ρ k)) (fun k hk hlt => sub_eq_zero.2 (c3 (.inl (es ▸ one_pos)) k hk hlt))
        fun e => hno ⟨t, by omega, by omega, hl, Ξ, V, f₁, hf₁, sub_eq_zero.1 e⟩)
  have leg : ∀ t, u3 ≤ t → t ≤ n1 → OnLeg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) (h u2 c) :=
    SevenSeenOver.settle E3 q l3 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V⟩ := S.view_ex (by omega) (by omega) hq
        rw [← views t b1 b2 hq _ V]
        exact (S.view_leg (by omega) (by omega) hq V fun _ _ _ => trivial).1
      · exact S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq (hP.resolve_right hq)
  have I := S.half_of_const hd (by omega) (show n1 ≤ T by omega) E6 (fun t a1 a2 hl Ξ V => views t (by omega) a2 hl Ξ V)
    fun t a1 a2 f hf hl Ξ x O => ?_
  · exact ⟨_, run (P := fun t => InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) _) I
      (fun t a1 a2 J => S.half_step (by omega) (by omega) J) m (by omega) le_rfl⟩
  · exact own t (by omega) a2 f Ξ _ x (fun hx => S.out (looks_same hl hx ▸ hf)) (leg t a1 a2.le) O

omit hd in
/-- **One half, services only**: after 24 epochs the half is in a service, with one reading for the rest of the stretch. -/
theorem ends {m : ℕ} (hm : m ≤ T) (hE : r.EpochsBetween 24 s m) :
    ∃ X, ∀ t, m ≤ t → t ≤ T → InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) X := by
  have G := S.geo
  obtain ⟨u, E1, hE, l1⟩ := split_epoch hE
  obtain ⟨n1, E2, hE⟩ := epochs_add 10 (b := 13) hE
  obtain ⟨n2, E3, E4⟩ := epochs_add 9 (b := 4) hE
  have k1 := E1.1
  have k2 := epochs_le E2
  have k3 := epochs_le E3
  have k4 := epochs_le E4
  have S' := S.mono k1 (le_refl T)
  have hd := S.down E1 (by omega)
  have go : ∀ n X, u ≤ n → n ≤ m → InHalf H a d ρ κ (h n) (z n) (p n) (v n) (p' n) (v' n) X →
      ∃ X, ∀ t, m ≤ t → t ≤ T → InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) X := fun n X a1 a2 I =>
    ⟨X, fun t b1 b2 => run (P := fun t => InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) X) I
      (fun t c1 c2 J => S'.half_step (by omega) c2 J) t (by omega) b2⟩
  rcases S'.none_right hd le_rfl (by omega) E2 with ⟨X, I⟩ | ⟨t, a1, a2, hl, Y, V, c, hc, hr⟩
  · exact go n1 X k2 (by omega) I
  obtain ⟨L, hh⟩ := S'.view_leg (Q := fun _ => True) a1 (by omega) hl V fun _ _ _ => trivial
  have R := S'.rows_stay hd (C := fun k => k = c) (fun k hk => hk ▸ hc) (u := t + 1) (by omega)
    ⟨Y, L, fun k hk => by rw [hk, hh c hc]; exact hr.le⟩
  obtain ⟨Ξ, L1, h1⟩ := R n1 (by omega) (by omega)
  rcases S'.one_right hd hc k2 (by omega) E3 ⟨Ξ, L1, h1 c rfl⟩ with ⟨X, I⟩ | ⟨t', b1, b2, hl', Y', V', c', hc', hne, hr'⟩
  · exact go n2 X (by omega) (by omega) I
  obtain ⟨Ξ', L2, h2⟩ := R t' (by omega) (by omega)
  have hr2 := L2.keeps G V' hc (h2 c rfl)
  obtain ⟨L', hh'⟩ := S'.view_leg (Q := fun _ => True) (by omega) (by omega) hl' V' fun _ _ _ => trivial
  have R' := S'.rows_stay hd (C := fun k => k = c ∨ k = c') (by rintro k (rfl | rfl) <;> assumption) (u := t' + 1) (by omega)
    ⟨Y', L', by
      rintro k (rfl | rfl)
      · rw [hh' _ hc]; exact hr2.le
      · rw [hh' _ hc']; exact hr'.le⟩
  obtain ⟨X, I⟩ := S'.two_right hd hc hc' hne.symm (by omega) hm E4 (R' n2 (by omega) (by omega))
  exact go m X (by omega) le_rfl I

end Sys
end runs
end half

/-! ## Views of a service, and what a *Look* does in them -/

section views

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {p i : Fin n} {a : Fin m} {b Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- **What a leader sees as a service is one**, places taken as targets, whatever own colour it takes. -/
theorem serve_of (h : Team x col e) (hp : Leads x b p) (hI : InService n (palette col) (seenBy col x p a) Ξ) :
    Serve col x x Ξ ∧ Ord col x x Ξ := by
  have ne : ∀ {j}, Foll n (x j).1 → j ≠ p := fun hj e' => h.not_foll hp (e' ▸ hj)
  have mem : ∀ {j}, Foll n (x j).1 → (x j, col j) ∈ seenBy col x p a := fun hj => SevenSeenInside.mem_seenBy (ne hj)
  have get : ∀ q ∈ seenBy col x p a, Foll n q.1.1 → ∃ j, q = (x j, col j) ∧ Foll n (x j).1 := by
    intro q hq hf
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, by rw [ite_eq_right (ne hf)], hf⟩
  have lmem : ∀ j, ∃ k, (x j, k) ∈ seenBy col x p a := fun j => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  obtain ⟨I1, I2, I3⟩ := hI
  -- the ray of a leader
  have ray : ∀ b l, Leads x b l → x l = (b, Ξ) ∨ ∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      x l = onWay b Ξ (signalFor col x b Ξ f) s ∧ Clear col x b Ξ f := by
    intro b l hl
    obtain ⟨k, hk⟩ := lmem l
    rcases I3 b hl.1 _ hk hl.2 with h1 | ⟨q, hq, hf, ho, ⟨s, s0, s1, e1, e2⟩, hc⟩
    · exact .inl h1
    · obtain ⟨j, rfl, hj⟩ := get q hq hf
      have e1 : (x l).1 - b = s * ((signalFor col x b Ξ j).1 - b) := e1
      have e2 : (x l).2 - Ξ = s * ((signalFor col x b Ξ j).2 - Ξ) := e2
      refine .inr ⟨j, hj, ho, s, s0, s1, Prod.ext ?_ ?_, fun f' hf' ho' hlt => hc _ (mem hf') hf' ho' hlt⟩
      · show (x l).1 = b + s * ((signalFor col x b Ξ j).1 - b)
        linear_combination e1
      · show (x l).2 = Ξ + s * ((signalFor col x b Ξ j).2 - Ξ)
        linear_combination e2
  refine ⟨⟨?_, fun f hf => ⟨rfl, ?_⟩, fun b l hl => ?_⟩, fun b l hl => ?_⟩
  · obtain ⟨q, hq, q', hq', hf, hf', hne⟩ := I1
    obtain ⟨j, rfl, hj⟩ := get q hq hf
    obtain ⟨j', rfl, hj'⟩ := get q' hq' hf'
    exact ⟨j, j', hj, hj', hne⟩
  · rcases I2 _ (mem hf) hf with h1 | ⟨b', hb', ho, ⟨h1, h2⟩, q, hq, hw, h3⟩
    · exact .inl ⟨rfl, h1⟩
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
      exact .inr ⟨h1.le, le_rfl, h2.le, b', l, ⟨hb', hw⟩, ho, h3, rfl⟩
  · rcases ray b l hl with h1 | ⟨f, hf, ho, s, s0, s1, h1, -⟩
    · obtain ⟨f, hf, ho, -⟩ := h.served_ne hl.1 p
      exact ⟨f, hf, ho, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [onWay_zero, h1], by rw [onWay_zero, h1],
        fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
    · exact ⟨f, hf, ho, s, s, s0, s1, s0, s1, h1, h1, fun hx => absurd hx (lt_irrefl _), fun hx => absurd hx (lt_irrefl _)⟩
  · have : OrdAt col x b Ξ (x l) := by
      rcases ray b l hl with h1 | ⟨f, hf, ho, s, s0, s1, h1, hc⟩
      · rw [h1]; exact ordAt_base h hl.1
      · rw [h1]; exact ordAt_ray h hl.1 hf ho s0 s1 fun _ => hc
    exact ⟨this, this⟩

/-- In a service no leader is below the rows. -/
theorem serve_notLow {y : Fin n → ℝ × ℝ} (h : Team x col e) (hS : Serve col x y Ξ) : Service.NotLow col x Ξ := by
  intro b l hl _ hx
  obtain ⟨f, hf, ho, s, -, s0, s1, -, -, ex, -⟩ := hS.lead b l hl
  rw [ex] at hx ⊢
  rw [Service.onWay_col h hl.1 hf ho s0 s1 hx]
  exact Service.row_card_le _ _

/-- The final phase gives a view of it, with the true colour of the leader. -/
theorem final_seen {y : Fin n → ℝ × ℝ} (hF : Finish col x y Ξ) (hL : Service.NotLow col x Ξ) :
    InFinal n (palette col) (seenBy col x p (col p)) Ξ := by
  have e1 : seenBy col x p (col p) = Finset.univ.image fun j => (x j, col j) := by
    refine Finset.image_congr fun j _ => ?_
    by_cases hj : j = p
    · simp [hj]
    · simp [hj]
  rw [e1]
  obtain ⟨h1, h2⟩ := orderly_inFinal hF
  refine ⟨h1, fun b hb q hq hw => ?_⟩
  rcases h2 b hb q hq hw with a | a | a | ⟨a, a' | ⟨c1, c2, c3⟩⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · exact .inr (.inr (.inr ⟨a, .inl a'⟩))
  · refine .inr (.inr (.inr ⟨a, .inr ⟨c1, c2, ?_, c3⟩⟩))
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    exact hL b l ⟨hb, hw⟩ (fun f hf => c1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)) hf) c2

/-- **One *Look* of a leader that sees a service and no final phase**: its new target keeps the service. -/
theorem lead_look (h : Team x col e) (hp : Leads x b p) (hT : SevenMixed.Turn col x p ρ z)
    (hI : InService n (palette col) (seenBy col x p a) Ξ)
    (hno : ¬ ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (seenBy col x p a) Ξ) :
    Serve col x (Function.update x p z) Ξ ∧ Ord col x (Function.update x p z) Ξ := by
  obtain ⟨S, O⟩ := serve_of h hp hI
  have hC : Service.InOrder col x x Ξ := ⟨.inl ⟨S, O⟩, serve_notLow h S⟩
  obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hTl := Service.team_shift h (x p).2
  have hv0 : (lower (x p).2 x p).2 = 0 := sub_self _
  have hs := (look_six hTl (Service.inOrder_shift _ hC) hQ hv0).1 hs
  have hlook := Service.inOrder_look (y' := lower (x p).2 (Function.update x p z)) (β := β) hTl
    (Service.inOrder_shift _ hC) hQ hv0 hs rfl b0 b1 (by
      unfold lower partWay
      rw [Function.update_self, hz]
      unfold partWay
      refine Prod.ext rfl ?_
      simp only; ring) (fun j hj => by unfold lower; rw [Function.update_of_ne hj])
  have hnow : Service.InOrder col x (Function.update x p z) Ξ := by
    have := Service.inOrder_shift (-(x p).2) hlook
    rwa [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at this
  rcases hnow.1 with h1 | h1
  · exact h1
  · exact absurd ⟨col p, mem_palette col p, Ξ, final_seen h1 hnow.2⟩ hno

/-- **One *Look* of a follower** while no break is complete and no homecoming goes on: it stays, or both leaders are on their
base columns, or it obeys a signal of its own leader. -/
theorem foll_look (h : Team x col e) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) :
    z = x i ∨ (∀ b l, Leads x b l → (x l).1 = b) ∨ ∃ b l, Leads x b l ∧ Own b (x i).1 ∧ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧
      x l = sig n (palette col).card b Ξ (x i).1 k ∧
      (∀ g, Foll n (x g).1 → Own b (x g).1 → g ≠ i → (x g).2 = Ξ ∨ (x g).2 = rowOf col Ξ g) ∧
      (x i).2 ≤ Ξ ∧ row Ξ k ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have stay : t = ((x i).1, 0) → z = x i := fun h => by
    rw [hz, h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho, -, hg⟩, r1, r2, rfl⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩
  · obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have hw : Wide (x l).1 b := wide_of_near hn
    have s1 := congrArg Prod.fst hs1
    have s2 := congrArg Prod.snd hs1
    have ez : z.2 = (x i).2 + β * row Ξ k := by rw [hz]; unfold partWay; simp only; ring
    have er : ∀ j, row (Ξ + (x i).2) j = row Ξ j + (x i).2 := fun j => by unfold row; ring
    refine .inr (.inr ⟨b, l, ⟨hb, hw⟩, ho, Ξ + (x i).2, k, k1, k2, Prod.ext s1 ?_, fun g hgf hgo hgi => ?_, by linarith, ?_, ?_⟩)
    · have s2 : (x l).2 - (x i).2 = Ξ - _ := s2
      show (x l).2 = Ξ + (x i).2 - _
      linear_combination s2
    · have := hg _ (hQ.mem hgi) hgf hgo fun e' => hgi (h.foll_inj hgf hi (by have := congrArg Prod.fst e'; exact this))
      rcases this with h1 | h1
      · have h1 : (x g).2 - (x i).2 = Ξ := h1
        exact .inl (by linarith)
      · have h1 : (x g).2 - (x i).2 = row Ξ _ := h1
        refine .inr ?_
        unfold rowOf; rw [er]; linarith
    · rw [er, ez]; nlinarith
    · rw [ez]; nlinarith
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  · refine .inr (.inl fun b l hl => ?_)
    by_contra hne
    exact hno ⟨b, hl.1, _, hQ.mem fun e' => hu b hl.1 (e' ▸ hl.2), hl.2, hne⟩

end views

/-! ## From places to the numbers of a half -/

section numbers

variable {n m : ℕ} {x x₀ y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {b Ξ : ℝ}

/-- The followers of the base `b`. -/
def halfOf (x : Fin n → ℝ × ℝ) (b : ℝ) : Finset (Fin n) := Finset.univ.filter fun g => Foll n (x g).1 ∧ Own b (x g).1

/-- The signal point for `g` under `Ξ` is `(b + sigA g, Ξ - sigD g)`. -/
def sigA (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : ℝ := (signalFor col x b 0 g).1 - b

@[inherit_doc sigA]
def sigD (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : ℝ := -(signalFor col x b 0 g).2

/-- The row of `g` is `below g` under `Ξ`. -/
def below (col : Fin n → Fin m) (g : Fin n) : ℝ := rk (palette col) (col g) + 1 / 2

/-- The distance of the column of `g` to the base. -/
def far (x : Fin n → ℝ × ℝ) (b : ℝ) (g : Fin n) : ℝ := |(x g).1 - b|

theorem mem_half {g : Fin n} : g ∈ halfOf x b ↔ Foll n (x g).1 ∧ Own b (x g).1 := by simp [halfOf]

theorem row_at (Ξ : ℝ) (g : Fin n) : rowOf col Ξ g = Ξ - below col g := rfl

theorem signal_at (Ξ : ℝ) (g : Fin n) : signalFor col x b Ξ g = (b + sigA col x b g, Ξ - sigD col x b g) := by
  unfold sigA sigD signalFor sig
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem on_iff {g : Fin n} {s : ℝ} {z : ℝ × ℝ} : On (sigA col x b g) (sigD col x b g) Ξ s (z.1 - b) z.2 ↔
    z = onWay b Ξ (signalFor col x b Ξ g) s := by
  rw [signal_at]
  unfold On onWay
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ ?_ <;> simp only <;> linarith
  · intro h
    rw [h]
    constructor <;> simp only <;> ring

/-- For even `n ≥ 6` every leader has two followers. -/
theorem half_two (h : Team x col e) (ho : ¬ Odd n) (hn : 6 ≤ n) (hb : Base n b) : 2 ≤ (halfOf x b).card := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hr : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∃ i₁ i₂ : ℕ, i₁ ≠ i₂ ∧ ∀ i, i = i₁ ∨ i = i₂ → i < n ∧
      ¬ Base n ((i : ℝ) - half n) ∧ Own b ((i : ℝ) - half n) := by
    rcases (base_even ho).1 hb with rfl | rfl
    · refine ⟨n - 2, n - 3, by omega, fun i hi => ?_⟩
      have h1 : i < n ∧ (n : ℝ) - 3 ≤ i ∧ (i : ℝ) ≤ n - 2 := by
        have a1 : n ≤ i + 3 := by omega
        have a2 : i + 2 ≤ n := by omega
        have a1 : (n : ℝ) ≤ i + 3 := by exact_mod_cast a1
        have a2 : (i : ℝ) + 2 ≤ n := by exact_mod_cast a2
        exact ⟨by omega, by linarith, by linarith⟩
      refine ⟨h1.1, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith [h1.2.1, h1.2.2]
      · unfold Own; rw [hh]; exact mul_nonneg (by linarith [h1.2.1]) (by linarith)
    · refine ⟨1, 2, by omega, fun i hi => ?_⟩
      have h1 : i < n ∧ (1 : ℝ) ≤ i ∧ (i : ℝ) ≤ 2 := by
        have a1 : 1 ≤ i := by omega
        have a2 : i ≤ 2 := by omega
        exact ⟨by omega, by exact_mod_cast a1, by exact_mod_cast a2⟩
      refine ⟨h1.1, ?_, ?_⟩
      · rw [base_even ho, hh]; rintro (e | e) <;> linarith [h1.2.1, h1.2.2]
      · unfold Own; rw [hh]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h1.2.2]) (by linarith)
  obtain ⟨i₁, i₂, n1, hi⟩ := key
  have get : ∀ i, i = i₁ ∨ i = i₂ → ∃ f ∈ halfOf x b, (x f).1 = (i : ℝ) - half n := fun i h1 => by
    obtain ⟨a1, a2, a3⟩ := hi i h1
    obtain ⟨f, hf, ef⟩ := h.foll_at a1 a2
    exact ⟨f, mem_half.2 ⟨hf, by rw [ef]; exact a3⟩, ef⟩
  obtain ⟨f₁, m1, e1⟩ := get i₁ (.inl rfl)
  obtain ⟨f₂, m2, e2⟩ := get i₂ (.inr rfl)
  refine Finset.one_lt_card.2 ⟨f₁, m1, f₂, m2, ?_⟩
  rintro rfl
  exact n1 (by exact_mod_cast (by linarith : (i₁ : ℝ) = i₂))

theorem geo_of (h : Team x col e) (ho : ¬ Odd n) (hn : 6 ≤ n) (hb : Base n b) :
    Geo (halfOf x b) (sigA col x b) (sigD col x b) (below col) (far x b) := by
  have form : ∀ g ∈ halfOf x b, 0 < sigD col x b g ∧ sigA col x b g ^ 2 + sigD col x b g ^ 2 = 1 / 9 := fun g hg => by
    obtain ⟨hf, hog⟩ := mem_half.1 hg
    obtain ⟨s, a, d, hs, -, hd, h1, -, h2⟩ := h.signal_form (col := col) hb hf hog
    unfold sigA sigD
    rw [h2 0]
    simp only
    have : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨by linarith, ?_⟩
    calc _ = s ^ 2 * a ^ 2 + d ^ 2 := by ring
      _ = _ := by rw [this, one_mul, h1]
  refine ⟨fun g hg => (form g hg).2, fun g hg => (form g hg).1, fun g _ => ?_, fun g hg g' hg' h1 h2 => ?_, fun g hg g' hg' h1 => ?_,
    half_two h ho hn hb⟩
  · have := rowOf_le col 0 g
    rw [row_at] at this; linarith
  · obtain ⟨hf, hog⟩ := mem_half.1 hg
    obtain ⟨hf', hog'⟩ := mem_half.1 hg'
    exact (h.signal_inj (Ξ := 0) hb hf hog hf' hog' zero_le_one le_rfl (by
      rw [onWay_one, signal_at, signal_at, h1, h2])).2
  · obtain ⟨hf, -⟩ := mem_half.1 hg
    obtain ⟨hf', -⟩ := mem_half.1 hg'
    exact h.foll_inj hf hf' (dist_one ho hb (h.onCol hf) (h.onCol hf') h1)

/-- The half is the same at all times. -/
theorem same_half (h₀ : Team x₀ col e) (h : Team x col e) {g : Fin n} :
    g ∈ halfOf x₀ b ↔ Foll n (x g).1 ∧ Own b (x g).1 := by
  rw [mem_half]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h₀.same_foll h).2 h1, by rw [h₀.same_abs h h1]; exact h2⟩
  · rintro ⟨h1, h2⟩
    have h1' := (h₀.same_foll h).1 h1
    exact ⟨h1', by rwa [h₀.same_abs h h1'] at h2⟩

/-- **A service gives a view of the half**; `y` is `x` with a new target for the leader. -/
theorem view_of (h₀ : Team x₀ col e) (h : Team x col e) (hl : Leads x b l) (S : Serve col x y Ξ) (O : Ord col x y Ξ)
    (hy : ∀ j, j ≠ l → y j = x j) : View (halfOf x₀ b) (sigA col x₀ b) (sigD col x₀ b) (below col) (far x₀ b)
      (fun g => (x g).2) Ξ ((x l).1 - b) (x l).2 ((y l).1 - b) (y l).2 := by
  have sg : ∀ {g}, g ∈ halfOf x₀ b → signalFor col x₀ b Ξ g = signalFor col x b Ξ g := fun hg =>
    (h₀.same_signal h (mem_half.1 hg).1).symm
  have fr : ∀ {g}, g ∈ halfOf x₀ b → far x₀ b g = |(x g).1 - b| := fun hg => by
    unfold far; rw [h₀.same_abs h (mem_half.1 hg).1]
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨hf, ho⟩ := (same_half h₀ h).1 hg
    have hgl : g ≠ l := fun e' => h.not_foll hl (e' ▸ hf)
    unfold Seen1
    rcases (S.foll g hf).2 with ⟨-, h1 | h1⟩ | ⟨h1, -, h3, b₁, l₁, hl₁, ho₁, h4, -⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · obtain rfl := own_unique hl.1 hl₁.1 (h.onCol hf) ho ho₁
      obtain rfl := h.lead_one hl hl₁
      rw [hy g hgl, row_at] at h1
      rcases h1.eq_or_lt with h1 | h1
      · exact .inr (.inl h1.symm)
      rcases h3.eq_or_lt with h3 | h3
      · exact .inl h3
      · exact .inr (.inr ⟨h1, h3, on_iff.2 (by rw [onWay_one, sg hg]; exact h4)⟩)
  · obtain ⟨f, hf, ho, s, s', s0, s1, s0', s1', e1, e2, c1, c2⟩ := S.lead b l hl
    have hg := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
    refine ⟨f, hg, s, s', s0, s1, s0', s1', on_iff.2 (by rw [sg hg]; exact e1), on_iff.2 (by rw [sg hg]; exact e2), c1, c2,
      fun hx g' hg' hlt => ?_⟩
    rw [fr hg', fr hg] at hlt
    obtain ⟨hf', ho'⟩ := (same_half h₀ h).1 hg'
    rcases hx with hx | hx
    · exact (O b l hl).1 f hf ho s hx s1 e1 g' hf' ho' hlt
    · exact (O b l hl).2 f hf ho s' hx s1' e2 g' hf' ho' hlt

end numbers

/-! ## A stretch with services only -/

section busy

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- The leader `p` sees at time `t` a final phase, for some own colour and some `Ξ`. -/
def SeesFinal (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (p : Fin w.1.n) : Prop :=
  ∃ a ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ

/-- **A last signal is obeyed**: a *Look* moves the follower `g` while all leaders are exactly on their base columns. -/
def LastSignal (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) (g : Fin w.1.n) : Prop :=
  Foll w.1.n (plc r α c t g).1 ∧ SevenNoSink.Moves r α c t g ∧ ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β

/-- **A stretch with services only**, with the two leaders named: every leader that looks sees a service and no final phase, and
no last signal is obeyed. -/
structure Busy (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n6 : 6 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) ∧ ¬ SeesFinal r α c t p
  sign : ∀ t, s ≤ t → t < T → ∀ g, ¬ LastSignal r α c t g

namespace Busy

variable (B : Busy r α c e b b' l l' s T)

include B

theorem symm : Busy r α c e b' b l' l s T := ⟨B.duo.symm, B.n6, B.near, B.quiet, B.view, B.sign⟩

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨B.duo.n5, fun j => ?_, B.duo.two, w.2.2.2⟩
  rcases B.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (B.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

/-- **The events of the half of `l`** are those of `Sys`. -/
theorem sys (hsT : s ≤ T) : Sys r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
    (below w.1.col) (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
    (fun t => (plc r α c t l).1 - b) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2)
    s T := by
  have D := B.duo
  have h₀ := B.team le_rfl hsT
  refine ⟨geo_of h₀ D.even B.n6 (D.lead s).1, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun t h1 h2 => ?_⟩
  have h := B.team h1 h2.le
  have keep : ∀ i, ¬ r.Looks t i → tgt r α c (t + 1) i = tgt r α c t i := fun i hi => by
    rcases D.one t i with ⟨β, -, -, -, h2⟩ | h'
    · exact h2
    · exact absurd h'.1 hi
  by_cases hq : r.Looks t l
  · -- the leader looks
    obtain ⟨-, x2, hT⟩ := D.look hq
    obtain ⟨⟨a, Ξ, hI⟩, hno⟩ := B.view t h1 h2 b l (D.lead t) hq
    obtain ⟨S, O⟩ := lead_look h (D.lead t) hT hI hno
    have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    refine .inl ⟨hq, by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩, Ξ, V⟩
    show (tgt r α c (t + 1) g).2 = (tgt r α c t g).2
    rw [keep g fun hx => h₀.not_foll (D.lead s) (looks_same hx hq ▸ (mem_half.1 hg).1)]
  by_cases hf : ∃ f ∈ halfOf (plc r α c s) b, r.Looks t f
  · -- a follower of the half looks
    obtain ⟨f, hf, hlf⟩ := hf
    obtain ⟨-, x2, hT⟩ := D.look hlf
    obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 hf
    refine .inr (.inl ⟨hq, f, hf, hlf, by simp only [x2], by simp only [x2], by simp only [keep l hq], by simp only [keep l hq],
      fun g hg => ⟨by simp only [x2], fun hgf => ?_⟩, ?_⟩)
    · have hx : ¬ r.Looks t g := fun hx => hgf (looks_same hx hlf)
      exact ⟨hx, by simp only [keep g hx]⟩
    obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
    rcases foll_look h q1 q2 hff hT with h3 | h3 | ⟨b₁, l₁, hl₁, ho₁, Ξ, k, k1, k2, h4, h5, h6, h7, h8⟩
    · exact .inl (by simp only [h3])
    · by_cases hm : tgt r α c (t + 1) f = plc r α c t f
      · exact .inl (by simp only [hm])
      · exact absurd ⟨hff, ⟨hlf, hm⟩, h3⟩ (B.sign t h1 h2 f)
    · right
      obtain rfl := own_unique (D.lead t).1 hl₁.1 (h.onCol hff) hfo ho₁
      obtain rfl := h.lead_one (D.lead t) hl₁
      obtain ⟨σ, a, d, hσ, ha, hd, hn, -, hs⟩ := sig_form (D.lead t).1 (h.onCol hff) hfo hff k1 k2
      have hs' := h4.trans (hs Ξ)
      refine ⟨Ξ, σ * a, d, k + 1 / 2, hd, ?_, by simp only [hs']; ring, by simp only [hs'], fun g hg hgf => ?_,
        fun g hg h9 h10 => ?_, h6, h7, h8⟩
      · have : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [mul_pow, this, one_mul, hn]
      · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
        exact h5 g a1 a2 hgf
      · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
        obtain ⟨-, e1, e2⟩ := h.way_decode (Ξ := Ξ) (D.lead t).1 a1 a2 hff hfo zero_le_one le_rfl k1 k2 (by
          rw [onWay_one, h₀.same_signal h (mem_half.1 hg).1, signal_at, h9, h10, hs Ξ])
        subst e1
        exact ⟨rfl, by unfold below; rw [e2]⟩
  · -- moves
    push Not at hf
    refine .inr (.inr ⟨hq, hf, ?_, fun g hg => ?_⟩)
    · rcases D.one t l with ⟨β, b0, b1, x1, x2⟩ | h'
      · refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
        · simp only [x1]; unfold partWay; simp only; ring
        · simp only [x1]; unfold partWay; simp only
      · exact absurd h'.1 hq
    · rcases D.one t g with ⟨β, b0, b1, x1, x2⟩ | h'
      · refine ⟨β, b0, b1, ?_, by simp only [x2]⟩
        simp only [x1]; unfold partWay; simp only
      · exact absurd h'.1 (hf g hg)

omit B in
/-- What the half of `l` says about the whole state. -/
theorem part {n m : ℕ} {x₀ x y : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {b Ξ : ℝ}
    (h₀ : Team x₀ col e) (h : Team x col e) (hl : Leads x b l) (hy : ∀ f, Foll n (x f).1 → (y f).1 = (x f).1)
    (I : InHalf (halfOf x₀ b) (sigA col x₀ b) (sigD col x₀ b) (below col) (far x₀ b) (fun g => (x g).2) (fun g => (y g).2)
      ((x l).1 - b) (x l).2 ((y l).1 - b) (y l).2 Ξ) :
    (∀ f, Foll n (x f).1 → Own b (x f).1 → (y f).1 = (x f).1 ∧ ((y f = x f ∧ ((x f).2 = Ξ ∨ (x f).2 = rowOf col Ξ f)) ∨
      (rowOf col Ξ f ≤ (y f).2 ∧ (y f).2 ≤ (x f).2 ∧ (x f).2 ≤ Ξ ∧
        ∃ b l, Leads x b l ∧ Own b (x f).1 ∧ x l = signalFor col x b Ξ f ∧ y l = x l))) ∧
    (∃ f, Foll n (x f).1 ∧ Own b (x f).1 ∧ ∃ s s' : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ s' ∧ s' ≤ 1 ∧
      x l = onWay b Ξ (signalFor col x b Ξ f) s ∧ y l = onWay b Ξ (signalFor col x b Ξ f) s' ∧
      (s < s' → (x f).2 ≠ rowOf col Ξ f) ∧ (s' < s → (x f).2 = rowOf col Ξ f)) ∧
    OrdAt col x b Ξ (x l) ∧ OrdAt col x b Ξ (y l) := by
  have sg : ∀ {g}, g ∈ halfOf x₀ b → signalFor col x₀ b Ξ g = signalFor col x b Ξ g := fun hg =>
    (h₀.same_signal h (mem_half.1 hg).1).symm
  have fr : ∀ {g}, g ∈ halfOf x₀ b → far x₀ b g = |(x g).1 - b| := fun hg => by
    unfold far; rw [h₀.same_abs h (mem_half.1 hg).1]
  obtain ⟨I1, g, hg, s, s', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩ := I
  obtain ⟨hf, ho⟩ := (same_half h₀ h).1 hg
  have e1 := on_iff.1 e1
  have e2 := on_iff.1 e2
  rw [sg hg] at e1 e2
  have clear : 0 < s ∨ 0 < s' → Clear col x b Ξ g := fun hx f' hf' ho' hlt => by
    have hg' := (same_half (b := b) h₀ h).2 ⟨hf', ho'⟩
    exact c3 hx f' hg' (by rw [fr hg, fr hg']; exact hlt)
  refine ⟨fun f hf ho => ⟨hy f hf, ?_⟩, ⟨g, hf, ho, s, s', s0, s1, s0', s1', e1, e2, c1, c2⟩, ?_, ?_⟩
  · have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
    rcases I1 f hm with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact .inl ⟨Prod.ext (hy f hf) h1, h2⟩
    · have h4 := on_iff.1 h4
      have h5 := on_iff.1 h5
      rw [onWay_one, sg hm] at h4 h5
      exact .inr ⟨h1, h2, h3, b, l, hl, ho, h4, h5.trans h4.symm⟩
  · rw [e1]; exact ordAt_ray h hl.1 hf ho s0 s1 fun hx => clear (.inl hx)
  · rw [e2]; exact ordAt_ray h hl.1 hf ho s0' s1' fun hx => clear (.inr hx)

/-- **A stretch with services only ends in a clean state** after 25 epochs. -/
theorem clean {m : ℕ} (hm : m ≤ T) (hE : r.EpochsBetween 25 s m) :
    ∃ t ≤ m, Clean α c (r.posAt t) (aimAt r t) w.1.col := by
  have D := B.duo
  obtain ⟨u, E1, E2⟩ := epochs_add 24 (b := 1) hE
  obtain ⟨u', E2, -, l2⟩ := Sys.split_epoch E2
  have su := epochs_le E1
  have uu := E2.1
  have hsT : s ≤ T := by omega
  obtain ⟨X, hX⟩ := (B.sys hsT).ends (show u ≤ T by omega) E1
  obtain ⟨X', hX'⟩ := (B.symm.sys hsT).ends (show u ≤ T by omega) E1
  obtain ⟨t, a1, a2, hl⟩ := Sys.look_in E2 l
  have I := hX t a1 (by omega)
  have I' := hX' t a1 (by omega)
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) (show t ≤ T by omega)
  obtain ⟨⟨a, Ξ, hI⟩, -⟩ := B.view t (by omega) (by omega) b l (D.lead t) hl
  obtain ⟨S, O⟩ := serve_of h (D.lead t) hI
  have eX : Ξ = X := by
    obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead t) S O fun _ _ => rfl
    exact I.reading (B.sys hsT).geo V1 ⟨g, hg, σ, s0, s1, e1⟩
  have eX' : Ξ = X' := by
    obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead' t) S O fun _ _ => rfl
    exact I'.reading (B.symm.sys hsT).geo V1 ⟨g, hg, σ, s0, s1, e1⟩
  subst eX; subst eX'
  have hy : ∀ f, Foll w.1.n (plc r α c t f).1 → (tgt r α c t f).1 = (plc r α c t f).1 := fun f hf => by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c t) e := fun j => ((D.stay t).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  obtain ⟨p1, p2, p3⟩ := part h₀ h (D.lead t) hy I
  obtain ⟨p1', p2', p3'⟩ := part h₀ h (D.lead' t) hy I'
  have S' : Serve w.1.col (plc r α c t) (tgt r α c t) Ξ := by
    refine ⟨S.two, fun f hf => ?_, fun β p hp => ?_⟩
    · by_cases ho : Own b (plc r α c t f).1
      · exact p1 f hf ho
      · refine p1' f hf ?_
        by_contra ho'
        exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 ho ho')
    · rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact p2
      · exact p2'
  have O' : Ord w.1.col (plc r α c t) (tgt r α c t) Ξ := fun β p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact p3
    · exact p3'
  exact ⟨t, by omega, (Service.clean_iff D.n5 D.two w.2.2.2).2
    ⟨(D.stay t).framed, fun β p hp => h.lead_near hp, Ξ, .inl ⟨S', O'⟩, serve_notLow h S'⟩⟩

end Busy

/-- **What `Seen` and `Inside` say about a stretch**, with the two leaders named. -/
theorem stretch (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 6 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) :
    ∃ e b b' l l', Duo r α c e b b' l l' ∧
      (∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
        (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1) ∧
      (∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H) ∧
      ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
        (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) ∨ SeesFinal r α c t p := by
  obtain ⟨e, b, b', l, l', Te, D⟩ := SevenSeenInside.duo_of hδ hr (by omega) ho h2 hF
  have hq : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H :=
    fun t h1 h3 => by
      obtain ⟨g1, g2⟩ := Te.inside_view (hI t h1 h3)
      exact ⟨g1, g2 ho⟩
  refine ⟨e, b, b', l, l', D, fun t h1 h3 β p hp => ?_, hq, fun t h1 h3 β p hp hl => ?_⟩
  · obtain ⟨o1, o2⟩ := hI t h1 h3 β p hp
    have hb := SevenSeen.base_ne (by omega) ho hp.1
    have hp' : Leads (tgt r α c t) β p := Settle.same_lead D.n5 (D.cells t) (fun j => ((D.stay t).2 j).2) hp
    exact ⟨⟨SevenSeenOver.inside_abs hb hp.2 o1, SevenSeenOver.inside_abs hb hp'.2 o2⟩, o1⟩
  · obtain ⟨g1, g2⟩ := hq t h1 h3.le
    have hL : LeadLooks r α c t p := ⟨hl, ⟨β, hp⟩, fun h => g1 (SevenSeen.wait_iff.1 h)⟩
    obtain ⟨a, ha, -, Ξ, h | h⟩ := (hS p t h1 h3 hL).resolve_left fun h => g2 (SevenSeen.home_iff.1 h)
    · exact .inl ⟨a, Ξ, h⟩
    · exact .inr ⟨a, ha, Ξ, h⟩

/-- **Services come first** between `s` and `T`: after a leader saw a final phase, or a last signal was obeyed, every leader
that looks sees a final phase. -/
def ServiceFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ t t', s ≤ t → t ≤ t' → t' < T →
    ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ SeesFinal r α c t p) ∨ ∃ g, LastSignal r α c t g) →
    ∀ β p, Leads (plc r α c t') β p → r.Looks t' p → SeesFinal r α c t' p

/-- `NoService` is a special case. -/
theorem serviceFirst_of_noService (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 6 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hN : SevenSeenInside.NoService r α c s T) : ServiceFirst r α c s T := by
  obtain ⟨-, -, -, -, -, -, -, -, hV⟩ := stretch hδ hr hn ho h2 hF hS hI
  intro t t' h1 h3 h4 _ β p hp hl
  exact (hV t' (by omega) h4 β p hp hl).resolve_left fun ⟨a, Ξ, h⟩ => hN t' (by omega) h4 β p hp hl a Ξ h

end busy

/-- **`SevenSeen.InsideEnds` for even `n ≥ 8` and stretches in which every leader that looks sees a final phase**, whether or
not it is also a service: `43 · size` epochs. -/
theorem over_of_final {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {r : SepERun (axesAt δ) program w.1 w.junk} (hr : EAdmitted (axesAt δ) w.1 r)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hE : r.EpochsBetween (43 * SevenStartEnds.size δ w.1) s T) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hV : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → SeesFinal r α c t p) :
    ∃ u ≤ T, Over r α c u := by
  obtain ⟨e, b, b', l, l', D, hN, hQ, -⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  have C : SevenSeenOver.Calm r α c e b b' l l' s T := ⟨D, by omega, hN, hQ, hV⟩
  have hs := SevenSeenOver.size_steps hδ hr (by omega) h2 (D.stay 0).1 hF
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨v, E₁, E₂⟩ := epochs_add (SevenStartEnds.size δ w.1) (b := 42) (epochs_fewer hE (by omega))
  obtain ⟨v', E₂, E₃⟩ := epochs_add 4 (b := 38) E₂
  obtain ⟨Ξ, S⟩ := C.stage hn (epochs_le E₁) E₂ (epochs_le E₃) (C.arrives hs E₁) (C.symm.arrives hs E₁)
  exact S.ends E₃ le_rfl

/-- **`ServiceFirst`, for even `n ≥ 6`**: the start is over within 25 epochs, or after 25 epochs every leader that looks sees a
final phase. -/
theorem over_or_final {δ : ℝ} (hδ : 0 < δ) {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (hn : 6 ≤ w.1.n) (ho : ¬ Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ} (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hO : ServiceFirst r α c s T) {m : ℕ} (hE : r.EpochsBetween 25 s m) (mT : m ≤ T) :
    (∃ u ≤ T, Over r α c u) ∨
      ∀ t, m ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p → SeesFinal r α c t p := by
  by_cases hx : ∃ t, m ≤ t ∧ t < T ∧ ∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ ¬ SeesFinal r α c t p
  · -- a leader still sees a service that is not final: nothing else happened before
    left
    obtain ⟨t', a1, a2, β', p', hp', hl', hno⟩ := hx
    obtain ⟨e, b, b', l, l', D, hN, hQ, hV⟩ := stretch hδ hr hn ho h2 hF hS hI
    have B : Busy r α c e b b' l l' s m := by
      refine ⟨D, hn, fun t h1 h3 => hN t h1 (h3.trans mT), fun t h1 h3 => hQ t h1 (h3.trans mT), fun t h1 h3 β p hp hl => ?_,
        fun t h1 h3 g hg => hno (hO t t' h1 (by omega) a2 (.inr ⟨g, hg⟩) β' p' hp' hl')⟩
      have hnf : ¬ SeesFinal r α c t p := fun h => hno (hO t t' h1 (by omega) a2 (.inl ⟨β, p, hp, hl, h⟩) β' p' hp' hl')
      exact ⟨(hV t h1 (by omega) β p hp hl).resolve_right hnf, hnf⟩
    obtain ⟨u, hu, hC⟩ := B.clean le_rfl hE
    exact ⟨u, hu.trans mT, .inl hC⟩
  · push Not at hx
    exact .inr hx

/-- **`SevenSeen.InsideEnds` for even `n ≥ 8` and stretches in which services come first**: `68 · size` epochs contain a time
at which the start is over.  The number of services in the stretch is not restricted. -/
theorem over_of_serviceFirst : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ServiceFirst r α c s T → ∃ u ≤ T, Over r α c u := by
  refine ⟨68, fun δ hδ w hn ho h2 r hr α c hF s T hE ⟨hS, hI⟩ hO => ?_⟩
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨m, E₁, E₂⟩ := epochs_add 25 (b := 43 * SevenStartEnds.size δ w.1) (epochs_fewer hE (by omega))
  have sm := epochs_le E₁
  rcases over_or_final hδ hr (by omega) ho h2 hF hS hI hO E₁ (epochs_le E₂) with h | hx
  · exact h
  · exact over_of_final hδ hn ho h2 hr hF E₂ (fun l t h1 => hS l t (sm.trans h1))
      (fun t h1 h3 => hI t (sm.trans h1) h3) hx

end SevenSeenService

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
