module

public import MobilityMatters.Survey.Separation.Async.SevenSeenOdd
public import MobilityMatters.Survey.Separation.Async.SevenSeenService

@[expose] public section

/-!
# Seventh revision for `separation/async`: stretches in which the leader sees a service, odd `n ≥ 7`

Hub task 7224, which continues 7211 (`Async/SevenSeenOdd.lean`) and follows 7209 (`Async/SevenSeenService.lean`, even `n`).
Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and
proof, pp. 186-189; the signals and the final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh
revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.
No survey row is booked.

**`SevenSeen.InsideEnds` stays OPEN**, also for odd `n ≥ 7`.  Proved is its conclusion for odd `n ≥ 7` and stretches in which
the services come before the final phase (`ServiceFirst`, a hypothesis), with `48 · size` epochs and any number of services.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: the same for odd `n ≥ 7`, services first | `SevenOddService.over_of_serviceFirst` | PROVED (CONDITIONAL: `n ≥ 7`, `n` odd, `ServiceFirst`, and the hypotheses `Seen`, `Inside` of `InsideEnds`) |
| ours: services and homecomings only, the start is over within 27 epochs | `SevenOddService.Busy.ends` | PROVED (CONDITIONAL: `Busy`, so odd `n ≥ 7`) |
| ours: the same in numbers, 26 epochs | `SevenOddService.Sys.ends` | PROVED (CONDITIONAL: `Sys`) |
| ours: final phases and homecomings only, `21 · size` epochs | `SevenOddService.over_of_raw` | PROVED (CONDITIONAL: `SevenSeenOdd.Raw`, so odd `n ≥ 7`; the argument of 7211) |
| ours: `NoService` gives `ServiceFirst` | `SevenOddService.serviceFirst_of_noService` | PROVED (CONDITIONAL: `Solo`, so odd `n ≥ 7`; `NoService`, `Seen`, `Inside`) |
| ours: the hypothesis of 7209 gives `ServiceFirst` | `SevenOddService.serviceFirst_of_even` | PROVED (CONDITIONAL: `SevenSeenService.ServiceFirst`) |
| ours: one *Look* of the leader in a homecoming | `SevenOddService.home_look` | PROVED, one *Look* |
| ours: one *Look* of a follower in a homecoming | `SevenOddService.home_stay` | PROVED, one *Look* |

All theorems about runs also ask for the setting of `InsideEnds`: an admitted run (`EAdmitted`), two colours, a start in a frame
(`IsFrame`).  The other hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`: each *Look* of a leader is in a sound view (a service or a final phase) or a homecoming, unless the
  break is complete.
* `SevenSeen.Inside`: place and target of the leader are less than `1/3` from the middle column, in units of the spacing.
* `ServiceFirst`: after a *Look* of the leader that sees a final phase, and after a last signal that moves a follower, the
  leader sees a final phase or a homecoming at each *Look*.  A view that is both a service and a final phase counts as final.

`Busy` is a stretch in which each *Look* of the leader is in a homecoming or sees a service and no final phase, and no last
signal moves a follower.  `Sys` is what `Busy` says in numbers (`Busy.sys`).  `SevenSeenOdd.Solo` is the setting with the one
leader named, `SevenSeenOdd.Raw` the same with final phases and homecomings only.

## What is new for odd `n`

`SevenSeenService.Sys` cannot be used: its `Geo.key` says that no two followers of a leader have the same distance to the base,
which is false for the columns `u` and `-u`, and for odd `n` a leader inside its base can see a homecoming.

1. **Legs** (`Leg`).  Between two *Looks* the leader is on a ray below `(0, Ξ)` or on the home line `Ξ + |p| / 4`.  A signal
   obeyed on a leg has a reading `Ξ'` with `Ξ ≤ Ξ' ≤ Ξ + 5/12`, and on the home line `Ξ' ≠ Ξ` (`Leg.circle`,
   `HomeLeg.no_right`).  If `Ξ' ≠ Ξ`, all other followers are `13/12` or more below `Ξ` (`Leg.wrong`).
2. **No homecoming** is seen while a follower is far below (`Leg.no_call`), and none after a service, places and targets
   (`no_call_of_half`): there the leader is not above the common row, in a homecoming it is.
3. **No follower on its row** (`Sys.none_right`, 12 epochs).  Rays go only to closest followers.  So a follower `c` that is not
   closest comes to rest, and its height is the reading of every service and the row of every homecoming.  If a service is seen,
   no homecoming comes back and all readings are the same.  If three epochs have only homecomings, all followers come to rest
   on the row, and the state is `Homing`.
4. The other cases are those of 7209: one follower on its row 9 epochs, two of them 4 epochs.

If the leader sees a service that is neither final nor a homecoming after 27 epochs, `ServiceFirst` makes the first 27 epochs
`Busy`.  If not, the argument of 7211 applies.

## What is left for `InsideEnds` (a flat list)

1. Odd `n ≥ 7`: `ServiceFirst` is not proved.  It **fails in the first epoch from planted states** with pending moves, by the
   search of task 7231 (`Async/SevenOddLate.lean`), so it cannot be proved from the shape of one state alone; it is enough to have
   it from some multiple of `size` epochs on.
2. `n = 5`: `Solo` asks for `n ≥ 7`.  The part on services needs only four followers with two distances (`geo_of`), but the final
   phase needs `SevenSeenOdd.Reads.spare`, a follower that is neither a caller nor `i`, and this needs `n ≥ 7`.
3. Even `n`: see `Async/SevenSeenService.lean`.

## Search for item 1: evidence, not a proof

**Correction (task 7231): the program of this search had a wrong rule.**  In it a follower stays if the final phase that it reads is not
legitimate; `Three.Reply` has this clause only for even `n`.  So what follows is about another program and is no evidence for ours.
The search with the right rule is described in `Async/SevenOddLate.lean`.  The theorems of this file are not touched.

An exact program (vectors over a basis of a real cyclotomic field), about 7 CPU-minutes, best first and not exhaustive, from
random planted states that a run need not reach; `(n, colours) = (5,2), (7,2), (7,3), (9,2)`.  A service after a final phase or
a last signal was found only in the first epoch (`n = 5` and `n = 7`), and never without a pending move of a follower at the final phase.
The fault for `n = 5` known from 7209 is the control.  The start of `SevenPhi.bad_run` has two leaders and is none for odd `n`.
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

namespace SevenOddService

open Settle (Cells facts_of)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenOdd (Solo Raw solo_of raw_of team_at not_wait not_out inner_of own_mid size_one size_two)
open SevenSeenService (On Seen1 View Obeyed OnLeg InHalf SeesFinal LastSignal halfOf mem_half sigA sigD below far
  row_at signal_at same_half serve_of serve_notLow lead_look foll_look view_of)
open SevenSeenService.Sys (split_epoch look_in)

/-! ## The leader and its followers as sequences of numbers -/

section numbers

/-- **The followers `H` of the one leader**, counted from the middle column: the signal point for `g` under `Ξ` is
`(a g, Ξ - d g)`, the row of `g` is `ρ g` below `Ξ`, and `κ g` is the distance of its column to the base.  Two followers may
have the same distance, so `SevenSeenService.Geo` does not hold; `far` says that not all distances are equal. -/
structure Geo {N : ℕ} (H : Finset (Fin N)) (a d ρ κ : Fin N → ℝ) : Prop where
  norm : ∀ g ∈ H, a g ^ 2 + d g ^ 2 = 1 / 9
  pos : ∀ g ∈ H, 0 < d g
  row : ∀ g ∈ H, 3 / 2 ≤ ρ g
  inj : ∀ g ∈ H, ∀ g' ∈ H, a g = a g' → d g = d g' → g = g'
  far : ∃ f ∈ H, ∃ c ∈ H, κ f < κ c

/-- **The places are a homecoming** to the row `X`, with the leader inside its base. -/
def Call {N : ℕ} (H : Finset (Fin N)) (h : Fin N → ℝ) (X p v : ℝ) : Prop :=
  (∀ g ∈ H, h g = X) ∧ p ≠ 0 ∧ |p| < 1 / 3 ∧ v = X + |p| / 4

/-- **The leader sees a homecoming** to `X` and gets the target `(p', v')` on its home line. -/
def Home {N : ℕ} (H : Finset (Fin N)) (h : Fin N → ℝ) (X p v p' v' : ℝ) : Prop :=
  Call H h X p v ∧ |p'| ≤ |p| ∧ 0 ≤ p * p' ∧ v' = X + |p'| / 4

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- **The events of the leader `q` and its followers** from time `s` to `T`: `h`, `z` are the heights of places and targets
of the followers, `(p, v)` and `(p', v')` place and target of the leader.  The leader sees a service or a homecoming. -/
structure Sys (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  step : ∀ t, s ≤ t → t < T →
    (r.Looks t q ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ (∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g) ∧
      ((∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))) ∨
        ∃ X, Home H (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)))) ∨
    (¬ r.Looks t q ∧ ∃ f ∈ H, r.Looks t f ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t ∧
      (∀ g ∈ H, h (t + 1) g = h t g ∧ (g ≠ f → ¬ r.Looks t g ∧ z (t + 1) g = z t g)) ∧
      (z (t + 1) f = h t f ∨ ∃ Ξ, Obeyed H a d ρ (h t) f Ξ (p t) (v t) (z (t + 1) f))) ∨
    (¬ r.Looks t q ∧ (∀ g ∈ H, ¬ r.Looks t g) ∧
      (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧ v (t + 1) = v t + β * (v' t - v t) ∧
        p' (t + 1) = p' t ∧ v' (t + 1) = v' t) ∧
      ∀ g ∈ H, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g)

section geo

variable {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h : Fin N → ℝ} {Ξ Ξ' X p v p' v' z' : ℝ}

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

/-- **At a signal point** under `Ξ` the leader is `1/3` away from `(0, Ξ)`, so every signal is read under `Ξ`. -/
theorem Geo.at_point (G : Geo H a d ρ κ) {g : Fin N} (hg : g ∈ H) {A D : ℝ} (h1 : On (a g) (d g) Ξ 1 p v) (hD : 0 < D)
    (hn : A ^ 2 + D ^ 2 = 1 / 9) (hp : p = A) (hv : v = Ξ' - D) : Ξ' = Ξ := by
  obtain ⟨e1, e2⟩ := h1
  have n1 := G.norm g hg
  have n2 := G.pos g hg
  have hA : A = a g := by linarith
  have : (D - d g) * (D + d g) = 0 := by rw [hA] at hn; linear_combination hn - n1
  rcases mul_eq_zero.1 this with k | k <;> linarith

theorem Geo.other (G : Geo H a d ρ κ) (f : Fin N) : ∃ c ∈ H, c ≠ f := by
  obtain ⟨g, hg, c, hc, hlt⟩ := G.far
  by_cases hgf : g = f
  · exact ⟨c, hc, by rintro rfl; rw [hgf] at hlt; exact lt_irrefl _ hlt⟩
  · exact ⟨g, hg, hgf⟩

/-- **The leader is on its home line** above `Ξ`, place and target, and no follower is above `Ξ`. -/
def HomeLeg (H : Finset (Fin N)) (h : Fin N → ℝ) (p v p' v' Ξ : ℝ) : Prop :=
  (∀ g ∈ H, h g ≤ Ξ) ∧ |p| < 1 / 3 ∧ v = Ξ + |p| / 4 ∧ |p'| ≤ |p| ∧ 0 ≤ p * p' ∧ v' = Ξ + |p'| / 4

/-- **A leg of the leader**: on a ray under `Ξ` or on the home line above `Ξ`. -/
def Leg (H : Finset (Fin N)) (a d ρ : Fin N → ℝ) (Q : Fin N → Prop) (h : Fin N → ℝ) (p v p' v' Ξ : ℝ) : Prop :=
  OnLeg H a d ρ Q h p v p' v' Ξ ∨ HomeLeg H h p v p' v' Ξ

variable {Q : Fin N → Prop}

theorem Home.leg (hH : Home H h X p v p' v') : HomeLeg H h p v p' v' X :=
  ⟨fun g hg => (hH.1.1 g hg).le, hH.1.2.2.1, hH.1.2.2.2, hH.2.1, hH.2.2.1, hH.2.2.2⟩

theorem leg_of_view (G : Geo H a d ρ κ) (V : View H a d ρ κ h Ξ p v p' v')
    (hQ : ∀ g ∈ H, (∀ g' ∈ H, κ g' < κ g → h g' = Ξ - ρ g') → Q g) : OnLeg H a d ρ Q h p v p' v' Ξ := by
  obtain ⟨V1, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, c2, c3⟩ := V
  exact ⟨fun f hf => (V1 f hf).le (G.row f hf), g, hg, s, s', s0, s1, s0', s1', e1, e2, fun hh => (c2 hh).le, fun hh => hQ g hg (c3 hh)⟩

theorem ray_band (G : Geo H a d ρ κ) (L : OnLeg H a d ρ Q h p v p' v' Ξ) : v ≤ Ξ ∧ Ξ - 1 / 3 ≤ v := by
  obtain ⟨-, g, hg, s, -, s0, s1, -, -, e1, -⟩ := L
  exact G.band hg s0 s1 e1

theorem Leg.le (L : Leg H a d ρ Q h p v p' v' Ξ) : ∀ g ∈ H, h g ≤ Ξ := L.elim And.left And.left

/-- On a leg the leader is at most `1/12` above and `1/3` below `Ξ`. -/
theorem Leg.band (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) : v ≤ Ξ + 1 / 12 ∧ Ξ - 1 / 3 ≤ v := by
  rcases L with L | ⟨-, h1, h2, -⟩
  · have := ray_band G L
    constructor <;> linarith
  · have := abs_nonneg p
    constructor <;> linarith

/-- **The circle**: a signal obeyed on a leg under `Ξ` is read under some `Ξ'` with `Ξ ≤ Ξ' ≤ Ξ + 5/12`; on the home line `Ξ'` is
not `Ξ`. -/
theorem Leg.circle (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {A D : ℝ} (hD : 0 < D)
    (hn : A ^ 2 + D ^ 2 = 1 / 9) (hp : p = A) (hv : v = Ξ' - D) :
    Ξ ≤ Ξ' ∧ Ξ' ≤ Ξ + 5 / 12 ∧ (Ξ' = Ξ → OnLeg H a d ρ Q h p v p' v' Ξ) := by
  rcases L with L | ⟨-, h1, h2, -⟩
  · obtain ⟨-, g, hg, s, -, s0, s1, -, -, e1, -⟩ := id L
    obtain ⟨c1, c2, -⟩ := G.circle hg s0 s1 e1 hD hn hp hv
    exact ⟨c1, by linarith, fun _ => L⟩
  · have := abs_nonneg p
    have : D ≤ 1 / 3 := by nlinarith [sq_nonneg A]
    exact ⟨by linarith, by linarith, fun e' => by exfalso; linarith⟩

/-- The next reading of a service is near. -/
theorem Leg.gap (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {g : Fin N} (hg : g ∈ H) {s : ℝ} (s0 : 0 ≤ s)
    (s1 : s ≤ 1) (h1 : On (a g) (d g) Ξ' s p v) : Ξ ≤ Ξ' + 1 / 3 ∧ Ξ' ≤ Ξ + 5 / 12 := by
  have b1 := G.band hg s0 s1 h1
  have b2 := L.band G
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

theorem Leg.gap' (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {x y : ℝ} (V : View H a d ρ κ h Ξ' p v x y) :
    Ξ ≤ Ξ' + 1 / 3 ∧ Ξ' ≤ Ξ + 5 / 12 := by
  obtain ⟨-, g, hg, s, -, s0, s1, -, -, e1, -⟩ := V
  exact L.gap G hg s0 s1 e1

theorem Call.band (hC : Call H h X p v) : X < v ∧ v < X + 1 / 12 := by
  obtain ⟨-, h1, h2, h3⟩ := hC
  have := abs_pos.2 h1
  constructor <;> linarith

/-- **No homecoming while a follower is far below.** -/
theorem Leg.no_call (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {c : Fin N} (hc : c ∈ H) (hr : h c ≤ Ξ - 1 / 2)
    (hC : Call H h X p v) : False := by
  have b1 := L.band G
  have b2 := hC.band
  have := hC.1 c hc
  linarith [b1.2, b2.2]

/-- **Who is on its row is seen there at the next *Look***. -/
theorem Leg.keeps (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {x y : ℝ} (V : View H a d ρ κ h Ξ' p v x y)
    {c : Fin N} (hc : c ∈ H) (hr : h c ≤ Ξ - ρ c) : h c = Ξ' - ρ c := by
  have h1 := L.gap' G V
  have h2 := G.row c hc
  rcases V.1 c hc with h | h | ⟨h3, -, h4, h5⟩
  · linarith [h1.1]
  · exact h
  · have := (L.circle G (G.pos c hc) (G.norm c hc) (by rw [h4, one_mul]) (by rw [h5, one_mul])).1
    linarith

/-- **A signal under the reading of the leg** is for the follower of the ray, and the leader holds it. -/
theorem Leg.right (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {f : Fin N}
    (O : Obeyed H a d ρ h f Ξ p v z') : Q f ∧ Ξ - ρ f ≤ z' ∧ z' ≤ h f ∧ h f ≤ Ξ ∧
      (z' = h f ∨ (On (a f) (d f) Ξ 1 p v ∧ On (a f) (d f) Ξ 1 p' v')) := by
  obtain ⟨A, D, W, hD, hn, hp, hv, -, hd, hf, z1, z2⟩ := O
  obtain ⟨-, g, hg, s, s', s0, s1, s0', s1', e1, e2, c, hQ⟩ := (L.circle G hD hn hp hv).2.2 rfl
  obtain ⟨hs, ha, hd'⟩ := (G.circle hg s0 s1 e1 hD hn hp hv).2.2 rfl
  obtain ⟨rfl, rfl⟩ := hd g hg ha hd'
  subst hs
  refine ⟨hQ (.inl one_pos), z1, z2, hf, ?_⟩
  rcases s1'.eq_or_lt with rfl | hlt
  · exact .inr ⟨e1, e2⟩
  · exact .inl (le_antisymm z2 ((c hlt).trans z1))

/-- On the home line no signal has the reading of the leg. -/
theorem HomeLeg.no_right (L : HomeLeg H h p v p' v' Ξ) {f : Fin N} (O : Obeyed H a d ρ h f Ξ p v z') : False := by
  obtain ⟨A, D, W, hD, -, -, hv, -⟩ := O
  have := abs_nonneg p
  linarith [L.2.2.1]

/-- **A signal under any other reading**: all other followers are far below `Ξ`. -/
theorem Leg.wrong (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {f : Fin N}
    (O : Obeyed H a d ρ h f Ξ' p v z') : Ξ ≤ Ξ' ∧ (Ξ' ≠ Ξ → ∀ g ∈ H, g ≠ f → h g ≤ Ξ - 13 / 12 ∧ h g = Ξ' - ρ g) := by
  obtain ⟨A, D, W, hD, hn, hp, hv, ho, -⟩ := O
  obtain ⟨c1, c2, -⟩ := L.circle G hD hn hp hv
  refine ⟨c1, fun hne k hk hkf => ?_⟩
  have h1 := lt_of_le_of_ne c1 (Ne.symm hne)
  have h2 := L.le k hk
  have h3 := G.row k hk
  rcases ho k hk hkf with h | h
  · linarith
  · exact ⟨by linarith, h⟩

/-- If another follower is on its row, its height gives the reading of a signal. -/
theorem Leg.reads (G : Geo H a d ρ κ) (L : Leg H a d ρ Q h p v p' v' Ξ) {f c : Fin N}
    (O : Obeyed H a d ρ h f Ξ' p v z') (hc : c ∈ H) (hcf : c ≠ f) (hr : h c ≤ Ξ - ρ c) : Ξ' = h c + ρ c ∧ Ξ' = Ξ := by
  have h1 := (L.wrong G O).1
  obtain ⟨A, D, W, -, -, -, -, ho, -⟩ := O
  have h3 := G.row c hc
  rcases ho c hc hcf with h | h
  · linarith
  · exact ⟨by linarith, by linarith⟩

/-- **The leader holds the signal point** of `c` under `Y`, place and target, and `c` is far below `Y`. -/
def Held (a d h : Fin N → ℝ) (c : Fin N) (Y p v p' v' : ℝ) : Prop :=
  On (a c) (d c) Y 1 p v ∧ On (a c) (d c) Y 1 p' v' ∧ h c ≤ Y - 3 / 4

/-- **A *Look* at the signal point of `c`**, if `c` is far below and not seen on its row: the same reading, and the leader stays. -/
theorem held_of_view (G : Geo H a d ρ κ) {c : Fin N} (hc : c ∈ H) {Y x y : ℝ} (e : On (a c) (d c) Y 1 p v) (hl : h c ≤ Y - 3 / 4)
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

/-- While the leader holds a signal point it sees no homecoming. -/
theorem Held.no_call (G : Geo H a d ρ κ) {c : Fin N} (hc : c ∈ H) {Y : ℝ} (I : Held a d h c Y p v p' v')
    (hC : Call H h X p v) : False := by
  have b1 := G.band hc zero_le_one le_rfl I.1
  have := hC.1 c hc
  linarith [b1.2, hC.band.2, I.2.2]

/-- A service of places and targets is a leg. -/
theorem half_leg (G : Geo H a d ρ κ) {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ) :
    Leg H a d ρ (fun _ => True) h p v p' v' Ξ := by
  obtain ⟨I1, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, c2, -⟩ := I
  refine .inl ⟨fun f hf => ?_, g, hg, s, s', s0, s1, s0', s1', e1, e2, fun hh => (c2 hh).le, fun _ => trivial⟩
  have := G.row f hf
  rcases I1 f hf with ⟨-, h | h⟩ | h
  · exact h.le
  · linarith
  · exact h.2.2.1

/-- The leader is at the signal point of a follower, or all followers wait on `Ξ` or on their rows. -/
theorem rest_of_half {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ) :
    (∃ g ∈ H, On (a g) (d g) Ξ 1 p v) ∨ ∀ c ∈ H, h c = Ξ ∨ h c = Ξ - ρ c := by
  by_cases hx : ∃ g ∈ H, On (a g) (d g) Ξ 1 p v
  · exact .inl hx
  · refine .inr fun c hc => ?_
    rcases I.1 c hc with h | h
    · exact h.2
    · exact absurd ⟨c, hc, h.2.2.2.1⟩ hx

/-- **After a service no homecoming comes back**: the leader is below the common row of the followers. -/
theorem no_call_of_half (G : Geo H a d ρ κ) {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ)
    (hC : Call H h X p v) : False := by
  have hb : v ≤ Ξ ∧ Ξ - 1 / 3 ≤ v := by
    obtain ⟨-, g, hg, s, -, s0, s1, -, -, e1, -⟩ := I
    exact G.band hg s0 s1 e1
  have hv := hC.band
  obtain ⟨c, hc, h2⟩ : ∃ c ∈ H, h c = Ξ ∨ h c = Ξ - ρ c := by
    rcases rest_of_half I with ⟨f, hf, h1⟩ | hr
    · obtain ⟨c, hc, c1⟩ := G.other f
      rcases I.1 c hc with h | h
      · exact ⟨c, hc, h.2⟩
      · exact absurd (G.ray hc hf one_pos zero_le_one h.2.2.2.1 h1).2 c1
    · obtain ⟨c, hc, -⟩ := G.far
      exact ⟨c, hc, hr c hc⟩
  have h1 := hC.1 c hc
  have h3 := G.row c hc
  rcases h2 with h2 | h2 <;> linarith [hb.1, hb.2, hv.1, hv.2]

/-- **A half in a service has one reading.** -/
theorem reading_of_half (G : Geo H a d ρ κ) {z : Fin N → ℝ} (I : InHalf H a d ρ κ h z p v p' v' Ξ)
    (V : ∀ g ∈ H, Seen1 (a g) (d g) (ρ g) Ξ' (h g) p v) (R : ∃ g ∈ H, ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ On (a g) (d g) Ξ' s p v) :
    Ξ' = Ξ := by
  obtain ⟨g, hg, s, s0, s1, e1⟩ := R
  obtain ⟨b1, b2⟩ := (half_leg G I).gap G hg s0 s1 e1
  have fin : ∀ c ∈ H, (h c = Ξ ∨ h c = Ξ - ρ c) → (h c = Ξ' ∨ h c = Ξ' - ρ c) → Ξ' = Ξ := fun c hc h1 h2 => by
    have := G.row c hc
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  rcases rest_of_half I with ⟨f, hf, h1⟩ | hr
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
theorem half_of_view (G : Geo H a d ρ κ) {z : Fin N → ℝ} {p₀ v₀ : ℝ} (V : View H a d ρ κ h Ξ p v p' v')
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

/-! ## The followers and the leader in a run -/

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

/-- **A ray goes on** until the next *Look* of the leader. -/
theorem ray_step {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hd : ∀ g ∈ H, z t g ≤ h t g) (hq : ¬ r.Looks t q)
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
  · obtain ⟨J1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c, hQ⟩ := leg_of_view S.geo V hQ
    rw [d1, d2]
    exact ⟨⟨fun f hf => by rw [(hh f hf).1]; exact J1 f hf, g, hg, σ, σ', s0, s1, s0', s1', e1, e2,
      by rw [(hh g hg).1]; exact c, hQ⟩, fun g hg => (hh g hg).1⟩
  · exact absurd hq hq'
  · exact absurd hq hq'

/-- **On the home line the leader goes on** until its next *Look*. -/
theorem home_step {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hd : ∀ g ∈ H, z t g ≤ h t g) (hq : ¬ r.Looks t q)
    (L : HomeLeg H (h t) (p t) (v t) (p' t) (v' t) Ξ) :
    HomeLeg H (h (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) Ξ := by
  have hl := S.low h1 h2 hd
  obtain ⟨L1, a1, a2, a3, a4, a5⟩ := L
  refine ⟨fun f hf => (hl f hf).trans (L1 f hf), ?_⟩
  rcases S.step t h1 h2 with ⟨hq', -⟩ | ⟨-, f, hf, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, b0, b1, d1, d2, d3, d4⟩, -⟩
  · exact absurd hq' hq
  · rw [d1, d2, d3, d4]; exact ⟨a1, a2, a3, a4, a5⟩
  · have hm := SevenOver.offs_mix (b := 0) (u := p t) (v := p' t) (fun _ => a4) b0 b1
    simp only [offs, ite_true] at hm
    rw [d1, d2, d3, d4, hm]
    refine ⟨by nlinarith, by rw [a2, a5]; ring, by nlinarith, ?_, a5⟩
    have e : (p t + β * (p' t - p t)) * p' t = (1 - β) * (p t * p' t) + β * p' t ^ 2 := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) a4) (mul_nonneg b0 (sq_nonneg _))

/-- **A leg goes on** until the next *Look* of the leader. -/
theorem leg_step {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hd : ∀ g ∈ H, z t g ≤ h t g) (hq : ¬ r.Looks t q)
    (L : Leg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Ξ) :
    Leg H a d ρ Q (h (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) Ξ :=
  L.imp (S.ray_step h1 h2 hd hq) (S.home_step h1 h2 hd hq)

theorem view_ex {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t q) :
    (∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))) ∨
      ∃ X, Home H (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)) := by
  rcases S.step t h1 h2 with ⟨-, -, -, -, V⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
  · exact V
  · exact absurd hq hq'
  · exact absurd hq hq'

/-- After a *Look* in a homecoming the leader is on the home line. -/
theorem home_leg {t : ℕ} {X : ℝ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t q)
    (hH : Home H (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1))) :
    HomeLeg H (h (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) X := by
  rcases S.step t h1 h2 with ⟨-, d1, d2, hh, -⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
  · obtain ⟨a0, a1⟩ := hH.leg
    rw [d1, d2]
    exact ⟨fun g hg => by rw [(hh g hg).1]; exact a0 g hg, a1⟩
  · exact absurd hq hq'
  · exact absurd hq hq'

/-- **A half in a service stays in it**, with one reading for ever. -/
theorem half_step {t : ℕ} (h1 : s ≤ t) (h2 : t < T)
    (I : InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) Ξ) :
    InHalf H a d ρ κ (h (t + 1)) (z (t + 1)) (p (t + 1)) (v (t + 1)) (p' (t + 1)) (v' (t + 1)) Ξ := by
  have G := S.geo
  have L := half_leg G I
  -- the parts depend only on the values at the followers of the half
  have same : ∀ {x x' y y' : Fin w.1.n → ℝ} {p v p' v' : ℝ}, (∀ g ∈ H, x' g = x g ∧ y' g = y g) →
      InHalf H a d ρ κ x y p v p' v' Ξ → InHalf H a d ρ κ x' y' p v p' v' Ξ := by
    rintro x x' y y' p v p' v' e ⟨J1, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, c1, c2, c3⟩
    exact ⟨fun f hf => by rw [(e f hf).1, (e f hf).2]; exact J1 f hf, g, hg, σ, σ', s0, s1, s0', s1', e1, e2,
      by rw [(e g hg).1]; exact c1, by rw [(e g hg).1]; exact c2, fun hh f hf hlt => by rw [(e f hf).1]; exact c3 hh f hf hlt⟩
  rcases S.step t h1 h2 with ⟨-, d1, d2, hh, hV⟩ | ⟨-, f, hf, -, d1, d2, d3, d4, hh, hz⟩ |
    ⟨-, -, ⟨β, b0, b1, d1, d2, d3, d4⟩, hh⟩
  · -- a *Look* of the leader, which is no homecoming
    obtain ⟨Ξ', V⟩ := hV.resolve_right fun ⟨_, hX⟩ => no_call_of_half G I hX.1
    obtain rfl : Ξ' = Ξ := by
      obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := id V
      exact reading_of_half G I V1 ⟨g, hg, σ, s0, s1, e1⟩
    rw [d1, d2]
    exact same hh (half_of_view G V fun g hg => (I.1 g hg).imp And.left fun h => ⟨h.1, h.2.1, h.2.2.2⟩)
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
        rcases rest_of_half I with ⟨g, hg, h1⟩ | hr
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

variable (hd : ∀ t, s ≤ t → t ≤ T → ∀ g ∈ H, z t g ≤ h t g)

include hd

/-- **One reading for three epochs is enough**: if from `u` to `m` no view is a homecoming
and all views and all signals have the reading `X`, then the
half is in a service under `X` at time `m`. -/
theorem half_of_const {u m : ℕ} {X : ℝ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.EpochsBetween 3 u m)
    (cV : ∀ t, u ≤ t → t < m → r.Looks t q → ∀ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)) → Ξ = X)
    (cH : ∀ t, u ≤ t → t < m → r.Looks t q → ∀ X, ¬ Call H (h t) X (p t) (v t))
    (cO : ∀ t, u ≤ t → t < m → ∀ f ∈ H, r.Looks t f → ∀ Ξ x, Obeyed H a d ρ (h t) f Ξ (p t) (v t) x → Ξ = X) :
    InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X := by
  have G := S.geo
  obtain ⟨u1, E1, hE, l1⟩ := split_epoch hE
  obtain ⟨u2, E2, hE, l2⟩ := split_epoch hE
  obtain ⟨u3, E3, hE, l3⟩ := split_epoch hE
  have a1 := E1.1
  have a2 := E2.1
  have a3 := E3.1
  have leg : ∀ t, u1 ≤ t → t ≤ m → Leg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) X :=
    SevenSeenOver.settle E1 q l1 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V⟩ := (S.view_ex (by omega) (by omega) hq).resolve_right fun ⟨X, hX⟩ => cH t b1 b2 hq X hX.1
        obtain rfl := cV t b1 b2 hq _ V
        exact .inl (S.view_leg (by omega) (by omega) hq V fun _ _ _ => trivial).1
      · exact S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq (hP.resolve_right hq)
  -- every pending follower is held
  have held : ∀ g ∈ H, ∀ t, u2 ≤ t → t ≤ m → z t g = h t g ∨ (X - ρ g ≤ z t g ∧ z t g ≤ h t g ∧
      On (a g) (d g) X 1 (p t) (v t) ∧ On (a g) (d g) X 1 (p' t) (v' t)) := by
    intro g hg
    refine SevenSeenOver.settle E2 g l2 fun t b1 b2 hP => ?_
    rcases S.step t (by omega) (by omega) with ⟨hq, d1, d2, hh, hV⟩ | ⟨-, f, hf, hl, d1, d2, d3, d4, hh, hz⟩ |
      ⟨-, hn, ⟨β, b0, b1, d1, d2, d3, d4⟩, hh⟩
    · obtain ⟨Ξ, V⟩ := hV.resolve_right fun ⟨X, hX⟩ => cH t (by omega) b2 hq X hX.1
      have hP := hP.resolve_right fun hx => S.out (looks_same hx hq ▸ hg)
      obtain rfl := cV t (by omega) b2 hq _ V
      have := (half_of_view G V (z := fun k => if k = g then z t g else h t k) (p₀ := p' t) (v₀ := v' t) fun k hk => by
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
  · rcases S.step t (by omega) (by omega) with ⟨-, d1, d2, hh, hV⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
    · obtain ⟨Ξ, V⟩ := hV.resolve_right fun ⟨X, hX⟩ => cH t (by omega) b2 hq X hX.1
      obtain rfl := cV t (by omega) b2 hq _ V
      have := half_of_view G V fun g hg => held g hg t b1 b2.le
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
  have nc := fun X => I.no_call (X := X) S.geo hc
  obtain ⟨e1, e2, e3⟩ := I
  rcases S.step t h1 h2 with ⟨hq, d1, d2, -, hV⟩ | ⟨-, f, -, -, d1, d2, d3, d4, -⟩ | ⟨-, -, ⟨β, -, -, d1, d2, d3, d4⟩, -⟩
  · obtain ⟨Y', V⟩ := hV.resolve_right fun ⟨X, hX⟩ => nc X hX.1
    exact ⟨by rw [d1, d2]; exact e1, (held_of_view S.geo hc e1 e3 V (hno hq Y' V)).2, hl⟩
  · exact ⟨by rw [d1, d2]; exact e1, by rw [d3, d4]; exact e2, hl⟩
  · have p1 : p (t + 1) = p t := by rw [d1, e1.1, e2.1]; ring
    have p2 : v (t + 1) = v t := by rw [d2, e1.2, e2.2]; ring
    exact ⟨by rw [p1, p2]; exact e1, by rw [d3, d4]; exact e2, hl⟩

/-- **A signal under another reading than that of the leg**: within the four epochs from `u` to `m` the leader sees any other
follower `c` on its row, or there is a service, places and targets, at time `m`. -/
theorem wrong_next {t u m : ℕ} {f c : Fin w.1.n} {Ξ' x : ℝ} (h1 : s ≤ t) (hm : m ≤ T) (tu : t < u) (hE : r.EpochsBetween 4 u m)
    (L : Leg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Ξ) (hq : ¬ r.Looks t q) (hc : c ∈ H) (hcf : c ≠ f)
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
  have inv : ∀ t', t + 1 ≤ t' → t' ≤ m → (Leg H a d ρ Q (h t') (p t') (v t') (p' t') (v' t') Ξ ∧ h t' c ≤ Ξ - 13 / 12 ∧ t' ≤ t₀) ∨
      ∃ Y, Held a d (h t') c Y (p t') (v t') (p' t') (v' t') := by
    refine run (.inl ⟨S.leg_step h1 (by omega) (hd t h1 (by omega)) hq L,
      (S.low h1 (by omega) (hd t h1 (by omega)) c hc).trans W, by omega⟩) fun t' a1 a2 hP => ?_
    have hdt := hd t' (by omega) (by omega)
    have hlow := S.low (by omega) (by omega) hdt c hc
    rcases hP with ⟨L', W', a3⟩ | ⟨Y, I⟩
    · by_cases hq' : r.Looks t' q
      · right
        obtain ⟨Y, V⟩ := (S.view_ex (by omega) (by omega) hq').resolve_right fun ⟨X, hX⟩ =>
          L'.no_call G hc (by linarith) hX.1
        have g1 := L'.gap' G V
        have hr := hno t' (by omega) a2 hq' Y V
        have hY : On (a c) (d c) Y 1 (p t') (v t') := by
          rcases V.1 c hc with h | h | h
          · linarith [g1.1]
          · exact absurd h hr
          · exact h.2.2
        have hlo : h t' c ≤ Y - 3 / 4 := by linarith [g1.1]
        have e2 := (held_of_view G hc hY hlo V hr).2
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
  refine ⟨Y, S.half_of_const hd (by omega) hm E3 (fun t' a1 a2 hl' Y' V => ?_)
    (fun t' a1 a2 _ X hX => (hold t' a1 a2.le).no_call G hc hX) fun t' a1 a2 f' _ _ Y' x' O' => ?_⟩
  · obtain ⟨e1, -, e3⟩ := hold t' a1 a2.le
    exact (held_of_view G hc e1 e3 V (hno t' (by omega) a2 hl' Y' V)).1
  · obtain ⟨A, D, W', hD, hn, hp, hv, -⟩ := O'
    exact G.at_point hc (hold t' a1 a2.le).1 hD hn hp hv

/-- Followers that are on their rows at a *Look* are seen there at all later ones. -/
theorem rows_stay {C : Fin w.1.n → Prop} (hC : ∀ c, C c → c ∈ H) (hne : ∃ c, C c) {u : ℕ} (hu : s ≤ u)
    (h0 : ∃ Ξ, Leg H a d ρ (fun _ => True) (h u) (p u) (v u) (p' u) (v' u) Ξ ∧ ∀ c, C c → h u c ≤ Ξ - ρ c) :
    ∀ t, u ≤ t → t ≤ T → ∃ Ξ, Leg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Ξ ∧
      ∀ c, C c → h t c ≤ Ξ - ρ c := by
  have G := S.geo
  refine run h0 fun t a1 a2 ⟨Ξ, L, hc⟩ => ?_
  by_cases hq : r.Looks t q
  · obtain ⟨Y, V⟩ := (S.view_ex (by omega) a2 hq).resolve_right fun ⟨X, hX⟩ => by
      obtain ⟨c, hcc⟩ := hne
      exact L.no_call G (hC c hcc) (by linarith [hc c hcc, G.row c (hC c hcc)]) hX.1
    obtain ⟨L', hh⟩ := S.view_leg (Q := fun _ => True) (by omega) a2 hq V fun _ _ _ => trivial
    exact ⟨Y, .inl L', fun c hcc => by rw [hh c (hC c hcc)]; exact (L.keeps G V (hC c hcc) (hc c hcc)).le⟩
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
    (h0 : ∃ Ξ, Leg H a d ρ (fun _ => True) (h u) (p u) (v u) (p' u) (v' u) Ξ ∧ ∀ k, (k = c ∨ k = c') → h u k ≤ Ξ - ρ k) :
    ∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X := by
  have G := S.geo
  have hC : ∀ k, (k = c ∨ k = c') → k ∈ H := by rintro k (rfl | rfl) <;> assumption
  have R := S.rows_stay hd hC ⟨c, .inl rfl⟩ hu h0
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
  have calls : ∀ t, u ≤ t → t < m → ∀ X, ¬ Call H (h t) X (p t) (v t) := fun t a1 a2 X hX => by
    obtain ⟨Y, L, hY⟩ := R t a1 (by omega)
    exact L.no_call G hc (by linarith [hY c (.inl rfl), G.row c hc]) hX
  have eq : h u1 c + ρ c = h u1 c' + ρ c' := by
    obtain ⟨u2, E2, -, l2⟩ := split_epoch hE
    obtain ⟨t, b1, b2, hl⟩ := look_in E2 q
    obtain ⟨Y, V⟩ := (S.view_ex (by omega) (by omega) hl).resolve_right fun ⟨X, hX⟩ => calls t (by omega) (by omega) X hX.1
    obtain ⟨x1, x2⟩ := views t b1 (by omega) _ _ _ V
    exact x1.symm.trans x2
  refine ⟨h u1 c + ρ c, S.half_of_const hd (by omega) hm hE (fun t a1 a2 _ Ξ V => (views t a1 a2 Ξ _ _ V).1)
    (fun t a1 a2 _ => calls t (by omega) a2)
    fun t a1 a2 f hf _ Ξ x O => ?_⟩
  by_cases hcf : c = f
  · have := reads t (by omega) (by omega) f Ξ x O c' (.inr rfl) (fun e => hne (hcf.trans e.symm))
    rw [this, (rc' t a1 a2.le).2, eq]
  · have := reads t (by omega) (by omega) f Ξ x O c (.inl rfl) hcf
    rw [this, (rc t a1 a2.le).2]

/-- **One follower on its row**: within nine epochs the half is in a service, or a second one is seen on its row. -/
theorem one_right {c : Fin w.1.n} (hc : c ∈ H) {u m : ℕ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.EpochsBetween 9 u m)
    (h0 : ∃ Ξ, Leg H a d ρ (fun _ => True) (h u) (p u) (v u) (p' u) (v' u) Ξ ∧ h u c ≤ Ξ - ρ c) :
    (∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X) ∨
      ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧ ∃ g ∈ H, g ≠ c ∧ h t g = Y - ρ g := by
  have G := S.geo
  by_cases hno : ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧
      ∃ g ∈ H, g ≠ c ∧ h t g = Y - ρ g
  · exact .inr hno
  left
  have R := S.rows_stay hd (C := fun k => k = c) (fun k hk => hk ▸ hc) ⟨c, rfl⟩ hu
    (by obtain ⟨Ξ, L, h⟩ := h0; exact ⟨Ξ, L, fun k hk => hk ▸ h⟩)
  obtain ⟨n1, E5, E6⟩ := epochs_add 5 (b := 4) hE
  have nm := epochs_le E6
  obtain ⟨u1, E1, E5, l1⟩ := split_epoch E5
  obtain ⟨u2, E2, E3, l2⟩ := split_epoch E5
  have uu := E1.1
  have uu' := E2.1
  -- a signal for `c` has the reading of the leg, or the half is in a service at time `m`
  by_cases hw : ∃ t Ξ Y x, u ≤ t ∧ t < n1 ∧ ¬ r.Looks t q ∧ Leg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Y ∧
      Obeyed H a d ρ (h t) c Ξ (p t) (v t) x ∧ Ξ ≠ Y
  · obtain ⟨t, Ξ, Y, x, a1, a2, hq, L, O, hne⟩ := hw
    obtain ⟨g, hg, hgc⟩ := G.other c
    rcases S.wrong_next hd (by omega) hm a2 E6 L hq hg hgc O hne with h | ⟨t', b1, b2, hl, Y', V, h⟩
    · exact h
    · exact absurd ⟨t', by omega, b2, hl, Y', V, g, hg, hgc, h⟩ hno
  have own : ∀ t, u ≤ t → t < n1 → ∀ Ξ Y x, ¬ r.Looks t q → Leg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) Y →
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
  have calls : ∀ t, u ≤ t → t < n1 → ∀ X, ¬ Call H (h t) X (p t) (v t) := fun t a1 a2 X hX => by
    obtain ⟨Y, L, hY⟩ := R t a1 (by omega)
    exact L.no_call G hc (by linarith [hY c rfl, G.row c hc]) hX
  have leg : ∀ t, u2 ≤ t → t ≤ n1 → Leg H a d ρ (fun _ => True) (h t) (p t) (v t) (p' t) (v' t) (h u1 c + ρ c) :=
    SevenSeenOver.settle E2 q l2 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V⟩ := (S.view_ex (by omega) (by omega) hq).resolve_right fun ⟨X, hX⟩ => calls t (by omega) b2 X hX.1
        rw [← views t b1 b2 _ _ _ V]
        exact .inl (S.view_leg (by omega) (by omega) hq V fun _ _ _ => trivial).1
      · exact S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq (hP.resolve_right hq)
  have I := S.half_of_const hd (by omega) (show n1 ≤ T by omega) E3 (fun t a1 a2 _ Ξ V => views t (by omega) a2 Ξ _ _ V)
    (fun t a1 a2 _ => calls t (by omega) a2)
    fun t a1 a2 f hf hl Ξ x O => ?_
  · exact ⟨_, run (P := fun t => InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) _) I
      (fun t a1 a2 J => S.half_step (by omega) (by omega) J) m (by omega) le_rfl⟩
  · have hq : ¬ r.Looks t q := fun hx => S.out (looks_same hl hx ▸ hf)
    by_cases hcf : c = f
    · subst hcf; exact own t (by omega) a2 _ _ x hq (leg t a1 a2.le) O
    · obtain ⟨Y, L, hY⟩ := R t (by omega) (by omega)
      rw [(L.reads G O hc hcf (hY c rfl)).1, (rc t (by omega) a2.le).2]

/-- **No follower on its row**: within twelve epochs there is a service, places and targets, or a follower is seen on its row,
or the leader sees a homecoming that no pending target spoils. -/
theorem none_right {u m : ℕ} (hu : s ≤ u) (hm : m ≤ T) (hE : r.EpochsBetween 12 u m) :
    (∃ X, InHalf H a d ρ κ (h m) (z m) (p m) (v m) (p' m) (v' m) X) ∨
      (∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧
        ∃ g ∈ H, h t g = Y - ρ g) ∨
      ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ X, Home H (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧ ∀ g ∈ H, z t g = h t g := by
  have G := S.geo
  by_cases hno : ∃ t, u ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ Y, View H a d ρ κ (h t) Y (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧
        ∃ g ∈ H, h t g = Y - ρ g
  · exact .inr (.inl hno)
  -- the closest followers; `c` is none of them
  obtain ⟨Q, hQd⟩ : ∃ Q : Fin w.1.n → Prop, Q = fun g => ∀ g' ∈ H, κ g ≤ κ g' := ⟨_, rfl⟩
  obtain ⟨f₁, hf₁, c, hc, hlt⟩ := G.far
  have hcQ : ¬ Q c := fun h => by rw [hQd] at h; exact absurd (h f₁ hf₁) (not_le.2 hlt)
  have near : ∀ t Ξ, u ≤ t → t < m → r.Looks t q → View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)) →
      ∀ g ∈ H, (∀ g' ∈ H, κ g' < κ g → h t g' = Ξ - ρ g') → Q g := fun t Ξ a1 a2 hl V g hg hx => by
    rw [hQd]; intro g' hg'
    by_contra hlt'
    exact hno ⟨t, a1, a2, hl, Ξ, V, g', hg', hx g' hg' (not_le.1 hlt')⟩
  obtain ⟨n1, E6, E7⟩ := epochs_add 8 (b := 4) hE
  obtain ⟨u1, E1, E6, l1⟩ := split_epoch E6
  obtain ⟨u2, E2, E6, l2⟩ := split_epoch E6
  obtain ⟨w1, F1, E6, j1⟩ := split_epoch E6
  obtain ⟨w2, F2, E6, j2⟩ := split_epoch E6
  obtain ⟨w3, F3, E6, j3⟩ := split_epoch E6
  have k1 := E1.1
  have k2 := E2.1
  have i1 := F1.1
  have i2 := F2.1
  have i3 := F3.1
  have k7 := epochs_le E7
  -- all rays go to the closest followers
  have legs : ∀ t, u1 ≤ t → t ≤ n1 → ∃ Ξ, Leg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Ξ :=
    SevenSeenOver.settle E1 q l1 fun t b1 b2 hP => by
      by_cases hq : r.Looks t q
      · rcases S.view_ex (by omega) (by omega) hq with ⟨Ξ, V⟩ | ⟨X, hX⟩
        · exact ⟨Ξ, .inl (S.view_leg (by omega) (by omega) hq V (near t Ξ b1 (by omega) hq V)).1⟩
        · exact ⟨X, .inr (S.home_leg (by omega) (by omega) hq hX)⟩
      · obtain ⟨Ξ, L⟩ := hP.resolve_right hq
        exact ⟨Ξ, S.leg_step (by omega) (by omega) (hd t (by omega) (by omega)) hq L⟩
  by_cases hw : ∃ t f Ξ Y x, u1 ≤ t ∧ t < n1 ∧ ¬ r.Looks t q ∧ Leg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Y ∧
      Obeyed H a d ρ (h t) f Ξ (p t) (v t) x ∧ Ξ ≠ Y
  · obtain ⟨t, f, Ξ, Y, x, a1, a2, hq, L, O, hne⟩ := hw
    obtain ⟨g, hg, hgf⟩ := G.other f
    rcases S.wrong_next hd (by omega) hm a2 E7 L hq hg hgf O hne with h | ⟨t', b1, b2, hl, Y', V, h⟩
    · exact .inl h
    · exact absurd ⟨t', by omega, b2, hl, Y', V, g, hg, h⟩ hno
  have own : ∀ t, u1 ≤ t → t < n1 → ∀ f Ξ Y x, ¬ r.Looks t q → Leg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) Y →
      Obeyed H a d ρ (h t) f Ξ (p t) (v t) x → Ξ = Y := fun t a1 a2 f Ξ Y x hq L O => by
    by_contra hne
    exact hw ⟨t, f, Ξ, Y, x, a1, a2, hq, L, O, hne⟩
  -- so `c` rests, and its height is every reading
  have rc := S.rests hc (by omega) (show n1 ≤ T by omega) E2 l2 fun t a1 a2 hl Ξ x O => by
    exfalso
    obtain ⟨Y, L⟩ := legs t a1 a2.le
    obtain rfl := own t a1 a2 c Ξ Y x (fun hx => S.out (looks_same hl hx ▸ hc)) L O
    exact hcQ (L.right G O).1
  have views : ∀ t, u2 ≤ t → t < n1 → r.Looks t q → ∀ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1)) →
      Ξ = h u2 c := fun t a1 a2 hl Ξ V => by
    have e := (rc t a1 a2.le).2
    rcases V.1 c hc with h' | h' | h'
    · rw [← e, h']
    · exact absurd ⟨t, by omega, by omega, hl, Ξ, V, c, hc, h'⟩ hno
    · exfalso
      obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', e1, e2, -, -, c3⟩ := id V
      obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 h'.2.2 e1
      exact hcQ (near t Ξ (by omega) (by omega) hl V c hc (c3 (.inl (es ▸ one_pos))))
  have homes : ∀ t, u2 ≤ t → t < n1 → ∀ X, Call H (h t) X (p t) (v t) → X = h u2 c := fun t a1 a2 X hX => by
    rw [← (rc t a1 a2.le).2, hX.1 c hc]
  by_cases hV : ∃ t, u2 ≤ t ∧ t < w3 ∧ r.Looks t q ∧ ∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))
  · -- a service is seen: no homecoming comes back, and all readings are the same
    left
    obtain ⟨t₁, a1, a2, hl, Ξ, V⟩ := hV
    obtain rfl := views t₁ a1 (by omega) hl Ξ V
    have calls : ∀ t, OnLeg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) (h u2 c) → u2 ≤ t → t < n1 → ∀ X,
        ¬ Call H (h t) X (p t) (v t) := fun t L b1 b2 X hX => by
      have := homes t b1 b2 X hX
      linarith [hX.band.1, (ray_band G L).1]
    have leg : ∀ t, t₁ + 1 ≤ t → t ≤ n1 → OnLeg H a d ρ Q (h t) (p t) (v t) (p' t) (v' t) (h u2 c) := by
      refine run (S.view_leg (by omega) (by omega) hl V (near t₁ _ (by omega) (by omega) hl V)).1 fun t b1 b2 L => ?_
      by_cases hq : r.Looks t q
      · obtain ⟨Ξ, V'⟩ := (S.view_ex (by omega) (by omega) hq).resolve_right fun ⟨X, hX⟩ =>
          calls t L (by omega) b2 X hX.1
        have e := views t (by omega) b2 hq Ξ V'
        have := (S.view_leg (by omega) (by omega) hq V' (near t _ (by omega) (by omega) hq V')).1
        rwa [e] at this
      · exact S.ray_step (by omega) (by omega) (hd t (by omega) (by omega)) hq L
    have I := S.half_of_const hd (by omega) (show n1 ≤ T by omega) E6
      (fun t a1 a2 hl Ξ V => views t (by omega) a2 hl Ξ V)
      (fun t b1 b2 _ => calls t (leg t (by omega) b2.le) (by omega) b2) fun t b1 b2 f hf hl Ξ x O =>
        own t (by omega) b2 f Ξ _ x (fun hx => S.out (looks_same hl hx ▸ hf)) (.inl (leg t (by omega) b2.le)) O
    exact ⟨_, run (P := fun t => InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) _) I
      (fun t a1 a2 J => S.half_step (by omega) (by omega) J) m (by omega) le_rfl⟩
  · -- only homecomings: all followers come to rest
    right; right
    have only : ∀ t, u2 ≤ t → t < w3 → r.Looks t q → ∃ X, Home H (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)) :=
      fun t a1 a2 hl => (S.view_ex (by omega) (by omega) hl).resolve_left fun h => hV ⟨t, a1, a2, hl, h⟩
    have leg : ∀ t, w1 ≤ t → t ≤ w3 → ∃ X, HomeLeg H (h t) (p t) (v t) (p' t) (v' t) X :=
      SevenSeenOver.settle F1 q (by omega) fun t b1 b2 hP => by
        by_cases hq : r.Looks t q
        · obtain ⟨X, hX⟩ := only t b1 b2 hq
          exact ⟨X, S.home_leg (by omega) (by omega) hq hX⟩
        · obtain ⟨X, L⟩ := hP.resolve_right hq
          exact ⟨X, S.home_step (by omega) (by omega) (hd t (by omega) (by omega)) hq L⟩
    obtain ⟨t, a1, a2, hl⟩ := look_in F3 q
    obtain ⟨X, hX⟩ := only t (by omega) a2 hl
    refine ⟨t, by omega, by omega, hl, X, hX, fun g hg => ?_⟩
    refine (S.rests hg (by omega) (show w3 ≤ T by omega) F2 i3 (fun t b1 b2 hl Ξ x O => ?_) t a1 a2.le).1
    exfalso
    obtain ⟨X, L⟩ := leg t b1 b2.le
    obtain rfl := own t (by omega) (by omega) g Ξ X x (fun hx => S.out (looks_same hl hx ▸ hg)) (.inr L) O
    exact L.no_right O

omit hd in
/-- **Services and homecomings only**: after 26 epochs there is a service, places and targets, with one reading for the rest of
the stretch, or before that the leader sees a homecoming that no pending target spoils. -/
theorem ends {m : ℕ} (hm : m ≤ T) (hE : r.EpochsBetween 26 s m) :
    (∃ X, ∀ t, m ≤ t → t ≤ T → InHalf H a d ρ κ (h t) (z t) (p t) (v t) (p' t) (v' t) X) ∨
      ∃ t, s ≤ t ∧ t < m ∧ r.Looks t q ∧ ∃ X, Home H (h t) X (p t) (v t) (p' (t + 1)) (v' (t + 1)) ∧ ∀ g ∈ H, z t g = h t g := by
  have G := S.geo
  obtain ⟨u, E1, hE, l1⟩ := split_epoch hE
  obtain ⟨n1, E2, hE⟩ := epochs_add 12 (b := 13) hE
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
  rcases S'.none_right hd le_rfl (by omega) E2 with ⟨X, I⟩ | ⟨t, a1, a2, hl, Y, V, c, hc, hr⟩ | ⟨t, a1, a2, hx⟩
  · exact .inl (go n1 X k2 (by omega) I)
  swap
  · exact .inr ⟨t, by omega, by omega, hx⟩
  left
  obtain ⟨L, hh⟩ := S'.view_leg (Q := fun _ => True) a1 (by omega) hl V fun _ _ _ => trivial
  have R := S'.rows_stay hd (C := fun k => k = c) (fun k hk => hk ▸ hc) ⟨c, rfl⟩ (u := t + 1) (by omega)
    ⟨Y, .inl L, fun k hk => by rw [hk, hh c hc]; exact hr.le⟩
  obtain ⟨Ξ, L1, h1⟩ := R n1 (by omega) (by omega)
  rcases S'.one_right hd hc k2 (by omega) E3 ⟨Ξ, L1, h1 c rfl⟩ with ⟨X, I⟩ | ⟨t', b1, b2, hl', Y', V', c', hc', hne, hr'⟩
  · exact go n2 X (by omega) (by omega) I
  obtain ⟨Ξ', L2, h2⟩ := R t' (by omega) (by omega)
  have hr2 := L2.keeps G V' hc (h2 c rfl)
  obtain ⟨L', hh'⟩ := S'.view_leg (Q := fun _ => True) (by omega) (by omega) hl' V' fun _ _ _ => trivial
  have R' := S'.rows_stay hd (C := fun k => k = c ∨ k = c') (by rintro k (rfl | rfl) <;> assumption) ⟨c, .inl rfl⟩
    (u := t' + 1) (by omega)
    ⟨Y', .inl L', by
      rintro k (rfl | rfl)
      · rw [hh' _ hc]; exact hr2.le
      · rw [hh' _ hc']; exact hr'.le⟩
  obtain ⟨X, I⟩ := S'.two_right hd hc hc' hne.symm (by omega) hm E4 (R' n2 (by omega) (by omega))
  exact go m X (by omega) le_rfl I

end Sys
end runs
end numbers

/-! ## From places to the numbers -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l i : Fin n} {ρ : ℝ} {z : ℝ × ℝ}

/-- For odd `n ≥ 5` the followers of the one leader form a `Geo`; the two end columns next to each other show `far`. -/
theorem geo_of (h : Team x col e) (ho : Odd n) (hn : 5 ≤ n) :
    Geo (halfOf x 0) (sigA col x 0) (sigD col x 0) (below col) (far x 0) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have form : ∀ g ∈ halfOf x 0, 0 < sigD col x 0 g ∧ sigA col x 0 g ^ 2 + sigD col x 0 g ^ 2 = 1 / 9 := fun g hg => by
    obtain ⟨hf, hog⟩ := mem_half.1 hg
    obtain ⟨s, a, d, hs, -, hd, h1, -, h2⟩ := h.signal_form (col := col) hb hf hog
    unfold sigA sigD
    rw [h2 0]
    simp only
    have : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨by linarith, ?_⟩
    calc _ = s ^ 2 * a ^ 2 + d ^ 2 := by ring
      _ = _ := by rw [this, one_mul, h1]
  refine ⟨fun g hg => (form g hg).2, fun g hg => (form g hg).1, fun g _ => ?_, fun g hg g' hg' h1 h2 => ?_, ?_⟩
  · have := rowOf_le col 0 g
    rw [row_at] at this; linarith
  · obtain ⟨hf, hog⟩ := mem_half.1 hg
    obtain ⟨hf', hog'⟩ := mem_half.1 hg'
    exact (h.signal_inj (Ξ := 0) hb hf hog hf' hog' zero_le_one le_rfl (by
      rw [onWay_one, signal_at, signal_at, h1, h2])).2
  · have hh : half n = ((n : ℝ) - 1) / 2 := rfl
    have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨f, hf, ef⟩ := h.foll_at (i := 1) (by omega) (by rw [base_odd ho, hh]; push_cast; intro e'; linarith)
    obtain ⟨c, hc, ec⟩ := h.foll_at (i := 0) (by omega) (by rw [base_odd ho, hh]; push_cast; intro e'; linarith)
    refine ⟨f, mem_half.2 ⟨hf, own_mid _⟩, c, mem_half.2 ⟨hc, own_mid _⟩, ?_⟩
    unfold far
    rw [ef, ec, hh, abs_of_nonpos (by push_cast; linarith), abs_of_nonpos (by push_cast; linarith)]
    push_cast; linarith

/-- **One *Look* of the leader in a homecoming**: it goes on towards its base on the home line. -/
theorem home_look (hn : 5 ≤ n) (hl : Leads x 0 l) (hT : SevenMixed.Turn col x l ρ z) (hH : ∃ H, HomeX x H) :
    ∃ X β, HomeX x X ∧ 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x l) (0, X) β := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  obtain ⟨H, hH⟩ := hH
  rcases hs with ⟨-, X, hX, ⟨hu, -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨h, -⟩
  · exact absurd hl.2 (hu 0 hl.1)
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    exact ⟨_, β, (SevenOver.homeAt_iff hA).1 hX, b0, b1, hz⟩
  · exact absurd ⟨H - (x l).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ h

/-- **One *Look* of a follower in a homecoming**: it stays. -/
theorem home_stay (hi : Inner n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hH : ∃ H, HomeX x H) : z = x i := by
  obtain ⟨Q, σ, β, t, -, hQ, hs, b0, b1, hz, -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  obtain ⟨H, hH⟩ := hH
  rcases hs with ⟨-, X, hX, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨h, -⟩
  · rw [hz, ht]; exact SevenSpan.way_self (x i) β
  · exact absurd hi hu
  · exact absurd ⟨H - (x i).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩ h

/-- A homecoming in numbers. -/
theorem call_of {x₀ : Fin n → ℝ × ℝ} {X : ℝ} (h₀ : Team x₀ col e) (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l)
    (hp : |(x l).1| < 1 / 3) (hX : HomeX x X) : Call (halfOf x₀ 0) (fun g => (x g).2) X ((x l).1 - 0) (x l).2 := by
  obtain ⟨h1, h2, b, l', hl', hne⟩ := hX
  obtain rfl := (base_odd ho).1 hl'.1
  obtain rfl := h.lead_one hl hl'
  have h3 := (h2 0 l hl).2
  simp only [offs, ite_true] at h3
  rw [sub_zero]
  exact ⟨fun g hg => h1 g (inner_of h ((same_half h₀ h).1 hg).1), hne, hp, h3⟩

end places

/-! ## A stretch with services and homecomings -/

section busy

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **A stretch with services and homecomings only**, with the leader named: whenever the leader looks there is a homecoming, or it
sees a service and no final phase; and no last signal is obeyed. -/
structure Busy (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (s T : ℕ) :
    Prop where
  solo : Solo r α c e l
  near : ∀ t, s ≤ t → t ≤ T → |(plc r α c t l).1| < 1 / 3 ∧ |(tgt r α c t l).1| < 1 / 3
  view : ∀ t, s ≤ t → t < T → r.Looks t l → (∃ H, HomeX (plc r α c t) H) ∨
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) ∧ ¬ SeesFinal r α c t l
  sign : ∀ t, s ≤ t → t < T → ∀ g, ¬ LastSignal r α c t g

namespace Busy

variable (B : Busy r α c e l s T)

include B

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := team_at B.solo (B.near t h1 h2).1

/-- **The events of the stretch** are those of `Sys`. -/
theorem sys (hsT : s ≤ T) : Sys r (halfOf (plc r α c s) 0) l (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0)
    (below w.1.col) (far (plc r α c s) 0) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
    (fun t => (plc r α c t l).1 - 0) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - 0) (fun t => (tgt r α c t l).2)
    s T := by
  have D := B.solo
  have h₀ := B.team le_rfl hsT
  refine ⟨geo_of h₀ D.odd D.team.n5, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun t h1 h2 => ?_⟩
  have h := B.team h1 h2.le
  have hN := (B.near t h1 h2.le).1
  have keep : ∀ i, ¬ r.Looks t i → tgt r α c (t + 1) i = tgt r α c t i := fun i hi =>
    ((D.team.one t i).resolve_right hi).elim fun _ h' => h'.2.2.2
  by_cases hq : r.Looks t l
  · -- the leader looks
    obtain ⟨-, x2, hT⟩ := D.look hq
    refine .inl ⟨hq, by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩, ?_⟩
    · show (tgt r α c (t + 1) g).2 = (tgt r α c t g).2
      rw [keep g fun hx => h₀.not_foll (D.lead s) (looks_same hx hq ▸ (mem_half.1 hg).1)]
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · right
      obtain ⟨X, β, hX, b0, b1, hz⟩ := home_look D.team.n5 (D.lead t) hT hH
      have hC := call_of h₀ h D.odd (D.lead t) hN hX
      have h3 := hC.2.2.2
      refine ⟨X, hC, ?_⟩
      simp only [sub_zero] at h3 ⊢
      rw [hz]
      unfold partWay
      simp only
      have e1 : (plc r α c t l).1 + β * (0 - (plc r α c t l).1) = (1 - β) * (plc r α c t l).1 := by ring
      have e2 : |(1 - β) * (plc r α c t l).1| = (1 - β) * |(plc r α c t l).1| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
      have e3 := abs_nonneg (plc r α c t l).1
      rw [e1, e2]
      refine ⟨by nlinarith, ?_, by rw [h3]; ring⟩
      have : (plc r α c t l).1 * ((1 - β) * (plc r α c t l).1) = (1 - β) * (plc r α c t l).1 ^ 2 := by ring
      rw [this]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · left
      obtain ⟨⟨a, Ξ, hI⟩, hno⟩ := (B.view t h1 h2 hq).resolve_left hH
      obtain ⟨S, O⟩ := lead_look h (D.lead t) hT hI hno
      have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
      rw [Function.update_self] at V
      exact ⟨Ξ, V⟩
  by_cases hf : ∃ f ∈ halfOf (plc r α c s) 0, r.Looks t f
  · -- a follower looks
    obtain ⟨f, hf, hlf⟩ := hf
    obtain ⟨-, x2, hT⟩ := D.look hlf
    obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 hf
    refine .inr (.inl ⟨hq, f, hf, hlf, by simp only [x2], by simp only [x2], by simp only [keep l hq], by simp only [keep l hq],
      fun g hg => ⟨by simp only [x2], fun hgf => ?_⟩, ?_⟩)
    · have hx : ¬ r.Looks t g := fun hx => hgf (looks_same hx hlf)
      exact ⟨hx, by simp only [keep g hx]⟩
    by_cases hH : ∃ H, HomeX (plc r α c t) H
    · exact .inl (by simp only [home_stay (inner_of h hff) hT hH])
    rcases foll_look h (not_wait D hN) hH hff hT with h3 | h3 | ⟨b₁, l₁, hl₁, ho₁, Ξ, k, k1, k2, h4, h5, h6, h7, h8⟩
    · exact .inl (by simp only [h3])
    · by_cases hm : tgt r α c (t + 1) f = plc r α c t f
      · exact .inl (by simp only [hm])
      · exact absurd ⟨hff, ⟨hlf, hm⟩, h3⟩ (B.sign t h1 h2 f)
    · right
      obtain rfl := (base_odd D.odd).1 hl₁.1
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
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t l).resolve_right hq
      refine ⟨β, b0, b1, ?_, ?_, by simp only [x2], by simp only [x2]⟩
      · simp only [x1]; unfold partWay; simp only; ring
      · simp only [x1]; unfold partWay; simp only
    · obtain ⟨β, b0, b1, x1, x2⟩ := (D.team.one t g).resolve_right (hf g hg)
      refine ⟨β, b0, b1, ?_, by simp only [x2]⟩
      simp only [x1]; unfold partWay; simp only

/-- **A stretch with services and homecomings only ends the start** within 27 epochs: in a clean state or in a homecoming. -/
theorem ends {m : ℕ} (hm : m ≤ T) (hE : r.EpochsBetween 27 s m) : ∃ t ≤ m, Over r α c t := by
  have D := B.solo
  obtain ⟨u, E1, E2⟩ := epochs_add 26 (b := 1) hE
  obtain ⟨u', E2, -, l2⟩ := split_epoch E2
  have su := epochs_le E1
  have uu := E2.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have sy := B.sys hsT
  rcases sy.ends (show u ≤ T by omega) E1 with ⟨X, hX⟩ | ⟨t, a1, a2, hl, X, hH, hz⟩
  · obtain ⟨t, a1, a2, hl⟩ := look_in E2 l
    have I := hX t a1 (by omega)
    have h := B.team (show s ≤ t by omega) (show t ≤ T by omega)
    obtain ⟨⟨a, Ξ, hI⟩, -⟩ := (B.view t (by omega) (by omega) hl).resolve_left fun ⟨H, hH⟩ =>
      no_call_of_half sy.geo I (call_of h₀ h D.odd (D.lead t) (B.near t (by omega) (by omega)).1 hH)
    obtain ⟨S, O⟩ := serve_of h (D.lead t) hI
    have eX : Ξ = X := by
      obtain ⟨V1, g, hg, σ, -, s0, s1, -, -, e1, -⟩ := view_of h₀ h (D.lead t) S O fun _ _ => rfl
      exact reading_of_half sy.geo I V1 ⟨g, hg, σ, s0, s1, e1⟩
    subst eX
    have hy : ∀ f, Foll w.1.n (plc r α c t f).1 → (tgt r α c t f).1 = (plc r α c t f).1 := fun f hf => by
      have hi := inner_of h hf
      have hc : Cells (tgt r α c t) e := fun j => ((D.team.stay t).2 j).2
      rw [Settle.inner_at D.team.n5 hc (Settle.same_inner D.team.n5 (D.team.cells t) hc hi),
        Settle.inner_at D.team.n5 (D.team.cells t) hi]
    obtain ⟨p1, p2, p3⟩ := SevenSeenService.Busy.part h₀ h (D.lead t) hy I
    have one : ∀ β p, Leads (plc r α c t) β p → β = 0 ∧ p = l := fun β p hp => by
      obtain rfl := (base_odd D.odd).1 hp.1
      exact ⟨rfl, (h.lead_one (D.lead t) hp).symm⟩
    have S' : Serve w.1.col (plc r α c t) (tgt r α c t) Ξ := by
      refine ⟨S.two, fun f hf => p1 f hf (own_mid _), fun β p hp => ?_⟩
      obtain ⟨rfl, rfl⟩ := one β p hp
      exact p2
    have O' : Ord w.1.col (plc r α c t) (tgt r α c t) Ξ := fun β p hp => by
      obtain ⟨rfl, rfl⟩ := one β p hp
      exact p3
    exact ⟨t, by omega, .inl ((Service.clean_iff D.team.n5 D.team.two w.2.2.2).2
      ⟨(D.team.stay t).framed, fun β p hp => h.lead_near hp, Ξ, .inl ⟨S', O'⟩, serve_notLow h S'⟩)⟩
  · -- a homecoming that nothing spoils
    have h := B.team a1 (show t ≤ T by omega)
    have hF : ∀ g, Inner w.1.n (plc r α c t g).1 → g ∈ halfOf (plc r α c s) 0 := fun g hg =>
      (same_half h₀ h).2 ⟨fun b hb hw => hg b hb (wide_of_near hw), own_mid _⟩
    have h3 := hH.1.2.2.2
    simp only [sub_zero] at h3
    have hlt := (B.near t a1 (by omega)).1
    have h0 : ∀ b p, Leads (plc r α c t) b p → (0 ≤ offs b (plc r α c t p).1 ∧ offs b (plc r α c t p).1 ≤ 2 / 5) ∧
        (plc r α c t p).2 = X + offs b (plc r α c t p).1 / 4 := fun b p hp => by
      obtain rfl := (base_odd D.odd).1 hp.1
      obtain rfl := h.lead_one (D.lead t) hp
      simp only [offs, ite_true]
      exact ⟨⟨abs_nonneg _, by linarith⟩, h3⟩
    have hX : HomeX (plc r α c t) X := ⟨fun g hg => hH.1.1 g (hF g hg), h0, 0, l, D.lead t, by
      have := hH.1.2.1; simpa using this⟩
    refine ⟨t, by omega, .inr (.inr ⟨X, ?_, fun g hg => (hz g (hF g hg)).trans (hH.1.1 g (hF g hg)), fun b p hp => ?_⟩)⟩
    · exact (SevenOver.homeAt_iff (n := w.1.n) (H := X) (v := 0) (SevenSpan.image_iff (plc r α c t))).2 (by rwa [add_zero])
    · obtain rfl := (base_odd D.odd).1 hp.1
      obtain rfl := h.lead_one (D.lead t) hp
      have hs := (D.look hl).1
      show (0 ≤ offs 0 (tgt r α c t l).1 ∧ offs 0 (tgt r α c t l).1 ≤ offs 0 (plc r α c t l).1) ∧
        (tgt r α c t l).2 = X + offs 0 (tgt r α c t l).1 / 4
      rw [hs]
      exact ⟨⟨(h0 0 l hp).1.1, le_rfl⟩, (h0 0 l hp).2⟩

end Busy

/-- **What `Seen` and `Inside` say about a stretch**, odd `n`: the leader is near its base, and whenever it looks there is a
homecoming, or it sees a service or a final phase. -/
theorem stretch (D : Solo r α c e l) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) :
    (∀ t, s ≤ t → t ≤ T → |(plc r α c t l).1| < 1 / 3 ∧ |(tgt r α c t l).1| < 1 / 3) ∧
      ∀ t, s ≤ t → t < T → r.Looks t l → (∃ H, HomeX (plc r α c t) H) ∨
        (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) ∨ SeesFinal r α c t l := by
  have near : ∀ t, s ≤ t → t ≤ T → |(plc r α c t l).1| < 1 / 3 ∧ |(tgt r α c t l).1| < 1 / 3 := fun t h1 h2 => by
    obtain ⟨o1, o2⟩ := hI t h1 h2 0 l (D.lead t)
    unfold Outside at o1 o2
    rw [ite_eq_left rfl, not_le] at o1 o2
    exact ⟨o1, o2⟩
  refine ⟨near, fun t h1 h2 hl => ?_⟩
  have hL : LeadLooks r α c t l := ⟨hl, ⟨0, D.lead t⟩, fun h => not_wait D (near t h1 h2.le).1 (SevenSeen.wait_iff.1 h)⟩
  rcases hS l t h1 h2 hL with h | ⟨a, ha, -, Ξ, h | h⟩
  · exact .inl (SevenSeen.home_iff.1 h)
  · exact .inr (.inl ⟨a, Ξ, h⟩)
  · exact .inr (.inr ⟨a, ha, Ξ, h⟩)

/-- **Services come first** between `s` and `T`: after a leader saw a final phase, or a last signal was obeyed, a leader that
looks sees a final phase or a homecoming. -/
def ServiceFirst (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∀ t t', s ≤ t → t ≤ t' → t' < T →
    ((∃ β p, Leads (plc r α c t) β p ∧ r.Looks t p ∧ SeesFinal r α c t p) ∨ ∃ g, LastSignal r α c t g) →
    ∀ β p, Leads (plc r α c t') β p → r.Looks t' p → SeesFinal r α c t' p ∨ ∃ H, HomeX (plc r α c t') H

/-- The hypothesis of the even case gives this one. -/
theorem serviceFirst_of_even (h : SevenSeenService.ServiceFirst r α c s T) : ServiceFirst r α c s T :=
  fun t t' h1 h2 h3 h4 β p hp hl => .inl (h t t' h1 h2 h3 h4 β p hp hl)

/-- `NoService`, the hypothesis of `SevenSeenOdd.over_of_noService`, is a special case. -/
theorem serviceFirst_of_noService (D : Solo r α c e l) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (hN : SevenSeenInside.NoService r α c s T) : ServiceFirst r α c s T := by
  intro t t' h1 h3 h4 _ β p hp hl
  obtain rfl := (base_odd D.odd).1 hp.1
  obtain rfl := SevenSpan.lead_one D.team.n5 (D.team.cells t') hp (D.lead t')
  rcases (stretch D hS hI).2 t' (by omega) h4 hl with h | ⟨a, Ξ, h⟩ | h
  · exact .inr h
  · exact absurd h (hN t' (by omega) h4 0 p hp hl a Ξ)
  · exact .inl h

/-- **`21 · size` epochs without a view that is only a service** end the start: the argument of
`SevenSeenOdd.over_of_noService` with `Raw` as hypothesis. -/
theorem over_of_raw (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (R : Raw r α c e l s T) (hE : r.EpochsBetween (21 * SevenStartEnds.size δ w.1) s T) : ∃ u ≤ T, Over r α c u := by
  have D := R.solo
  have hδ := D.pos
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨v₁, E₁, E₂⟩ := epochs_add (2 * SevenStartEnds.size δ w.1) (b := 7 + (5 + SevenStartEnds.size δ w.1 + 6))
    (epochs_fewer hE (by omega))
  obtain ⟨v₂, E₂, E₃⟩ := epochs_add 7 E₂
  obtain ⟨v₃, E₃, E₄⟩ := epochs_add (5 + SevenStartEnds.size δ w.1) E₃
  have h3 := epochs_le E₃
  have h4 := epochs_le E₄
  obtain ⟨Ξ, S⟩ := (R.mid (epochs_le E₁) (R.arrives (size_one hδ hr D hF) E₁)).stage E₂ (h3.trans h4)
  exact S.ends h3 (S.exact (size_two hδ hr D hF) E₃ h4) E₄ le_rfl

end busy

/-- **`SevenSeen.InsideEnds` for odd `n ≥ 7` and stretches in which services come first**: `48 · size` epochs contain a time
at which the start is over.  The number of services in the stretch is not restricted. -/
theorem over_of_serviceFirst : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
    ServiceFirst r α c s T → ∃ u ≤ T, Over r α c u := by
  refine ⟨48, fun δ hδ w hn ho h2 r hr α c hF s T hE ⟨hS, hI⟩ hO => ?_⟩
  obtain ⟨e, l, D⟩ := solo_of hδ hr hn ho h2 hF
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨m, E₁, E₂⟩ := epochs_add 27 (b := 21 * SevenStartEnds.size δ w.1) (epochs_fewer hE (by omega))
  have sm := epochs_le E₁
  have mT := epochs_le E₂
  obtain ⟨hN, hV⟩ := stretch D hS hI
  by_cases hx : ∃ t, m ≤ t ∧ t < T ∧ r.Looks t l ∧ ¬ (SeesFinal r α c t l ∨ ∃ H, HomeX (plc r α c t) H)
  · -- the leader still sees a service that is not final: nothing else happened before
    obtain ⟨t', a1, a2, hl', hno⟩ := hx
    have B : Busy r α c e l s m := by
      refine ⟨D, fun t h1 h3 => hN t h1 (h3.trans mT), fun t h1 h3 hl => ?_,
        fun t h1 h3 g hg => hno (hO t t' h1 (by omega) a2 (.inr ⟨g, hg⟩) 0 l (D.lead t') hl')⟩
      have hnf : ¬ SeesFinal r α c t l := fun h =>
        hno (hO t t' h1 (by omega) a2 (.inl ⟨0, l, D.lead t, hl, h⟩) 0 l (D.lead t') hl')
      exact (hV t h1 (by omega) hl).imp_right fun h => ⟨h.resolve_right hnf, hnf⟩
    obtain ⟨u, hu, hC⟩ := B.ends le_rfl E₁
    exact ⟨u, hu.trans mT, hC⟩
  · push Not at hx
    refine over_of_raw hr hF (s := m) ⟨D, fun t h1 h3 => hN t (sm.trans h1) h3, fun t h1 h3 hl => ?_⟩ E₂
    exact (hx t h1 h3 hl).symm

end SevenOddService

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
