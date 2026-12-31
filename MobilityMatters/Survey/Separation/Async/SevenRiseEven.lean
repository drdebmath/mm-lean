module

public import MobilityMatters.Survey.Separation.Async.SevenRiseFrame

@[expose] public section

/-!
# Seventh revision for `separation/async`: no run enters a frame with an old target above, so the rise bound covers all runs

Hub task 7239, after task 7234 (`Async/SevenRiseFrame.lean`), items 1 and 3 of its list.  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (rules A, B and C: p. 187;
the last signals: p. 188).  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one:
nothing here says that the paper is right or wrong.  No survey row is booked.

`κ` is the number of colours; heights are in grid units.

| source | Lean | status |
|---|---|---|
| ours: on a level row every target is at the height of its place | `SevenRiseEven.row_level` | PROVED |
| item (1): in the **first** frame of any run every target, of followers and leaders, is at the height of its place; if that frame is not the start, all robots are on one height | `SevenRiseEven.first_level` | PROVED |
| item (1): before every framed time, or at it, there is a time with the same frame at which no follower has a target above its place (`Flat`) | `SevenRiseEven.flat_before` | PROVED |
| so, all `n ≥ 5`: from **every** framed time `s` on, for ever, the followers rise by at most `κ - 1/4` | `SevenRiseEven.rise_every` | PROVED; `Framed` at `s`, **no** `Flat` |
| the same for the common `Ξ`, and for every `Ξ` that a view names: `Ξ₀ + 2 κ + 1/2` | `SevenRiseEven.level_every`, `SevenRiseEven.read_every` | PROVED; the same, and `Of` for the view in `read_every` |
| from the first frame on, for ever, no follower is more than `1/2` above the highest follower of that time | `SevenRiseEven.rise_first` | PROVED |
| item (2): even `n`, a bound for ever from a frame with old targets above | | NOT NEEDED: `rise_every` covers every framed time of every run |
| `1/2` in place of `κ - 1/4` in `rise_every` | | **OPEN**, not tried |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

All theorems about runs also ask for `0 < δ`, an admitted run (`EAdmitted`), `n ≥ 5` and two colours.  `Ξ₀` is any height that is not
below a place or a target of a follower at the time `s`.  The start may be any start: with shared columns, or with distinct columns
and no frame.

## Why

`SevenRiseFrame` left open whether rule B (`Rise` of `Step`, straight up to the highest robot) can still be pending when the places
become a frame.  It cannot.  For that a robot would have to complete the frame by a sideways move while another one is on its way up.

* Rule A moves a robot by a fifth of the way to the nearest other column.  Such moves never make a frame
  (`ThreeEarly.lean`, `pre_not_frame`).
* Rule C acts only when all robots are on one height, and then no target is off that height (`Two.OnRow`).
* Rule B itself is vertical, so it does not change whether the places are a frame.

So a new frame is a level row (`enterRow`).  A start that is a frame has no pending move.

**Later** a follower can of course have a target above its place: a last signal does this.  Such a target was made in the frame, and
`rise_every` allows it at the time `s`.

## Search: evidence, not a proof

Own program, exact rational numbers, no tolerance: random runs with the rules A, B and C, both rights, stops at any part of the way, up to
the first frame.  Starts: frames of which one to three robots are put back on the column of a neighbour, that column chosen where possible
so that rule A leads the robot home; frames with one robot shifted; lattice starts.  `n = 5, 6, 7, 8`: 41202 first frames, 32482 of them
from shared columns, none with a target off the height of its place.  Random, not exhaustive.  **Control:** with a third in place of a
fifth in rule A the same program finds first frames with a pending rise (98 for `n = 5`, 87 for `n = 6`), so the constant matters.
Not run: the control on the fault of task 7160 and the start of `SevenPhi.bad_run`; both begin in a frame, where this program stops.

## What is left (a flat list)

1. `1/2` in place of `κ - 1/4` in `rise_every`; the searches of tasks 7226 and 7234 suggest it.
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

namespace SevenRiseEven

open SevenSpan (plc tgt)
open SevenRiseBase (Flat)
open SevenRiseFrame (Of Names)

/-- On a level row all robots are on one height, and every target is at the height of its place. -/
theorem row_level {n : ℕ} {p g : Fin n → P} (h : RowPhase p g) : (∀ i j, p i 1 = p j 1) ∧ ∀ i, g i 1 = p i 1 := by
  obtain ⟨L, R, k, h⟩ := h
  exact ⟨h.row, h.flat⟩

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The first frame of a run**: every target is at the height of its place.  If the start is no frame, all robots are on one
height. -/
theorem first_level (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (h0 : ∀ s < T, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s)))
    (hF : IsFrame w.1.n α c (Finset.univ.image (r.posAt T))) :
    (∀ i, aimAt r T i 1 = r.posAt T i 1) ∧ (0 < T → ∀ i j, r.posAt T i 1 = r.posAt T j 1) := by
  cases T with
  | zero =>
    have e := (SevenFirstTargets.start_framed hr hn (by rwa [start_at hr] at hF)).2
    exact ⟨fun i => by rw [e], fun h => absurd h (lt_irrefl _)⟩
  | succ T =>
    obtain ⟨h1, h3⟩ := row_level (enterRow δ hδ w r hr hn h2 α c T (fun s hs => h0 s (by omega)) hF)
    exact ⟨h3, fun _ => h1⟩

/-- **No frame is entered with an old target above**: every framed time `t` has a time `T ≤ t` with the same frame, the first
frame of the run, at which no follower has a target above its place. -/
theorem flat_before (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hF : Framed α c (r.posAt t) (aimAt r t)) : ∃ T ≤ t, Framed α c (r.posAt T) (aimAt r T) ∧ Flat r α c T ∧
      ∀ s < T, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s)) := by
  obtain ⟨T, hT, ⟨α₀, c₀, h1⟩, h0⟩ := first_frame ⟨α, c, hF.isFrame⟩
  have F0 := p2_enter δ hδ w r hr hn h2 α₀ c₀ T h1
  obtain ⟨rfl, rfl⟩ := frame_same hn hF.isFrame (p2_frame δ hδ w r hr hn h2 α₀ c₀ T F0 t hT).isFrame
  refine ⟨T, hT, F0, fun f _ => le_of_eq ?_, h0⟩
  have e := (first_level hδ hr hn h2 h0 h1).1 f
  show (aimAt r T f 1 - 0) / _ = (r.posAt T f 1 - 0) / _
  rw [e]

/-- **The rise bound from every framed time `s` of every run**, for ever, all `n ≥ 5`: the followers rise by at most `κ - 1/4` above
the places and targets of the time `s`. -/
theorem rise_every (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ}
    (hF : Framed α c (r.posAt s) (aimAt r s)) {Ξ₀ : ℝ}
    (h0 : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) :
    (plc r α c t f).2 ≤ Ξ₀ + (palette w.1.col).card - 1 / 4 ∧ (tgt r α c t f).2 ≤ Ξ₀ + (palette w.1.col).card - 1 / 4 := by
  obtain ⟨T, hT, F0, hfl, -⟩ := flat_before hδ hr hn h2 hF
  exact SevenRiseBase.rise_any hδ hr hn h2 F0 hfl hT h0 ht hf

/-- The same for the common `Ξ`: it has a row at most `1/4` above a follower. -/
theorem level_every (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ}
    (hF : Framed α c (r.posAt s) (aimAt r s)) {Ξ₀ : ℝ}
    (h0 : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    {f : Fin w.1.n} (hf : Inner w.1.n (plc r α c t f).1) {Ξ : ℝ} {k : ℕ} (hk : k ≤ (palette w.1.col).card)
    (hrow : row Ξ k ≤ (plc r α c t f).2 + 1 / 4) : Ξ ≤ Ξ₀ + 2 * (palette w.1.col).card + 1 / 2 := by
  obtain ⟨T, hT, F0, hfl, -⟩ := flat_before hδ hr hn h2 hF
  exact SevenRiseBase.level_any hδ hr hn h2 F0 hfl hT h0 ht hf hk hrow

/-- The same for every `Ξ` that a view names. -/
theorem read_every (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s : ℕ}
    (hF : Framed α c (r.posAt s) (aimAt r s)) {Ξ₀ : ℝ}
    (h0 : ∀ f, Inner w.1.n (plc r α c s f).1 → (plc r α c s f).2 ≤ Ξ₀ ∧ (tgt r α c s f).2 ≤ Ξ₀) {t : ℕ} (ht : s ≤ t)
    {S : GridView w.1.m} {Ξ v : ℝ} (hS : Of (plc r α c t) v S) (h : Names w.1.n (palette w.1.col) S Ξ) :
    Ξ + v ≤ Ξ₀ + 2 * (palette w.1.col).card + 1 / 2 := by
  obtain ⟨T, hT, F0, hfl, -⟩ := flat_before hδ hr hn h2 hF
  exact SevenRiseFrame.read_any hδ hr hn h2 F0 hfl hT h0 ht hS h

/-- **From the first frame on, for ever**, no follower and no target of a follower is more than `1/2` above the highest follower
of that time. -/
theorem rise_first (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (h0 : ∀ s < T, ∀ α c, ¬ IsFrame w.1.n α c (Finset.univ.image (r.posAt s)))
    (hF : IsFrame w.1.n α c (Finset.univ.image (r.posAt T))) {A : ℝ}
    (hA : ∀ f, Inner w.1.n (plc r α c T f).1 → (plc r α c T f).2 ≤ A) {t : ℕ} (ht : T ≤ t) {f : Fin w.1.n}
    (hf : Inner w.1.n (plc r α c t f).1) : (plc r α c t f).2 ≤ A + 1 / 2 ∧ (tgt r α c t f).2 ≤ A + 1 / 2 := by
  refine SevenRiseBase.rise_top hδ hr hn h2 (p2_enter δ hδ w r hr hn h2 α c T hF) (fun f _ => le_of_eq ?_) hA ht hf
  have e := (first_level hδ hr hn h2 h0 hF).1 f
  show (aimAt r T f 1 - 0) / _ = (r.posAt T f 1 - 0) / _
  rw [e]

end runs

end SevenRiseEven

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
