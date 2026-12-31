module

public import MobilityMatters.Survey.Separation.Async.SevenLastThenSignal

@[expose] public section

/-!
# Seventh revision for `separation/async`: last signals do not spoil later signals, unless they overlap with a leg of the leader; two colours, even `n ≥ 8`

Hub task 7245, which continues 7235 (`Async/SevenLastThenSignal.lean`, item 1 of its list).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the
final phase are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`,
task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenLastThenSignal.right_or_lastSignal` says, for two colours: four epochs after the start of a stretch a signal is right, or a
follower of the same half obeyed a last signal before it.  Here last signals are allowed.  **The case that task 7235 left open, a
follower lifted by last signals between the signal to another follower and its own signal, is impossible** (`Mixed.not_both`).  One
other escape stays, `Overlap`: a last signal, or a pending rise of a follower, at a time when the leader of the half is on a leg (its
place or its target is off its base column).  The rise may have any cause, also a target older than the stretch, so
`right_or_overlap` is not shown to be stronger than `right_or_lastSignal`.  **`SevenSeen.InsideEnds`, `LateRight` and `LateServiceFirst` stay OPEN**, and so does
`LateRight` for two colours.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: late signals are right | `SevenLateSignals.LateRight` | **OPEN**, not used here |
| ours: the same for at most two colours | `SevenLiftedSignals.LateRightTwo` | **OPEN**, STATED ONLY |
| ours: from `C` epochs on no overlap, at most two colours | `SevenLiftedSignals.LateApartTwo` | **OPEN**, STATED ONLY |
| p. 188, LAST SIGNAL: what one last signal says about the half | `SevenLiftedSignals.last_form` | PROVED, one *Look* (CONDITIONAL: `n` even, at most two colours, no waiting state and no homecoming, all leaders on their base columns) |
| ours: the bound `X + 4/3 - ρ` is kept by a last signal | `SevenLiftedSignals.Last.bound` | PROVED, one *Look*, in numbers |
| ours: two followers that got signals before do not both wait on `X` | `SevenLiftedSignals.Mixed.not_both` | PROVED (CONDITIONAL: `Mixed`, three followers or more) |
| pp. 187-188: a signal is read under the `Ξ` of the last view of its leader | `SevenLiftedSignals.Mixed.reading` | PROVED (CONDITIONAL: `Mixed`, three followers or more, that last view at least two epochs after the start) |
| ours: every signal of a leader is right after 4 epochs | `SevenLiftedSignals.Apart.right` | PROVED (CONDITIONAL: `Apart`, so even `n ≥ 8`, at most two colours, no overlap in the half) |
| ours: after 4 epochs a signal is right, or `Overlap` | `SevenLiftedSignals.right_or_overlap` | PROVED (CONDITIONAL: `n ≥ 8`, `n` even, two colours, `Seen`, `Inside`) |
| ours: `LateRightTwo` | `SevenLiftedSignals.lateRightTwo_of` | PROVED (CONDITIONAL: `LateApartTwo`, which is open) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `Apart` (only used inside this file): the two leaders, `n ≥ 8`, at most two colours; both leaders stay within `1/3` of their base
  columns and not outside; no waiting state and no homecoming; every view of the leader `l` is a service or a final phase; and no
  `Overlap` in the half of `l`.  Services, final phases and last signals may come in any order.  Nothing is asked of the other half.
* `Mixed`: the events of one half in numbers, with last signals.  `Apart.mixed` proves it from `Apart`.

As in `Async/SevenLateSignals.lean`, only signals given while a leader is off its base column are meant (`hoff`), and `RightSignal`
says that the leader *can* read the `Ξ` in its last view.  Nothing is said about what a last signal decodes.

## Why

Rows are `3/2` and `5/2` below the reading; `ρ c` is the row of `c`.  Let a signal to `f` be read under `Y₀`, not under the `X` of the
leader's last view at `a₀`.  Then `X < Y₀ ≤ X + 1/3`.  Each other follower waits on `X` at `a₀`, and its last move before that came
from a signal, since a last signal moves by `1/2` at most.  Take two of them, `c` first (time `k`) and `c'` later (time `k'`).

1. After `k` the follower `c` only falls, so it is at `X` or higher until `a₀`.
2. At `k'` the follower `c` waits (it is too high for its row), so that signal is right and `c'` is closer to the base than `c`.
3. So at `k` the follower `c'` does not wait, else `c` would be closer.  It is on its row, and must be lifted to `X` before `a₀`.
4. Each last signal in between has one `Z` that fits `c`, `c'` and a third follower: all are within `1/4` of their rows, only one
   colour is off its rows, and at most one follower of the half is above its row and one below (`Last`).
   * If the signal to `c` was wrong, all others were on their rows, so each is at `X + 4/3 - ρ` or lower.  Every last signal keeps
     this (`Last.bound`).
   * If it was right, `c'` was at `X - 7/6` or lower.  Alone it can climb to `X - 5/12` (`Last.climb`).  Its next lift needs that all
     others respect the bound above, and then the first case applies.
   * If `c` has the last colour, or `c'` has it and the signal to `c` was right, `c'` is too low to read a final phase (`Last.dead`).

So `c'` is below `X` at `a₀`, a contradiction.  Both signals to `c` and `c'` may be wrong here, so nothing is asked of earlier signals.

## What is left (a flat list)

1. **`LateApartTwo`**: no overlap from a fixed number of epochs on.  By hand, not proved: while a rise from a last signal is
   pending, a leader leaves its base column only if a service is read soon after a final phase.  In one half this is possible in
   numbers (all its followers of the first colour, on one height); then a follower of the last colour in the other half must
   have had a large move pending that no leader held.  So both halves are needed together, with `SevenHeldSignals.Field.lets_go`.
2. Three colours or more: `Last` and its lemmas are for two rows only.  See also item 2 of `Async/SevenLastThenSignal.lean`.
3. From `LateRight` to `LateServiceFirst`: a separate task.  `n = 6` and odd `n`: not treated here.

No run was found with a wrong signal after a last signal, and none is excluded beyond what is proved here.

## Search: evidence, not a proof

Run before the proof: the program of task 7235 (exact arithmetic, integer vectors over a cyclotomic basis, no tolerance) with
counters for `Overlap`.  14 runs of 40 to 60 seconds, about 12 CPU-minutes; the totals below are those of the first 11 runs, `(n, colours) = (8, 2), (10, 2)`.
* **Idle starts** (every target is the place, as at the start of a run; also the start of task 7160 and its neighbours): 684,317
  signals and 382,197 last signals.  After a last signal no signal was obeyed in the same half within the stretch, so these runs
  say nothing about the rank of such signals.  Overlap: a last signal while the target of its leader is off the base column was
  counted in four idle runs and met three times, in the first epoch; a rise on a leg was counted in all and never met.
* **Planted old targets** (a run need not reach them): 21,925 signals after a last signal of the same half, epochs 0 to 3, none with a
  wrong rank or another reading.  Overlap occurs, in the first epoch only.
* Controls: the homecoming of task 7160 is found for `n = 6`, and wrong ranks are found in the first epoch from deep old targets.

Limits: random, not exhaustive; the zeros for overlap after the first epoch are weak evidence.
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

namespace SevenLiftedSignals

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenLateSignals (last_look leg_on stands gate_both half_three obeyed_of LeadReads final_view RightSignal)
open SevenLastThenSignal (last_such)

/-! ## One last signal in numbers, two colours -/

section numbers

variable {N : ℕ} {H : Finset (Fin N)} {ρ h z : Fin N → ℝ} {f c c' g : Fin N} {X z' : ℝ}

/-- **The follower `f` obeys a last signal** and gets the target height `z'`, two colours: rows are `3/2` and `5/2` below `Z`.
It takes the row `W` below `Z` for its own (it does not know its colour).  All followers of the half are within `1/4` of their rows;
only one colour is off its rows; at most one follower is above its row and at most one below (the callers).  The full target `τ` is
the row or `1/4` beside it; it is above the row only if the other colour is exactly on its rows and no other follower of the colour
that `f` takes for its own is above its row.  The robot may stop on its way, so `z'` is between its place and `τ`. -/
def Last (H : Finset (Fin N)) (ρ h : Fin N → ℝ) (f : Fin N) (z' : ℝ) : Prop :=
  ∃ Z W τ : ℝ, (W = 3 / 2 ∨ W = 5 / 2) ∧ |h f - (Z - W)| ≤ 1 / 4 ∧ (∀ g ∈ H, g ≠ f → |h g - (Z - ρ g)| ≤ 1 / 4) ∧
    (∀ g ∈ H, g ≠ f → h g ≠ Z - ρ g → h f ≠ Z - W → ρ g = W) ∧
    (∀ g ∈ H, g ≠ f → ∀ g' ∈ H, g' ≠ f → h g ≠ Z - ρ g → h g' ≠ Z - ρ g' → ρ g = ρ g') ∧
    (∀ g ∈ H, g ≠ f → ∀ g' ∈ H, g' ≠ f → g ≠ g' →
      ¬ (Z - ρ g < h g ∧ Z - ρ g' < h g') ∧ ¬ (h g < Z - ρ g ∧ h g' < Z - ρ g')) ∧
    (∀ g ∈ H, g ≠ f → ¬ (Z - ρ g < h g ∧ Z - W < h f) ∧ ¬ (h g < Z - ρ g ∧ h f < Z - W)) ∧
    (τ = Z - W ∨ τ = Z - W - 1 / 4 ∨
      (τ = Z - W + 1 / 4 ∧ ∀ g ∈ H, g ≠ f → (ρ g ≠ W → h g = Z - ρ g) ∧ (ρ g = W → h g ≤ Z - ρ g))) ∧
    ((h f ≤ z' ∧ z' ≤ τ) ∨ (τ ≤ z' ∧ z' ≤ h f))

/-- A last signal changes the height by at most `1/2`. -/
theorem Last.half (L : Last H ρ h f z') : |z' - h f| ≤ 1 / 2 := by
  obtain ⟨Z, W, τ, -, h1, -, -, -, -, -, h2, h3⟩ := L
  have := abs_le.1 h1
  have h2 : Z - W - 1 / 4 ≤ τ ∧ τ ≤ Z - W + 1 / 4 := by
    rcases h2 with h | h | ⟨h, -⟩ <;> constructor <;> linarith
  rw [abs_le]
  rcases h3 with h | h <;> constructor <;> linarith [h.1, h.2, h2.1, h2.2, this.1, this.2]

/-- **Who is far below another follower reads no final phase**: with `c` at `X` or higher, `f` is at `X + ρ c - 3` or higher. -/
theorem Last.dead (L : Last H ρ h f z') (hc : c ∈ H) (hcf : c ≠ f) (hX : X ≤ h c) : X + ρ c - 3 ≤ h f := by
  obtain ⟨Z, W, τ, hW, h1, h2, -⟩ := L
  have h1 := abs_le.1 h1
  have h2 := abs_le.1 (h2 c hc hcf)
  rcases hW with rfl | rfl <;> linarith [h1.1, h2.2]

/-- **The bound `X + 4/3 - ρ` is kept by a last signal**, if `c` of the first colour is at `X` or higher and all others respect it. -/
theorem Last.bound (L : Last H ρ h f z') (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) (hf : f ∈ H) (hc : c ∈ H) (hg : g ∈ H)
    (hcf : c ≠ f) (hgf : g ≠ f) (hgc : g ≠ c) (hρc : ρ c = 3 / 2) (hX : X ≤ h c) (bf : h f ≤ X + 4 / 3 - ρ f)
    (bg : h g ≤ X + 4 / 3 - ρ g) : z' ≤ X + 4 / 3 - ρ f := by
  obtain ⟨Z, W, τ, hW, h1, h2, h3, h4, h5, h6, h7, h8⟩ := L
  suffices ht : τ ≤ X + 4 / 3 - ρ f ∨ τ ≤ h f by
    rcases ht with ht | ht <;> rcases h8 with h8 | h8 <;> linarith [h8.1, h8.2]
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 (h2 c hc hcf)
  have a3 := abs_le.1 (h2 g hg hgf)
  have b1 := h3 c hc hcf
  have b2 := h3 g hg hgf
  have b3 := h4 c hc hcf g hg hgf
  have b4 := h5 c hc hcf g hg hgf (Ne.symm hgc)
  have b5 := h6 c hc hcf
  have b6 := h6 g hg hgf
  have b7 : τ ≤ Z - W ∨ (τ = Z - W + 1 / 4 ∧ (ρ c ≠ W → h c = Z - ρ c) ∧ (ρ c = W → h c ≤ Z - ρ c) ∧
      (ρ g ≠ W → h g = Z - ρ g)) := by
    rcases h7 with h | h | ⟨h, h'⟩
    · exact .inl h.le
    · exact .inl (by linarith)
    · exact .inr ⟨h, (h' c hc hcf).1, (h' c hc hcf).2, (h' g hg hgf).1⟩
  clear h1 h2 h3 h4 h5 h6 h7 h8
  rw [hρc] at a2 b1 b3 b4 b5 b7
  obtain ⟨a11, a12⟩ := a1
  obtain ⟨a21, a22⟩ := a2
  obtain ⟨a31, a32⟩ := a3
  rcases hW with rfl | rfl
  · -- `f` takes the first colour for its own
    rcases hρ f hf with e | e <;> rw [e] at bf ⊢
    swap
    · exfalso; linarith
    have hlt : h f < h c := by linarith
    rcases lt_trichotomy (h c) (Z - 3 / 2) with k | k | k
    · exact absurd ⟨k, hlt.trans k⟩ b5.2
    · exfalso
      have kf : h f < Z - 3 / 2 := hlt.trans_eq k
      rcases hρ g hg with eg | eg <;> rw [eg] at bg a31 a32 b2 b6
      · exact b6.2 ⟨by linarith, kf⟩
      · have : h g = Z - 5 / 2 := by
          by_contra hx; have := b2 hx kf.ne; norm_num at this
        linarith
    · left
      have hτ : τ ≤ Z - 3 / 2 := by
        rcases b7 with h | ⟨-, -, h, -⟩
        · exact h
        · exact absurd (h rfl) (not_le.2 k)
      by_cases kf : h f = Z - 3 / 2
      · linarith
      have kf : h f < Z - 3 / 2 := lt_of_le_of_ne (not_lt.1 fun hx => b5.1 ⟨k, hx⟩) kf
      rcases hρ g hg with eg | eg <;> rw [eg] at bg a31 a32 b2 b6
      · have := not_lt.1 fun hx => b6.2 ⟨hx, kf⟩
        linarith
      · have : h g = Z - 5 / 2 := by
          by_contra hx; have := b2 hx kf.ne; norm_num at this
        linarith
  · -- `f` takes the second colour for its own
    by_cases k : h c = Z - 3 / 2
    · rcases hρ g hg with eg | eg <;> rw [eg] at bg a31 a32 b2 b6 b7
      · have kg : h g ≠ Z - 3 / 2 := by intro hx; linarith
        have kf : h f = Z - 5 / 2 := by
          by_contra hx; have := b2 kg hx; norm_num at this
        right
        rcases b7 with h | ⟨-, -, -, h⟩
        · linarith
        · exact absurd (h (by norm_num)) kg
      · have kf := not_lt.1 fun hx => b6.2 ⟨show h g < Z - 5 / 2 by linarith, hx⟩
        have hτ : τ ≤ Z - 5 / 2 + 1 / 4 := by rcases b7 with h | ⟨h, -⟩ <;> linarith
        left
        rcases hρ f hf with e | e <;> rw [e] at bf ⊢ <;> linarith
    · have hτ : τ ≤ Z - 5 / 2 := by
        rcases b7 with h | ⟨-, h, -⟩
        · exact h
        · exact absurd (h (by norm_num)) k
      have kf : h f = Z - 5 / 2 := by
        by_contra hx; have := b1 k hx; norm_num at this
      exact .inr (by linarith)

/-- **A last signal of a follower `f` while another one, `c'`, is low**: the new target is not above the place, or it respects the
bound, or the place of `f` does not. -/
theorem Last.beside (L : Last H ρ h f z') (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) (hf : f ∈ H) (hc : c ∈ H) (hc' : c' ∈ H)
    (hcf : c ≠ f) (hcf' : c' ≠ f) (hρc : ρ c = 3 / 2) (hρc' : ρ c' = 3 / 2) (hX : X ≤ h c) (hl : h c' ≤ X - 5 / 12) :
    z' ≤ h f ∨ z' ≤ X + 4 / 3 - ρ f ∨ X + 4 / 3 - ρ f < h f := by
  obtain ⟨Z, W, τ, hW, h1, h2, -, -, -, -, h7, h8⟩ := L
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 (h2 c hc hcf)
  have a3 := abs_le.1 (h2 c' hc' hcf')
  rw [hρc] at a2
  rw [hρc'] at a3
  have hτ : τ ≤ Z - W := by
    rcases h7 with h | h | ⟨-, h⟩
    · exact h.le
    · linarith
    · exfalso
      obtain ⟨k1, k2⟩ := h c hc hcf
      rw [hρc] at k1 k2
      rcases hW with rfl | rfl
      · linarith [k2 rfl, a3.1]
      · linarith [k1 (by norm_num), a3.1]
  rcases h8 with ⟨h8, h9⟩ | ⟨-, h8⟩
  swap
  · exact .inl h8
  rcases hW with rfl | rfl <;> rcases hρ f hf with e | e <;> rw [e]
  · exact .inr (.inl (by linarith [a3.1]))
  · exact .inr (.inr (by linarith [a1.1, a2.2]))
  · exact .inr (.inl (by linarith [a3.1]))
  · exact .inr (.inl (by linarith [a3.1]))

/-- **A last signal of the low follower `c'` itself**: it stays at or below `X - 5/12`; or it goes to `X - 1/6` at most, and then
all others except `c` respect the bound. -/
theorem Last.climb (L : Last H ρ h c' z') (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) (hc : c ∈ H) (hcc : c ≠ c')
    (hρc : ρ c = 3 / 2) (hρc' : ρ c' = 3 / 2) (hX : X ≤ h c) (hX' : h c ≤ X + 1 / 3) (hl : h c' ≤ X - 5 / 12) :
    z' ≤ X - 5 / 12 ∨ (z' ≤ X - 1 / 6 ∧ ∀ g ∈ H, g ≠ c → h g ≤ X + 4 / 3 - ρ g) := by
  obtain ⟨Z, W, τ, hW, h1, h2, -, h4, h5, -, h7, h8⟩ := L
  have a1 := abs_le.1 h1
  have a2 := abs_le.1 (h2 c hc hcc)
  rw [hρc] at a2
  have up : z' ≤ h c' ∨ z' ≤ τ := by rcases h8 with h | h; exacts [.inr h.2, .inl h.2]
  rcases hW with rfl | rfl
  · have k : Z - 3 / 2 < h c := by linarith [a1.1]
    have hτ : τ ≤ Z - 3 / 2 := by
      rcases h7 with h | h | ⟨-, h⟩
      · exact h.le
      · linarith
      · have := (h c hc hcc).2 hρc
        rw [hρc] at this; linarith
    refine .inr ⟨by rcases up with h | h <;> linarith [a1.1], fun g hg hgc => ?_⟩
    by_cases hgf : g = c'
    · subst hgf; rw [hρc']; linarith
    rcases hρ g hg with e | e
    · have := (h5 c hc hcc g hg hgf (Ne.symm hgc)).1
      rw [hρc, e] at this
      have := not_lt.1 fun hx => this ⟨k, hx⟩
      rw [e]; linarith [a1.1]
    · have : h g = Z - ρ g := by
        by_contra hx
        have := h4 c hc hcc g hg hgf (by rw [hρc]; exact k.ne') hx
        rw [hρc, e] at this; norm_num at this
      rw [this, e]; linarith [a1.1]
  · left
    have hτ : τ ≤ h c - 3 / 4 := by
      rcases h7 with h | h | ⟨h, h'⟩
      · linarith [a2.1]
      · linarith [a2.1]
      · have := (h' c hc hcc).1 (by rw [hρc]; norm_num)
        rw [hρc] at this; linarith
    rcases up with h | h <;> linarith

/-- **What stays true for the followers other than `c`** while `c` is at `X` or higher: all of them respect the bound `X + 4/3 - ρ`,
places and targets; or `c'` is at `X - 5/12` or lower, and who rises from below its bound does not rise above it. -/
def Below (H : Finset (Fin N)) (ρ h z : Fin N → ℝ) (c c' : Fin N) (X : ℝ) : Prop :=
  (∀ g ∈ H, g ≠ c → h g ≤ X + 4 / 3 - ρ g ∧ z g ≤ X + 4 / 3 - ρ g) ∨
  (ρ c' = 3 / 2 ∧ (h c ≤ X + 1 / 3 ∧ z c ≤ h c) ∧ (h c' ≤ X - 5 / 12 ∧ z c' ≤ X - 5 / 12) ∧
    ∀ g ∈ H, g ≠ c → z g ≤ h g ∨ z g ≤ X + 4 / 3 - ρ g ∨ X + 4 / 3 - ρ g < h g)

theorem Below.lt (B : Below H ρ h z c c' X) (hρ : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2) (hc' : c' ∈ H) (hcc : c' ≠ c) :
    h c' < X := by
  rcases B with B | ⟨-, -, ⟨B, -⟩, -⟩
  · have := (B c' hc' hcc).1
    rcases hρ c' hc' with e | e <;> rw [e] at this <;> linarith
  · linarith

end numbers

/-! ## One half with last signals -/

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {s T : ℕ}

/-- **The events of one half with last signals**, two colours, from time `s` to `T`.  As in `SevenLastThenSignal.Half`, and a
follower may also obey a last signal (`Last`) while the leader is on its base column.  `calm` and `clear` say that last signals and
the legs of the leader do not overlap: while place or target of the leader is off the base column, no follower of the half is on
its way up, and none obeys a last signal. -/
structure Mixed (r : SepERun (axesAt δ) program w.1 w.junk) (H : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (s T : ℕ) : Prop where
  geo : Geo H a d ρ κ
  out : q ∉ H
  rows : ∀ g ∈ H, ρ g = 3 / 2 ∨ ρ g = 5 / 2
  step : ∀ t, s ≤ t → t < T →
    (r.Looks t q ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ (∀ g ∈ H, h (t + 1) g = h t g ∧ z (t + 1) g = z t g) ∧
      ((∃ Ξ, View H a d ρ κ (h t) Ξ (p t) (v t) (p' (t + 1)) (v' (t + 1))) ∨ (p t = 0 ∧ p' (t + 1) = 0))) ∨
    (¬ r.Looks t q ∧ ∃ f ∈ H, r.Looks t f ∧ p (t + 1) = p t ∧ v (t + 1) = v t ∧ p' (t + 1) = p' t ∧ v' (t + 1) = v' t ∧
      (∀ g ∈ H, h (t + 1) g = h t g ∧ (g ≠ f → ¬ r.Looks t g ∧ z (t + 1) g = z t g)) ∧
      (z (t + 1) f = h t f ∨
        (p t ≠ 0 ∧ ∃ Ξ, Obeyed H a d ρ (h t) f Ξ (p t) (v t) (z (t + 1) f) ∧ Ξ - 5 / 2 ≤ z (t + 1) f) ∨
        (p t = 0 ∧ Last H ρ (h t) f (z (t + 1) f)))) ∨
    (¬ r.Looks t q ∧ (∀ g ∈ H, ¬ r.Looks t g) ∧
      (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ p (t + 1) = p t + β * (p' t - p t) ∧ v (t + 1) = v t + β * (v' t - v t) ∧
        p' (t + 1) = p' t ∧ v' (t + 1) = v' t) ∧
      ∀ g ∈ H, ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ h (t + 1) g = h t g + β * (z t g - h t g) ∧ z (t + 1) g = z t g)
  calm : ∀ t, s ≤ t → t < T → p t ≠ 0 ∨ p' t ≠ 0 → ∀ g ∈ H, z t g ≤ h t g
  clear : ∀ t, s ≤ t → t < T → p' t ≠ 0 → ∀ f ∈ H, r.Looks t f → z (t + 1) f = h t f ∨ p t ≠ 0

namespace Mixed

variable (S : Mixed r H q a d ρ κ h z p v p' v' s T)

include S

/-- A leader with place and target on its base column stays there until its next *Look*. -/
theorem home {j k : ℕ} (hj : s ≤ j) (jk : j ≤ k) (hk : k ≤ T) (h0 : p j = 0) (h0' : p' j = 0)
    (hn : ∀ i, j ≤ i → i < k → ¬ r.Looks i q) : p k = 0 := by
  refine (Sys.run (P := fun i => p i = 0 ∧ p' i = 0) ⟨h0, h0'⟩ (fun i i1 i2 hP => ?_) k jk le_rfl).1
  obtain ⟨j1, j2⟩ := hP
  show p (i + 1) = 0 ∧ p' (i + 1) = 0
  rcases S.step i (by omega) (by omega) with ⟨hq', -⟩ | ⟨-, f, -, -, d1, -, d3, -⟩ | ⟨-, -, ⟨β, -, -, d1, -, d3, -⟩, -⟩
  · exact absurd hq' (hn i i1 i2)
  · exact ⟨by rw [d1, j1], by rw [d3, j2]⟩
  · exact ⟨by rw [d1, j1, j2]; ring, by rw [d3, j2]⟩

/-- **The leg before a time `k`** at which the leader is off its base column: since its last *Look*, place or target is off it. -/
theorem away {u k : ℕ} (hu : s ≤ u) (hk : k ≤ T) (hp : p k ≠ 0) (hn : ∀ j, u < j → j < k → ¬ r.Looks j q) :
    ∀ j, u < j → j ≤ k → p j ≠ 0 ∨ p' j ≠ 0 := by
  intro j j1 j2
  by_contra hx
  push Not at hx
  exact hp (S.home (by omega) j2 hk hx.1 hx.2 fun i i1 i2 => hn i (by omega) i2)

/-- On a leg the events are those of `Sys`: services and signals only. -/
theorem sys {u k : ℕ} (hu : s ≤ u) (hk : k ≤ T) (hp : p k ≠ 0) (hn : ∀ j, u < j → j < k → ¬ r.Looks j q)
    (hl : r.Looks u q) (V : ∃ Ξ, View H a d ρ κ (h u) Ξ (p u) (v u) (p' (u + 1)) (v' (u + 1))) :
    Sys r H q a d ρ κ h z p v p' v' u k := by
  refine ⟨S.geo, S.out, fun t t1 t2 => ?_⟩
  rcases S.step t (hu.trans t1) (by omega) with ⟨k1, k2, k3, k4, -⟩ | ⟨k1, f, hf, k2, k3, k4, k5, k6, k7, k8⟩ | k
  · refine .inl ⟨k1, k2, k3, k4, ?_⟩
    rcases t1.eq_or_lt with rfl | t1
    · exact V
    · exact absurd k1 (hn t t1 t2)
  · refine .inr (.inl ⟨k1, f, hf, k2, k3, k4, k5, k6, k7, ?_⟩)
    rcases k8 with k8 | ⟨-, Ξ, O, -⟩ | ⟨h0, -⟩
    · exact .inl k8
    · exact .inr ⟨Ξ, O⟩
    · left
      have t1 : u < t := lt_of_le_of_ne t1 fun e => k1 (e ▸ hl)
      have := (S.away hu hk hp hn t t1 t2.le).resolve_left (not_not.2 h0)
      exact (S.clear t (by omega) (by omega) this f hf k2).resolve_right (not_not.2 h0)
  · exact .inr (.inr k)

/-- **A leader off its base column at the time `k` is on a leg that began with a service** (or a final phase seen from off the base
column), and since then no follower of the half went up. -/
theorem leg {u₀ k : ℕ} (h0 : s ≤ u₀) (hk : k < T) (hex : ∃ u, u₀ ≤ u ∧ u < k ∧ r.Looks u q) (hp : p k ≠ 0) :
    ∃ u X, u₀ ≤ u ∧ u < k ∧ r.Looks u q ∧ (∀ j, u < j → j < k → ¬ r.Looks j q) ∧
      View H a d ρ κ (h u) X (p u) (v u) (p' (u + 1)) (v' (u + 1)) ∧
      OnLeg H a d ρ (fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X - ρ g') (h k) (p k) (v k) (p' k) (v' k) X ∧
      ∀ g ∈ H, h k g ≤ h u g := by
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look hex
  have V : ∃ Ξ, View H a d ρ κ (h u) Ξ (p u) (v u) (p' (u + 1)) (v' (u + 1)) := by
    rcases S.step u (by omega) (by omega) with ⟨-, d1, -, -, V | ⟨k1, k2⟩⟩ | ⟨hq', -⟩ | ⟨hq', -⟩
    · exact V
    · exact absurd (S.home (j := u + 1) (by omega) u2 hk.le (by rw [d1, k1]) k2 fun i i1 i2 => u4 i (by omega) i2) hp
    · exact absurd u3 hq'
    · exact absurd u3 hq'
  have S' := S.sys (by omega) hk.le hp u4 u3 V
  obtain ⟨X, V⟩ := V
  obtain ⟨L₀, hh⟩ := S'.view_leg (Q := fun g => ∀ g' ∈ H, κ g' < κ g → h u g' = X - ρ g') le_rfl u2 u3 V fun g _ hx => hx
  obtain ⟨L, low⟩ := leg_on S' (by omega) u2 le_rfl
    (fun j j1 j2 => S.calm j (by omega) (by omega) (S.away (by omega) hk.le hp u4 j (by omega) j2))
    (fun j j1 j2 => u4 j (by omega) j2) L₀
  exact ⟨u, X, u1, u2, u3, u4, V, L, fun g hg => (low g hg).trans_eq (hh g hg)⟩

/-- **A follower whose *Looks* change nothing stays between its place and its target.** -/
theorem between {c : Fin w.1.n} (hc : c ∈ H) {A B : ℝ} {i t : ℕ} (hi : s ≤ i) (it : i ≤ t) (ht : t ≤ T)
    (hn : ∀ j, i ≤ j → j < t → r.Looks j c → z (j + 1) c = h j c) (h0 : (A ≤ h i c ∧ h i c ≤ B) ∧ A ≤ z i c ∧ z i c ≤ B) :
    (A ≤ h t c ∧ h t c ≤ B) ∧ A ≤ z t c ∧ z t c ≤ B := by
  refine Sys.run (P := fun t => (A ≤ h t c ∧ h t c ≤ B) ∧ A ≤ z t c ∧ z t c ≤ B) h0 (fun j j1 j2 hP => ?_) t it le_rfl
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := hP
  show (A ≤ h (j + 1) c ∧ h (j + 1) c ≤ B) ∧ A ≤ z (j + 1) c ∧ z (j + 1) c ≤ B
  rcases S.step j (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, hf, -, -, -, -, hh, -⟩ | ⟨-, -, -, hh⟩
  · rw [(hh c hc).1, (hh c hc).2]; exact ⟨⟨i1, i2⟩, i3, i4⟩
  · rw [(hh c hc).1]
    by_cases hcf : c = f
    · subst hcf; rw [hn j j1 j2 hf]; exact ⟨⟨i1, i2⟩, i1, i2⟩
    · rw [((hh c hc).2 hcf).2]; exact ⟨⟨i1, i2⟩, i3, i4⟩
  · obtain ⟨β, b0, b1, e1, e2⟩ := hh c hc
    rw [e1, e2]
    exact ⟨⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 i3), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)],
      by nlinarith [mul_nonneg b0 (sub_nonneg.2 i4), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i2)]⟩, i3, i4⟩

/-- Such a follower keeps a target at or below its place. -/
theorem under {c : Fin w.1.n} (hc : c ∈ H) {i t : ℕ} (hi : s ≤ i) (it : i ≤ t) (ht : t ≤ T)
    (hn : ∀ j, i ≤ j → j < t → r.Looks j c → z (j + 1) c = h j c) (h0 : z i c ≤ h i c) : z t c ≤ h t c := by
  refine Sys.run (P := fun t => z t c ≤ h t c) h0 (fun j j1 j2 hP => ?_) t it le_rfl
  show z (j + 1) c ≤ h (j + 1) c
  rcases S.step j (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, -, hf, -, -, -, -, hh, -⟩ | ⟨-, -, -, hh⟩
  · rw [(hh c hc).1, (hh c hc).2]; exact hP
  · rw [(hh c hc).1]
    by_cases hcf : c = f
    · subst hcf; exact (hn j j1 j2 hf).le
    · rw [((hh c hc).2 hcf).2]; exact hP
  · obtain ⟨β, b0, b1, e1, e2⟩ := hh c hc
    rw [e1, e2]; nlinarith

/-- **A follower whose *Looks* change nothing for an epoch does not change its height any more.** -/
theorem same_height {c : Fin w.1.n} (hc : c ∈ H) {u u' t : ℕ} (hu : s ≤ u) (E : r.Epoch u u') (h1 : u' ≤ t) (ht : t ≤ T)
    (hn : ∀ k, u ≤ k → k < t → r.Looks k c → z (k + 1) c = h k c) : ∀ k, u' ≤ k → k ≤ t → h k c = h u' c := by
  have uu := E.1
  have rest : ∀ k, u' ≤ k → k ≤ t → z k c = h k c := by
    refine SevenSeenOver.settle E c h1 fun k a1 a2 hP => ?_
    rcases S.step k (by omega) (by omega) with ⟨hq, -, -, hh, -⟩ | ⟨-, f, hf, hl, -, -, -, -, hh, -⟩ | ⟨-, hn', -, hh⟩
    · rw [(hh c hc).1, (hh c hc).2]
      exact hP.resolve_right fun hx => S.out (looks_same hx hq ▸ hc)
    · rw [(hh c hc).1]
      by_cases hcf : c = f
      · subst hcf; exact hn k a1 a2 hl
      · rw [((hh c hc).2 hcf).2]; exact hP.resolve_right ((hh c hc).2 hcf).1
    · obtain ⟨β, -, -, e1, e2⟩ := hh c hc
      rw [e1, e2, hP.resolve_right (hn' c hc)]; ring
  intro k k1 k2
  have e := rest u' le_rfl h1
  have := (S.between hc (A := h u' c) (B := h u' c) (by omega) k1 (by omega) (fun j j1 j2 => hn j (by omega) (by omega))
    ⟨⟨le_rfl, le_rfl⟩, e.ge, e.le⟩).1
  exact le_antisymm this.2 this.1

/-- **`Below` is kept by every event** while `c` is at `X` or higher and its *Looks* change nothing, for three followers or more. -/
theorem below (h3 : 3 ≤ H.card) {c c' : Fin w.1.n} (hc : c ∈ H) (hc' : c' ∈ H) (hcc : c ≠ c') (hρc : ρ c = 3 / 2) {X : ℝ}
    {i t : ℕ} (hi : s ≤ i) (it : i ≤ t) (ht : t ≤ T) (hX : ∀ j, i ≤ j → j ≤ t → X ≤ h j c)
    (hn : ∀ j, i ≤ j → j < t → r.Looks j c → z (j + 1) c = h j c) (h0 : Below H ρ (h i) (z i) c c' X) :
    Below H ρ (h t) (z t) c c' X := by
  refine Sys.run (P := fun t => Below H ρ (h t) (z t) c c' X) h0 (fun j j1 j2 hP => ?_) t it le_rfl
  have hXj := hX j j1 j2.le
  show Below H ρ (h (j + 1)) (z (j + 1)) c c' X
  rcases S.step j (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, hf, hlf, -, -, -, -, hh, hz⟩ | ⟨-, -, -, hh⟩
  · rcases hP with hP | ⟨hP1, hP2, hP3, hP4⟩
    · exact .inl fun g hg hgc => by rw [(hh g hg).1, (hh g hg).2]; exact hP g hg hgc
    · refine .inr ⟨hP1, by rw [(hh c hc).1, (hh c hc).2]; exact hP2, by rw [(hh c' hc').1, (hh c' hc').2]; exact hP3,
        fun g hg hgc => by rw [(hh g hg).1, (hh g hg).2]; exact hP4 g hg hgc⟩
  · have e1 := fun g hg => (hh g hg).1
    have e2 := fun g hg hgf => ((hh g hg).2 hgf).2
    by_cases hfc : f = c
    · subst hfc
      have ez := hn j j1 j2 hlf
      rcases hP with hP | ⟨hP1, hP2, hP3, hP4⟩
      · exact .inl fun g hg hgc => by rw [e1 g hg, e2 g hg hgc]; exact hP g hg hgc
      · refine .inr ⟨hP1, by rw [e1 f hf, ez]; exact ⟨hP2.1, le_rfl⟩, by rw [e1 c' hc', e2 c' hc' (Ne.symm hcc)]; exact hP3,
          fun g hg hgc => by rw [e1 g hg, e2 g hg hgc]; exact hP4 g hg hgc⟩
    have hz' : z (j + 1) f ≤ h j f ∨ Last H ρ (h j) f (z (j + 1) f) := by
      rcases hz with hz | ⟨-, Ξ, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩, -⟩ | ⟨-, hz⟩
      · exact .inl hz.le
      · exact .inl hz
      · exact .inr hz
    rcases hP with hP | ⟨hP1, hP2, hP3, hP4⟩
    · -- all respect the bound
      refine .inl fun g hg hgc => ?_
      by_cases hgf : g = f
      · subst hgf
        rw [e1 g hg]
        refine ⟨(hP g hg hgc).1, ?_⟩
        rcases hz' with hz' | L
        · exact hz'.trans (hP g hg hgc).1
        obtain ⟨g', hg', hne⟩ := Finset.exists_mem_ne (show 1 < (H.erase c).card by rw [Finset.card_erase_of_mem hc]; omega) g
        rw [Finset.mem_erase] at hg'
        exact L.bound S.rows hg hc hg'.2 (Ne.symm hgc) hne hg'.1 hρc hXj (hP g hg hgc).1 (hP g' hg'.2 hg'.1).1
      · rw [e1 g hg, e2 g hg hgf]; exact hP g hg hgc
    by_cases hfc' : f = c'
    · -- the low follower itself
      subst hfc'
      have cl : z (j + 1) f ≤ X - 5 / 12 ∨ (z (j + 1) f ≤ X - 1 / 6 ∧ ∀ g ∈ H, g ≠ c → h j g ≤ X + 4 / 3 - ρ g) := by
        rcases hz' with hz' | L
        · exact .inl (hz'.trans hP3.1)
        · exact L.climb S.rows hc hcc hρc hP1 hXj hP2.1 hP3.1
      rcases cl with cl | ⟨cl, all⟩
      · refine .inr ⟨hP1, by rw [e1 c hc, e2 c hc hcc]; exact hP2, by rw [e1 f hf]; exact ⟨hP3.1, cl⟩, fun g hg hgc => ?_⟩
        by_cases hgf : g = f
        · subst hgf; rw [hP1]; exact .inr (.inl (by linarith))
        · rw [e1 g hg, e2 g hg hgf]; exact hP4 g hg hgc
      · refine .inl fun g hg hgc => ?_
        rw [e1 g hg]
        refine ⟨all g hg hgc, ?_⟩
        by_cases hgf : g = f
        · subst hgf; rw [hP1]; linarith
        rw [e2 g hg hgf]
        rcases hP4 g hg hgc with k | k | k
        · exact k.trans (all g hg hgc)
        · exact k
        · exact absurd (all g hg hgc) (not_le.2 k)
    · refine .inr ⟨hP1, by rw [e1 c hc, e2 c hc (Ne.symm hfc)]; exact hP2,
        by rw [e1 c' hc', e2 c' hc' (Ne.symm hfc')]; exact hP3, fun g hg hgc => ?_⟩
      by_cases hgf : g = f
      · subst hgf
        rw [e1 g hg]
        rcases hz' with hz' | L
        · exact .inl hz'
        · exact L.beside S.rows hg hc hc' (Ne.symm hfc) (Ne.symm hfc') hρc hP1 hXj hP3.1
      · rw [e1 g hg, e2 g hg hgf]; exact hP4 g hg hgc
  · have conv : ∀ {β x y B : ℝ}, 0 ≤ β → β ≤ 1 → x ≤ B → y ≤ B → x + β * (y - x) ≤ B := fun b0 b1 h1 h2 => by
      nlinarith [mul_nonneg b0 (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h1)]
    rcases hP with hP | ⟨hP1, hP2, hP3, hP4⟩
    · refine .inl fun g hg hgc => ?_
      obtain ⟨β, b0, b1, e1, e2⟩ := hh g hg
      rw [e1, e2]
      exact ⟨conv b0 b1 (hP g hg hgc).1 (hP g hg hgc).2, (hP g hg hgc).2⟩
    · refine .inr ⟨hP1, ?_, ?_, fun g hg hgc => ?_⟩
      · obtain ⟨β, b0, b1, e1, e2⟩ := hh c hc
        rw [e1, e2]
        exact ⟨conv b0 b1 hP2.1 (hP2.2.trans hP2.1), by nlinarith [hP2.2]⟩
      · obtain ⟨β, b0, b1, e1, e2⟩ := hh c' hc'
        rw [e1, e2]
        exact ⟨conv b0 b1 hP3.1 hP3.2, hP3.2⟩
      · obtain ⟨β, b0, b1, e1, e2⟩ := hh g hg
        rw [e1, e2]
        rcases le_or_gt (z j g) (h j g) with k | k
        · exact .inl (by nlinarith)
        · rcases hP4 g hg hgc with k' | k' | k'
          · exact absurd k (not_lt.2 k')
          · exact .inr (.inl k')
          · exact .inr (.inr (by nlinarith [mul_nonneg b0 (sub_nonneg.2 k.le)]))

/-- **Who is much too low for a last signal stays low**, while `c` is at `X` or higher. -/
theorem stays_dead {c c' : Fin w.1.n} (hc : c ∈ H) (hc' : c' ∈ H) (hcc : c ≠ c') {X B : ℝ} (hB : B < X + ρ c - 3)
    {i t : ℕ} (hi : s ≤ i) (it : i ≤ t) (ht : t ≤ T) (hX : ∀ j, i ≤ j → j ≤ t → X ≤ h j c)
    (h0 : h i c' ≤ B ∧ z i c' ≤ B) : h t c' ≤ B ∧ z t c' ≤ B := by
  refine Sys.run (P := fun t => h t c' ≤ B ∧ z t c' ≤ B) h0 (fun j j1 j2 hP => ?_) t it le_rfl
  obtain ⟨i1, i2⟩ := hP
  show h (j + 1) c' ≤ B ∧ z (j + 1) c' ≤ B
  rcases S.step j (by omega) (by omega) with ⟨-, -, -, hh, -⟩ | ⟨-, f, hf, hlf, -, -, -, -, hh, hz⟩ | ⟨-, -, -, hh⟩
  · rw [(hh c' hc').1, (hh c' hc').2]; exact ⟨i1, i2⟩
  · rw [(hh c' hc').1]
    refine ⟨i1, ?_⟩
    by_cases hcf : c' = f
    · subst hcf
      rcases hz with hz | ⟨-, Ξ, ⟨A, D, W, -, -, -, -, -, -, -, -, hz⟩, -⟩ | ⟨-, L⟩
      · exact hz.le.trans i1
      · exact hz.trans i1
      · have := L.dead hc hcc (hX j j1 j2.le)
        linarith
    · rw [((hh c' hc').2 hcf).2]; exact i2
  · obtain ⟨β, b0, b1, e1, e2⟩ := hh c' hc'
    rw [e1, e2]
    exact ⟨by nlinarith [mul_nonneg b0 (sub_nonneg.2 i2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 i1)], i2⟩

/-- **If `c` obeys a signal while `c'` waits on the same `Y`, then `c` is closer to the base than `c'`.** -/
theorem closer {c c' : Fin w.1.n} (hc : c ∈ H) (hc' : c' ∈ H) (hne : c' ≠ c) {s₁ k : ℕ} (E : r.Epoch s s₁) (h1 : s₁ ≤ k)
    (hk : k < T) (hp : p k ≠ 0) {Y x : ℝ} (O : Obeyed H a d ρ (h k) c Y (p k) (v k) x) (hw : h k c' = Y) : κ c < κ c' := by
  have G := S.geo
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E q
  obtain ⟨u, X₀, u1, u2, -, -, -, L, low⟩ := S.leg (u₀ := s) le_rfl hk ⟨u₀, v1, by omega, v3⟩ hp
  have hρ := G.row c' hc'
  obtain rfl : Y = X₀ := by
    by_contra hY
    have := ((L.wrong G O).2 hY c' hc' hne).2
    linarith
  by_contra hlt
  have hlt : κ c' < κ c := lt_of_le_of_ne (not_lt.1 hlt) fun e => hne (G.key c' hc' c hc e)
  have h1 := (L.right G O).1 c' hc' hlt
  linarith [low c' hc']

/-- **The case that was left by task 7235 is impossible.**  Two followers `c`, `c'` of a half obey a signal, `c` first at the time
`k` and `c'` at `k'`, and later *Looks* change nothing for them.  Both signals send to `Y₀ - ρ` or lower with `Y₀ ≤ X + 1/3`.  Then
they are not both at `X` at a later time `a₀`.  Last signals may lift any follower in between, `c'` too. -/
theorem not_both (h3 : 3 ≤ H.card) {c c' : Fin w.1.n} (hc : c ∈ H) (hc' : c' ∈ H) (hne : c' ≠ c) {X Y₀ : ℝ} (hY : Y₀ ≤ X + 1 / 3)
    {s₁ k k' a₀ : ℕ} (E : r.Epoch s s₁) (h1 : s₁ ≤ k) (kk : k < k') (ka : k' < a₀) (ha : a₀ < T)
    (hl : r.Looks k c) (hp : p k ≠ 0) {Y : ℝ} (O : Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c))
    (y1 : Y - 5 / 2 ≤ z (k + 1) c) (y2 : z (k + 1) c ≤ Y₀ - ρ c)
    (hp' : p k' ≠ 0) {Y' : ℝ} (O' : Obeyed H a d ρ (h k') c' Y' (p k') (v k') (z (k' + 1) c'))
    (y1' : Y' - 5 / 2 ≤ z (k' + 1) c') (y2' : z (k' + 1) c' ≤ Y₀ - ρ c')
    (hn : ∀ j, k < j → j < a₀ → r.Looks j c → z (j + 1) c = h j c) (hX : h a₀ c = X) (hX' : h a₀ c' = X) : False := by
  have G := S.geo
  have e1 := E.1
  -- the event at the time `k`
  have look : (∀ g ∈ H, h (k + 1) g = h k g) ∧ ∀ g ∈ H, g ≠ c → z (k + 1) g = z k g := by
    rcases S.step k (by omega) (by omega) with ⟨hq, -⟩ | ⟨-, f, -, hf, -, -, -, -, hh, -⟩ | ⟨-, hx, -⟩
    · exact absurd (looks_same hl hq ▸ hc) S.out
    · obtain rfl := looks_same hl hf
      exact ⟨fun g hg => (hh g hg).1, fun g hg hgc => ((hh g hg).2 hgc).2⟩
    · exact absurd hl (hx c hc)
  have zc : z (k + 1) c ≤ h (k + 1) c := by
    rw [look.1 c hc]
    obtain ⟨A, D, W, -, -, -, -, -, -, -, -, h9⟩ := O
    exact h9
  -- after it `c` only falls, and it is not below `X` before `a₀`
  have un : ∀ j, k + 1 ≤ j → j ≤ a₀ → z j c ≤ h j c := fun j j1 j2 =>
    S.under hc (by omega) j1 (by omega) (fun i i1 i2 => hn i (by omega) (by omega)) zc
  have hi : ∀ j, k + 1 ≤ j → j ≤ a₀ → X ≤ h j c := fun j j1 j2 => by
    rw [← hX]
    exact (S.between hc (A := z j c) (B := h j c) (by omega) j2 (by omega) (fun i i1 i2 => hn i (by omega) i2)
      ⟨⟨un j j1 j2, le_rfl⟩, le_rfl, un j j1 j2⟩).1.2
  have r1 := S.rows c hc
  have r2 := S.rows c' hc'
  -- at the time `k'` the follower `c` waits, so `c'` is closer
  have late : κ c' < κ c := by
    refine S.closer hc' hc (Ne.symm hne) E (by omega) (by omega) hp' O' ?_
    have := hi k' (by omega) ka.le
    obtain ⟨A, D, W, -, -, -, -, ho, -⟩ := O'
    rcases ho c hc (Ne.symm hne) with h9 | h9
    · exact h9
    · exfalso
      rcases r1 with e | e <;> rcases r2 with e' | e' <;> rw [e] at h9 <;> rw [e'] at y2' <;> linarith
  -- at the time `k` the follower `c'` is on its row
  have row : h k c' = Y - ρ c' := by
    have ho := O
    obtain ⟨A, D, W, -, -, -, -, ho, -⟩ := ho
    rcases ho c' hc' hne with h9 | h9
    · exact absurd (S.closer hc hc' hne E h1 (by omega) hp O h9) (not_lt.2 late.le)
    · exact h9
  have down := S.calm k (by omega) (by omega) (.inl hp)
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E q
  obtain ⟨u, X₀, u1, u2, -, -, -, L, low⟩ := S.leg (u₀ := s) le_rfl (show k < T by omega) ⟨u₀, v1, by omega, v3⟩ hp
  have right : Y = X₀ → Y ≤ X + 1 / 3 := fun e => by
    have := (L.right G (e ▸ O)).2.1
    linarith
  have start : h (k + 1) c' ≤ Y - ρ c' ∧ z (k + 1) c' ≤ Y - ρ c' := by
    rw [look.1 c' hc', look.2 c' hc' hne, ← row]; exact ⟨le_rfl, down c' hc'⟩
  rcases r1 with e | e
  swap
  · -- `c` has the last colour
    have := (S.stays_dead hc hc' (Ne.symm hne) (X := X) (B := X - 7 / 6) (by rw [e]; linarith) (by omega)
      (show k + 1 ≤ a₀ by omega) ha.le hi (by
        rw [e] at y2
        rcases r2 with e' | e' <;> rw [e'] at start <;> constructor <;> linarith [start.1, start.2])).1
    linarith
  by_cases hY0 : Y = X₀
  · -- the signal to `c` is right
    have hYX := right hY0
    rcases r2 with e' | e'
    swap
    · have := (S.stays_dead hc hc' (Ne.symm hne) (X := X) (B := X - 13 / 6) (by rw [e]; linarith) (by omega)
        (show k + 1 ≤ a₀ by omega) ha.le hi (by rw [e'] at start; constructor <;> linarith [start.1, start.2])).1
      linarith
    have B : Below H ρ (h (k + 1)) (z (k + 1)) c c' X := by
      refine .inr ⟨e', ⟨?_, zc⟩, by rw [e'] at start; constructor <;> linarith [start.1, start.2], fun g hg hgc => .inl ?_⟩
      · rw [look.1 c hc]
        obtain ⟨A, D, W, -, -, -, -, -, -, h9, -⟩ := O
        linarith
      · rw [look.1 g hg, look.2 g hg hgc]; exact down g hg
    have := (S.below h3 hc hc' (Ne.symm hne) e (by omega) (show k + 1 ≤ a₀ by omega) ha.le hi
      (fun j j1 j2 => hn j (by omega) j2) B).lt S.rows hc' hne
    linarith
  · -- the signal to `c` is wrong: all others are on their rows
    have W := (L.wrong G O).2 hY0
    have B : Below H ρ (h (k + 1)) (z (k + 1)) c c' X := by
      refine .inl fun g hg hgc => ?_
      rw [look.1 g hg, look.2 g hg hgc]
      have := (W g hg hgc).2
      have := down g hg
      rw [e] at y2
      constructor <;> linarith
    have := (S.below h3 hc hc' (Ne.symm hne) e (by omega) (show k + 1 ≤ a₀ by omega) ha.le hi
      (fun j j1 j2 => hn j (by omega) j2) B).lt S.rows hc' hne
    linarith

/-- **After three epochs every signal is read under the leader's own `Ξ`**, two colours, three followers or more, with last signals
that do not overlap with the legs of the leader.  `a₀` is the leader's last *Look*, `X` its reading there. -/
theorem reading (h3 : 3 ≤ H.card) {s₁ s₂ : ℕ} (E₁ : r.Epoch s s₁) (E₂ : r.Epoch s₁ s₂) {a₀ : ℕ} (h₀ : s₂ ≤ a₀)
    (hq : r.Looks a₀ q) {X : ℝ} (V : View H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))) :
    ∀ t, a₀ < t → t < T → p t ≠ 0 → (∀ k, a₀ < k → k < t → ¬ r.Looks k q) → ∀ f ∈ H, ∀ Ξ' x, r.Looks t f →
      Obeyed H a d ρ (h t) f Ξ' (p t) (v t) x → Ξ' = X := by
  have G := S.geo
  have e1 := E₁.1
  have e2 := E₂.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro at' tT hpt hn f hf Ξ' x hlf O
  by_contra hne
  have S' := S.sys (by omega) tT.le hpt hn hq ⟨X, V⟩
  have aw := S.away (by omega) tT.le hpt hn
  obtain ⟨L₀, hh⟩ := S'.view_leg (Q := fun _ => True) le_rfl at' hq V fun _ _ _ => trivial
  have hn' : ∀ k, a₀ + 1 ≤ k → k < t → ¬ r.Looks k q := fun k k1 k2 => hn k (by omega) k2
  have hd' : ∀ k, a₀ + 1 ≤ k → k ≤ t → ∀ g ∈ H, z k g ≤ h k g := fun k k1 k2 =>
    S.calm k (by omega) (by omega) (aw k (by omega) k2)
  obtain ⟨L, low⟩ := leg_on S' (by omega) at' le_rfl hd' hn' L₀
  have W := (L.wrong G O).2 hne
  have up : Ξ' ≤ X + 1 / 3 := by
    obtain ⟨A, D, W', hD, hN, hp1, hv1, -⟩ := id O
    obtain ⟨-, g, hg, σ, σ', s0, s1, -, -, o1, -⟩ := id L
    exact (G.circle hg s0 s1 o1 hD hN hp1 hv1).2.1
  -- the leader is not at a signal point under `X`, place and target
  have no : ∀ c ∈ H, ∀ k, a₀ + 1 ≤ k → k ≤ t → On (a c) (d c) X 1 (p k) (v k) → On (a c) (d c) X 1 (p' k) (v' k) → False := by
    intro c hc k k1 k2 o1 o2
    obtain ⟨A, D, W', hD, hN, hp, hv, -⟩ := O
    exact hne (G.at_point hc (stands S' (by omega) k2 le_rfl (fun j j1 j2 => hn' j (by omega) j2) o1 o2).1 hD hN hp hv)
  -- every other follower waits at the leader's last *Look*
  have waits : ∀ c ∈ H, c ≠ f → h a₀ c = X := by
    intro c hc hcf
    obtain ⟨w1, w2⟩ := W c hc hcf
    have lt := (L.wrong G O).1
    have lc := low c hc
    rw [hh c hc] at lc
    rcases V.1 c hc with h1 | h1 | ⟨h1, -, h2⟩
    · exact h1
    · exact absurd (le_antisymm (by linarith) lt) hne
    · exfalso
      obtain ⟨-, g, hg, σ, σ', s0, s1, s0', s1', o1, o2, -, c2, -⟩ := id V
      obtain ⟨es, rfl⟩ := G.ray hc hg one_pos s0 h2 o1
      subst es
      have : σ' = 1 := by
        by_contra hx
        exact h1.ne' (c2 (lt_of_le_of_ne s1' hx))
      subst this
      rcases S'.step a₀ le_rfl (by omega) with ⟨-, d1, d2, -, -⟩ | ⟨hq'', -⟩ | ⟨hq'', -⟩
      · exact no c hc _ le_rfl at' (by rw [d1, d2]; exact h2) o2
      · exact absurd hq hq''
      · exact absurd hq hq''
  -- its last move came before that *Look*, and from a signal
  have early : ∀ c ∈ H, c ≠ f → ∃ k Y, s₁ ≤ k ∧ k < a₀ ∧ r.Looks k c ∧ p k ≠ 0 ∧
      Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c) ∧ Y - 5 / 2 ≤ z (k + 1) c ∧ z (k + 1) c ≤ Ξ' - ρ c ∧
      ∀ j, k < j → j < a₀ → r.Looks j c → z (j + 1) c = h j c := by
    intro c hc hcf
    obtain ⟨w1, w2⟩ := W c hc hcf
    have wt := waits c hc hcf
    have hex : ∃ k, s₁ ≤ k ∧ k < t ∧ (r.Looks k c ∧ z (k + 1) c ≠ h k c) := by
      by_contra hno
      push Not at hno
      have eq := S.same_height hc (by omega) E₂ (show s₂ ≤ t by omega) tT.le hno
      have h5 := eq a₀ h₀ at'.le
      have h6 := eq t (by omega) le_rfl
      linarith
    obtain ⟨k, k1, k2, ⟨kl, kz⟩, k4⟩ := last_such hex
    have null : ∀ j, k < j → j < t → r.Looks j c → z (j + 1) c = h j c := fun j j1 j2 hl => by
      by_contra hx; exact k4 j j1 j2 ⟨hl, hx⟩
    have ev : h (k + 1) c = h k c ∧ ((p k ≠ 0 ∧ ∃ Y, Obeyed H a d ρ (h k) c Y (p k) (v k) (z (k + 1) c) ∧
        Y - 5 / 2 ≤ z (k + 1) c) ∨ (p k = 0 ∧ Last H ρ (h k) c (z (k + 1) c))) := by
      rcases S.step k (by omega) (by omega) with ⟨hq', -⟩ | ⟨-, f', hf', hl', -, -, -, -, hx, hz⟩ | ⟨-, hn'', -⟩
      · exact absurd (looks_same kl hq' ▸ hc) S.out
      · obtain rfl := looks_same kl hl'
        exact ⟨(hx c hc).1, hz.resolve_left kz⟩
      · exact absurd kl (hn'' c hc)
    have kb : k < a₀ := by
      by_contra hk
      rcases (not_lt.1 hk).eq_or_lt with rfl | h4
      · exact S.out (looks_same kl hq ▸ hc)
      rcases ev.2 with ⟨hp, Y, O', -⟩ | ⟨h0, -⟩
      · obtain rfl := ih k k2 h4 (by omega) hp (fun j j1 j2 => hn j j1 (by omega)) c hc Y _ kl O'
        obtain ⟨Lk, -⟩ := leg_on S' (by omega) h4 k2.le hd' (fun j j1 j2 => hn' j j1 (by omega)) L₀
        rcases (Lk.right G O').2.2.2.2 with h5 | ⟨h5, h6⟩
        · exact kz h5
        · exact no c hc k h4 k2.le h5 h6
      · have := (aw k h4 k2.le).resolve_left (not_not.2 h0)
        exact kz ((S.clear k (by omega) (by omega) this c hc kl).resolve_right (not_not.2 h0))
    rcases ev.2 with ⟨hp, Y, O', hY⟩ | ⟨-, hL⟩
    · have hz : z (k + 1) c ≤ h (k + 1) c := by
        rw [ev.1]
        obtain ⟨A, D, W', -, -, -, -, -, -, -, -, h9⟩ := O'
        exact h9
      have := (S.between hc (A := z (k + 1) c) (B := h (k + 1) c) (by omega) (show k + 1 ≤ t by omega) tT.le
        (fun j j1 j2 => null j (by omega) j2) ⟨⟨hz, le_rfl⟩, le_rfl, hz⟩).1.1
      exact ⟨k, Y, k1, kb, kl, hp, O', hY, by linarith, fun j j1 j2 => null j j1 (by omega)⟩
    · -- a last signal moves by `1/2` at most
      exfalso
      have hb := abs_le.1 hL.half
      rcases le_total (z (k + 1) c) (h k c) with hz | hz
      · have b1 := S.between hc (A := z (k + 1) c) (B := h k c) (by omega) (show k + 1 ≤ a₀ by omega) (by omega)
          (fun j j1 j2 => null j (by omega) (by omega)) ⟨⟨by rw [ev.1]; exact hz, ev.1.le⟩, le_rfl, hz⟩
        have b2 := S.between hc (A := z (k + 1) c) (B := h k c) (by omega) (show k + 1 ≤ t by omega) tT.le
          (fun j j1 j2 => null j (by omega) j2) ⟨⟨by rw [ev.1]; exact hz, ev.1.le⟩, le_rfl, hz⟩
        linarith [b1.1.2, b2.1.1, hb.1]
      · have b1 := S.between hc (A := h k c) (B := z (k + 1) c) (by omega) (show k + 1 ≤ a₀ by omega) (by omega)
          (fun j j1 j2 => null j (by omega) (by omega)) ⟨⟨ev.1.ge, by rw [ev.1]; exact hz⟩, hz, le_rfl⟩
        have b2 := S.between hc (A := h k c) (B := z (k + 1) c) (by omega) (show k + 1 ≤ t by omega) tT.le
          (fun j j1 j2 => null j (by omega) j2) ⟨⟨ev.1.ge, by rw [ev.1]; exact hz⟩, hz, le_rfl⟩
        linarith [b1.1.2, b2.1.1, hb.2]
  obtain ⟨c, hc, c', hc', hcc⟩ := Finset.one_lt_card.1 (show 1 < (H.erase f).card by
    have := Finset.pred_card_le_card_erase (s := H) (a := f); omega)
  rw [Finset.mem_erase] at hc hc'
  obtain ⟨k, Y, k1, k2, kl, hp, O₁, y1, y2, n1⟩ := early c hc.2 hc.1
  obtain ⟨k', Y', k1', k2', kl', hp', O₂, y1', y2', n2⟩ := early c' hc'.2 hc'.1
  rcases lt_trichotomy k k' with hk | rfl | hk
  · exact S.not_both h3 hc.2 hc'.2 (Ne.symm hcc) up E₁ k1 hk k2' (by omega) kl hp O₁ y1 y2 hp' O₂ y1' y2' n1
      (waits c hc.2 hc.1) (waits c' hc'.2 hc'.1)
  · exact hcc (looks_same kl kl')
  · exact S.not_both h3 hc'.2 hc.2 hcc up E₁ k1' hk k2 (by omega) kl' hp' O₂ y1' y2' hp O₁ y1 y2 n2
      (waits c' hc'.2 hc'.1) (waits c hc.2 hc.1)

end Mixed

end half

/-! ## One last signal of the program -/

section look

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {b σ : ℝ} {z : ℝ × ℝ}

/-- **Two followers of one half that are off their rows on the same side stand in one column**: both call the same leader, and only
the closest follower of the calling colour does so. -/
theorem same_side (ho : ¬ Odd n) (hb : Base n b) {R : GridView m} {K : Finset (Fin m)} {Ξ : ℝ} (hP : OnePattern n K R Ξ)
    {g g' : (ℝ × ℝ) × Fin m} (hg : g ∈ R) (hg' : g' ∈ R) (f1 : Foll n g.1.1) (f2 : Foll n g'.1.1) (c1 : OnCol n g.1.1)
    (c2 : OnCol n g'.1.1) (o1 : Own b g.1.1) (o2 : Own b g'.1.1)
    (h : (0 < off K Ξ g ∧ 0 < off K Ξ g') ∨ (off K Ξ g < 0 ∧ off K Ξ g' < 0)) : g.1.1 = g'.1.1 := by
  have n1 : off K Ξ g ≠ 0 := by rcases h with h | h; exacts [h.1.ne', h.1.ne]
  have n2 : off K Ξ g' ≠ 0 := by rcases h with h | h; exacts [h.2.ne', h.2.ne]
  obtain ⟨b₁, hb₁, cl₁, s1⟩ := (hP.1.2.1 g hg f1).2 n1
  obtain ⟨b₂, hb₂, cl₂, s2⟩ := (hP.1.2.1 g' hg' f2).2 n2
  have hcol := hP.2 g hg g' hg' f1 f2 n1 n2
  have hbb : b₁ = b₂ := by
    rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · have a1 := (s1.resolve_left fun h => absurd k1 (not_lt.2 h.1.le)).2
      have a2 := (s2.resolve_left fun h => absurd k2 (not_lt.2 h.1.le)).2
      by_contra hne
      rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 hb₁ with rfl | rfl <;>
        rcases (base_even ho).1 hb₂ with rfl | rfl <;>
        first
          | exact absurd rfl hne
          | exact absurd o1 a1
          | exact absurd o2 a2
    · have a1 := (s1.resolve_right fun h => absurd k1 (not_lt.2 h.1.le)).2
      have a2 := (s2.resolve_right fun h => absurd k2 (not_lt.2 h.1.le)).2
      rw [← own_unique hb hb₁ c1 o1 a1, ← own_unique hb hb₂ c2 o2 a2]
  subst hbb
  exact dist_one ho hb₁ c1 c2 (le_antisymm (cl₁ g' hg' f2 hcol.symm) (cl₂ g hg f1 hcol))

/-- **One *Look* that moves the follower `i` while all leaders are on their base columns** is a last signal in the sense of `Last`,
for at most two colours, if there is no waiting state and no homecoming. -/
theorem last_form (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hK : (palette col).card ≤ 2)
    (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H) (hb : Base n b) (hi : Foll n (x i).1) (hio : Own b (x i).1)
    (hT : SevenMixed.Turn col x i σ z) (hz : z ≠ x i) (hall : ∀ β p, Leads x β p → (x p).1 = β) :
    Last (halfOf x₀ b) (below col) (fun g => (x g).2) i z.2 := by
  obtain ⟨Q, σ', β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, hH', -⟩ | ⟨-, ⟨-, H, hW', -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu', -⟩⟩⟩
  · exact absurd ⟨_, (SevenOver.homeAt_iff hA).1 hH'⟩ hH
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  swap
  · exact absurd hu hu'
  rcases hs with ⟨-, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have h' : Team (lower (x i).2 x) col e := Service.team_shift h _
  have hT : tidy n Q = Q := tidy_eq (h'.sees_near hQ)
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hn, Ξ, k, ⟨hs1, k1, k2, ho₁, -⟩, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, k, hk, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- a signal needs a leader off its base column
    exfalso
    obtain ⟨l, -, rfl⟩ := (hQ q).1 hq
    have s1 : (x l).1 = (sig n (palette col).card b₁ Ξ (x i).1 k).1 := by have h9 := congrArg Prod.fst hs1; exact h9
    obtain ⟨σ, A, D, hσ, hA0, -, -, -, F⟩ := sig_form hb₁ (h.onCol hi) ho₁ hi k1 k2
    rw [F Ξ] at s1
    simp only at s1
    have := hall b₁ l ⟨hb₁, wide_of_near hn⟩
    rcases hσ with rfl | rfl <;> linarith
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  -- the view with the colour `k` for the robot itself
  obtain ⟨R, hRR⟩ : ∃ R, R = insert (((x i).1, (0 : ℝ)), k) Q := ⟨_, rfl⟩
  rw [← hRR] at hR hRep
  have mi : (((x i).1, (0 : ℝ)), k) ∈ R := by rw [hRR]; exact Finset.mem_insert_self _ _
  have mg : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ R := fun {g} hg => by
    rw [hRR]; exact Finset.mem_insert_of_mem (hQ.mem hg)
  have hP := hR.1
  have oi : off (palette col) Ξ (((x i).1, (0 : ℝ)), k) = (x i).2 - (Ξ + (x i).2 - (rk (palette col) k + 1 / 2)) := by
    unfold off row; simp only; ring
  have og : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = (x g).2 - (Ξ + (x i).2 - below col g) := fun g => by
    unfold off row below; simp only; ring
  have hm : ∀ {g}, g ∈ halfOf x₀ b → Foll n (x g).1 ∧ Own b (x g).1 := fun hg => (same_half h₀ h).1 hg
  have hki : ∀ g, below col g = rk (palette col) k + 1 / 2 ↔ col g = k := fun g => by
    unfold below
    constructor
    · intro h9
      exact rk_inj (mem_palette col g) hk (by exact_mod_cast (by linarith : (rk (palette col) (col g) : ℝ) = rk (palette col) k))
    · intro h9; rw [h9]
  have inj : ∀ {g}, Foll n (x g).1 → (x i).1 = (x g).1 → g = i := fun hg h9 => h.foll_inj hg hi h9.symm
  refine ⟨Ξ + (x i).2, rk (palette col) k + 1 / 2, t.2 + (x i).2, ?_, ?_, fun g hg hgi => ?_, fun g hg hgi n1 n2 => ?_,
    fun g hg hgi g' hg' hgi' n1 n2 => ?_, fun g hg hgi g' hg' hgi' hne => ?_, fun g hg hgi => ?_, ?_, ?_⟩
  · have k1 := rk_pos hk
    have k2 := (rk_le (palette col) k).trans hK
    rcases (show rk (palette col) k = 1 ∨ rk (palette col) k = 2 by omega) with h9 | h9 <;> rw [h9] <;> norm_num
  · rw [← oi]; exact (hP.1.2.1 _ mi hi).1
  · rw [← og]; exact (hP.1.2.1 _ (mg hgi) (hm hg).1).1
  · refine (hki g).2 (hP.2 _ (mg hgi) _ mi (hm hg).1 hi ?_ ?_)
    · rw [og]; exact sub_ne_zero.2 n1
    · rw [oi]; exact sub_ne_zero.2 n2
  · have := hP.2 _ (mg hgi) _ (mg hgi') (hm hg).1 (hm hg').1 (by rw [og]; exact sub_ne_zero.2 n1)
      (by rw [og]; exact sub_ne_zero.2 n2)
    simp only at this
    unfold below; rw [this]
  · have key := fun hh => hne (h.foll_inj (hm hg).1 (hm hg').1 (same_side ho hb hP (mg hgi) (mg hgi') (hm hg).1 (hm hg').1
      (h.onCol (hm hg).1) (h.onCol (hm hg').1) (hm hg).2 (hm hg').2 hh))
    rw [og, og] at key
    exact ⟨fun h9 => key (.inl ⟨sub_pos.2 h9.1, sub_pos.2 h9.2⟩), fun h9 => key (.inr ⟨sub_neg.2 h9.1, sub_neg.2 h9.2⟩)⟩
  · have key := fun hh => hgi (h.foll_inj (hm hg).1 hi (same_side ho hb hP (mg hgi) mi (hm hg).1 hi
      (h.onCol (hm hg).1) (h.onCol hi) (hm hg).2 hio hh))
    rw [og, oi] at key
    exact ⟨fun h9 => key (.inl ⟨sub_pos.2 h9.1, sub_pos.2 h9.2⟩), fun h9 => key (.inr ⟨sub_neg.2 h9.1, sub_neg.2 h9.2⟩)⟩
  · unfold Reply at hRep
    rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨hneed, ⟨hset, ⟨-, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · right; left; rw [ht]; unfold row; simp only; ring
    · refine .inr (.inr ⟨by rw [ht]; unfold row; simp only; ring, fun g hg hgi => ⟨fun h9 => ?_, fun h9 => ?_⟩⟩)
      · have h1 : (x g).2 - (x i).2 = row Ξ _ := hset.2 _ (mg hgi) (hm hg).1 fun h8 => h9 ((hki g).2 h8)
        show (x g).2 = Ξ + (x i).2 - below col g
        unfold row at h1; unfold below; linarith
      · -- another follower of the colour above its row is the closest one to the same base
        show (x g).2 ≤ Ξ + (x i).2 - below col g
        by_contra hgt
        have hgt : 0 < off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) := by rw [og]; linarith
        have hc := (hki g).1 h9
        obtain ⟨b₁, hN⟩ := hneed.1
        have hno₁ : ¬ Own b₁ (x i).1 := fun h8 => hno ⟨b₁, hN, h8⟩
        obtain ⟨hb₁, cl₁, -⟩ := hN
        obtain ⟨b₂, hb₂, cl₂, s2⟩ := (hP.1.2.1 _ (mg hgi) (hm hg).1).2 hgt.ne'
        have hno₂ := (s2.resolve_left fun h8 => absurd hgt (not_lt.2 h8.1.le)).2
        simp only at hno₂
        have hbb : b₁ = b₂ := by
          by_contra hne
          have o2 := (hm hg).2
          rcases (base_even ho).1 hb with rfl | rfl <;> rcases (base_even ho).1 hb₁ with rfl | rfl <;>
            rcases (base_even ho).1 hb₂ with rfl | rfl <;>
            first
              | exact absurd rfl hne
              | exact absurd hio hno₁
              | exact absurd o2 hno₂
        subst hbb
        have d1 := cl₁ _ (mg hgi) (hm hg).1 hc
        have d2 := cl₂ _ mi hi hc.symm
        exact hgi (inj (hm hg).1 (dist_one ho hb₁ (h.onCol hi) (h.onCol (hm hg).1) (le_antisymm d1 d2)))
    · exact absurd ht stay
    · left; rw [ht]; unfold row; simp only; ring
  · show ((x i).2 ≤ z.2 ∧ z.2 ≤ t.2 + (x i).2) ∨ (t.2 + (x i).2 ≤ z.2 ∧ z.2 ≤ (x i).2)
    rw [ez]
    rcases le_total 0 t.2 with h9 | h9
    · exact .inl ⟨by nlinarith, by nlinarith⟩
    · exact .inr ⟨by nlinarith, by nlinarith⟩

end look

/-! ## Signals in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **A last signal and a leg of the leader `l` overlap** at the time `u`; `b` is the base of `l`: the place or the target of `l`
is off the base column, and a follower of the half is on its way up or obeys a last signal at this time. -/
def Overlap (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (u : ℕ) : Prop :=
  Leads (plc r α c u) b l ∧ ((plc r α c u l).1 ≠ b ∨ (tgt r α c u l).1 ≠ b) ∧ ∃ g, Foll w.1.n (plc r α c u g).1 ∧ Own b (plc r α c u g).1 ∧
    ((plc r α c u g).2 < (tgt r α c u g).2 ∨ LastSignal r α c u g)

/-- **A stretch without overlap in the half of `l`**, at most two colours, even `n ≥ 8`.  Services, final phases and last signals may
come in any order.  `duo`, `near`, `quiet` and `view` are as in `SevenLastThenSignal.Unlifted`. -/
structure Apart (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  col : (palette w.1.col).card ≤ 2
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → r.Looks t l →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) ∨ SeesFinal r α c t l
  apart : ∀ t, s ≤ t → t < T → ¬ Overlap r α c b l t

namespace Apart

variable (B : Apart r α c e b b' l l' s T)

include B

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := by
  refine ⟨B.duo.n5, fun j => ?_, B.duo.two, w.2.2.2⟩
  rcases B.duo.cells t j with ⟨hb, hw⟩ | h
  · exact .inl ⟨hb, (B.near t h1 h2 _ j ⟨hb, hw⟩).1.1⟩
  · exact .inr h

/-- One *Look* of the leader, in the numbers of its half; or it looks on its base column and its target is on it too. -/
theorem look {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hq : r.Looks t l) : (∃ Ξ, LeadReads w.1.col (plc r α c t) l Ξ ∧
    View (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (far (plc r α c s) b) (fun g => (plc r α c t g).2) Ξ ((plc r α c t l).1 - b) (plc r α c t l).2
      ((tgt r α c (t + 1) l).1 - b) (tgt r α c (t + 1) l).2) ∨
    ((plc r α c t l).1 - b = 0 ∧ (tgt r α c (t + 1) l).1 - b = 0) := by
  have D := B.duo
  have h₀ := B.team le_rfl (h1.trans h2.le)
  have h := B.team h1 h2.le
  obtain ⟨-, -, hT⟩ := D.look hq
  obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
  by_cases hF : SeesFinal r α c t l
  · by_cases hx : (plc r α c t l).1 = b
    · right
      obtain ⟨a, ha, Ξ, hI⟩ := id hF
      have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
        obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
        have h8 := B.n8
        obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
        obtain ⟨i1, k1⟩ := (hNK g).1 hg
        obtain ⟨i2, k2⟩ := (hNK g').1 hg'
        rcases SevenSeenInside.one_off D (D.lead t) hI i1 i2 k1 k2 hne with h | h
        · exact ⟨g, (D.inner t i1).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
        · exact ⟨g', (D.inner t i2).foll, by rw [← SevenSeenOver.lev_gap, h, sub_self]⟩
      obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOver.lead_go h D.even (D.lead t) hT q2 q1
        (fun β p hp => (B.near t h1 h2.le β p hp).2) ha hI hex
      have base : zt.1 = b := by
        rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩
        · rw [h]
        · exact h
      refine ⟨by rw [hx, sub_self], ?_⟩
      rw [hz]; unfold partWay; simp only; rw [base, hx]; ring
    · obtain ⟨a, ha, Ξ, hI⟩ := id hF
      exact .inl ⟨Ξ, .inr ⟨a, ha, hI⟩, final_view h₀ h D.even (D.lead t) hT q2 q1
        (fun β p hp => (B.near t h1 h2.le β p hp).2) ha hI hx⟩
  · obtain ⟨a, Ξ, hI⟩ := (B.view t h1 h2 hq).resolve_right hF
    obtain ⟨S, O⟩ := lead_look h (D.lead t) hT hI hF
    have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact .inl ⟨Ξ, .inl ⟨a, hI⟩, V⟩

/-- **One *Look* of a follower of the half**, in numbers: it stays; or it obeys a signal of the leader, which is off its base
column; or it obeys a last signal, and all leaders are on their base columns. -/
theorem foll {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : f ∈ halfOf (plc r α c s) b) (hlf : r.Looks t f) :
    (tgt r α c (t + 1) f).2 = (plc r α c t f).2 ∨
    ((plc r α c t l).1 - b ≠ 0 ∧ ∃ Ξ, Obeyed (halfOf (plc r α c s) b) (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
      (below w.1.col) (fun g => (plc r α c t g).2) f Ξ ((plc r α c t l).1 - b) (plc r α c t l).2 (tgt r α c (t + 1) f).2 ∧
      Ξ - 5 / 2 ≤ (tgt r α c (t + 1) f).2) ∨
    (((plc r α c t l).1 - b = 0 ∧ Last (halfOf (plc r α c s) b) (below w.1.col) (fun g => (plc r α c t g).2) f
      (tgt r α c (t + 1) f).2) ∧ LastSignal r α c t f) := by
  have D := B.duo
  have hn := B.n8
  have h₀ := B.team le_rfl (h1.trans h2.le)
  have h := B.team h1 h2.le
  obtain ⟨-, x2, hT⟩ := D.look hlf
  obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 hf
  by_cases hm : tgt r α c (t + 1) f = plc r α c t f
  · exact .inl (by rw [hm])
  obtain ⟨q1, q2⟩ := B.quiet t h1 h2.le
  right
  by_cases hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β
  · left
    obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hff hT hm hoff
    obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hff) hfo Rd.own
    obtain rfl := h.lead_one (D.lead t) Rd.lead
    refine ⟨fun h0 => ?_, Ξ, obeyed_of h₀ h hff Rd r1 r2, ?_⟩
    · obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form Rd.lead.1 (h.onCol hff) Rd.own hff Rd.k1 Rd.k2
      have h9 : (plc r α c t l).1 = b + σ * a := congrArg Prod.fst (Rd.point.trans (hs Ξ))
      rcases hσ with rfl | rfl <;> linarith
    · have hk : (k : ℝ) ≤ 2 := by exact_mod_cast Rd.k2.trans B.col
      refine le_trans ?_ r1
      unfold row; linarith
  · push Not at hoff
    exact .inr ⟨⟨by rw [hoff b l (D.lead t), sub_self], last_form h₀ h D.even B.col q1 q2 (D.lead t).1 hff hfo hT hm hoff⟩,
      hff, ⟨hlf, hm⟩, hoff⟩

/-- **The events of the half of `l`** are those of `Mixed`. -/
theorem mixed (hsT : s ≤ T) : Mixed r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b)
    (below w.1.col) (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
    (fun t => (plc r α c t l).1 - b) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2)
    s T := by
  have D := B.duo
  have h₀ := B.team le_rfl hsT
  have hn := B.n8
  refine ⟨geo_of h₀ D.even (by omega) (D.lead s).1, fun hm => h₀.not_foll (D.lead s) (mem_half.1 hm).1, fun g _ => ?_,
    fun t h1 h2 => ?_, fun t h1 h2 hoff g hg => ?_, fun t h1 h2 hoff f hf hlf => ?_⟩
  · have k1 := rk_pos (mem_palette w.1.col g)
    have k2 := (rk_le (palette w.1.col) (w.1.col g)).trans B.col
    unfold below
    rcases (show rk (palette w.1.col) (w.1.col g) = 1 ∨ rk (palette w.1.col) (w.1.col g) = 2 by omega) with h9 | h9 <;>
      rw [h9] <;> norm_num
  · have h := B.team h1 h2.le
    have keep : ∀ i, ¬ r.Looks t i → tgt r α c (t + 1) i = tgt r α c t i := fun i hi => by
      rcases D.one t i with ⟨β, -, -, -, h2⟩ | h'
      · exact h2
      · exact absurd h'.1 hi
    by_cases hq : r.Looks t l
    · obtain ⟨-, x2, -⟩ := D.look hq
      refine .inl ⟨hq, by simp only [x2], by simp only [x2], fun g hg => ⟨by simp only [x2], ?_⟩,
        (B.look h1 h2 hq).imp (fun ⟨Ξ, _, V⟩ => ⟨Ξ, V⟩) id⟩
      show (tgt r α c (t + 1) g).2 = (tgt r α c t g).2
      rw [keep g fun hx => h₀.not_foll (D.lead s) (looks_same hx hq ▸ (mem_half.1 hg).1)]
    by_cases hf : ∃ f ∈ halfOf (plc r α c s) b, r.Looks t f
    · obtain ⟨f, hf, hlf⟩ := hf
      obtain ⟨-, x2, -⟩ := D.look hlf
      refine .inr (.inl ⟨hq, f, hf, hlf, by simp only [x2], by simp only [x2], by simp only [keep l hq], by simp only [keep l hq],
        fun g hg => ⟨by simp only [x2], fun hgf => ?_⟩, ?_⟩)
      · have hx : ¬ r.Looks t g := fun hx => hgf (looks_same hx hlf)
        exact ⟨hx, by simp only [keep g hx]⟩
      · exact (B.foll h1 h2 hf hlf).imp id (Or.imp id And.left)
    · push Not at hf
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
  · obtain ⟨g1, g2⟩ := (same_half h₀ (B.team h1 h2.le)).1 hg
    by_contra hlt
    exact B.apart t h1 h2 ⟨D.lead t, hoff.imp sub_ne_zero.1 sub_ne_zero.1, g, g1, g2, .inl (not_le.1 hlt)⟩
  · obtain ⟨g1, g2⟩ := (same_half h₀ (B.team h1 h2.le)).1 hf
    rcases B.foll h1 h2 hf hlf with h9 | ⟨h9, -⟩ | ⟨-, h9⟩
    · exact .inl h9
    · exact .inr h9
    · exact absurd ⟨D.lead t, .inr (sub_ne_zero.1 hoff), f, g1, g2, .inr h9⟩ (B.apart t h1 h2)

/-- **Every signal of `l` is right after four epochs**, two colours, without overlap. -/
theorem right {m t : ℕ} {f : Fin w.1.n} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h2 : t < T)
    (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hM : SevenNoSink.Moves r α c t f)
    (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) : RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, l4⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have h₀ := B.team le_rfl (show s ≤ T by omega)
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.mixed (show s ≤ T by omega)
  obtain ⟨-, x2, hT⟩ := D.look hM.1
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) h2.le
  obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hf hT hM.2 hoff
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hf) ho Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  have O := obeyed_of h₀ h hf Rd r1 r2
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
  have off : (plc r α c t l).1 - b ≠ 0 := fun h0 => by
    obtain ⟨σ, a, d, hσ, ha, -, -, -, hs⟩ := sig_form Rd.lead.1 (h.onCol hf) Rd.own hf Rd.k1 Rd.k2
    have h9 : (plc r α c t l).1 = b + σ * a := congrArg Prod.fst (Rd.point.trans (hs Ξ))
    rcases hσ with rfl | rfl <;> linarith
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₄ l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨X, hX, V⟩ := (B.look (show s ≤ u by omega) (show u < T by omega) u3).resolve_right fun h0 => by
    obtain ⟨-, x3, -⟩ := D.look u3
    exact off (S.home (j := u + 1) (by omega) u2 h2.le (by simp only [x3]; exact h0.1) h0.2 fun i i1 i2 => u4 i (by omega) i2)
  obtain rfl := S.reading (half_three h₀ D.even hn (D.lead s).1) E₁ E₂ (show s₂ ≤ u by omega) u3 V t u2 h2 off u4 f hm Ξ _ hM.1 O
  have S' := S.sys (show s ≤ u by omega) h2.le off u4 u3 ⟨Ξ, V⟩
  obtain ⟨L₀, -⟩ := S'.view_leg (Q := fun _ => True) le_rfl u2 u3 V fun _ _ _ => trivial
  obtain ⟨L, -⟩ := leg_on S' (by omega) u2 le_rfl
    (fun j j1 j2 => S.calm j (by omega) (by omega) (S.away (by omega) h2.le off u4 j (by omega) j2))
    (fun k k1 k2 => u4 k (by omega) k2) L₀
  obtain ⟨-, r3, -, -, r5⟩ := L.right S.geo O
  -- the target is not the place, and both are in one column
  have hcol : (tgt r α c (t + 1) f).1 = (plc r α c t f).1 := by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  obtain ⟨o1, o2⟩ := r5.resolve_left fun hx => hM.2 (Prod.ext hcol hx)
  have p1 := on_iff.1 o1
  have p2 := on_iff.1 o2
  rw [onWay_one, ← h₀.same_signal h (mem_half.1 hm).1] at p1 p2
  have hk : k = rk (palette w.1.col) (w.1.col f) := (h.way_decode (Ξ := Ξ) (D.lead t).1 hf ho hf ho zero_le_one le_rfl Rd.k1 Rd.k2 (by
    rw [onWay_one, ← p1]; exact Rd.point)).2.2
  subst hk
  refine ⟨Ξ, u, u2, u3, u4, hX, Rd, r1, fun t' t1 hn' => ?_⟩
  have stand : plc r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f ∧ tgt r α c t' l = signalFor w.1.col (plc r α c t) b Ξ f := by
    induction t', t1 using Nat.le_induction with
    | base => exact ⟨p1, p2⟩
    | succ t' t1 ih =>
      obtain ⟨i1, i2⟩ := ih fun k k1 k2 => hn' k k1 (by omega)
      obtain ⟨β, -, -, x3, x4⟩ := (D.one t' l).resolve_right fun hx => hn' t' t1 (by omega) hx.1
      exact ⟨by rw [x3, i1, i2, SevenSeenInside.way_rest], by rw [x4, i2]⟩
  exact stand.1

end Apart

/-- **Two colours: after four epochs a signal is right, or a last signal overlapped with a leg of the leader in the same half**, even
`n ≥ 8`, under the hypotheses `Seen` and `Inside` of `InsideEnds`.  Last signals that do not overlap with a leg do no harm. -/
theorem right_or_overlap (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hK : (palette w.1.col).card ≤ 2)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 4 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧
      (RightSignal r α c b l t f ∨ ∃ u, s ≤ u ∧ u ≤ t ∧ Overlap r α c b l u) := by
  have sm := epochs_le hE
  obtain ⟨e, b, b', l, l', D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  have main : ∀ {b b' l l'}, Duo r α c e b b' l l' → Own b (plc r α c t f).1 → ∃ b l, Leads (plc r α c t) b l ∧
      Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨ ∃ u, s ≤ u ∧ u ≤ t ∧ Overlap r α c b l u) := by
    intro b b' l l' D hfo
    refine ⟨b, l, D.lead t, hfo, ?_⟩
    by_cases c1 : ∃ u, s ≤ u ∧ u ≤ t ∧ Overlap r α c b l u
    · exact .inr c1
    have B : Apart r α c e b b' l l' s (t + 1) := ⟨D, hn, hK, fun u a1 a2 => hN u a1 (by omega),
      fun u a1 a2 => hQ u a1 (by omega), fun u a1 a2 hl => hV u a1 (by omega) b l (D.lead u) hl,
      fun u a1 a2 hx => c1 ⟨u, a1, Nat.lt_succ_iff.1 a2, hx⟩⟩
    exact .inl (B.right hE h1 (Nat.lt_succ_self t) hf hfo hM hoff)
  by_cases hfo : Own b (plc r α c t f).1
  · exact main D hfo
  · refine main D.symm ?_
    by_contra hfo'
    exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 hfo hfo')

/-- **`LateRight` for at most two colours**: the text of `SevenLateSignals.LateRight` with this one more hypothesis.  STATED, OPEN. -/
def LateRightTwo : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ t f, m ≤ t → t < T → Foll w.1.n (plc r α c t f).1 → SevenNoSink.Moves r α c t f →
    (∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) →
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ RightSignal r α c b l t f

/-- **From `C` epochs on no last signal overlaps with a leg of the leader of the same half**, at most two colours, even `n ≥ 8`.
STATED, OPEN.  The number `C` is chosen before the team, the run and the stretch. -/
def LateApartTwo : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 8 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card ≤ 2 →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) →
  ∀ u, m ≤ u → u < T → ∀ b l, ¬ Overlap r α c b l u

/-- **`LateRightTwo` follows from `LateApartTwo`**, with four epochs more. -/
theorem lateRightTwo_of (hA : LateApartTwo) : LateRightTwo := by
  obtain ⟨C, hA⟩ := hA
  refine ⟨C + 4, fun δ hδ w hn ho h2 hK r hr α c hF s m T hE hmT hyp t f h1 h3 hf hM hoff => ?_⟩
  obtain ⟨s', E₁, E₂⟩ := epochs_add C hE
  have a1 := epochs_le E₁
  have a2 := epochs_le E₂
  obtain ⟨b, l, hl, hfo, h | ⟨u, u1, u2, hu⟩⟩ := right_or_overlap hδ hr hn ho h2 hK hF
    (fun l t h1 => hyp.1 l t (a1.trans h1)) (fun t h1 => hyp.2 t (a1.trans h1)) E₂ h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, h⟩
  · exact absurd hu (hA δ hδ w hn ho h2 hK r hr α c hF s s' T E₁ (by omega) hyp u u1 (by omega) b l)

end runs

end SevenLiftedSignals
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
