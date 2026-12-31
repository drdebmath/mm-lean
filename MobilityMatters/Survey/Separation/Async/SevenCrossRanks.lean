module

public import MobilityMatters.Survey.Separation.Async.SevenLowRanks
public import MobilityMatters.Survey.Separation.Async.SevenLiftedSignals

@[expose] public section

/-!
# Seventh revision for `separation/async`: last signals of the other half, two colours or more, even `n ≥ 8`

Hub task 7255, which continues 7246 (`Async/SevenLowRanks.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on pp. 187-188,
LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one:
nothing here says that the paper is right or wrong.  No survey row is booked.

`SevenLowRanks.right_or_both` left a third case: a last signal was obeyed in the OTHER half, the leader saw a final phase from its base
column, and two followers of its half have low ranks.  **This case is narrowed here, not removed.**  It needs one of two things more:

* `Crossed`: some leader has its place or target off its base column while a follower of the other half has its target above its place, or
  obeys a last signal;
* `Twice`: four colours or more, and a follower of the last colour in the other half was lifted by two last signals.

So without a crossing one lift is not enough, and up to three colours only a crossing is left.  Both count only after the first epoch.
**`SevenSeen.InsideEnds`, `LateRight` and `LateServiceFirst` stay OPEN**, and last signals of the same half are not treated.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: late signals are right | `SevenLateSignals.LateRight` | **OPEN**, not used here |
| ours: services come first after a fixed number of epochs | `SevenLateSignals.LateServiceFirst` | **OPEN**, not used here |
| ours: readings of final phases only fall while one half only falls | `SevenCrossRanks.Fits.mono` | PROVED, in numbers (CONDITIONAL: three followers or more in the half) |
| ours: how far last signals lift a follower of the last colour | `SevenCrossRanks.start`, `SevenCrossRanks.climb` | PROVED, in numbers (CONDITIONAL: every event is one of `Rise`, three followers or more in the half, which only fall; `rise` and `excluded` prove this for runs) |
| p. 188, LAST SIGNAL: the follower goes to at most `1/4` above the row that it takes for its own | `SevenCrossRanks.last_lift` | PROVED, one *Look* (CONDITIONAL: `n` even, no waiting view and no homecoming, all leaders on their base columns) |
| pp. 187-188: a final phase in the view of a leader | `SevenCrossRanks.final_fits` | PROVED (CONDITIONAL: `n` even, some follower exactly on its row) |
| ours: the leader was called down before a wrong signal | `SevenCrossRanks.called` | PROVED (CONDITIONAL: `Half`, `Sees`) |
| ours: no signal is read under another `Ξ` than that of the last view of its leader | `SevenCrossRanks.no_bad` | PROVED (CONDITIONAL: `Half`, `Sees`, three followers or more, no target of the half above its place, that last view at least five epochs after the start, and `Excluded`) |
| ours: before a wrong signal the whole other half waits | `SevenCrossRanks.far_waits` | PROVED (CONDITIONAL: `Pair`, `Unlifted` for this leader only, one epoch and a *Look* of the other leader before, no `Crossed`) |
| ours: `Excluded` holds in runs | `SevenCrossRanks.excluded` | PROVED (CONDITIONAL: the same, two epochs before, no `Crossed` and no `Twice`) |
| ours: every signal of `l` is right after 6 epochs | `SevenCrossRanks.right` | PROVED (CONDITIONAL: `Pair`, `Unlifted` for `l`, no `Crossed` and no `Twice` after the first epoch) |
| ours: `right_or_both` with its third case narrowed | `SevenCrossRanks.right_or_twice` | PROVED (CONDITIONAL: an admitted run from a frame, `n ≥ 8`, `n` even, two colours or more, `Seen`, `Inside`) |
| ours: the same without `Twice` | `SevenCrossRanks.right_or_crossed` | PROVED (CONDITIONAL: the same, and at most three colours) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `SevenStartEnds.Seen`, for all leaders: each *Look* of a leader is in a sound view or a homecoming (or the break is complete).
* `SevenSeen.Inside`, for all leaders: neither place nor target is outside the base.
* `Pair`: the two leaders, `n ≥ 8` and even; both leaders stay within `1/3` of their base columns and not outside, no waiting state, no
  homecoming, every view of a leader is a service or a final phase.  Used only inside this file; `right_or_twice` proves it from its own
  hypotheses.
* `SevenLastThenSignal.Unlifted`, for a leader `l`: the same with only the views of `l`, and no follower of `l` obeys a last signal.
* `SevenLastThenSignal.Half`, `SevenLowRanks.Sees`: the events of one half in numbers; `Unlifted.half` and `SevenLowRanks.sees` prove them.

As in `Async/SevenLateSignals.lean`, only signals given while a leader is off its base column are meant (`hoff`), and `RightSignal` says
that the leader *can* read the `Ξ` in its last view.

## Why

`κ` is the number of colours, the row of rank `k` is `k + 1/2` below `Ξ`.  The steps are those of `Async/SevenLowRanks.lean`.  Let a signal to
`f` be read under `Y`, not under the `X` of the last view of its leader `q`, at the time `a₀`.  Then all other followers of the half wait on
`X` at `a₀`, and at some time `k < a₀` all followers of the half but one were on their rows under some `Y'`, with
`Y' ≤ X + (κ + 1/2) - 7/6`.  Between `k` and `a₀` the leader was called down, at a time `j`; there a follower `g` of the last colour is within `1/4`
of its row.  If `g` is in the half of `q`, the old argument goes through.  Let `g` be in the other half.

1. **Where `g` starts** (`start`).  The final phase at `j` is read at `Y'` or lower, since all but one of the half of `q` are on their rows
   under `Y'` or below.  So `g` is at most at `Y' - (κ + 1/2) + 1/4 ≤ X - 11/12`.  Its target could be higher, from an older last signal; but
   that one was read under a `Ξ` of at most `Y'` too, and in the last row, so the same bound holds for the target.
2. **How far one last signal lifts** (`last_lift`).  `g` takes some row for its own, is within `1/4` of it, and goes at most `1/4` above it: at
   most `1/2` up.
3. **One is not enough** (`climb`).  After one lift place and target are at most at `X - 5/12`.  But `g` waits on `X` at `a₀` (step 5).
4. **Two need four colours.**  Two followers of the half of `q` are at `X` or higher until `a₀`, and not both are above their rows, so a final
   phase is read at `X + 3/2` or higher: `g` is too low for the row of rank 1.  The first lift is in a row of rank less than `κ`, so it is
   read at `X + κ - 7/6` or lower, and later final phases are not read higher (`Fits.mono`).  A second lift in the row of rank `k ≥ 2` ends at
   `X + κ - k - 17/12` at most, and for `κ ≤ 3` this is again at most `X - 5/12`.
5. **`g` waits on `X`** (`far_waits`).  The old proof needs that the other half only falls.  It is needed only from the last *Look* of one of the
   leaders before `a₀` on, and in that window some leader is always off its base column, with its place or its target (`away`).  So there a
   rise or a last signal in the other half is a crossing (`window`).

## Search

Random runs of the program in exact arithmetic (about 10 CPU-minutes; `(n, κ)` = (8,3), (8,4), (10,3)).  This is evidence and no proof.

* From idle starts: 115,747 signals for (8,3) and (8,4) together, none under a wrong reading, and no crossing.
* From planted old targets a last signal was read in the row of another colour, up to three times for one follower, always in the first
  epoch.  After such lifts 784 services were scripted, and no signal had another reading.
* A last signal while the target of a leader was off its base column was met twice, from planted states, in the first epoch only.
* No run had all that the third case of `right_or_both` asks for, so the search says nothing about whether that case can occur.
* Controls: the known homecoming of task 7160 is found again, and planted deep targets give wrong ranks in the first epoch.

Whether a run from a frame reaches `Crossed` after its first epoch, or `Twice`, is open.

## What is left (a flat list)

1. **Last signals of the same half**, as in `Async/SevenLastThenSignal.lean`.
2. **`Crossed`** after the first epoch, any number of colours.
3. **`Twice`**, for four colours or more: the numbers alone do not exclude it here.
4. From `LateRight` to `LateServiceFirst`, `n = 6` and odd `n`: not treated here.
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

namespace SevenCrossRanks

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenNoSink (looks_same)
open SevenSeenInside (seenBy)
open SevenSeenService
open SevenSeenOver (lead_go)
open SevenLateSignals (last_look leg_on stands gate_both half_three obeyed_of RightSignal)
open SevenLastThenSignal (Half Unlifted)
open SevenLowRanks (Bad signal waits wrong_one stays_low sees sigA_ne other_waits obeyed_unique view_unique)

/-! ## How far last signals lift one follower, in numbers -/

section numbers

variable {N : ℕ} {H : Finset (Fin N)} {ρ y y' : Fin N → ℝ} {Z Z' X Y : ℝ}

/-- **The followers `H` of one half fit a final phase** under `Z`: all are within `1/4` of their rows, at most one of them is above its
row, and at most one is below. -/
def Fits (H : Finset (Fin N)) (ρ y : Fin N → ℝ) (Z : ℝ) : Prop :=
  (∀ g ∈ H, |y g - (Z - ρ g)| ≤ 1 / 4) ∧ ∀ g ∈ H, ∀ g' ∈ H, g ≠ g' →
    ¬ (Z - ρ g < y g ∧ Z - ρ g' < y g') ∧ ¬ (y g < Z - ρ g ∧ y g' < Z - ρ g')

/-- Two followers at `X` or higher: the final phase is read at `X + 3/2` or higher. -/
theorem Fits.low (F : Fits H ρ y Z) (row : ∀ g ∈ H, 3 / 2 ≤ ρ g) {g g' : Fin N} (hg : g ∈ H) (hg' : g' ∈ H) (hne : g ≠ g')
    (h : X ≤ y g) (h' : X ≤ y g') : X + 3 / 2 ≤ Z := by
  by_contra hx
  have := row g hg
  have := row g' hg'
  exact (F.2 g hg g' hg' hne).1 ⟨by linarith, by linarith⟩

/-- **Readings of final phases only fall**, if three followers or more only fall. -/
theorem Fits.mono (F : Fits H ρ y Z) (F' : Fits H ρ y' Z') (h3 : 3 ≤ H.card) (hy : ∀ g ∈ H, y' g ≤ y g) : Z' ≤ Z := by
  by_contra hx
  push Not at hx
  obtain ⟨g₁, h1, g₂, h2, g₃, h3, n1, n2, n3⟩ := Finset.two_lt_card.1 (show 2 < H.card by omega)
  have key : ∀ g ∈ H, Z - ρ g < y g ∨ y' g < Z' - ρ g := fun g hg => by
    by_contra hk
    push Not at hk
    linarith [hy g hg, hk.1, hk.2]
  rcases key g₁ h1 with a | a <;> rcases key g₂ h2 with b | b <;> rcases key g₃ h3 with c | c
  · exact (F.2 g₁ h1 g₂ h2 n1).1 ⟨a, b⟩
  · exact (F.2 g₁ h1 g₂ h2 n1).1 ⟨a, b⟩
  · exact (F.2 g₁ h1 g₃ h3 n2).1 ⟨a, c⟩
  · exact (F'.2 g₂ h2 g₃ h3 n3).2 ⟨b, c⟩
  · exact (F.2 g₂ h2 g₃ h3 n3).1 ⟨b, c⟩
  · exact (F'.2 g₁ h1 g₃ h3 n2).2 ⟨a, c⟩
  · exact (F'.2 g₁ h1 g₂ h2 n1).2 ⟨a, b⟩
  · exact (F'.2 g₁ h1 g₂ h2 n1).2 ⟨a, b⟩

/-- All followers but one on their rows under `Y` or lower: a final phase is read at `Y` or lower. -/
theorem Fits.high (F : Fits H ρ y Z) (h3 : 3 ≤ H.card) {c : Fin N} (hy : ∀ g ∈ H, g ≠ c → y g ≤ Y - ρ g) : Z ≤ Y := by
  by_contra hx
  push Not at hx
  obtain ⟨g, hg, g', hg', hne⟩ := Finset.one_lt_card.1 (show 1 < (H.erase c).card by
    have := Finset.pred_card_le_card_erase (s := H) (a := c); omega)
  rw [Finset.mem_erase] at hg hg'
  exact (F.2 g hg.2 g' hg'.2 hne).2 ⟨by linarith [hy g hg.2 hg.1], by linarith [hy g' hg'.2 hg'.1]⟩

/-- **One event of a follower** with place `y` and target `x` at the time `τ`: it moves towards its target; or it looks and does not get
a higher target; or it is lifted (`U`) by a last signal, read under `Z` in the row of rank `k`, while the other half `H` fits `Z`. -/
def Rise (H : Finset (Fin N)) (ρ : Fin N → ℝ) (K : ℕ) (U : ℕ → Prop) (h : ℕ → Fin N → ℝ) (y x : ℕ → ℝ) (τ : ℕ) : Prop :=
  (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ y (τ + 1) = y τ + β * (x τ - y τ) ∧ x (τ + 1) = x τ) ∨ (y (τ + 1) = y τ ∧ x (τ + 1) ≤ y τ) ∨
  (y (τ + 1) = y τ ∧ y τ < x (τ + 1) ∧ U τ ∧ ∃ Z, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ |y τ - (Z - (k + 1 / 2))| ≤ 1 / 4 ∧
    x (τ + 1) ≤ Z - (k + 1 / 2) + 1 / 4 ∧ Fits H ρ (h τ) Z)

variable {U : ℕ → Prop} {h : ℕ → Fin N → ℝ} {yy xx : ℕ → ℝ} {K : ℕ}

/-- **Place and target at a true final phase**: at the time `j` the follower is seen in the row of its own, last, rank `K`.  Then its target is
at most `1/4` above the highest place of that row too. -/
theorem start (h3 : 3 ≤ H.card) {k j a₀ : ℕ} (fall : ∀ i ∈ H, ∀ τ τ', k ≤ τ → τ ≤ τ' → τ' ≤ a₀ → h τ' i ≤ h τ i) {c : Fin N} {Y' : ℝ}
    (top : ∀ i ∈ H, i ≠ c → h k i = Y' - ρ i) (st : ∀ τ, k ≤ τ → τ < a₀ → Rise H ρ K U h yy xx τ) (h0 : xx k ≤ yy k) (kj : k ≤ j)
    (ja : j ≤ a₀) (Fj : Fits H ρ (h j) Z) (gj : |yy j - (Z - (K + 1 / 2))| ≤ 1 / 4) :
    yy j ≤ Y' - (K + 1 / 2) + 1 / 4 ∧ xx j ≤ Y' - (K + 1 / 2) + 1 / 4 := by
  have high : ∀ τ Z, k ≤ τ → τ ≤ a₀ → Fits H ρ (h τ) Z → Z ≤ Y' := fun τ Z t1 t2 F => F.high h3 fun i hi hic =>
    (fall i hi k τ le_rfl t1 t2).trans (top i hi hic).le
  have inv : ∀ τ, k ≤ τ → τ ≤ j → xx τ ≤ yy τ ∨ ∃ i Z, ∃ m : ℕ, k ≤ i ∧ i ≤ τ ∧ Fits H ρ (h i) Z ∧ m ≤ K ∧
      Z - (m + 1 / 2) - 1 / 4 ≤ yy τ ∧ Z - (m + 1 / 2) - 1 / 4 ≤ xx τ ∧ xx τ ≤ Z - (m + 1 / 2) + 1 / 4 := by
    refine Sys.run (.inl h0) fun τ t1 t2 hP => ?_
    rcases st τ t1 (by omega) with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, -, Z, m, -, m2, e3, e4, F⟩
    · rcases hP with hP | ⟨i, Z, m, i1, i2, F, m2, p1, p2, p3⟩
      · left; rw [e1, e2]; nlinarith
      · right
        refine ⟨i, Z, m, i1, by omega, F, m2, ?_, by rw [e2]; exact p2, by rw [e2]; exact p3⟩
        rw [e1]
        nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)]
    · exact .inl (by rw [e1]; exact e2)
    · have e3 := abs_le.1 e3
      exact .inr ⟨τ, Z, m, t1, by omega, F, m2, by rw [e1]; linarith [e3.1], by linarith [e3.1], e4⟩
  have a1 := abs_le.1 gj
  have a2 := high j Z kj ja Fj
  refine ⟨by linarith [a1.2], ?_⟩
  rcases inv j kj le_rfl with hP | ⟨i, Z', m, i1, i2, F, m2, p1, p2, p3⟩
  · linarith [a1.2]
  · have a3 := F.mono Fj h3 fun g hg => fall g hg i j i1 i2 ja
    have a4 := high i Z' i1 (i2.trans ja) F
    have : K ≤ m := by
      by_contra hx
      have : (m : ℝ) + 1 ≤ K := by exact_mod_cast not_le.1 hx
      linarith [a1.2]
    obtain rfl := le_antisymm m2 this
    linarith

/-- **One lift is not enough, and two need four colours.**  All of `H` but `c` are on their rows under `Y'` at the time `k`; at the later time `j`
the follower with place `yy` and target `xx` is in the last row under a final phase, and at `a₀` it is on `X`, as two followers of `H` are.  If
`Y' ≤ X + (K + 1/2) - 7/6`, it was lifted twice in between, and `K ≥ 4`. -/
theorem climb (h3 : 3 ≤ H.card) (row : ∀ g ∈ H, 3 / 2 ≤ ρ g) {k j a₀ : ℕ}
    (fall : ∀ i ∈ H, ∀ τ τ', k ≤ τ → τ ≤ τ' → τ' ≤ a₀ → h τ' i ≤ h τ i) {c g₁ g₂ : Fin N} {Y' : ℝ} (m1 : g₁ ∈ H) (m2 : g₂ ∈ H)
    (hne : g₁ ≠ g₂) (w1 : h a₀ g₁ = X) (w2 : h a₀ g₂ = X) (top : ∀ i ∈ H, i ≠ c → h k i = Y' - ρ i)
    (hY : Y' ≤ X + (K + 1 / 2) - 7 / 6) (st : ∀ τ, k ≤ τ → τ < a₀ → Rise H ρ K U h yy xx τ) (h0 : xx k ≤ yy k) (kj : k ≤ j)
    (ja : j ≤ a₀) (Fj : Fits H ρ (h j) Z) (gj : |yy j - (Z - (K + 1 / 2))| ≤ 1 / 4) (w : yy a₀ = X) :
    4 ≤ K ∧ ∃ u₁ u₂, j ≤ u₁ ∧ u₁ < u₂ ∧ u₂ < a₀ ∧ (U u₁ ∧ yy u₁ < xx (u₁ + 1)) ∧ U u₂ ∧ yy u₂ < xx (u₂ + 1) := by
  obtain ⟨b1, b2⟩ := start h3 fall top st h0 kj ja Fj gj
  have high : ∀ τ Z, k ≤ τ → τ ≤ a₀ → Fits H ρ (h τ) Z → Z ≤ Y' := fun τ Z t1 t2 F => F.high h3 fun i hi hic =>
    (fall i hi k τ le_rfl t1 t2).trans (top i hi hic).le
  have low : ∀ τ Z, k ≤ τ → τ ≤ a₀ → Fits H ρ (h τ) Z → X + 3 / 2 ≤ Z := fun τ Z t1 t2 F =>
    F.low row m1 m2 hne (w1 ▸ fall g₁ m1 τ a₀ t1 t2 le_rfl) (w2 ▸ fall g₂ m2 τ a₀ t1 t2 le_rfl)
  have inv : ∀ τ, j ≤ τ → τ ≤ a₀ → (yy τ ≤ X - 11 / 12 ∧ xx τ ≤ X - 11 / 12) ∨
      ((yy τ ≤ X - 5 / 12 ∧ xx τ ≤ X - 5 / 12) ∧ ∃ u₁, j ≤ u₁ ∧ u₁ < τ ∧ (U u₁ ∧ yy u₁ < xx (u₁ + 1)) ∧
        ∃ Z, Fits H ρ (h u₁) Z ∧ Z ≤ X + (K + 1 / 2) - 5 / 3) ∨
      (4 ≤ K ∧ ∃ u₁ u₂, j ≤ u₁ ∧ u₁ < u₂ ∧ u₂ < τ ∧ (U u₁ ∧ yy u₁ < xx (u₁ + 1)) ∧ U u₂ ∧ yy u₂ < xx (u₂ + 1)) := by
    refine Sys.run (.inl ⟨by linarith, by linarith⟩) fun τ t1 t2 hP => ?_
    -- a bound on place and target is kept, except by a lift
    have keep : ∀ B, yy τ ≤ B ∧ xx τ ≤ B → (yy (τ + 1) ≤ B ∧ xx (τ + 1) ≤ B) ∨ (yy (τ + 1) = yy τ ∧ yy τ < xx (τ + 1) ∧ U τ ∧
        ∃ Z, ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ |yy τ - (Z - (k + 1 / 2))| ≤ 1 / 4 ∧ xx (τ + 1) ≤ Z - (k + 1 / 2) + 1 / 4 ∧ Fits H ρ (h τ) Z) := by
      rintro B ⟨p1, p2⟩
      rcases st τ (by omega) t2 with ⟨β, b0, b1, e1, e2⟩ | ⟨e1, e2⟩ | h'
      · refine .inl ⟨?_, by rw [e2]; exact p2⟩
        rw [e1]
        nlinarith [mul_nonneg b0 (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 p1)]
      · exact .inl ⟨by rw [e1]; exact p1, e2.trans p1⟩
      · exact .inr h'
    rcases hP with hP | ⟨hP, u₁, u1, u2, hu, Z₁, F₁, hZ₁⟩ | ⟨hK, u₁, u₂, u1, u2, u3, hu⟩
    · rcases keep _ hP with h' | ⟨e1, e2, hU, Z, m, m1, m2, e3, e4, F⟩
      · exact .inl h'
      have e3 := abs_le.1 e3
      have hZ := high τ Z (by omega) t2.le F
      rcases m2.eq_or_lt with rfl | m2
      · exact .inl ⟨by rw [e1]; exact hP.1, by linarith⟩
      have m2 : (m : ℝ) + 1 ≤ K := by exact_mod_cast m2
      exact .inr (.inl ⟨⟨by rw [e1]; linarith [hP.1], by linarith [e3.1, hP.1]⟩, τ, t1, Nat.lt_succ_self τ, ⟨hU, e2⟩, Z, F,
        by linarith [e3.1, hP.1]⟩)
    · rcases keep _ hP with h' | ⟨e1, e2, hU, Z, m, m1, m2, e3, e4, F⟩
      · exact .inr (.inl ⟨h', u₁, u1, by omega, hu, Z₁, F₁, hZ₁⟩)
      by_cases hK : 4 ≤ K
      · exact .inr (.inr ⟨hK, u₁, τ, u1, u2, Nat.lt_succ_self τ, hu, hU, e2⟩)
      right; left
      have hK : (K : ℝ) ≤ 3 := by exact_mod_cast (by omega : K ≤ 3)
      have e3 := abs_le.1 e3
      have h5 := low τ Z (by omega) t2.le F
      have h6 := F₁.mono F h3 fun g hg => fall g hg u₁ τ (by omega) u2.le t2.le
      have m1 : 2 ≤ m := by
        by_contra hx
        obtain rfl : m = 1 := by omega
        norm_num at e3
        linarith [e3.1, hP.1]
      have m1 : (2 : ℝ) ≤ m := by exact_mod_cast m1
      exact ⟨⟨by rw [e1]; exact hP.1, by linarith⟩, u₁, u1, by omega, hu, Z₁, F₁, hZ₁⟩
    · exact .inr (.inr ⟨hK, u₁, u₂, u1, u2, by omega, hu⟩)
  rcases inv a₀ ja le_rfl with ⟨hP, -⟩ | ⟨⟨hP, -⟩, -⟩ | hP
  · linarith
  · linarith
  · exact hP

end numbers

/-! ## One half with a wrong signal: the final phase in between -/

section half

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H F : Finset (Fin w.1.n)} {q : Fin w.1.n}
  {a d ρ κ : Fin w.1.n → ℝ} {h z : ℕ → Fin w.1.n → ℝ} {p v p' v' : ℕ → ℝ} {R : ℝ} {s T : ℕ} {Q : Fin w.1.n → Prop}

/-- **What the other half has to exclude**: a signal to `f` under another reading (`Bad`) from the time `m` on, an older time `k ≥ m'` at which all
followers of the half but `c` are on their rows under `Y'`, and a *Look* of the leader `q` at a time `j` in between that is no view of a service,
while a follower `g` of the other half has the last colour. -/
def Excluded (r : SepERun (axesAt δ) program w.1 w.junk) (H F : Finset (Fin w.1.n)) (q : Fin w.1.n) (a d ρ κ : Fin w.1.n → ℝ)
    (h z : ℕ → Fin w.1.n → ℝ) (p v p' v' : ℕ → ℝ) (R : ℝ) (T m m' : ℕ) : Prop :=
  ∀ a₀ t X Y f, m ≤ a₀ → Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f → ∀ k Y' c j g, m' ≤ k → k ≤ j → j < a₀ → p k ≠ 0 →
    (∀ i ∈ H, i ≠ c → h k i = Y' - ρ i) → Y' ≤ X + R - 7 / 6 → r.Looks j q →
    (¬ ∃ Ξ, View H a d ρ κ (h j) Ξ (p j) (v j) (p' (j + 1)) (v' (j + 1))) → g ∈ F → g ∉ H → ρ g = R → False

section S

variable (S : Half r H q a d ρ κ h z p v p' v' R s T)

include S

/-- **The leader was called down**: `c'` is far below the leader at the time `k` and waits on the reading at `a₀`; so in between the leader saw,
from its base column, a final phase that is no view of a service. -/
theorem called (ha : ∀ g ∈ H, a g ≠ 0) (hL : SevenLowRanks.Sees r H F q a d ρ κ h p v p' v' R s T) {s₀ : ℕ} (hs : s ≤ s₀)
    (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g) {k a₀ : ℕ} {c' : Fin w.1.n} {X' X : ℝ} (sk : s₀ ≤ k) (ka : k < a₀)
    (aT : a₀ < T) (L : OnLeg H a d ρ Q (h k) (p k) (v k) (p' k) (v' k) X')
    (V : View H a d ρ κ (h a₀) X (p a₀) (v a₀) (p' (a₀ + 1)) (v' (a₀ + 1))) (hc' : c' ∈ H) (r2 : h k c' ≤ X' - 7 / 6)
    (w' : h a₀ c' = X) : ∃ j, k ≤ j ∧ j < a₀ ∧ r.Looks j q ∧ SevenLowRanks.Called F ρ R (h j) ∧
      ¬ ∃ Ξ, View H a d ρ κ (h j) Ξ (p j) (v j) (p' (j + 1)) (v' (j + 1)) := by
  by_contra hC
  refine (stays_low S ha hc' (hs.trans sk) ka.le aT (fun j j1 j2 => hd j (by omega) j2) (fun j j1 j2 hj => ?_) L r2 V).ne w'
  by_cases hV : ∃ Ξ, View H a d ρ κ (h j) Ξ (p j) (v j) (p' (j + 1)) (v' (j + 1))
  · exact .inl hV
  · obtain ⟨h1, h2, h3⟩ := (hL j (by omega) (by omega) hj).resolve_left hV
    exact .inr ⟨h1, h2, h3.resolve_right fun hc => hC ⟨j, j1, j2, hj, hc, hV⟩⟩

/-- **No wrong signal in a leg at whose start the followers of the half with the last colour wait**, if the other half excludes it. -/
theorem inner (ha : ∀ g ∈ H, a g ≠ 0) (hL : SevenLowRanks.Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) (h3 : 3 ≤ H.card)
    {s₀ s₁ s₂ s₃ : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (hX : Excluded r H F q a d ρ κ h z p v p' v' R T s₃ s₁) {a₀ : ℕ} {X : ℝ}
    (h₀ : s₃ ≤ a₀) (W : ∀ g ∈ H, ρ g = R → h a₀ g = X) : ∀ t f Y, ¬ Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f := by
  have e2 := E₂.1
  have e3 := E₃.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f Y B
  have first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X := fun k k1 k2 c hc hl hz Y' O => by
    by_contra hne
    exact ih k k2 c Y' ⟨k1, k2.trans B.tT, B.lq, fun j j1 j2 => B.no j j1 (by omega), B.V, hc, hl, hz, O, hne⟩
  have aT := B.lt.trans B.tT
  obtain ⟨-, up, wt, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  obtain ⟨c, hc, c', hc', -, hcf', k, Y', u, X', k1, k2, k3, k4, k5, L, B', k6, k7⟩ := wrong_one S hs h01 hd E₂ E₃ h₀ h3 B first
  have w' := (wt c' hc' hcf').1
  have rc := S.geo.row c hc
  obtain ⟨j, j1, j2, jl, ⟨⟨g, hg, gR⟩, Ξ, hj⟩, jV⟩ := called S ha hL hs hd (show s₀ ≤ k by omega) k3 aT L B.V hc' k7 w'
  by_cases hgH : g ∈ H
  · have a1 := abs_le.1 (hj g hg)
    have a2 := abs_le.1 (hj c' (hHF hc'))
    have hd' : ∀ i, k ≤ i → i ≤ T → ∀ g ∈ H, z i g ≤ h i g := fun i i1 i2 => hd i (by omega) i2
    have a3 := S.fall hgH (show s ≤ j by omega) j2.le aT.le fun i i1 i2 => hd' i (by omega) i2
    have a4 := S.fall hc' (show s ≤ k by omega) j1 (by omega) hd'
    rw [W g hgH gR] at a3
    rw [gR] at a1
    linarith [a1.2, a2.1]
  · exact hX a₀ t X Y f h₀ B k Y' c j g (by omega) j1 j2 (signal S (by omega) (by omega) hc B'.lf B'.mv).1
      (fun i hi hic => ((waits S (by omega) (fun i i1 i2 => hd i (by omega) i2) B').2.2.1 i hi hic).2) (by linarith) jl jV hg hgH gR

/-- **No wrong signal from the fifth epoch on**, if the other half excludes it. -/
theorem no_bad (ha : ∀ g ∈ H, a g ≠ 0) (hL : SevenLowRanks.Sees r H F q a d ρ κ h p v p' v' R s T) (hHF : H ⊆ F) (h3 : 3 ≤ H.card)
    {s₀ s₁ s₂ s₃ s₄ s₅ : ℕ} (hs : s ≤ s₀) (h01 : s₀ ≤ s₁) (hd : ∀ k, s₀ ≤ k → k ≤ T → ∀ g ∈ H, z k g ≤ h k g)
    (E₂ : r.Epoch s₁ s₂) (E₃ : r.Epoch s₂ s₃) (E₄ : r.Epoch s₃ s₄) (E₅ : r.Epoch s₄ s₅)
    (hX : Excluded r H F q a d ρ κ h z p v p' v' R T s₃ s₁) {a₀ : ℕ} {X : ℝ} (h₀ : s₅ ≤ a₀) :
    ∀ t f Y, ¬ Bad r H q a d ρ κ h z p v p' v' T a₀ t X Y f := by
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro f Y B
  have first : ∀ k, a₀ < k → k < t → ∀ c ∈ H, r.Looks k c → z (k + 1) c ≠ h k c → ∀ Y',
      Obeyed H a d ρ (h k) c Y' (p k) (v k) (z (k + 1) c) → Y' = X := fun k k1 k2 c hc hl hz Y' O => by
    by_contra hne
    exact ih k k2 c Y' ⟨k1, k2.trans B.tT, B.lq, fun j j1 j2 => B.no j j1 (by omega), B.V, hc, hl, hz, O, hne⟩
  have aT := B.lt.trans B.tT
  obtain ⟨-, up, wt, -⟩ := waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B
  obtain ⟨c, hc, c', hc', hne, hcf', k, Y', u, X', k1, k2, k3, k4, k5, -, B', k6, -⟩ :=
    wrong_one S hs (show s₀ ≤ s₃ by omega) hd E₄ E₅ h₀ h3 B first
  -- the older signal, to `c`, is wrong too; `c` has not the last colour, and the others wait at the start of that leg
  refine inner S ha hL hHF h3 hs h01 hd E₂ E₃ hX k1 (fun g hg gR => ?_) k c Y' B'
  by_cases hgc : g = c
  · exfalso
    subst hgc
    have a1 := S.fall hc' (show s ≤ k by omega) k3.le aT.le fun i i1 i2 => hd i (by omega) i2
    have a2 := S.geo.row c' hc'
    linarith [(wt c' hc' hcf').1]
  · exact ((waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) B').2.2.1 g hg hgc).1

end S

end half

/-! ## One *Look* of the program: a last signal, and a final phase in the view of a leader -/

section look

variable {n m : ℕ} {x x₀ : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i l : Fin n} {b b' σ Ξ : ℝ} {z : ℝ × ℝ} {a : Fin m}

/-- **A last signal that lifts the follower `i`**, any number of colours: `i` takes the row of some rank `k` for its own, is within `1/4` of it and
goes to `1/4` above it at most; and the followers of the half of the other base `b` fit the same final phase.  It is
`SevenLiftedSignals.last_form` for the other half and for any number of colours. -/
theorem last_lift (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hb : Base n b) (hi : Foll n (x i).1) (hio : ¬ Own b (x i).1) (hT : SevenMixed.Turn col x i σ z) (hz : (x i).2 < z.2)
    (hall : ∀ β p, Leads x β p → (x p).1 = β) : ∃ Z, ∃ k : ℕ, 1 ≤ k ∧ k ≤ (palette col).card ∧ |(x i).2 - (Z - (k + 1 / 2))| ≤ 1 / 4 ∧
      z.2 ≤ Z - (k + 1 / 2) + 1 / 4 ∧ Fits (halfOf x₀ b) (below col) (fun g => (x g).2) Z := by
  obtain ⟨Q, σ', β, t, -, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have hu : Inner n (x i).1 := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have stay : t ≠ ((x i).1, 0) := fun h => by rw [ez, h] at hz; simp at hz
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
  have hgi : ∀ {g}, g ∈ halfOf x₀ b → g ≠ i := fun hg e' => hio (e' ▸ (hm hg).2)
  have t0 : 0 ≤ t.2 := by
    by_contra hx
    rw [ez] at hz
    nlinarith
  have up : t.2 + (x i).2 ≤ Ξ + (x i).2 - (rk (palette col) k + 1 / 2) + 1 / 4 := by
    unfold Reply at hRep
    rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
    · exact absurd ht stay
    · rw [ht]; unfold row; simp only; linarith
    · rw [ht]; unfold row; simp only; linarith
    · exact absurd ht stay
    · rw [ht]; unfold row; simp only; linarith
  refine ⟨Ξ + (x i).2, rk (palette col) k, rk_pos hk, rk_le _ _, ?_, ?_, fun g hg => ?_, fun g hg g' hg' hne => ?_⟩
  · rw [← oi]; exact (hP.1.2.1 _ mi hi).1
  · rw [ez]; nlinarith
  · rw [← og]; exact (hP.1.2.1 _ (mg (hgi hg)) (hm hg).1).1
  · have key := fun hh => hne (h.foll_inj (hm hg).1 (hm hg').1 (SevenLiftedSignals.same_side ho hb hP (mg (hgi hg)) (mg (hgi hg')) (hm hg).1
      (hm hg').1 (h.onCol (hm hg).1) (h.onCol (hm hg').1) (hm hg).2 (hm hg').2 hh))
    rw [og, og] at key
    exact ⟨fun h9 => key (.inl ⟨sub_pos.2 h9.1, sub_pos.2 h9.2⟩), fun h9 => key (.inr ⟨sub_neg.2 h9.1, sub_neg.2 h9.2⟩)⟩

/-- **A final phase in the view of a leader**: the followers of a half fit it, and every follower is within `1/4` of its row. -/
theorem final_fits (h₀ : Team x₀ col e) (h : Team x col e) (ho : ¬ Odd n) (hb : Base n b) (hl : Leads x b' l)
    (hI : InFinal n (palette col) (seenBy col x l a) Ξ) (hex : ∃ f, Foll n (x f).1 ∧ (x f).2 = Ξ - below col f) :
    Fits (halfOf x₀ b) (below col) (fun g => (x g).2) Ξ ∧ ∀ g, Foll n (x g).1 → |(x g).2 - (Ξ - below col g)| ≤ 1 / 4 := by
  have og : ∀ g, off (palette col) Ξ (x g, col g) = (x g).2 - (Ξ - below col g) := fun g => by
    unfold off row below; simp only
  have mg : ∀ {g}, Foll n (x g).1 → (x g, col g) ∈ seenBy col x l a := fun hg =>
    SevenSeenInside.mem_seenBy fun e' => h.not_foll hl (e' ▸ hg)
  have hm : ∀ {g}, g ∈ halfOf x₀ b → Foll n (x g).1 ∧ Own b (x g).1 := fun hg => (same_half h₀ h).1 hg
  have near : ∀ g, Foll n (x g).1 → |(x g).2 - (Ξ - below col g)| ≤ 1 / 4 := fun g hg => by
    rw [← og]; exact (hI.1 _ (mg hg) hg).1
  have hP : OnePattern n (palette col) (seenBy col x l a) Ξ := by
    obtain ⟨f, hf, ef⟩ := hex
    refine ⟨⟨⟨_, mg hf, hf, ?_⟩, fun q hq hqf => ⟨(hI.1 q hq hqf).1, fun h0 => ?_⟩, ?_⟩, fun q hq q' hq' hqf hqf' h0 h0' =>
      (((hI.1 q hq hqf).2 h0).1 q' hq' hqf' h0').symm⟩
    · have := og f
      unfold off at this
      unfold Right
      linarith
    · obtain ⟨-, ⟨β, l₁, -, -, -, hC⟩, -⟩ := (hI.1 q hq hqf).2 h0
      exact ⟨β, hC⟩
    · intro q hq q' hq' hqf hqf' β c1 c2
      have o1 : off (palette col) Ξ q ≠ 0 := c1.2.2.elim (fun h => h.1.ne) fun h => h.1.ne'
      have o2 : off (palette col) Ξ q' ≠ 0 := c2.2.2.elim (fun h => h.1.ne) fun h => h.1.ne'
      exact (((hI.1 q hq hqf).2 o1).1 q' hq' hqf' o2).symm
  refine ⟨⟨fun g hg => near g (hm hg).1, fun g hg g' hg' hne => ?_⟩, near⟩
  have key := fun hh => hne (h.foll_inj (hm hg).1 (hm hg').1 (SevenLiftedSignals.same_side ho hb hP (mg (hm hg).1) (mg (hm hg').1) (hm hg).1
    (hm hg').1 (h.onCol (hm hg).1) (h.onCol (hm hg').1) (hm hg).2 (hm hg').2 hh))
  rw [og, og] at key
  exact ⟨fun h9 => key (.inl ⟨sub_pos.2 h9.1, sub_pos.2 h9.2⟩), fun h9 => key (.inr ⟨sub_neg.2 h9.1, sub_neg.2 h9.2⟩)⟩

end look

/-! ## The run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **Some leader is not at rest on its base column**: its place or its target is off the column. -/
def Away (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) : Prop :=
  ∃ β p, Leads (plc r α c u) β p ∧ ((plc r α c u p).1 ≠ β ∨ (tgt r α c u p).1 ≠ β)

/-- **A last signal in the other half crosses a signal**: at the time `u` some leader has its place or its target off its base column, and
a follower `g` that is not in the half of `b` has its target above its place, or obeys a last signal at this very time. -/
def Crossed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (u : ℕ) : Prop :=
  Away r α c u ∧ ∃ g, Foll w.1.n (plc r α c u g).1 ∧ ¬ Own b (plc r α c u g).1 ∧
    ((plc r α c u g).2 < (tgt r α c u g).2 ∨ LastSignal r α c u g)

/-- **A follower of the last colour in the other half was lifted twice**, by two last signals from `s` on and before `t`, and there are four
colours or more. -/
def Twice (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (s t : ℕ) : Prop :=
  4 ≤ (palette w.1.col).card ∧ ∃ g, rk (palette w.1.col) (w.1.col g) = (palette w.1.col).card ∧ ∃ u₁ u₂, s ≤ u₁ ∧ u₁ < u₂ ∧ u₂ < t ∧
    (¬ Own b (plc r α c u₁ g).1 ∧ LastSignal r α c u₁ g ∧ (plc r α c u₁ g).2 < (tgt r α c (u₁ + 1) g).2) ∧
    LastSignal r α c u₂ g ∧ (plc r α c u₂ g).2 < (tgt r α c (u₂ + 1) g).2

/-- **A stretch with its two leaders**: `SevenLastThenSignal.Unlifted` for both leaders, without what it says of last signals. -/
structure Pair (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ)
    (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  duo : Duo r α c e b b' l l'
  n8 : 8 ≤ w.1.n
  near : ∀ t, s ≤ t → t ≤ T → ∀ β p, Leads (plc r α c t) β p →
    (|(plc r α c t p).1 - β| < 1 / 3 ∧ |(tgt r α c t p).1 - β| < 1 / 3) ∧ ¬ Outside β (plc r α c t p).1
  quiet : ∀ t, s ≤ t → t ≤ T → (¬ ∃ H, SevenOver.WaitX (plc r α c t) H) ∧ ¬ ∃ H, SevenOver.HomeX (plc r α c t) H
  view : ∀ t, s ≤ t → t < T → ∀ β p, Leads (plc r α c t) β p → r.Looks t p →
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) Ξ) ∨ SeesFinal r α c t p

theorem Pair.symm (P : Pair r α c e b b' l l' s T) : Pair r α c e b' b l' l s T := ⟨P.duo.symm, P.n8, P.near, P.quiet, P.view⟩

theorem Pair.unlifted (P : Pair r α c e b b' l l' s T) {s' T' : ℕ} (hs : s ≤ s') (hT : T' ≤ T)
    (sg : ∀ t, s' ≤ t → t < T' → ∀ g, Own b (plc r α c t g).1 → ¬ LastSignal r α c t g) : Unlifted r α c e b b' l l' s' T' :=
  ⟨P.duo, P.n8, fun t h1 h2 => P.near t (hs.trans h1) (h2.trans hT), fun t h1 h2 => P.quiet t (hs.trans h1) (h2.trans hT),
    fun t h1 h2 => P.view t (hs.trans h1) (h2.trans_le hT) b l (P.duo.lead t), sg⟩

/-- A leader at rest on its base column stays there until its next *Look*. -/
theorem still (D : Duo r α c e b b' l l') {i : Fin w.1.n} {β : ℝ} {u t : ℕ} (ut : u ≤ t) (h1 : (plc r α c u i).1 = β)
    (h2 : (tgt r α c u i).1 = β) (hn : ∀ k, u ≤ k → k < t → ¬ r.Looks k i) : (plc r α c t i).1 = β ∧ (tgt r α c t i).1 = β := by
  induction t, ut using Nat.le_induction with
  | base => exact ⟨h1, h2⟩
  | succ t ut ih =>
    obtain ⟨i1, i2⟩ := ih fun k a1 a2 => hn k a1 (by omega)
    obtain ⟨σ, -, -, x1, x2⟩ := (D.one t i).resolve_right fun hx => hn t ut (by omega) hx.1
    refine ⟨?_, by rw [x2, i2]⟩
    rw [x1]; unfold partWay; simp only; rw [i1, i2]; ring

/-- A leader that is off its base column was not at rest on it since its last *Look*. -/
theorem away (D : Duo r α c e b b' l l') {i : Fin w.1.n} {β : ℝ} {u t : ℕ} (hl : ∀ k, Leads (plc r α c k) β i)
    (ht : (plc r α c t i).1 ≠ β) (hn : ∀ k, u < k → k < t → ¬ r.Looks k i) : ∀ τ, u < τ → τ ≤ t → Away r α c τ := fun τ t1 t2 => by
  refine ⟨β, i, hl τ, ?_⟩
  by_contra hx
  push Not at hx
  exact ht (still D t2 hx.1 hx.2 fun k k1 k2 => hn k (by omega) k2).1

/-- **A window for the other half**: it begins at a *Look* of a leader and ends with a *Look* of a follower of the half of `b`, and in
between some leader is never at rest.  Without a crossing the other half obeys no last signal there, and no target in it is above its place. -/
theorem window (P : Pair r α c e b b' l l' s T) {u t : ℕ} {i f : Fin w.1.n} {β : ℝ} (su : s ≤ u) (ut : u < t) (tT : t < T)
    (hi : Leads (plc r α c u) β i) (li : r.Looks u i) (lf : r.Looks t f) (hf : Own b (plc r α c t f).1)
    (hA : ∀ τ, u < τ → τ ≤ t → Away r α c τ) (hC : ∀ τ, u ≤ τ → τ ≤ t → ¬ Crossed r α c b τ) :
    Unlifted r α c e b' b l' l u (t + 1) ∧
      ∀ k, u ≤ k → k ≤ t + 1 → ∀ g ∈ halfOf (plc r α c u) b', (tgt r α c k g).2 ≤ (plc r α c k g).2 := by
  have D := P.duo
  have B₀ : ∀ {k}, s ≤ k → k ≤ T → Team (plc r α c k) w.1.col e := fun {k} k1 k2 =>
    (P.unlifted (s' := k) (T' := k) k1 k2 fun j j1 j2 => by omega).team le_rfl le_rfl
  have hu := B₀ su (by omega)
  have other : ∀ {k}, s ≤ k → k ≤ T → ∀ {g}, Foll w.1.n (plc r α c k g).1 → Own b' (plc r α c k g).1 → ¬ Own b (plc r α c k g).1 :=
    fun {k} k1 k2 {g} g1 g2 g3 => D.ne (own_unique (D.lead k).1 (D.lead' k).1 ((B₀ k1 k2).onCol g1) g3 g2)
  have sg : ∀ k, u ≤ k → k < t + 1 → ∀ g, Own b' (plc r α c k g).1 → ¬ LastSignal r α c k g := fun k k1 k2 g g1 g2 => by
    rcases k1.eq_or_lt with rfl | k1
    · exact hu.not_foll hi (looks_same g2.2.1.1 li ▸ g2.1)
    · exact hC k k1.le (by omega) ⟨hA k k1 (by omega), g, g2.1, other (by omega) (by omega) g2.1 g1, .inr g2⟩
  have mid : ∀ k, u < k → k ≤ t → ∀ g ∈ halfOf (plc r α c u) b', (tgt r α c k g).2 ≤ (plc r α c k g).2 := fun k k1 k2 g hg => by
    obtain ⟨g1, g2⟩ := (same_half hu (B₀ (show s ≤ k by omega) (by omega))).1 hg
    by_contra hx
    exact hC k k1.le k2 ⟨hA k k1 k2, g, g1, other (by omega) (by omega) g1 g2, .inl (not_le.1 hx)⟩
  -- a *Look* of another robot changes neither the place nor the target
  have same : ∀ {k g j}, r.Looks k j → g ≠ j → plc r α c (k + 1) g = plc r α c k g ∧ tgt r α c (k + 1) g = tgt r α c k g :=
    fun {k g j} hj hne => by
      refine ⟨by rw [(D.look hj).2.1], ?_⟩
      rcases D.one k g with ⟨-, -, -, -, h⟩ | h
      · exact h
      · exact absurd (looks_same h.1 hj) hne
  refine ⟨P.symm.unlifted su (by omega) sg, fun k k1 k2 g hg => ?_⟩
  rcases k1.eq_or_lt with rfl | k1
  · obtain ⟨e1, e2⟩ := same li fun h => hu.not_foll hi (h ▸ (mem_half.1 hg).1)
    rw [← e1, ← e2]
    exact mid (u + 1) (by omega) (by omega) g hg
  rcases k2.eq_or_lt with rfl | k2
  · obtain ⟨g1, g2⟩ := (same_half hu (B₀ (show s ≤ t by omega) (by omega))).1 hg
    obtain ⟨e1, e2⟩ := same (g := g) lf fun h => other (by omega) (by omega) g1 g2 (by rw [h]; exact hf)
    rw [e1, e2]
    exact mid t ut le_rfl g hg
  · exact mid k k1 (by omega) g hg

/-- **At the last *Look* of `l` before a wrong signal of `l` all followers of the other half wait** on the `X` that `l` reads, unless a
last signal of the other half crosses.  `SevenLowRanks.far_waits` has no last signal at all. -/
theorem far_waits (P : Pair r α c e b b' l l' s T) (B : Unlifted r α c e b b' l l' s T) {s₀ a₀ t : ℕ} {X Y : ℝ} {f : Fin w.1.n}
    (E₁ : r.Epoch s s₀) (hex : ∃ u, s₀ ≤ u ∧ u < a₀ ∧ r.Looks u l') (hC : ∀ τ, s₀ ≤ τ → τ ≤ t → ¬ Crossed r α c b τ)
    (Bd : Bad r (halfOf (plc r α c s) b) l (sigA w.1.col (plc r α c s) b) (sigD w.1.col (plc r α c s) b) (below w.1.col)
      (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2) (fun t => (plc r α c t l).1 - b)
      (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2) T a₀ t X Y f) :
    ∀ g ∈ halfOf (plc r α c s) b', (plc r α c a₀ g).2 = X := by
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have e1 := E₁.1
  obtain ⟨u, v1, v2, v3, v4⟩ := last_look hex
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) tT.le
  have S := B.half hsT
  have hXY := (waits S (by omega) (fun k k1 k2 => S.down E₁ (by omega) k (by omega) k2) Bd).1
  have hp := (signal S (by omega) tT Bd.hf Bd.lf Bd.mv).1
  obtain ⟨Ξ, h1, V⟩ := (SevenLowRanks.sees B (show s ≤ a₀ by omega) (by omega) Bd.lq).resolve_right fun h0 =>
    hp (S.home (by omega) at' tT.le Bd.lq h0.1 h0.2.1 Bd.no)
  obtain rfl := view_unique S.geo V Bd.V
  obtain ⟨hff, hfo⟩ := (same_half h₀ h).1 Bd.hf
  obtain ⟨-, x2, hT⟩ := D.look Bd.lf
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) tT.le
  obtain ⟨b₁, l₁, Y', k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hff hT (fun h0 => Bd.mv (congrArg Prod.snd h0))
    ⟨b, l, D.lead t, fun h0 => hp (by simp only [h0, sub_self])⟩
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hff) hfo Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  obtain rfl := obeyed_unique Bd.O (obeyed_of h₀ h hff Rd r1 r2)
  have hlow : ∀ g ∈ halfOf (plc r α c s) b', Y - below w.1.col g ≤ (plc r α c t g).2 := fun g hg => by
    obtain ⟨hgf, hgo⟩ := (same_half h₀ h).1 hg
    have hne : g ≠ f := by
      rintro rfl
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (h.onCol hgf) hfo hgo)
    have hb : 0 ≤ below w.1.col g := by unfold below; positivity
    rcases Rd.other g hgf hne with (h3 | h3) | ⟨h3, -⟩
    · linarith
    · exact h3.ge
    · exact h3.le
  have aw := away D D.lead (i := l) (u := a₀) (fun h0 => hp (by simp only [h0, sub_self])) Bd.no
  -- the halves at two times
  have half : ∀ {k}, s ≤ k → k ≤ T → halfOf (plc r α c k) b' = halfOf (plc r α c s) b' := fun {k} k1 k2 =>
    Finset.ext fun g => (mem_half.trans (same_half h₀ (B.team k1 k2)).symm)
  intro g hg
  by_cases hl' : (plc r α c a₀ l').1 = b'
  · -- `l'` is on its base column: its half only falls from `a₀` on
    obtain ⟨B', dn⟩ := window P (show s ≤ a₀ by omega) at' tT (D.lead a₀) Bd.lq Bd.lf hfo aw fun τ t1 t2 => hC τ (by omega) t2
    have S' := B'.half (by omega)
    have hg' := hg
    rw [← half (show s ≤ a₀ by omega) (by omega)] at hg'
    have fl := S'.fall hg' le_rfl at'.le (by omega) dn
    rcases h1 g hg with e | e | ⟨-, -, hon⟩
    · exact e
    · have := hlow g hg
      linarith
    · exact absurd (by simpa [hl'] using hon.1.symm) (sigA_ne h₀ (D.lead' s).1 g hg)
  · have aw' := away D D.lead' (i := l') (u := u) hl' v4
    obtain ⟨B', dn⟩ := window P (show s ≤ u by omega) (v2.trans at') tT (D.lead' u) v3 Bd.lf hfo (fun τ t1 t2 => by
      rcases le_or_gt τ a₀ with h9 | h9
      · exact aw' τ t1 h9
      · exact aw τ h9 t2) fun τ t1 t2 => hC τ (by omega) t2
    have hu := B.team (show s ≤ u by omega) (by omega)
    have S' := B'.half (by omega)
    have sA : ∀ g ∈ halfOf (plc r α c s) b', sigA w.1.col (plc r α c u) b' g = sigA w.1.col (plc r α c s) b' g ∧
        sigD w.1.col (plc r α c u) b' g = sigD w.1.col (plc r α c s) b' g := fun g hg => by
      unfold sigA sigD
      rw [h₀.same_signal hu (mem_half.1 hg).1]
      exact ⟨rfl, rfl⟩
    refine other_waits S' (sigA_ne hu (D.lead' u).1) le_rfl dn ⟨u, le_rfl, v2, v3⟩ at'.le (Nat.lt_succ_self t) hXY
      (fun g hg => ?_) (fun g hg => ?_) ?_ g (by rw [half (by omega) (by omega)]; exact hg)
    · rw [half (by omega) (by omega)] at hg
      rw [(sA g hg).1, (sA g hg).2]
      exact h1 g hg
    · rw [half (by omega) (by omega)] at hg
      exact hlow g hg
    · rcases Rd.leads b' l' (D.lead' t) D.ne.symm with ⟨g, hg, hgo, σ, s0, s1, h3⟩ | ⟨h3, -⟩
      · have hm := (same_half (b := b') hu h).2 ⟨hg, hgo⟩
        exact .inr ⟨g, hm, σ, s0, s1, on_iff.2 (by rw [← hu.same_signal h (mem_half.1 hm).1]; exact h3)⟩
      · exact .inl (by simp only [h3, sub_self])

/-- **One event of a follower of the other half** is one of `Rise`. -/
theorem rise (P : Pair r α c e b b' l l' s T) {τ : ℕ} (h1 : s ≤ τ) (h2 : τ < T) {g : Fin w.1.n}
    (hg : Foll w.1.n (plc r α c τ g).1) (hgo : ¬ Own b (plc r α c τ g).1) :
    Rise (halfOf (plc r α c s) b) (below w.1.col) (palette w.1.col).card (fun τ => LastSignal r α c τ g) (fun t g => (plc r α c t g).2)
      (fun t => (plc r α c t g).2) (fun t => (tgt r α c t g).2) τ := by
  have D := P.duo
  have hn := P.n8
  have tm : ∀ {k}, s ≤ k → k ≤ T → Team (plc r α c k) w.1.col e := fun {k} k1 k2 =>
    (P.unlifted (s' := k) (T' := k) k1 k2 fun j j1 j2 => by omega).team le_rfl le_rfl
  have h₀ := tm le_rfl (h1.trans h2.le)
  have h := tm h1 h2.le
  obtain ⟨q1, q2⟩ := P.quiet τ h1 h2.le
  rcases D.one τ g with ⟨β, b0, b1, x1, x2⟩ | ⟨lg, -, x2, hT⟩
  · refine .inl ⟨β, b0, b1, ?_, by simp only [x2]⟩
    simp only [x1]; unfold partWay; simp only
  by_cases hz : (tgt r α c (τ + 1) g).2 ≤ (plc r α c τ g).2
  · exact .inr (.inl ⟨by simp only [x2], hz⟩)
  have hz := not_le.1 hz
  have mv : tgt r α c (τ + 1) g ≠ plc r α c τ g := fun h0 => by rw [h0] at hz; exact lt_irrefl _ hz
  have hall : ∀ β p, Leads (plc r α c τ) β p → (plc r α c τ p).1 = β := by
    by_contra hno
    push Not at hno
    obtain ⟨-, -, -, -, -, -, r2⟩ := gate_both h (by omega) D.even q1 q2 hg hT mv hno
    exact absurd r2 (not_le.2 hz)
  obtain ⟨Z, k, k1, k2, a1, a2, F⟩ := last_lift h₀ h D.even q1 q2 (D.lead τ).1 hg hgo hT hz hall
  exact .inr (.inr ⟨by simp only [x2], hz, ⟨hg, ⟨lg, mv⟩, hall⟩, Z, k, k1, k2, a1, a2, F⟩)

/-- **What the other half has to exclude is excluded**, unless a last signal of it crosses or its follower of the last colour was lifted twice. -/
theorem excluded (P : Pair r α c e b b' l l' s T) (B : Unlifted r α c e b b' l l' s T) {s₁ s₂ m : ℕ} (E₁ : r.Epoch s s₁)
    (E₂ : r.Epoch s₁ s₂) (hm : s₂ ≤ m) (hC : ∀ τ, s₁ ≤ τ → τ < T → ¬ Crossed r α c b τ) (hW : ∀ t, t < T → ¬ Twice r α c b s₁ t) :
    Excluded r (halfOf (plc r α c s) b) (halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b') l (sigA w.1.col (plc r α c s) b)
      (sigD w.1.col (plc r α c s) b) (below w.1.col) (far (plc r α c s) b) (fun t g => (plc r α c t g).2) (fun t g => (tgt r α c t g).2)
      (fun t => (plc r α c t l).1 - b) (fun t => (plc r α c t l).2) (fun t => (tgt r α c t l).1 - b) (fun t => (tgt r α c t l).2)
      ((palette w.1.col).card + 1 / 2) T m s₁ := by
  intro a₀ t X Y f ha Bd k Y' c' j g k1 k2 k3 hp top hY lj jV hgF hgH hgR
  have D := B.duo
  have hn := B.n8
  have at' := Bd.lt
  have tT := Bd.tT
  have e1 := E₁.1
  have e2 := E₂.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have S := B.half hsT
  have hd : ∀ k, s₁ ≤ k → k ≤ T → ∀ g ∈ halfOf (plc r α c s) b, (tgt r α c k g).2 ≤ (plc r α c k g).2 := S.down E₁ (by omega)
  have hg := (Finset.mem_union.1 hgF).resolve_left hgH
  have fg : ∀ {τ}, s ≤ τ → τ ≤ T → Foll w.1.n (plc r α c τ g).1 ∧ ¬ Own b (plc r α c τ g).1 := fun {τ} t1 t2 => by
    have h := B.team t1 t2
    obtain ⟨g1, g2⟩ := (same_half h₀ h).1 hg
    exact ⟨g1, fun g3 => hgH ((same_half h₀ h).2 ⟨g1, g3⟩)⟩
  obtain ⟨y₀, y1, y2, y3⟩ := Sys.look_in E₂ l'
  have ga := far_waits P B E₁ ⟨y₀, y1, by omega, y3⟩ (fun τ t1 t2 => hC τ t1 (by omega)) Bd g hg
  have h3 := half_three h₀ D.even hn (D.lead s).1
  have wt := (waits S (by omega) (fun k k1 k2 => hd k (by omega) k2) Bd).2.2.1
  obtain ⟨g₁, m1, g₂, m2, hne⟩ := Finset.one_lt_card.1 (show 1 < ((halfOf (plc r α c s) b).erase f).card by
    have := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s) b) (a := f); omega)
  rw [Finset.mem_erase] at m1 m2
  -- the leader is off its base column at the time `k`, so `g` is not on its way up there
  have h0 : (tgt r α c k g).2 ≤ (plc r α c k g).2 := by
    by_contra hx
    obtain ⟨g1, g2⟩ := fg (show s ≤ k by omega) (by omega)
    exact hC k k1 (by omega) ⟨⟨b, l, D.lead k, .inl fun h9 => hp (by simp only [h9, sub_self])⟩, g, g1, g2, .inl (not_le.1 hx)⟩
  -- the final phase at the time `j`
  have h := B.team (show s ≤ j by omega) (by omega)
  obtain ⟨-, -, hT⟩ := D.look lj
  obtain ⟨a, -, Z, hI⟩ : SeesFinal r α c j l := by
    by_contra hF
    obtain ⟨a, Ξ, hI⟩ := (B.view j (by omega) (by omega) lj).resolve_right hF
    obtain ⟨S₁, O₁⟩ := lead_look h (D.lead j) hT hI hF
    have V := view_of h₀ h (D.lead j) S₁ O₁ fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact jV ⟨Ξ, V⟩
  have hex : ∃ f, Foll w.1.n (plc r α c j f).1 ∧ (plc r α c j f).2 = Z - below w.1.col f := by
    have key : ∀ i, SevenSeenInside.lev w.1.col (plc r α c j) i = Z → (plc r α c j i).2 = Z - below w.1.col i := fun i hi => by
      have h9 : gap w.1.col (plc r α c j) Z i = 0 := by rw [← SevenSeenOver.lev_gap, hi, sub_self]
      unfold gap at h9
      rw [row_at] at h9
      linarith
    obtain ⟨N, hN, hNK⟩ := SevenSeenInside.many D
    obtain ⟨i, hi, i', hi', hne⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
    obtain ⟨i1, k1⟩ := (hNK i).1 hi
    obtain ⟨i2, k2⟩ := (hNK i').1 hi'
    rcases SevenSeenInside.one_off D (D.lead j) hI i1 i2 k1 k2 hne with h | h
    · exact ⟨i, (D.inner j i1).foll, key i h⟩
    · exact ⟨i', (D.inner j i2).foll, key i' h⟩
  obtain ⟨Fj, gj⟩ := final_fits h₀ h D.even (D.lead s).1 (D.lead j) hI hex
  have gj := gj g (fg (show s ≤ j by omega) (by omega)).1
  rw [hgR] at gj
  obtain ⟨K4, u₁, u₂, u1, u2, u3, ⟨U1, r1⟩, U2, r2⟩ := climb (U := fun τ => LastSignal r α c τ g)
    (h := fun t g => (plc r α c t g).2) (yy := fun t => (plc r α c t g).2) (xx := fun t => (tgt r α c t g).2) h3 (fun i hi => S.geo.row i hi)
    (fun i hi τ τ' t1 t2 t3 => S.fall hi (by omega) t2 (by omega) fun x x1 x2 => hd x (by omega) x2) m1.2 m2.2 hne
    (wt g₁ m1.2 m1.1).1 (wt g₂ m2.2 m2.1).1 top hY
    (fun τ t1 t2 => rise P (by omega) (by omega) (fg (show s ≤ τ by omega) (by omega)).1 (fg (show s ≤ τ by omega) (by omega)).2)
    h0 k2 k3.le Fj gj ga
  refine hW t tT ⟨K4, g, ?_, u₁, u₂, by omega, u2, by omega, ⟨(fg (show s ≤ u₁ by omega) (by omega)).2, U1, r1⟩, U2, r2⟩
  unfold below at hgR
  exact_mod_cast add_right_cancel hgR

/-- **Every signal is right after six epochs**, for any number of colours, if no follower of its own half obeys a last signal, no last signal
of the other half crosses, and no follower of the last colour in the other half is lifted twice.  Crossings and lifts count from the end `s₁` of the
first epoch on. -/
theorem right (B : Unlifted r α c e b b' l l' s T) (P : Pair r α c e b b' l l' s T) {m t : ℕ} {f : Fin w.1.n}
    (hC : ∀ s₁ τ, r.Epoch s s₁ → s₁ ≤ τ → τ < T → ¬ Crossed r α c b τ)
    (hW : ∀ s₁ t, r.Epoch s s₁ → t < T → ¬ Twice r α c b s₁ t) (hE : r.EpochsBetween 6 s m)
    (h1 : m ≤ t) (h2 : t < T) (hf : Foll w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    RightSignal r α c b l t f := by
  have D := B.duo
  have hn := B.n8
  obtain ⟨s₁, E₁, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₂, E₂, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₃, E₃, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₄, E₄, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₅, E₅, hE, -⟩ := Sys.split_epoch hE
  obtain ⟨s₆, E₆, hE, l6⟩ := Sys.split_epoch hE
  have e1 := E₁.1
  have e2 := E₂.1
  have e3 := E₃.1
  have e4 := E₄.1
  have e5 := E₅.1
  have e6 := E₆.1
  have hsT : s ≤ T := by omega
  have h₀ := B.team le_rfl hsT
  have h := B.team (show s ≤ t by omega) h2.le
  have S := B.half hsT
  obtain ⟨u₀, v1, v2, v3⟩ := Sys.look_in E₆ l
  obtain ⟨u, u1, u2, u3, u4⟩ := last_look (k := t) ⟨u₀, v1, by omega, v3⟩
  obtain ⟨-, x2, hT⟩ := D.look hM.1
  obtain ⟨q1, q2⟩ := B.quiet t (by omega) h2.le
  obtain ⟨b₁, l₁, Ξ, k, Rd, r1, r2⟩ := gate_both h (by omega) D.even q1 q2 hf hT hM.2 hoff
  obtain rfl := own_unique (D.lead t).1 Rd.lead.1 (h.onCol hf) ho Rd.own
  obtain rfl := h.lead_one (D.lead t) Rd.lead
  have O := obeyed_of h₀ h hf Rd r1 r2
  have hm := (same_half (b := b) h₀ h).2 ⟨hf, ho⟩
  -- the target is not the place, and both are in one column
  have hcol : (tgt r α c (t + 1) f).1 = (plc r α c t f).1 := by
    have hi : Inner w.1.n (plc r α c t f).1 := fun β hb hw => h.not_foll ⟨hb, hw⟩ hf
    have hc : Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    rw [Settle.inner_at D.n5 hc (Settle.same_inner D.n5 (D.cells t) hc hi), Settle.inner_at D.n5 (D.cells t) hi]
  have mv : (tgt r α c (t + 1) f).2 ≠ (plc r α c t f).2 := fun hx => hM.2 (Prod.ext hcol hx)
  have off := (signal S (by omega) h2 hm hM.1 mv).1
  obtain ⟨X, hX, V⟩ := (B.look (show s ≤ u by omega) (show u < T by omega) u3).resolve_right fun h0 =>
    off (S.home (by omega) u2 h2.le u3 h0.1 h0.2 u4)
  obtain rfl : Ξ = X := by
    by_contra hne
    exact no_bad S (F := halfOf (plc r α c s) b ∪ halfOf (plc r α c s) b') (sigA_ne h₀ (D.lead s).1)
      (fun k k1 k2 hk => (SevenLowRanks.sees B k1 k2 hk).imp (fun ⟨Ξ, _, V⟩ => ⟨Ξ, V⟩) id) Finset.subset_union_left
      (half_three h₀ D.even hn (D.lead s).1) e1 le_rfl (S.down E₁ (by omega)) E₂ E₃ E₄ E₅
      (excluded P B E₁ E₂ e3 (fun τ => hC s₁ τ E₁) fun t => hW s₁ t E₁)
      u1 t f Ξ ⟨u2, h2, u3, u4, V, hm, hM.1, mv, O, hne⟩
  have S₁ := S.sys (u := u) (T' := t) (by omega) h2.le fun j j1 j2 hj => by
    rcases j1.eq_or_lt with rfl | j1
    · exact ⟨Ξ, V⟩
    · exact absurd hj (u4 j j1 j2)
  obtain ⟨L₀, -⟩ := S₁.view_leg (Q := fun _ => True) le_rfl u2 u3 V fun _ _ _ => trivial
  obtain ⟨L, -⟩ := leg_on S₁ (by omega) u2 le_rfl (fun k k1 k2 => S.down E₁ (by omega) k (by omega) (by omega))
    (fun k k1 k2 => u4 k (by omega) k2) L₀
  obtain ⟨-, r3, -, -, r5⟩ := L.right S.geo O
  obtain ⟨o1, o2⟩ := r5.resolve_left mv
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

/-- **After six epochs a signal is right, or one of three things happened before it**: a last signal was obeyed in the same half; or, after the
first epoch, a last signal of the other half crossed (`Crossed`); or, after the first epoch, a follower of the last colour in the other half was
lifted twice, with four colours or more (`Twice`).  In the last two cases all that `SevenLowRanks.right_or_both` says in its third case holds as
well.  Even `n ≥ 8`, two colours or more; `Seen` and `Inside` are the hypotheses of `InsideEnds`. -/
theorem right_or_twice (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    {m t : ℕ} (hE : r.EpochsBetween 6 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      (∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∨
      (((∃ s₁ u, r.Epoch s s₁ ∧ s₁ ≤ u ∧ u ≤ t ∧ Crossed r α c b u) ∨ ∃ s₁, r.Epoch s s₁ ∧ Twice r α c b s₁ t) ∧
        (∃ u g, s ≤ u ∧ u < t ∧ ¬ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∧
        (∃ u, s ≤ u ∧ u < t ∧ r.Looks u l ∧ SeesFinal r α c u l ∧ (plc r α c u l).1 = b) ∧
        ∃ g g', g ≠ g' ∧ Foll w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧ Foll w.1.n (plc r α c t g').1 ∧
          Own b (plc r α c t g').1 ∧
          rk (palette w.1.col) (w.1.col g) + rk (palette w.1.col) (w.1.col g') < (palette w.1.col).card)) := by
  have sm := epochs_le hE
  obtain ⟨b, l, hl, hfo, h | h | h⟩ := SevenLowRanks.right_or_both hδ hr hn ho h2 hF hS hI hE h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, .inl h⟩
  · exact ⟨b, l, hl, hfo, .inr (.inl h)⟩
  refine ⟨b, l, hl, hfo, ?_⟩
  by_cases c1 : ∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g
  · exact .inr (.inl c1)
  by_cases c2 : ∃ s₁ u, r.Epoch s s₁ ∧ s₁ ≤ u ∧ u ≤ t ∧ Crossed r α c b u
  · exact .inr (.inr ⟨.inl c2, h⟩)
  by_cases c3 : ∃ s₁, r.Epoch s s₁ ∧ Twice r α c b s₁ t
  · exact .inr (.inr ⟨.inr c3, h⟩)
  left
  obtain ⟨e, b₁, b₂, l₁, l₂, D, hN, hQ, hV⟩ := stretch hδ hr (by omega) ho h2 hF hS hI
  have sign : ∀ u, s ≤ u → u < t + 1 → ∀ g, Own b (plc r α c u g).1 → ¬ LastSignal r α c u g := fun u a1 a2 g hgo hg => by
    rcases (Nat.lt_succ_iff.1 a2).eq_or_lt with rfl | a2
    · obtain ⟨β, p, hp, hne⟩ := hoff
      exact hne (hg.2.2 β p hp)
    · exact c1 ⟨u, g, a1, a2, hgo, hg⟩
  have main : ∀ {b' l'}, Duo r α c e b b' l l' → RightSignal r α c b l t f := fun {b' l'} D => by
    have P : Pair r α c e b b' l l' s (t + 1) :=
      ⟨D, hn, fun u a1 a2 => hN u a1 (by omega), fun u a1 a2 => hQ u a1 (by omega), fun u a1 a2 => hV u a1 (by omega)⟩
    exact right (P.unlifted le_rfl le_rfl sign) P (fun s₁ τ E a1 a2 hx => c2 ⟨s₁, τ, E, a1, by omega, hx⟩)
      (fun s₁ t' E a2 ⟨x1, g, x2, u₁, u₂, x3, x4, x5, x6⟩ => c3 ⟨s₁, E, x1, g, x2, u₁, u₂, x3, x4, by omega, x6⟩)
      hE h1 (Nat.lt_succ_self t) hf hfo hM hoff
  rcases D.third hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main D
  · exact main D.symm

/-- **Up to three colours, without a crossing, no wrong signal**: `right_or_twice` without its case `Twice`; the third case is given in short,
as `Crossed` only.  After six epochs a signal is right, or a
last signal was obeyed before it in the same half, or a last signal of the other half crossed after the first epoch. -/
theorem right_or_crossed (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 8 ≤ w.1.n) (ho : ¬ Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t)
    (h4 : (palette w.1.col).card ≤ 3) {m t : ℕ} (hE : r.EpochsBetween 6 s m) (h1 : m ≤ t) (h3 : t < T) {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1)
    (hM : SevenNoSink.Moves r α c t f) (hoff : ∃ β p, Leads (plc r α c t) β p ∧ (plc r α c t p).1 ≠ β) :
    ∃ b l, Leads (plc r α c t) b l ∧ Own b (plc r α c t f).1 ∧ (RightSignal r α c b l t f ∨
      (∃ u g, s ≤ u ∧ u < t ∧ Own b (plc r α c u g).1 ∧ LastSignal r α c u g) ∨
      ∃ s₁ u, r.Epoch s s₁ ∧ s₁ ≤ u ∧ u ≤ t ∧ Crossed r α c b u) := by
  obtain ⟨b, l, hl, hfo, h | h | ⟨h | ⟨-, -, h, -⟩, -⟩⟩ := right_or_twice hδ hr hn ho h2 hF hS hI hE h1 h3 hf hM hoff
  · exact ⟨b, l, hl, hfo, .inl h⟩
  · exact ⟨b, l, hl, hfo, .inr (.inl h)⟩
  · exact ⟨b, l, hl, hfo, .inr (.inr h)⟩
  · omega

end runs

end SevenCrossRanks

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
