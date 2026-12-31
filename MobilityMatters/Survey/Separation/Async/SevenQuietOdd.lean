module

public import MobilityMatters.Survey.Separation.Async.SevenQuiet
public import MobilityMatters.Survey.Separation.Async.SevenSpanMid

@[expose] public section

/-!
# Seventh revision for `separation/async`: `QuietEnds` for odd `n`, without a hypothesis

Hub task 7217, which joins task 7207 (`Async/SevenSpanMid.lean`) and task 7198 (`Async/SevenQuiet.lean`).  This is about OUR
REVISED PROGRAM (`Revised.Three.Four.Five.Six.Seven.program`), never about the printed one.  No survey row is booked by this
file, and it proves no time bound for the survey.

Source: [Flocchini2025Separation], Theorem 2 (pp. 186-189), the result our program is meant for.  All statements below are
ours, not the source's.

`QuietEnds`: a stretch of `C * size` epochs in which no *Look* of a leader has a good view ends the start (`Over`).

## Status

| Statement | Lean name | Status | Hypotheses |
|---|---|---|---|
| `SevenQuiet.SpanOdd`, the bounds of `Span` for odd `n` | `SevenQuietOdd.spanOdd` | PROVED | none |
| `SevenQuiet.QuietEndsOdd`, `QuietEnds` for odd `n` | `SevenQuietOdd.quietEndsOdd` | PROVED | none |
| the same for one run, with the constant `267` | `SevenQuietOdd.quiet_ends` | PROVED | none on the run but those of `QuietEnds` and odd `n` |
| `QuietEnds` for even `n` | `SevenQuietOdd.QuietEndsEven` | STATED ONLY, OPEN: neither proved nor refuted, not examined here | |
| `SevenStartEnds.QuietEnds`, all `n` | `SevenQuietOdd.quietEnds_of_even` | PROVED (CONDITIONAL) | `QuietEndsEven` |
| `QuietEnds` holds if and only if its case of even `n` does | `SevenQuietOdd.quietEnds_iff_even` | PROVED | none |

So exactly the case of even `n` is left of `QuietEnds`.  The full `Span` is false (`SevenLowLooks.not_span`, a run with
`n = 6`) and is not used.  No search and no simulation was run for this file: it only composes proved theorems.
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

namespace SevenQuietOdd

/-- **`SevenQuiet.SpanOdd`, PROVED**: for odd `n`, before the first clean state no target is more than `3 κ + 3` below the
start or `κ + 1` above it. -/
theorem spanOdd : SevenQuiet.SpanOdd := SevenSpanMid.spanOdd

/-- **`SevenQuiet.QuietEndsOdd`, PROVED**: `QuietEnds` for odd `n`, no hypothesis. -/
theorem quietEndsOdd : SevenQuiet.QuietEndsOdd := SevenQuiet.quietEnds_odd spanOdd

/-- **`QuietEnds` for one run with odd `n`**, with the constant `267` and no bound on the heights as a hypothesis. -/
theorem quiet_ends {δ : ℝ} (hδ : 0 < δ) (w : SepWorld) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (r : SepERun (axesAt δ) program w.1 w.junk) (hr : EAdmitted (axesAt δ) w.1 r) {α c : ℝ}
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hE : r.EpochsBetween (267 * SevenStartEnds.size δ w.1) s T) (hU : ∀ l, SevenStartEnds.Unseen r α c s T l) :
    ∃ u ≤ T, Over r α c u := by
  by_contra hno
  exact hno (SevenQuiet.quiet_run hδ hr hn ho h2 hF (fun t ht => spanOdd δ hδ w hn ho h2 r hr α c hF _ _ (height_bounds w) t
    fun u hu h => hno ⟨u, by omega, .inl h⟩) hE hU)

/-- **What is left of `QuietEnds`**, STATED ONLY, OPEN: `SevenStartEnds.QuietEnds`, word by word, for the worlds with even
`n`. -/
def QuietEndsEven : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → ¬ Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    (∀ l, SevenStartEnds.Unseen r α c s T l) → ∃ u ≤ T, Over r α c u

/-- **`QuietEnds` from its case of even `n`**, the only hypothesis. -/
theorem quietEnds_of_even (hE : QuietEndsEven) : SevenStartEnds.QuietEnds := SevenQuiet.quietEnds_of spanOdd hE

/-- Nothing is lost: `QuietEnds` holds if and only if its case of even `n` does. -/
theorem quietEnds_iff_even : SevenStartEnds.QuietEnds ↔ QuietEndsEven :=
  ⟨fun ⟨C, h⟩ => ⟨C, fun δ hδ w hn _ => h δ hδ w hn⟩, quietEnds_of_even⟩

end SevenQuietOdd

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
