module

public import Mathlib.Data.Fin.Basic

@[expose] public section

/-!
# Shared run lemma of the `NbrIds` counterexamples (collaborative exploration)

One copy of the induction `run_stays_in_first` used by `LargeGlobal/NbrIdsCounterexample.lean` and
`LargeLocal/NbrIdsCounterexample.lean` (deduplication task 5121).  It is stated for any family of
positions in which every step either stays or follows a port, and where no port changes the copy.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] Thm 3.4 counterexample (GA-nbr-ids), unswitched run stays in copy `0` | `stays_in_first_copy` | PROVED (induction only) |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

universe u v w

/-- If every agent starts in copy `0`, no port leaves its copy, and each step either keeps the
node or follows some port, then every agent stays in copy `0` at every round. -/
theorem stays_in_first_copy {V : Type u} {ι : Type v} {D : Type w} (copy : V → Fin 2) (nbr : V → D → V)
    (pos : ℕ → ι → V) (h0 : ∀ i, copy (pos 0 i) = 0)
    (hnbr : ∀ v q, copy (nbr v q) = copy v)
    (hstep : ∀ t i, pos (t + 1) i = pos t i ∨ ∃ q, pos (t + 1) i = nbr (pos t i) q)
    (t : ℕ) (i : ι) : copy (pos t i) = 0 := by
  induction t with
  | zero => exact h0 i
  | succ t ih =>
    rcases hstep t i with h | ⟨q, h⟩
    · rw [h]; exact ih
    · rw [h, hnbr]; exact ih

end MobilityMatters.Survey.CollaborativeExploration.Shared
