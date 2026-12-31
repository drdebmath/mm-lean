module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Safety invariant after a tower: the shared proof of `safeAfterTower`

Documented shared entry point for the repeated private helper `safeAfterTower` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches (task #5020).
The statement is the local `SafeOrder m q q s` with the local `oneFlip` and `twoFlips`
unfolded, so each branch applies it by definitional unfolding of its private definitions.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safeaftertower.safeAfterTower` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safeaftertower

open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- After a tower at `q` followed by a singleton `s` that is neither `q` nor one flip from `q`,
the four clauses of the branches' `SafeOrder m q q s` hold (unfolded). -/
theorem safeAfterTower {d : ℕ} {m : Option (Fin d)} {q s : Fin d → Bool}
    (hne : s ≠ q) (hn : ¬ ∃ i, s = flipR q i) :
    (q = q → q ≠ s) ∧
    (q = s → ¬ ∃ i, q = flipR q i) ∧
    (q = q → ¬ ∃ i, s = flipR q i) ∧
    (q = s → m ≠ none → ¬ ∃ i j, i ≠ j ∧ q = flipR (flipR q i) j) :=
  ⟨fun _ h => hne h.symm, fun h => (hne h.symm).elim, fun _ => hn,
    fun h => (hne h.symm).elim⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safeaftertower
