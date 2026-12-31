module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdEquivariant
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk

@[expose] public section

/-!
# Uniform circle formation in ASYNC: the standard walker and finish rules

Source: [Flocchini2017Uniform] (arXiv version). Subtask of #732; see the task brief.
Reopened after the vocabulary correction of #732 (23 Nov 2026): `stdFinish S x = x` off the internal
points and every finish-set choice is guarded by `∃!`, so `finishEquivariant_stdFinish` (#757) is
provable from frame invariance; restub #757 with its unchanged statement. Statements unchanged.

| Source | Lean name | Status |
| --- | --- | --- |
| [Flocchini2017Uniform] §4.1, the walker rule is frame invariant | `stdWalker_equivariant` | PROVED (`walkerEquivariant_stdWalker`, AsyncCircleStdEquivariant) |
| [Flocchini2017Uniform] §4.1, the finish rule is frame invariant (Obs 4.1.19) | `stdFinish_equivariant` | PROVED (`finishEquivariant_stdFinish`, #757) |
| [Flocchini2017Uniform] Props 4.1.4–4.1.22, the rule obligations for `n > 5` | `rulesOk_std` | PROVED (the seven parts from AsyncCircleStdRulesOk) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- [Flocchini2017Uniform] §4.1, p. 29: the standard walker rule `stdWalker` commutes with every
similarity frame (possibly reflected) on Valid sets, `WalkerEquivariant stdWalker`. Re-exported
from `walkerEquivariant_stdWalker` (AsyncCircleStdEquivariant). -/
theorem stdWalker_equivariant : WalkerEquivariant stdWalker := by
  exact walkerEquivariant_stdWalker

/-- [Flocchini2017Uniform] §4.1, pp. 29–31: the standard finish rule `stdFinish` commutes with
every similarity frame at the points of Valid and Ready sets, `FinishEquivariant stdFinish`.
Re-exported from `finishEquivariant_stdFinish` (AsyncCircleStdEquivariant, #757). -/
theorem stdFinish_equivariant : FinishEquivariant stdFinish := by
  exact finishEquivariant_stdFinish

/-- [Flocchini2017Uniform] Obs. 4.1.19, Props. 4.1.20–4.1.22 and the finish-set stability of the
proof of Lemma 5.3.10: for teams of `n > 5` robots the standard walker and finish rules meet the
interface `RulesOk` used by the phase analysis. The seven fields are `stdWalker_foot`,
`stdWalker_none`, `stdWalker_movable`, `stdFinish_corr`, `stdFinish_analogous`, `stdFinish_reach`
and `stdFinish_stable` (AsyncCircleStdRulesOk). -/
theorem rulesOk_std {n : ℕ} (hn : 5 < n) : RulesOk stdWalker stdFinish n := by
  exact ⟨stdWalker_foot hn, stdWalker_none hn, stdWalker_movable hn, stdFinish_corr hn,
    stdFinish_analogous hn, stdFinish_reach hn, stdFinish_stable hn⟩

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
