module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedCore

@[expose] public section

/-!
# Five robots: the standard finish set is a relocation

Source: Flocchini2017Uniform.arxiv.pdf, Prop. 4.1.20 pp. 30-31 (used for n = 5 by Thm. 5.4.3
p. 74).

| source | Lean name | status |
|---|---|---|
| Prop. 4.1.20 pp. 30-31, for every Valid set (no size or Ready hypothesis) | `five_std_finish_reloc` | PROVED (via the size-independent `finishSet_reloc_of_valid` in `AsyncCircleLockedCore`) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

theorem five_std_finish_reloc {S : Finset P} (hS : IsValid S) :
    IsRelocation S (finishSet S) := by
  exact finishSet_reloc_of_valid hS

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
