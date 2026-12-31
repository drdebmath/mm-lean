module

public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentLower
public import MobilityMatters.Survey.CollaborativeExploration.TreeSilentCompetitive

@[expose] public section

/-! Rows 8 and 9 of collaborative exploration (`tree-silent`), for the count-blind class:
the Ω(k)·optimal lower bound of Fraigniaud et al. 2006 (Theorem 5.1) and the tightness. -/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeSilentRows

open MobilityMatters.Survey.CollaborativeExploration.TreeSilentPrecondition
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentLower
open MobilityMatters.Survey.CollaborativeExploration.TreeSilentCompetitive

/-- **Row 8**: the Ω(k)·optimal lower bound of Fraigniaud et al. 2006 (Theorem 5.1) for count-blind
programs, i.e. `row8_statement`.  It is closed by unfolding the statement and applying
`competitiveLower_countBlind`, the competitive lower bound with constant `20` over the generated
`tree-silent` model restricted to `countBlindClass`. -/
theorem row8 : row8_statement := by
  unfold row8_statement
  exact competitiveLower_countBlind

/-- **Row 9**: the tightness statement `row9_statement` for `tree-silent` on the count-blind class,
as a pair.  The upper half is `obligation_Fraigniaud2006Collective_tree_silent_0_cn` (CHOOSE-NEXT,
constant `2`) and the lower half is `competitiveLower_countBlind`, the same fact as row 8. -/
theorem row9 : row9_statement :=
  ⟨obligation_Fraigniaud2006Collective_tree_silent_0_cn, competitiveLower_countBlind⟩

end MobilityMatters.Survey.CollaborativeExploration.TreeSilentRows
