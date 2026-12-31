module

public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Survey.CollaborativeExploration.ConnectedModel

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `connected` of the family `collaborative-exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/CollaborativeExploration.lean` imports the files of all its variants.

Hub tasks 7030 and 7036: the result and the open question are stated over the hand-written
model `model_connected` (`Survey/CollaborativeExploration/ConnectedModel.lean`) with the
generic signature; they are closed propositions over its instances `CCWorld` and do not
read `M`.  The readings Q1 to Q4 are in the docstring of that file.
-/

namespace Claims

open MobilityMatters.Formalization
open MobilityMatters.Survey.CollaborativeExploration.Connected

namespace collaborative_exploration
-- The survey's problem `collaborative-exploration`: Collaborative exploration
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section connected
-- Variant "Connected team, labelled graphs, shared knowledge".

/-- The variant's assumptions, as the survey records them: communication = global, connectivity = connected, direction = undirected, dynamics = static, node-ids = labelled, timing = sync. -/
def assumptions_connected : Assumptions :=
  [("communication", "global"), ("connectivity", "connected"), ("direction", "undirected"), ("dynamics", "static"), ("node-ids", "labelled"), ("timing", "sync")]

/-- The assumptions of the hand-written model are those the survey records for the variant. -/
theorem model_connected_assumptions :
    model_connected.assumptions = assumptions_connected := rfl

/-- **Survey result [Mutzari2026Competitive]** (role "best"), on the variant "Connected team,
labelled graphs, shared knowledge": Corollary 3 and Theorem 4 (p. 5), for `n ≤ k` (title of
Section 4, p. 3).  One deterministic program for all `k` explores every instance with at most `k`
nodes and returns to the root in time `O(min(max(√D, log k), k^(1/3)) log k)` times the optimum of
a connected team that knows the graph; `D` is the radius from the root.
The survey's text `O(min(√D, k^(1/3)) log k)` is the form of the introduction (p. 2); the statement
here is the form of p. 5, which is weaker (`ccRow_of_intro`); the form of p. 2 is
`ccRowMutzariIntro`.  The paper has one algorithm per bound: asking one program for the minimum is
ours.  A visited node shows the labels of its neighbours (our reading Q1), and the optimum does not
return to the root (Q2; with return the row is the same, `ccRowMutzari_iff_return`). -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 7030, ruling of 24 Dec 2026): a closed proposition over the hand-written model
-- `model_connected`; it does not read `M`.  This file only states it; the proof, by a program of
-- our own, is in `Survey/CollaborativeExploration/Rows/Connected.lean` (hub task 7036).
def obligation_Mutzari2026Competitive_connected_0 (M : Model) (hassumptions : M.assumptions = assumptions_connected) : Prop :=
  ccRowMutzari

-- **Survey optimality**: the measure `memory` of the variant "Connected team, labelled graphs, shared knowledge" is unknown.  Memory is not bounded.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Connected team, labelled graphs, shared knowledge" is unknown.  No lower bound for connected teams; bounds for free teams do not apply, since the optimum differs.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Is there an algorithm with sublinear overhead for `n > k` agents?
[Mutzari2026Competitive] (Section 8, p. 8) asks for "a theoretical upper bound for CCGE under
n ≫ k".  Our reading (Q4): one program for all `k` explores every instance, `n > k` included, in
time at most `f k` times the connected optimum, for some `f = o(k)`.  Status OPEN. -/
-- Reviewed restatement (table `CONCRETE_QUESTION_ON` of `scripts/formalize.py`; hub
-- task 7030, ruling of 24 Dec 2026, Q4): a closed proposition over the hand-written model
-- `model_connected`; it does not read `M`.  Status OPEN (stated, no proof).
def open_connected_collaborative_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_connected) : Prop :=
  ccOpenSublinear

end connected

end collaborative_exploration

end Claims
