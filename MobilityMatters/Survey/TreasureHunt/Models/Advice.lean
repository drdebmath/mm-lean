module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Formalization.Claims.TreasureHunt.Advice
public import MobilityMatters.Survey.TreasureHunt.AdviceModel

@[expose] public section

/-!
# The model of the variant `advice` of the family `treasure-hunt`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.TreasureHunt.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The **axes** of the variant "Treasure hunt with advice" of the family
`treasure-hunt`, as the survey records them: `direction = undirected`,
`dynamics = static`, `graph-size = finite`, `help = advice`. The axes the
variant does not record are the defaults of the family. The **fault budget**
of the variant is `f = 0`: the number of agents that may misbehave is a
parameter of the variant and not of the instance. -/
def axes_advice : GraphAgentAxes where
  dynamics := .static
  direction := .undirected
  count := .any
  ids := .anonymous
  algorithm := .deterministic
  faults := .none
  communication := .none
  timing := .sync
  nodeMemory := .none
  nodeIds := .anonymous
  topology := .arbitrary
  initial := .arbitrary
  orientation := .unoriented
  knowledge := .none
  markers := .none
  marking := .none
  advice := .none
  termination := .return_
  graphSize := .finite
  start := .delay
  help := .advice
  team := .any
  appearance := .initial
  connectivity := .free
  crashes := 0
  faultsConsistent := by decide

/-- The **model** of the variant "Treasure hunt with advice" of the family
`treasure-hunt`: the hunter reaches the treasure at cost at most `C`, helped
by the advice an oracle computed ([Miller2015Tradeoffs]).

The model is `model_advice_cost` (routed by `VARIANT_MODELS`; it does not read
the axes above); it is the model the survey's claims of the variant are stated
over.

**Source audit (hub task 834).** The engine does not read `help = advice`
(defect queue item 38), so the model is the hand-written advice model
`model_advice_cost` of `Survey/TreasureHunt/AdviceModel.lean`: the advised
algorithms (`Assemble/GraphAgents/Advice.lean`: one decoder fixed before the
instance, an oracle that sees the instance and the budget) of the labelled
first-hit model with the budget `C` in the instance; solving adds "at most `C`
edge traversals until the first discovery" (`MoveCost`/`HuntCost`), and the
memory measure is the length of the advice. The source's nodes have distinct
identities ([Miller2015Tradeoffs] §1): the model reads labelled nodes, while
the axes above keep the survey's record. Survey-data correction owed: node-ids
= labelled, and the range `3 ≤ D ≤ C ≤ e` of the budget.

Rows: Thm 3.1 (p.11) is `obligation_Miller2015Tradeoffs_advice_0`, read on
`model_advice_graph` with the class `MillerRange` (`ROW_BINDINGS`); Thm 4.1
(p.14, trees) is `millerTreeUpper` and Thms 3.2/4.2 (lower bound) are
`millerTreeLower`, both stated in `Survey/TreasureHunt/AdviceModel.lean`.
STATED ONLY; the proofs are follow-up tasks. -/
noncomputable def model_advice : Model :=
  model_advice_cost

end MobilityMatters.Survey.TreasureHunt.Models
