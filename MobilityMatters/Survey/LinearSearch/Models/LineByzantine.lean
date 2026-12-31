module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.CertifiedSearch
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LinearSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `line_byzantine` of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LinearSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "$k$ robots on a line, Byzantine faults" of
the family `linear-search`, as the survey records them:
`communication = wireless`, `domain = line`, `emergence = present`,
`goal = search`, `speeds = equal`. The axes the variant does not record are
the defaults of the family. The **fault budget** of the variant is `f = 1`:
the number of agents that may misbehave is a parameter of the variant and not
of the instance. -/
def axes_line_byzantine : SearchAxes where
  communication := .wireless
  faults := .byzantine
  speeds := .equal
  randomness := .deterministic
  domain := .line
  exits := .one
  goal := .search
  robots := .any
  movement := .oneWay
  faultsBudget := 1
  faultsConsistent := by decide
  written := ["emergence"]

/-- The **meanings of the assumptions** of the variant "$k$ robots on a line,
Byzantine faults" of the family `linear-search`: one value file per assumption
the assembler reads, the goal of the family, and the fault budget (the split
of the engine by assumption, `scripts/search_assumption_files.json`, 13 Nov
2026). -/
noncomputable def parts_line_byzantine : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.Byzantine.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Line.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.CertifiedSearch.meaningAt Assemble.Search.Assumptions.Family.Domain.Line.meaning 1 true
  budget := 1

/-- The **model** of the variant "$k$ robots on a line, Byzantine faults" of
the family `linear-search`: a robot reaches the target
([BaezaYates1993Searching]), scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [Czyzowicz2021Byzantine] and [Kupavskii2018Lower] and
their Lean reading** (hub task 278, 20 Nov 2026; updated hub task 373 2b, 3
Dec 2026).

Goal: `certified-search` (`Family/LinearSearch/Goal/CertifiedSearch.meaningAt
Domain.Line.meaning 1 true`, hub task 373; `axes_line_byzantine.goal` stays
`.search`; only `line-byzantine` is routed in `linear-search`, never a rays
variant): a non-faulty robot visits the target and the broadcast transcript
determines its location (`Certified`) by `alg.T * dist w.start w.hidden`
([Czyzowicz2021Byzantine] p. 1-2). In `CertifiedSearch.lean`, `msg false` is a
silent-from-start projection (not the crash fault layer; unused here, since
`byz = true` ).

Faults: a Byzantine robot lies only in its messages (`w.lies`) and cannot move
off its algorithm trajectory (`Consistent` compares `alg.γ w' alg.coins j u`
on non-silent broadcasts; engine finding SE-fault-motion, whereas the source
lets liars move freely, so upper rows certify only this weaker adversary).
Budget f = 1 (engine finding SE-budget).

Consequence: [Czyzowicz2021Byzantine] Thm 1 (`3 ≤ k`, ratio 9) is restated
over this goal (STATED ONLY until a proof task checks and books it); the lower
row [Kupavskii2018Lower] B(3,1) ≥ 5.23 still holds (silent liars are the crash
adversary and certified search implies visit). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_line_byzantine familyGoal` of the old engine,
-- by `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_line_byzantine : Model :=
  Assemble.Search.Compose.assemble axes_line_byzantine familyGoal parts_line_byzantine

end MobilityMatters.Survey.LinearSearch.Models
