module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.Wireless
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Rays
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.Evacuation.Goal.All
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.Evacuation.Models.Common

@[expose] public section

/-!
# The model of the variant `rays_junction` of the family `evacuation`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.Evacuation.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "$m$ rays, $k = m$ wireless robots at the
junction" of the family `evacuation`, as the survey records them:
`communication = wireless`, `domain = rays`, `faults = none`,
`speeds = equal`. The axes the variant does not record are the defaults of the
family. The **fault budget** of the variant is `f = 0`: the number of agents
that may misbehave is a parameter of the variant and not of the instance. -/
def axes_rays_junction : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .rays
  exits := .one
  goal := .all
  robots := .any
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide

/-- The **meanings of the assumptions** of the variant "$m$ rays, $k = m$
wireless robots at the junction" of the family `evacuation`: one value file
per assumption the assembler reads, the goal of the family, and the fault
budget (the split of the engine by assumption,
`scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_rays_junction : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.Wireless.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Rays.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.Any.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.Evacuation.Goal.All.meaning
  budget := 0

/-- The **model** of the variant "$m$ rays, $k = m$ wireless robots at the
junction" of the family `evacuation`: every robot of the team reaches one of
the exits ([Czyzowicz2014Evacuating]), scored by the **evacuation time**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**[Brandt2020Rays] (author version) and its Lean reading** (hub task 228,
rulings of 19-20 Nov 2026; PDF pages): §1 p. 2, §2 p. 3, Obs. 1-3 pp. 4-5.

m rays meet at the junction j, all robots start at j
(`Family/Domain/Rays.lean` l. 22-28), the exit on one ray at distance ≥ 1 (l.
23, `1 ≤ w.radius` ); m = `w.rays` is known (EF1), wireless, goal `all`.

Deadline and measure: the strategy's ratio for m rays times the distance,
`alg.raysBound w.rays * dist w.start w.hidden` and `alg.raysBound w.rays`
(EV-rays-deadline, hub task 228: formerly the absolute `alg.T`, under which no
strategy met the goal on every instance), as [BFRW20] §2 p. 3 ('the ratio of
the time needed for all robots to reach the exit and the distance Z').

robots `.any` admits every m for a fixed team k; for m > k the ratio is at
least 3 + 2⌊(m−1)/k⌋ (p. 2), so the upper row is read on the slice m = k (Obs.
1) and the lower row on k ≤ m (Obs. 2). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_rays_junction familyGoal` of the old engine, by
-- `rfl` (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_rays_junction : Model :=
  Assemble.Search.Compose.assemble axes_rays_junction familyGoal parts_rays_junction

end MobilityMatters.Survey.Evacuation.Models
