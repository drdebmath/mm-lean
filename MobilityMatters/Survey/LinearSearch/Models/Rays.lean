module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Assemble.Search.Assumptions.Model.Communication.F2f
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Rays
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Robots.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay
public import MobilityMatters.Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Survey.LinearSearch.Models.Common

@[expose] public section

/-!
# The model of the variant `rays` of the family `linear-search`

GENERATED FILE, by `scripts/generate_models.py`

Split from the family's `Models.lean` on 12 Nov 2026 (one file per variant); the
family's `Models.lean` imports every variant's file.
-/

namespace MobilityMatters.Survey.LinearSearch.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Search

/-- The **axes** of the variant "One robot on $m$ rays" of the family
`linear-search`, as the survey records them: `emergence = present`,
`faults = none`, `goal = search`, `robots = one`, `speeds = equal`. The axes
the variant does not record are the defaults of the family. The **fault
budget** of the variant is `f = 0`: the number of agents that may misbehave is
a parameter of the variant and not of the instance. -/
def axes_rays : SearchAxes where
  communication := .f2f
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .rays
  exits := .one
  goal := .search
  robots := .one
  movement := .oneWay
  faultsBudget := 0
  faultsConsistent := by decide
  written := ["emergence"]

/-- The **meanings of the assumptions** of the variant "One robot on $m$ rays"
of the family `linear-search`: one value file per assumption the assembler
reads, the goal of the family, and the fault budget (the split of the engine
by assumption, `scripts/search_assumption_files.json`, 13 Nov 2026). -/
noncomputable def parts_rays : Assemble.Search.Compose.Parts where
  communication := Assemble.Search.Assumptions.Model.Communication.F2f.meaning
  faults := Assemble.Search.Assumptions.Model.Faults.None.meaning
  speeds := Assemble.Search.Assumptions.Model.Speeds.Equal.meaning
  algorithm := Assemble.Search.Assumptions.Model.Algorithm.Deterministic.meaning
  domain := Assemble.Search.Assumptions.Family.Domain.Rays.meaning
  exits := Assemble.Search.Assumptions.Family.Exits.One.meaning
  robots := Assemble.Search.Assumptions.Family.Robots.One.meaning
  movement := Assemble.Search.Assumptions.Family.Patrolling.Movement.OneWay.meaning
  goal := Assemble.Search.Assumptions.Family.LinearSearch.Goal.Search.meaning
  budget := 0

/-- The **model** of the variant "One robot on $m$ rays" of the family
`linear-search`: a robot reaches the target ([BaezaYates1993Searching]),
scored by the **competitive ratio**.

The model is assembled from the axes of the variant and from the goal of the
family; it is the model the survey's claims of the variant are stated over.

**The assumptions of [BaezaYates1993Searching] and their Lean reading** (hub
task 279, 23 Nov 2026): FAITHFUL.

Domain: m ≥ 2 rays from the origin, the robot starts at the origin and
recognises the target only when it is on it, "an integer number of steps away"
(§2.1 p. 3, §2.3 p. 8-9): the star `starPlane m` in the plane, target
`rayPoint m ray radius` with radius ≥ 1; a 1-Lipschitz path changes ray only
at the junction, so the path length along a ray is the distance. The real
targets contain the integer ones, so the lower row holds a fortiori.

Knowledge: the robot knows m (the rays are in `SameShape` of the model); the
source does not say so, but its spiral (turning points (m/(m-1))^i, rays
visited cyclically, p. 9) uses m.

Measure: the ratio per m, `alg.raysBound m` against the deadline
`raysBound(m)·radius` (engine finding EF2). Thm 2.3 (p. 9) is "optimal up to
lower order terms": a bound on the constant multiple of the distance, read as
`RNeedsAt` (a supremum, approached). -/
-- Composed from the files of the variant's own assumptions (the split of the
-- engine by assumption, 13 Nov 2026, `scripts/search_assumption_files.json` );
-- it is the model `assemble axes_rays familyGoal` of the old engine, by `rfl`
-- (`Assemble/Search/SplitCheckVariants.lean`).
noncomputable def model_rays : Model :=
  Assemble.Search.Compose.assemble axes_rays familyGoal parts_rays

end MobilityMatters.Survey.LinearSearch.Models
