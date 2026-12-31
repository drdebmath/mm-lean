module

@[expose] public section

/-!
# Leader election in the plane, variant `fat-transparent`: scope pointer (no declarations)

Hub task 378, coordinator ruling of 6 Dec 2026, item (1): the model of this variant is
**generated** (`Survey/LeaderElectionPlane/Models.lean`, `Models/FatTransparent.lean`, written only by
`scripts/generate_models.py`), not hand-written here.  This file holds no declaration; it only
records the replacement of the scope that `Goal.lean`'s PENDING table names, and can be deleted
when the coordinator updates the table and the task's file list.

The model is assembled on the static-decision assembler `Assemble/Plane/Decision.lean`
(`Decision.model`, ruling of 8 Dec 2026, option C3); the sanity pair of the audit #277 is in
`Survey/LeaderElectionPlane/ModelSanity.lean`.

The model of `fat-transparent` is **not generated** before the user's survey-data decision G1
(faults = none; the recorded axes leave faults at the level-0 `byzantine`, which the source does
not have; `builds/survey-data-batch-23nov.md`).

| source | Lean name | status |
|---|---|---|
| model of `fat-transparent` | `Decision.model` (generated as `model_fat_transparent`) | NOT STATED here (generated) |
-/
