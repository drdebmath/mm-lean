module

public import MobilityMatters.Survey.Exploration.IncDFS.Upper
public import MobilityMatters.Graphs.CubeConnectedCycles

@[expose] public section

/-!
# Cube-connected cycles as instances of `exploration/perpetual`

The graphs `CCC(2m)`, their ports, connectivity and diameter are in
`Graphs/CubeConnectedCycles.lean` (same names and namespace).  Here is the instance with a team of
`k` agents, and that the model admits it.

| Source | Lean name | Status |
|---|---|---|
| `CCC(2m)` with a team of `k` | `cccInst` | DEFINED |
| the instance is well formed for `exploration/perpetual` | `cccInst_ok` | PROVED |
-/

namespace MobilityMatters.Survey.Exploration.IncDFS.CCC

open Function
open MobilityMatters.Graphs.AgentsRound

variable {m : ℕ}

/-! ## The instance -/

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Exploration.Models in
/-- **The instance** `CCC(2m)` with a team of `k`. -/
noncomputable def cccInst (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := Fintype.card (Node m)
  D := 3
  G := cccPG hm
  H := cccH hm
  hAdj := Classical.decRel _
  compat := ccc_compat hm
  team := k
  hteam := hk
  start := fun _ => ⟨0, card_pos hm⟩
  labels := fun i => i.val
  blackHole := ⟨0, card_pos hm⟩
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, card_pos hm⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Survey.Exploration.Models in
theorem cccInst_ok (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    (partsOf axes_perpetual familyGoal).instanceOk axes_perpetual (cccInst hm k hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hk
  · trivial
  · intro i; exact i.isLt
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · trivial
  · exact ccc_connected hm
  · intro _; exact ccc_connected hm
  · intro _ u v huv; exact huv.symm
  · exact hk
  · exact ⟨graphSizeOf_ok_all axes_perpetual.graphSize _, rfl, LabelSpaceOk.of_zero _ _ rfl⟩

end MobilityMatters.Survey.Exploration.IncDFS.CCC
