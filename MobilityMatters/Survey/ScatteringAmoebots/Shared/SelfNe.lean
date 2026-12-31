module

public import MobilityMatters.Matter.Amoebots

@[expose] public section

/-!
# A lattice node differs from each of its six neighbours

Shared helper of the SILBOT scattering pieces (hub task 4967, deduplicating `self_ne` of
`Rows/SilbotRemaining/{NonReversingMixed,Reversing,Slide}.lean`).

| source | Lean name | status |
|---|---|---|
| triangular lattice: `dirVec e ≠ 0`, so `x ≠ x + dirVec e` | `node_ne_add_dirVec` | PROVED |
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.Shared

/-- A node of the triangular lattice is not its own neighbour in any direction `e`:
`x ≠ x + dirVec e`, because none of the six unit vectors is `0`. -/
theorem node_ne_add_dirVec (x : MobilityMatters.Matter.Node) (e : ZMod 6) :
    x ≠ x + MobilityMatters.Matter.dirVec e := by
  have hz : ∀ d : ZMod 6, MobilityMatters.Matter.dirVec d ≠ 0 := by decide
  intro h
  exact hz e (by simpa using congrArg (· - x) h.symm)

end MobilityMatters.Survey.ScatteringAmoebots.Shared
