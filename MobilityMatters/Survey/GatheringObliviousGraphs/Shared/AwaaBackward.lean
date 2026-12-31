module

public import MobilityMatters.Assemble.ObliviousGraphGathering
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# A backward step on the ring of five nodes

Shared lemma of the 5-ring tower adversaries (`RingRRUC/FiveTowerAwayStayAllAwayAcross`,
`FiveTowerAwayStayAllHoleAcross`, `FiveTowerMoveAAllHoleAcross`), which proved it three times
as `awaa_backward`, `awhac_backward`, `ahac_backward`: without multiplicity detection, on the
ring of five nodes, a robot at `p` whose view `V` makes it move `bwd` under orientation `true`,
or `fwd` under orientation `false`, ends at `p - 1`.

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2025Oblivious] Thm III.3 (p.5) adversaries | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.five_ring_backward` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

open MobilityMatters.Assemble.ObliviousGraphGathering

/-- On the 5-ring, a robot whose move under its orientation points to `p - 1` lands on `p - 1`. -/
theorem five_ring_backward {n : ℕ} (hn : n = 5) (alg : RingProgram)
    (c : Fin alg.robots → ZMod n) (j : Fin alg.robots) (p : ZMod n) (hp : c j = p)
    (o : Bool) (V : ZMod n → ℕ) (hV : view .none c p o = V)
    (ha : (o = true ∧ alg.move n V = .bwd) ∨ (o = false ∧ alg.move n V = .fwd)) :
    dest .none alg c o j = p - 1 := by
  subst n
  rcases ha with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  all_goals
    simp only [dest]
    rw [hp, hV, ha]
    fin_cases p <;> decide

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
