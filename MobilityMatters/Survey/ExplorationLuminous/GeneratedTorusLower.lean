module

public import MobilityMatters.Theorems.TorusQ4Every
public import MobilityMatters.Theorems.TorusTwoRobotsFail
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualChiralityPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualPhi2
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# The agents lower bound of the torus rows with `φ = 2`, over the generated models

[Darwich2023Torus], Theorem 1 ("two robots cannot explore a torus perpetually"), as the
survey records it on the variants `torus-fsync-perpetual-phi2` (no chirality) and
`torus-fsync-perpetual-chirality-phi2` (chirality): **at least three robots**.  The statement is
the uniform one (`QuestionOn`): no algorithm of at most two robots, with any number of colours,
explores every torus it admits.

| obligation | theorem |
|---|---|
| `lb_Darwich2023Torus_torus_fsync_perpetual_phi2_0` | `lb_agents_phi2` |
| `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0` | `lb_agents_chirality_phi2` |

The proof is `Theorems/TorusTwoRobotsFail.lean` (`two_robots_fail`): an algorithm of `k` colours
fails on the `N × N` torus, `N = 625 k² + 9`, which it admits (sides at least `2 · 2 + 1`).

**Not vacuous** (`lb_agents_phi2_met`, `lb_agents_chirality_phi2_met`): four robots (Q4,
`Theorems/TorusQ4Every.lean`) meet the goal on the `9 × 9` torus, which they admit; and the
smaller teams exist and admit tori (`two_robot_inhabited`: an algorithm of two robots that
admits the `5 × 5` torus).

The optimality rows (`optimal_agents_torus_fsync_perpetual_phi2`,
`optimal_agents_torus_fsync_perpetual_chirality_phi2`, `AgentComplexityIs M 3`) also need an
algorithm of **three** robots that explores every admitted torus with `φ = 2`; the library has
only the four robots of Q4, so these rows stay open here (the lower half, `3 ≤ agents` for every
algorithm that meets the goal, is `three_le_agents_phi2` and `three_le_agents_chirality_phi2`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower

open MobilityMatters.Formalization MobilityMatters.Assemble.LuminousTorus
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.TorusTwoRobotsFail

/-- **The agents lower bound in the paper's model with frames `F`**: no algorithm of at most two
robots explores every admitted torus. -/
theorem lb_agents_paper (asm : Assumptions) (F : List (Fin 8))
    (hF : F = allFrames ∨ F = rotFrames) :
    QuestionOn (paperTorusModel asm F) (fun _ => True) (Bound.atMost fun _ => 2) Bound.finite
      Bound.finite Bound.finite := by
  rintro ⟨alg, ha, -, -, -, ⟨w, -⟩, hall⟩
  have hr : alg.robots ≤ 2 := ha w
  exact two_robots_fail F hF alg hr
    (hall ⟨(625 * (alg.colours * alg.colours) + 9, 625 * (alg.colours * alg.colours) + 9),
      by simp only; omega, by simp only; omega⟩ ⟨by simp only; omega, by simp only; omega⟩ trivial)

/-- **Every algorithm that explores every admitted torus has at least three robots** (the lower
half of `AgentComplexityIs _ 3`). -/
theorem three_le_agents_paper (asm : Assumptions) (F : List (Fin 8))
    (hF : F = allFrames ∨ F = rotFrames) (alg : TorusAlgo)
    (h : ∀ w : TorusWorld, (paperTorusModel asm F).admits alg w →
      (paperTorusModel asm F).Solves alg w) : 3 ≤ alg.robots := by
  by_contra hlt
  have hr : alg.robots ≤ 2 := by omega
  exact two_robots_fail F hF alg hr
    (h ⟨(625 * (alg.colours * alg.colours) + 9, 625 * (alg.colours * alg.colours) + 9),
      by simp only; omega, by simp only; omega⟩ ⟨by simp only; omega, by simp only; omega⟩)

/-- **[Darwich2023Torus], `torus-fsync-perpetual-phi2`: at least three robots — PROVED over the
generated model** (Theorem 1: two robots, any number of colours, fail on some admitted torus). -/
theorem lb_agents_phi2 :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_phi2_0
      model_torus_fsync_perpetual_phi2 model_torus_fsync_perpetual_phi2_assumptions :=
  lb_agents_paper _ allFrames (Or.inl rfl)

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality-phi2`: at least three robots — PROVED
over the generated model** (Theorem 1, with chirality: the adversary uses rotations only). -/
theorem lb_agents_chirality_phi2 :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_0
      model_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2_assumptions :=
  lb_agents_paper _ rotFrames (Or.inr rfl)

/-- The `9 × 9` torus. -/
def w9 : TorusWorld := ⟨(9, 9), by norm_num, by norm_num⟩

/-- **Not vacuous** (no chirality): Q4 meets the goal on the `9 × 9` torus, which it admits. -/
theorem lb_agents_phi2_met : QuestionOn.Met model_torus_fsync_perpetual_phi2 (fun _ => True) :=
  ⟨MobilityMatters.Theorems.TorusQ4Local.q4Algo, w9, ⟨le_refl 9, le_refl 9⟩, trivial,
    MobilityMatters.Theorems.TorusQ4Every.q4_solves allFrames (Or.inl rfl) 9 9 le_rfl le_rfl⟩

/-- **Not vacuous** (chirality): Q4 meets the goal on the `9 × 9` torus. -/
theorem lb_agents_chirality_phi2_met :
    QuestionOn.Met model_torus_fsync_perpetual_chirality_phi2 (fun _ => True) :=
  ⟨MobilityMatters.Theorems.TorusQ4Local.q4Algo, w9, ⟨le_refl 9, le_refl 9⟩, trivial,
    MobilityMatters.Theorems.TorusQ4Every.q4_solves rotFrames (Or.inr rfl) 9 9 le_rfl le_rfl⟩

/-- An algorithm of two robots, one colour, that stays put. -/
def stillTwo : TorusAlgo where
  robots := 2
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule _ := (0, .stay)
  start C R := fun i => ⟨((i.val : ZMod C), (0 : ZMod R)), 0⟩

/-- **The smaller values exist**: an algorithm of two robots admits the `5 × 5` torus (in both
models). -/
theorem two_robot_inhabited (asm : Assumptions) (F : List (Fin 8)) :
    ∃ alg : TorusAlgo, alg.robots = 2 ∧ ∃ w : TorusWorld, (paperTorusModel asm F).admits alg w :=
  ⟨stillTwo, rfl, ⟨(5, 5), by norm_num, by norm_num⟩, by decide, by decide⟩

/-- The lower half of the optimality row of `torus-fsync-perpetual-phi2`. -/
theorem three_le_agents_phi2 (alg : TorusAlgo)
    (h : ∀ w, model_torus_fsync_perpetual_phi2.admits alg w →
      model_torus_fsync_perpetual_phi2.Solves alg w) : 3 ≤ alg.robots :=
  three_le_agents_paper _ allFrames (Or.inl rfl) alg h

/-- The lower half of the optimality row of `torus-fsync-perpetual-chirality-phi2`. -/
theorem three_le_agents_chirality_phi2 (alg : TorusAlgo)
    (h : ∀ w, model_torus_fsync_perpetual_chirality_phi2.admits alg w →
      model_torus_fsync_perpetual_chirality_phi2.Solves alg w) : 3 ≤ alg.robots :=
  three_le_agents_paper _ rotFrames (Or.inr rfl) alg h

end MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower.lb_agents_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower.lb_agents_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower.lb_agents_phi2_met
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower.lb_agents_chirality_phi2_met
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower.two_robot_inhabited
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusLower.three_le_agents_phi2
