module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusChiralTwo
public import MobilityMatters.Theorems.TorusQ4Every
public import MobilityMatters.Theorems.TorusThreeOneColourFail
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualChiralityPhi2

@[expose] public section

/-!
# Three one-colour robots fail on the torus with chirality and `φ = 2`, over the generated model

[Darwich2023Torus], Theorem 2, in the torus model of `Assemble/LuminousTorus.lean` with the four
rotations as frames (`assembleChirality`): **no algorithm of three robots with one colour explores
every admitted torus perpetually** (`Theorems/TorusThreeOneColourFail.lean`,
`three_one_colour_fail`: it fails on the `N × N` torus, `N = 2 · 1089³ + 1`).  With the upper half
(c121, three robots with two colours, `GeneratedTorusChiralTwo.optimal_colours_chirality_phi2_upper`)
this closes the colour optimality of the variant.

| obligation | theorem |
|---|---|
| `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1` (three robots, at most one colour, fail) | `lb_colours_chirality_phi2` |
| `optimal_colours_torus_fsync_perpetual_chirality_phi2` (both conjuncts) | `optimal_colours_chirality_phi2` |

**Not vacuous.**  The class is inhabited by three-robot one-colour algorithms
(`three_one_colour_inhabited`: an algorithm that stays put admits the `7 × 7` torus); the goal is
met in the model by three robots (c121, two colours, on the `7 × 7` torus:
`lb_colours_chirality_phi2_met`) and by one colour (Q4, four robots, on the `9 × 9` torus:
`one_colour_met`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour

open MobilityMatters.Formalization MobilityMatters.Assemble.LuminousTorus
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.TorusThreeOneColourFail

/-- The failing torus, `bigN × bigN`. -/
def wBig : TorusWorld := ⟨(bigN, bigN), by unfold bigN; norm_num, by unfold bigN; norm_num⟩

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality-phi2`: three robots need two colours
— PROVED over the generated model** (Theorem 2): no algorithm of three robots with one colour
explores every admitted torus; it fails on the `bigN × bigN` torus. -/
theorem lb_colours_chirality_phi2 :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_phi2_1
      model_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2_assumptions := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have hr : alg.robots = 3 := ha wBig
  have hk : alg.colours ≤ 1 := hc wBig
  have hadm : model_torus_fsync_perpetual_chirality_phi2.admits alg wBig := by
    show 2 * alg.robots + 1 ≤ bigN ∧ 2 * alg.robots + 1 ≤ bigN
    rw [hr]; unfold bigN; norm_num
  exact three_one_colour_fail alg hr hk (hall wBig hadm trivial)

/-- **The colour optimality of `torus-fsync-perpetual-chirality-phi2` — PROVED over the generated
model**: three robots with two colours explore every admitted torus (c121), and three robots with
one colour do not. -/
theorem optimal_colours_chirality_phi2 :
    Claims.exploration_luminous.obligation_optimal_colours_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2
      model_torus_fsync_perpetual_chirality_phi2_assumptions :=
  ⟨GeneratedTorusChiralTwo.optimal_colours_chirality_phi2_upper, lb_colours_chirality_phi2⟩

/-- An algorithm of three robots, one colour, that stays put. -/
def stillThree : TorusAlgo where
  robots := 3
  colours := 1
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule _ := (0, .stay)
  start C R := fun i => ⟨((i.val : ZMod C), (0 : ZMod R)), 0⟩

/-- **The class is inhabited**: an algorithm of three robots with one colour admits the `7 × 7`
torus. -/
theorem three_one_colour_inhabited :
    ∃ alg : TorusAlgo, alg.robots = 3 ∧ alg.colours = 1 ∧
      ∃ w, model_torus_fsync_perpetual_chirality_phi2.admits alg w :=
  ⟨stillThree, rfl, rfl, ⟨(7, 7), by norm_num, by norm_num⟩, by decide, by decide⟩

/-- **Not vacuous**: c121 (three robots, two colours) meets the goal on the `7 × 7` torus. -/
theorem lb_colours_chirality_phi2_met :
    QuestionOn.Met model_torus_fsync_perpetual_chirality_phi2 (fun _ => True) :=
  ⟨MobilityMatters.Theorems.TorusChiralTwoLocal.c121Algo, ⟨(7, 7), by norm_num, by norm_num⟩,
    ⟨le_refl 7, le_refl 7⟩, trivial,
    MobilityMatters.Theorems.TorusChiralTwoEvery.c121_solves 7 7 le_rfl le_rfl⟩

/-- **One colour is not degenerate**: Q4 (four robots, one colour) meets the goal on the `9 × 9`
torus. -/
theorem one_colour_met :
    ∃ alg : TorusAlgo, alg.colours = 1 ∧ ∃ w : TorusWorld,
      model_torus_fsync_perpetual_chirality_phi2.admits alg w ∧
        model_torus_fsync_perpetual_chirality_phi2.Solves alg w :=
  ⟨MobilityMatters.Theorems.TorusQ4Local.q4Algo, rfl, ⟨(9, 9), by norm_num, by norm_num⟩,
    ⟨le_refl 9, le_refl 9⟩,
    MobilityMatters.Theorems.TorusQ4Every.q4_solves rotFrames (Or.inr rfl) 9 9 le_rfl le_rfl⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour.lb_colours_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour.optimal_colours_chirality_phi2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour.lb_colours_chirality_phi2_met
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour.three_one_colour_inhabited
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusOneColour.one_colour_met
