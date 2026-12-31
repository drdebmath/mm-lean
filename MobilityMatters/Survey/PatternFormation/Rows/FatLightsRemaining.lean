module

public import MobilityMatters.Assemble.Plane.FatEventAbs
public import MobilityMatters.Survey.PatternFormation.BoseFat.Algorithm

@[expose] public section

/-!
# Pattern formation, opaque fat robots with lights: [Bose2020Fat] Thm 1 (sufficiency)

Hub task 935.  [Bose2020Fat] Thm 1 (arXiv 1910.02706, p.4), sufficiency half: for `n ≥ 3` opaque
unit discs with lights, one agreed axis and a common unit of length, one deterministic 10-colour
program forms every pattern of `n` distinct points, without collisions, from every start that is
not symmetric about a line parallel to the agreed axis through no robot centre
(`¬ MirrorPairedStart`), under every fair ASYNC non-rigid run, and stops.

The program is our own **repaired** ten-colour program (`Two.programTwo`, `BoseFat/ProtocolTwo`), not
the printed Algorithm 1: the row asks for one program with at most 10 colours, and the phase
statements for the first transcription of the printed rules were false (hub tasks 3011 to 3013).
The correctness of the printed Algorithm 1 is not claimed here.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 1 p.4, sufficiency (row `obligation_Bose2020Fat_fat_lights_0`) | `row` | PROVED (by our repaired program) |
| class witness (#706 rule) | `row_inhabited` | PROVED |
| a ten-colour program for Thm 1, sufficiency | `BoseFat.exists_fat_program` | PROVED (`BoseFat/Algorithm`, our repaired program) |
| engine bridge (fat boundary sight, non-rigid ASYNC) | `FatEventAbs.row_of_fat_forms` | PROVED (`Assemble/Plane/FatEventAbs`) |
| Algorithm 1 as printed | none | NOT STATED here |
| Thm 1 p.4, necessity | none | NOT STATED here |

Model remarks (model docstring, hub tasks 306 and 1482): boundary-point sight
(`SeesFatBoundary`) and a known common unit (radius units, `δ = 1`, a specialisation of the
source's unknown `δ`); frames re-chosen at every *Look*; swept non-overlap with touching allowed.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat

/-- **[Bose2020Fat] Thm 1 p.4, sufficiency**, at the variant's model, by our repaired ten-colour
program (not the printed Algorithm 1). -/
theorem row : Claims.pattern_formation.obligation_Bose2020Fat_fat_lights_0_at_model := by
  obtain ⟨u, hc, hF⟩ := exists_fat_program
  exact Assemble.Plane.FatEventAbs.row_of_fat_forms u hc hF

/-- The class of the row is inhabited by an admitted instance. -/
theorem row_inhabited :
    Claims.pattern_formation.obligation_Bose2020Fat_fat_lights_0_at_model_inhabited :=
  Assemble.Plane.FatEventAbs.fat_row_inhabited

end MobilityMatters.Survey.PatternFormation.BoseFat
