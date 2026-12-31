module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.PhaseOneLeftmost
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.PhaseOneColumn
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.PhaseOneGeneral
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.PhaseTwo
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.Formation
public import MobilityMatters.Survey.PatternFormation.BoseOpaque.SmallTeams

@[expose] public section

/-!
# Pattern formation, opaque robots with lights: [Bose2021Opaque] Thm 7 (sufficiency)

Hub task 932.  [Bose2021Opaque] Thm 7 (§6, arXiv v4 p.25), sufficiency half: one deterministic
six-colour program forms every pattern of `n` distinct points from every injective start that is
not symmetric about a line parallel to the agreed axis through no robot (`¬ MirrorPairedStart`),
under every fair ASYNC opaque rigid one-axis run, and stops.

| Source | Lean name | Status |
| --- | --- | --- |
| Thm 7, sufficiency (row `obligation_Bose2021Opaque_opaque_lights_0`) | `row` | PROVED (by an adapted program, see below) |
| the class of the row is inhabited (#706 rule) | `row_inhabited` | PROVED |
| Alg 1 (six colours, dispatcher), adapted | `bose`, `phaseTwoRule`, `formRule` | DEFINED |
| Thms 3-6 combined: every admitted run forms the pattern | `bose_forms` | PROVED |
| Thm 7, necessity (Thm 2) | none | NOT STATED |

Pieces: phase 1 (Alg 2, Thm 3) in `BoseOpaque/PhaseOne{Leftmost,Column,General}` reaches a
`Boundary`; phase 2 (Alg 3, Thms 4-5) in `BoseOpaque/PhaseTwo` turns a candidate configuration
into a leader configuration; pattern formation from a leader configuration (Alg 4, Thm 6) in
`BoseOpaque/Formation`; teams of at most two robots in `BoseOpaque/SmallTeams`.  Engine bridge:
`Assemble/Plane/OpaqueEventAbs.row_of_forms` (#1990).

The program is not the printed one.  It keeps the six colours and the phases of Algs 1-4, but
`becomeLeader` is adapted to frames chosen at each Look (`BoseOpaque/Protocol`), and the last
phase places the robots on a parabola instead of following Alg 4 (`BoseOpaque/Formation`).  Phase 2
(`PhaseTwo.phaseTwoRule`) is modelled on Alg 3 but was not compared with it line by line.  The row asks for some program with at most six colours,
so it does not depend on this choice; the correctness of the printed Algs 1-4 is not claimed.

Model remarks (recorded in the model docstring, task 307): frames are rechosen at every Look
(stronger than the source's persistent frames); `GoalTerminating` has no collision-freedom or
uniform-final-colour clause (weaker than the source's goal).
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

noncomputable section

/-- The phase-two rule of `candidate_to_leader` (adapted from Alg 3, not compared with it line by line). -/
def phaseTwoRule : PatternRule := Classical.choose candidate_to_leader
/-- The formation rule of `leader_forms` (replaces Alg 4: formation along a parabola). -/
def formRule : PatternRule := Classical.choose leader_forms

/-- **The program**, adapted from [Bose2021Opaque] Alg 1, six colours (not the printed program). -/
abbrev bose : PlaneUniformProgram Models.axes_opaque_lights := program phaseTwoRule formRule

/-- Every admitted opaque abstract run from a start that is not mirror-paired forms the pattern. -/
theorem bose_forms :
    OpaqueFormsOn (fun w => ¬ Symmetry.MirrorPairedStart w.2) bose := by
  intro w hw hcard hinj hnd g fr tr ev hrun hax h0
  rw [ruleOf_program] at hrun
  have h0 : g 0 = initial w.2.start := h0
  rw [mirrorPairedStart_iff] at hw
  have hP := Classical.choose_spec candidate_to_leader formRule (n := w.1)
  have hL := Classical.choose_spec leader_forms phaseTwoRule (n := w.1)
  by_cases hs : w.2.pattern.card ≤ 2
  · exact small_forms _ _ _ hs hcard hnd _ hinj g fr tr ev hrun hax h0
  replace hs : 2 < w.2.pattern.card := by omega
  have hB : ∃ t, Boundary (runRule phaseTwoRule formRule w.2.pattern) (g t) := by
    by_cases h₁ : UniqueLeftmost w.2.start
    · exact phaseOne_uniqueLeftmost _ _ _ hs hcard _ hinj hw h₁ g fr tr ev hrun hax h0
    by_cases h₂ : SameColumn w.2.start
    · exact phaseOne_sameColumn _ _ _ hs hcard _ hinj hw h₂ g fr tr ev hrun hax h0
    · exact phaseOne_general _ _ _ hs hcard _ hinj hw h₁ h₂ g fr tr ev hrun hax h0
  obtain ⟨t₁, hb | ⟨hc, hm⟩, hpend⟩ := hB
  · exact hL _ hs hcard hnd g fr tr ev hrun hax t₁ hb hpend
  · obtain ⟨t₂, -, hl, hpend₂⟩ := hP _ hs hcard g fr tr ev hrun hax t₁ hc hm hpend
    exact hL _ hs hcard hnd g fr tr ev hrun hax t₂ hl hpend₂

/-- **[Bose2021Opaque] Thm 7, sufficiency**, at the variant's model. -/
theorem row : Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_0_at_model :=
  row_of_forms bose (by decide) bose_forms

/-- The class of the row is inhabited by an admitted instance (three robots). -/
theorem row_inhabited :
    Claims.pattern_formation.obligation_Bose2021Opaque_opaque_lights_0_at_model_inhabited := by
  let uu : Compose.UniformAlgo (Models.parts_opaque_lights.readings Models.axes_opaque_lights
      Models.goal_opaque_lights) Models.goal_opaque_lights :=
    ⟨program (fun _ => stay) (fun _ => stay), Models.parts_opaque_lights.uniform_admissible
      Models.axes_opaque_lights Models.goal_opaque_lights rfl _⟩
  exact ⟨_, OpaqueEventAbs.threeRobots, @Compose.composeT_admits Models.axes_opaque_lights
    Models.goal_opaque_lights Models.parts_opaque_lights rfl uu OpaqueEventAbs.threeRobots,
    not_mirror_three _⟩


end

end MobilityMatters.Survey.PatternFormation.BoseOpaque
