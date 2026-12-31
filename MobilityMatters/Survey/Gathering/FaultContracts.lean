module

public import MobilityMatters.Formalization.Contracts
public import MobilityMatters.Survey.Gathering.ByzantineBridge
public import MobilityMatters.Survey.Gathering.IndulgentBridge
public import MobilityMatters.Survey.Gathering.Models.ByzantineFsync
public import MobilityMatters.Survey.Gathering.Models.ByzantineSsync
public import MobilityMatters.Survey.Gathering.Models.Crash
public import MobilityMatters.Survey.Gathering.Models.TwoLightsCrash
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong

@[expose] public section

/-!
# Typed source-contract pilot for gathering with faults

These scopes separate model capabilities from restrictions on instances and
programs. The parameterized Byzantine FSYNC family below is a contract shape;
it does not assert an algorithm exists. In particular, this per-team shape
does not settle the policy needed for a uniform family across `n`, nor whether
the same program may know `n` and `f`.

The two-cluster question is a proposed scoped question for investigation. It is
not presented as the source lower-bound note: the source note relaxes model
capabilities, and that relationship still needs source review.
-/

namespace MobilityMatters.Survey.Gathering.FaultContracts

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models

/-- Multiplicity sites of a plane start, deduplicated as a finite set. -/
noncomputable def multiplicitySites {k : ℕ} (start : Config k) : Finset P := by
  classical
  exact (Finset.univ.image start).filter fun p =>
    ∃ i j, i ≠ j ∧ start i = p ∧ start j = p

/-- The source's legal crash starts have at most one multiplicity site. -/
def legalCrashStart {k : ℕ} (start : Config k) : Prop :=
  (multiplicitySites start).card ≤ 1

/-- The source-specific FSYNC axes with fault budget `f`: common chirality and
strong multiplicity detection are explicit capabilities of the model. -/
def byzantineFsyncAxes (f : ℕ) : PlaneAxes :=
  { axes_byzantine_fsync_with_budget f with
    frames := .chirality
    multiplicity := .strong }

/-- Assumption parts for the source-specific FSYNC contract. -/
noncomputable def byzantineFsyncParts : Compose.Parts :=
  { parts_byzantine_fsync with
    frames := Assumptions.Model.Frames.Chirality.meaning
    multiplicity := Assumptions.Model.Multiplicity.Strong.meaning }

/-- Model for the source-specific FSYNC contract, retaining the gathering
goal and parameterized fault budget. -/
noncomputable def byzantineFsyncModel (f : ℕ) : Model :=
  Compose.compose (byzantineFsyncAxes f) goal_byzantine_fsync byzantineFsyncParts

/-- Theorem 5.10's scope: a positive fault budget, a fixed team `n`, and
the source bound `3*f + 1 ≤ n`. The separate three-robot result is not included. -/
def byzantineFsyncScope (f n : ℕ) : ClaimScope (byzantineFsyncModel f) where
  worlds := fun w => 1 ≤ f ∧ w.1.1 = n ∧ 3 * f + 1 ≤ n
  programs := fun _ => True

/-- The corresponding per-team zero-colour claim shape. This is not a proof
of an upper bound or a uniform algorithm. -/
abbrev byzantineFsyncZeroColourClaim (f n : ℕ) :=
  ScopedClaim (byzantineFsyncModel f) (byzantineFsyncScope f n)
    .finite (.exact 0) .finite .finite

/-- The base crash model restricted to team `n` and legal starts. -/
def pattanayakScope (n : ℕ) : ClaimScope (Compose.compose axes_crash goal_crash parts_crash) where
  worlds := fun w => w.1.1 = n ∧ legalCrashStart w.1.2.start
  programs := fun _ => True

/-- Per-team upper-scope proposition for the legal-start crash result. The
published source theorem is not supplied as a proof here. -/
abbrev pattanayakUpperScope (n : ℕ) :=
  ScopedClaim (Compose.compose axes_crash goal_crash parts_crash) (pattanayakScope n) .finite (.exact 0) .finite .finite

/-- A separate proposed two-cluster restriction, exactly two occupied sites,
each containing at least two robots. Kept distinct from the literal source
lower note pending a source-capability audit. -/
noncomputable def twoClusterStart {k : ℕ} (start : Config k) : Prop := by
  classical
  exact
  (Finset.univ.image start).card = 2 ∧
    ∀ p ∈ Finset.univ.image start, ∃ i j, i ≠ j ∧ start i = p ∧ start j = p

/-- The proposed four-robot two-cluster question in the native crash model. -/
def twoClusterTeamFourScope : ClaimScope (Compose.compose axes_crash goal_crash parts_crash) where
  worlds := fun w => w.1.1 = 4 ∧ twoClusterStart w.1.2.start
  programs := fun _ => True

abbrev twoClusterTeamFourQuestion :=
  ScopedQuestion (Compose.compose axes_crash goal_crash parts_crash) twoClusterTeamFourScope
    .finite .finite .finite .finite

/-- Existing native Byzantine SSYNC impossibility, expressed with the new
scoped question shape at exactly team three. This is a migrated alias only. -/
theorem byzantineSsyncScopedQuestion :
    ScopedQuestion (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync)
      ⟨fun w => (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).team w = 3, fun _ => True⟩
      .finite .finite .finite .finite := by
  apply (scopedQuestion_finite_iff_questionOn (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync)
    (fun w => (Compose.compose axes_byzantine_ssync goal_byzantine_ssync parts_byzantine_ssync).team w = 3)).2
  exact ByzantineBridge.byzantine_ssync_question

/-- Existing native indulgent impossibility, expressed as a team-two scoped
question. This is a migrated alias only. -/
theorem indulgentScopedQuestion :
    ScopedQuestion (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash)
      ⟨fun w => (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).team w = 2, fun _ => True⟩
      .finite .finite .finite .finite := by
  apply (scopedQuestion_finite_iff_questionOn (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash)
    (fun w => (Compose.compose axes_two_lights_crash goal_two_lights_crash parts_two_lights_crash).team w = 2)).2
  apply QuestionOn.of_forall
  intro a hin
  obtain ⟨w, hw, hteam⟩ := hin
  rcases a with ⟨k, alg, hadm⟩
  have hk : k = 2 := hadm.2.2
  subst k
  let inst : PlaneInstance 2 := ⟨fun i => !₂[((i : ℕ) : ℝ), 0], 0⟩
  have hwf : parts_two_lights_crash.WellFormed IndulgentBridge.Ax goal_two_lights_crash
      ⟨2, inst⟩ := ⟨rfl, trivial, trivial⟩
  have hsep : inst.start 0 ≠ inst.start 1 := by
    intro h
    have he := congrArg (fun p : P => p 0) h
    norm_num [inst] at he
  refine ⟨⟨⟨2, inst⟩, hwf⟩, ?_, rfl, ?_⟩
  · rfl
  · exact IndulgentBridge.not_solves_distinct (alg.at inst.pattern) (⟨hadm.1, Compose.Parts.admissible_at parts_two_lights_crash hadm _, hadm.2.2⟩) inst hwf hsep

end MobilityMatters.Survey.Gathering.FaultContracts
