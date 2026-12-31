module

public import MobilityMatters.Survey.MutualVisibility.Goal
public import MobilityMatters.Formalization.Claims.MutualVisibility.Byzantine
public import MobilityMatters.Formalization.Claims.MutualVisibility.Crash
public import MobilityMatters.Formalization.Claims.MutualVisibility.Fat
public import MobilityMatters.Formalization.Claims.MutualVisibility.FatFsync
public import MobilityMatters.Formalization.Claims.MutualVisibility.Lights
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsAsyncOneAxis
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsAsyncTime
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsFsyncChirality
public import MobilityMatters.Formalization.Claims.MutualVisibility.LightsSsyncNonrigid

@[expose] public section

/-!
# The claims-reading checks of `Goal.lean`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/MutualVisibility/Goal.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `Goal.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.MutualVisibility

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs
open MobilityMatters.Formalization
variable {n : ℕ}

/-- The assumption lists of the nine variants of the family, as the survey records them
in `data/problems/mutual-visibility.json`. -/
def variantAssumptions : List Assumptions :=
  [Claims.mutual_visibility.assumptions_lights,
    Claims.mutual_visibility.assumptions_lights_ssync_nonrigid,
    Claims.mutual_visibility.assumptions_lights_async_time,
    Claims.mutual_visibility.assumptions_lights_async_one_axis,
    Claims.mutual_visibility.assumptions_lights_fsync_chirality,
    Claims.mutual_visibility.assumptions_fat,
    Claims.mutual_visibility.assumptions_fat_fsync,
    Claims.mutual_visibility.assumptions_crash,
    Claims.mutual_visibility.assumptions_byzantine]

/-- Every variant of the family is a family of **luminous** robots with **unlimited
visibility**: the two axes the family shares with all its variants. -/
theorem every_variant_has_lights_and_unlimited_visibility :
    ∀ a ∈ variantAssumptions,
      ("memory", "lights") ∈ a ∧ ("visibility", "unlimited") ∈ a := by
  intro a ha
  simp only [variantAssumptions, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Claims.mutual_visibility.assumptions_lights,
      Claims.mutual_visibility.assumptions_lights_ssync_nonrigid,
      Claims.mutual_visibility.assumptions_lights_async_time,
      Claims.mutual_visibility.assumptions_lights_async_one_axis,
      Claims.mutual_visibility.assumptions_lights_fsync_chirality,
      Claims.mutual_visibility.assumptions_fat,
      Claims.mutual_visibility.assumptions_fat_fsync,
      Claims.mutual_visibility.assumptions_crash,
      Claims.mutual_visibility.assumptions_byzantine]

/-- No variant of the family records one of the four axes the family fixes itself, so
the fixed assumptions never contradict what a variant says. -/
theorem fixed_axes_are_not_recorded :
    ∀ a ∈ variantAssumptions, ∀ p ∈ a,
      p.1 ∉ ["algorithm", "ids", "multiplicity", "opacity"] := by
  intro a ha p hp
  simp only [variantAssumptions, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Claims.mutual_visibility.assumptions_lights,
      Claims.mutual_visibility.assumptions_lights_ssync_nonrigid,
      Claims.mutual_visibility.assumptions_lights_async_time,
      Claims.mutual_visibility.assumptions_lights_async_one_axis,
      Claims.mutual_visibility.assumptions_lights_fsync_chirality,
      Claims.mutual_visibility.assumptions_fat,
      Claims.mutual_visibility.assumptions_fat_fsync,
      Claims.mutual_visibility.assumptions_crash,
      Claims.mutual_visibility.assumptions_byzantine,
      List.mem_cons, List.mem_nil_iff, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

end MobilityMatters.Survey.MutualVisibility
