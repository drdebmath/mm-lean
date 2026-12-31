module

public import MobilityMatters.Survey.KGrouping.Goal
public import MobilityMatters.Formalization.Claims.KGrouping

@[expose] public section

/-!
# The assumption checks of the family `KGrouping`

Moved on 12 Nov 2026 from the engines and the family's `Goal.lean`, verbatim and in
their namespaces (so their names and statements are unchanged), so that the engines
and the goals import no family's claims: a change of this family's statements
rebuilds only the files of this family (`scripts/move_checks.py`).
-/

-- from `MobilityMatters.Survey.KGrouping.Goal`
namespace MobilityMatters.Survey.KGrouping

open Classical
open MobilityMatters.Common
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Specs
variable {n : ℕ}

/-- The defaults agree with the assumptions the survey records for the standard
variant `equal-groups`. -/
theorem defaultAssumptions_agree :
    ("body", "point") ∈ Claims.k_grouping.assumptions_equal_groups ∧
      ("visibility", "unlimited") ∈ Claims.k_grouping.assumptions_equal_groups ∧
      ("opacity", "transparent") ∈ Claims.k_grouping.assumptions_equal_groups ∧
      ("faults", "crash") ∈ Claims.k_grouping.assumptions_equal_groups ∧
      ("frames", "compass") ∈ Claims.k_grouping.assumptions_equal_groups := by
  simp [Claims.k_grouping.assumptions_equal_groups]

/-- The assumptions the survey records for the other two variants of the family:
`no-compass` fixes the scheduler and the faults, and fixes no agreement on the
local coordinate systems; `randomized-ssync` fixes the scheduler and the
algorithm. -/
theorem variantAssumptions_agree :
    (("scheduler", "fsync") ∈ Claims.k_grouping.assumptions_no_compass ∧
      ("faults", "none") ∈ Claims.k_grouping.assumptions_no_compass) ∧
    (("scheduler", "ssync") ∈ Claims.k_grouping.assumptions_randomized_ssync ∧
      ("algorithm", "randomized") ∈ Claims.k_grouping.assumptions_randomized_ssync) := by
  simp [Claims.k_grouping.assumptions_no_compass,
    Claims.k_grouping.assumptions_randomized_ssync]

/-- Every assumption the survey records for the standard variant is one of the
default assumptions. -/
theorem defaultAssumptions_of_claims :
    ∀ p ∈ Claims.k_grouping.assumptions_equal_groups, p ∈ defaultAssumptions := by
  intro p hp
  simp only [Claims.k_grouping.assumptions_equal_groups, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with h | h | h | h | h
  · simp [defaultAssumptions, equalGroupsAssumptions, h]
  · simp [defaultAssumptions, equalGroupsAssumptions, h]
  · simp [defaultAssumptions, equalGroupsAssumptions, h]
  · simp [defaultAssumptions, equalGroupsAssumptions, h]
  · simp [defaultAssumptions, equalGroupsAssumptions, h]

/-- Every assumption the survey records for the variant `no-compass` is one of
that variant's assumptions. -/
theorem noCompassAssumptions_of_claims :
    ∀ p ∈ Claims.k_grouping.assumptions_no_compass, p ∈ noCompassAssumptions := by
  intro p hp
  simp only [Claims.k_grouping.assumptions_no_compass, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with h | h | h | h | h
  · simp [noCompassAssumptions, h]
  · simp [noCompassAssumptions, h]
  · simp [noCompassAssumptions, h]
  · simp [noCompassAssumptions, h]
  · simp [noCompassAssumptions, h]

/-- Every assumption the survey records for the variant `randomized-ssync` is one
of that variant's assumptions. -/
theorem randomizedSSyncAssumptions_of_claims :
    ∀ p ∈ Claims.k_grouping.assumptions_randomized_ssync, p ∈ randomizedSSyncAssumptions := by
  intro p hp
  simp only [Claims.k_grouping.assumptions_randomized_ssync, List.mem_cons,
    List.mem_nil_iff, or_false] at hp
  rcases hp with h | h | h | h | h | h
  · simp [randomizedSSyncAssumptions, h]
  · simp [randomizedSSyncAssumptions, h]
  · simp [randomizedSSyncAssumptions, h]
  · simp [randomizedSSyncAssumptions, h]
  · simp [randomizedSSyncAssumptions, h]
  · simp [randomizedSSyncAssumptions, h]

/-- **No variant of the family records the multiplicity detection**: the paper's
model fixes it at *strong* ([Efrima2009Partition], §1), and the survey's data
records no value for it in any of the three variants. -/
theorem multiplicity_not_recorded :
    "multiplicity" ∉ recordedAxes Claims.k_grouping.assumptions_equal_groups ∧
      "multiplicity" ∉ recordedAxes Claims.k_grouping.assumptions_no_compass ∧
      "multiplicity" ∉ recordedAxes Claims.k_grouping.assumptions_randomized_ssync := by
  simp [recordedAxes, Claims.k_grouping.assumptions_equal_groups,
    Claims.k_grouping.assumptions_no_compass, Claims.k_grouping.assumptions_randomized_ssync]

/-- The assumptions the family fixes are on an axis that no variant of the family
records. -/
theorem fixedAssumptions_axis_not_recorded :
    ∀ p ∈ fixedAssumptions,
      ∀ a ∈ [Claims.k_grouping.assumptions_equal_groups,
        Claims.k_grouping.assumptions_no_compass,
        Claims.k_grouping.assumptions_randomized_ssync],
      p.1 ∉ recordedAxes a := by
  intro p hp a ha
  have hpa : p = ("multiplicity", "strong") := by
    simpa [fixedAssumptions] using hp
  have ha' : a = Claims.k_grouping.assumptions_equal_groups ∨
      a = Claims.k_grouping.assumptions_no_compass ∨
      a = Claims.k_grouping.assumptions_randomized_ssync := by
    simpa [List.mem_cons, List.mem_nil_iff, or_false] using ha
  subst hpa
  rcases ha' with h | h | h
  · subst h
    simp [recordedAxes, Claims.k_grouping.assumptions_equal_groups]
  · subst h
    simp [recordedAxes, Claims.k_grouping.assumptions_no_compass]
  · subst h
    simp [recordedAxes, Claims.k_grouping.assumptions_randomized_ssync]

end MobilityMatters.Survey.KGrouping
