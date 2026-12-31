module

public import MobilityMatters.Assemble.Search.Core
public import MobilityMatters.Survey.EvacuationDisk

@[expose] public section

/-! Conversions between disk-paper instances and the common search instance.
These use no axis or assembled model. Names and definitions are preserved. -/

namespace MobilityMatters.Assemble.Search

open MobilityMatters.Search
open MobilityMatters.Survey.EvacuationDisk
open Classical
open MobilityMatters.Formalization

/-- **Two exits at the same point are the same exit**: the exit of the disk is a
point of the boundary, and the proof that it is on the boundary does not matter. -/
theorem Exit.eq_of_pos_eq {a b : Exit} (h : a.pos = b.pos) : a = b := by
  cases a; cases b
  cases h
  rfl

/-- **Two disk instances with the same exit are the same instance**. -/
theorem OneExit.eq_of_exit_pos_eq {a b : OneExit} (h : a.exit.pos = b.exit.pos) : a = b := by
  obtain ⟨ea⟩ := a
  obtain ⟨eb⟩ := b
  have he : ea = eb := Exit.eq_of_pos_eq h
  cases he
  rfl

/-- The instance of the search model that corresponds to the disk instance `w`. -/
noncomputable def SearchInstance.ofDisk (w : OneExit) : SearchInstance where
  k := 2
  carrySpeed := 1
  hidden := w.exit.pos
  exits := {w.exit.pos}
  domain := unitDisk
  start := 0
  fence := unitDisk
  queen := 0
  active := 0
  rays := 2
  ray := 0
  radius := 1
  len := 2 * Real.pi
  faulty := ∅
  crashed := 0

/-- The disk instance that corresponds to the search instance `w`: the hidden point
of `w` when it is on the boundary of the disk, and the point `(1, 0)` otherwise. -/
noncomputable def OneExit.ofSearch (w : SearchInstance) :
    OneExit :=
  if h : w.hidden ∈ Metric.sphere 0 1 then ⟨⟨w.hidden, h⟩⟩
  else ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩

/-- The disk instance that corresponds to the search instance `ofDisk w` is `w`. -/
theorem OneExit.ofSearch_ofDisk (w : OneExit) :
    OneExit.ofSearch (SearchInstance.ofDisk w) = w := by
  have h : w.exit.pos ∈ Metric.sphere 0 1 := w.exit.onBoundary
  have h2 : OneExit.ofSearch (SearchInstance.ofDisk w)
      = ⟨⟨w.exit.pos, h⟩⟩ := by
    rw [OneExit.ofSearch, SearchInstance.ofDisk]
    split
    · next h' => exact OneExit.eq_of_exit_pos_eq rfl
    · next h' => exact absurd h h'
  rw [h2]

/-- The strategy of the search model that corresponds to the hand-written one: the
same trajectories, and the reports of the robots are the reliable ones. -/
noncomputable def SearchStrategy.ofDisk
    (alg : UnitStrategy 2 OneExit
      OneExit.exits) : SearchStrategy where
  k := 2
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ i t => alg.γ (OneExit.ofSearch w) i t
  T := alg.T
  reports := fun w i t =>
    if alg.γ (OneExit.ofSearch w) i t = w.hidden then some w.hidden else none

/-- The axes of the variant "two wireless robots, disk" of the family `evacuation`
[Czyzowicz2014Evacuating]. -/
def diskTwoWirelessAxes : SearchAxes where
  communication := .wireless
  faults := .none
  speeds := .equal
  randomness := .deterministic
  domain := .disk
  exits := .one
  goal := .all
  robots := .two
  faultsBudget := 0
  faultsConsistent := by decide

/-- The assumptions of the variant "two wireless robots, disk", as the survey
records them. -/
theorem axesToAssumptions_disk_two_wireless :
    axesToAssumptions diskTwoWirelessAxes evacuationGoal =
      [("communication", "wireless"), ("domain", "disk"), ("faults", "none"),
       ("robots", "two"), ("speeds", "equal")] := by
  simp [axesToAssumptions, diskTwoWirelessAxes, evacuationGoal, assumptionOfW,
    SearchFamily.defaults, evacuationDefaults, Communication.id, Faults.id, Speeds.id,
    SearchDomain.id, Exits.id, SearchGoalKind.id, Robots.id, Movement.id]

end MobilityMatters.Assemble.Search
