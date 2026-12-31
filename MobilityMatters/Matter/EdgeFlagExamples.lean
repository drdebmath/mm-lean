module

public import MobilityMatters.Matter.EdgeFlagInvariant

@[expose] public section

/-!
# An anonymous two-particle edge-flag handover

This is a small end-to-end example for the edge-flag engine.  The program has no
particle identifiers: both particles start in the same private state and all
owned flags start false.  A donor first writes true on the edge to a contracted
recipient; the recipient's anonymous incoming-port view then causes the matched
handover.
-/

namespace MobilityMatters.Matter.EdgeFlags.Examples

open MobilityMatters.Matter
open MobilityMatters.Matter.Ports
open MobilityMatters.Matter.PortCommunication
open MobilityMatters.Matter.EdgeFlags

abbrev PairId := Fin 2

def donor : PairId := 0
def recipient : PairId := 1

def n0 : Node := (0, 0)
def n1 : Node := n0 + dirVec 0
def n2 : Node := n1 + dirVec 0

def donorShape : Amp := ⟨n0, some n1⟩
def recipientShape : Amp := ⟨n2, none⟩

def initialShapes : PairId → Amp
  | 0 => donorShape
  | _ => recipientShape

def eastFrame : PairId → LocalOrientation := fun _ => ⟨0, false⟩

def flagProgram : Program Unit Bool where
  finiteState := inferInstance
  finiteFlags := inferInstance
  initState := ()
  initFlag := false
  compute := fun _ v =>
    let allTrue : Slot → Bool := fun _ => true
    if v.tailDirection.isSome then
      if v.outgoing (true, 0) = some true then
        ⟨.handoverContract true, (), allTrue⟩
      else
        ⟨.stay, (), allTrue⟩
    else if v.incoming (false, 3) = some true then
      ⟨.handoverExpand 3, (), allTrue⟩
    else
      ⟨.stay, (), allTrue⟩

def initialConfig : Configuration PairId Unit Bool := initial flagProgram initialShapes

noncomputable def afterDonorWrite : Configuration PairId Unit Bool :=
  step flagProgram eastFrame initialConfig (.solo donor)

@[simp] theorem initial_shape_donor : initialConfig.shape donor = donorShape := rfl

@[simp] theorem initial_shape_recipient :
    initialConfig.shape recipient = recipientShape := rfl

theorem initial_uniform :
    initialConfig.state donor = initialConfig.state recipient ∧
      initialConfig.flags donor (true, 0) = initialConfig.flags recipient (true, 0) := by
  constructor <;> rfl

theorem initial_state_all (i : PairId) : initialConfig.state i = () := rfl

theorem initial_flags_all (i : PairId) (s : Slot) : initialConfig.flags i s = false := rfl

/-- The geometric input is physically valid before either event. -/
theorem initial_physically_valid : initialConfig.PhysicallyValid := by
  constructor
  · intro i
    fin_cases i
    · change lattice.Adj n0 n1
      exact ⟨0, rfl⟩
    · change True
      trivial
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint ({n0, n1} : Finset Node) {n2}
      decide
    · change Disjoint ({n2} : Finset Node) {n0, n1}
      decide
    · exact (hij rfl).elim

/-- The donor's eastward tail slot is an actual boundary port. -/
theorem donor_east_valid : Valid donorShape ⟨0, false⟩ (true, 0) := by
  refine ⟨n1, rfl, ?_⟩
  change n2 ∉ ({n0, n1} : Finset Node)
  decide

/-- The recipient's westward head slot is an actual boundary port. -/
theorem recipient_west_valid : Valid recipientShape ⟨0, false⟩ (false, 3) := by
  refine ⟨n2, rfl, ?_⟩
  change n2 + dirVec 3 ∉ ({n2} : Finset Node)
  decide

theorem donor_local_tail : localTail donorShape ⟨0, false⟩ = some 0 := by
  exact localTail_eq_some donorShape ⟨0, false⟩ 0 rfl

theorem recipient_local_tail : localTail recipientShape ⟨0, false⟩ = none := by
  exact localTail_none_of_contracted recipientShape ⟨0, false⟩ rfl

theorem initial_donor_tail :
    (observe initialConfig eastFrame donor).tailDirection = some 0 := by
  change localTail donorShape ⟨0, false⟩ = some 0
  exact donor_local_tail

theorem initial_donor_outgoing :
    (observe initialConfig eastFrame donor).outgoing (true, 0) = some false := by
  classical
  change (if Valid donorShape ⟨0, false⟩ (true, 0) then some false else none) = some false
  exact if_pos donor_east_valid

/-- The first local turn stays and writes true, without reading an identifier. -/
theorem donor_first_turn :
    turn flagProgram eastFrame initialConfig donor = ⟨.stay, (), fun _ => true⟩ := by
  change flagProgram.compute () (observe initialConfig eastFrame donor) = _
  simp [flagProgram, initial_donor_tail, initial_donor_outgoing]

theorem donor_first_turn_is_stay :
    (turn flagProgram eastFrame initialConfig donor).command = .stay := by
  rw [donor_first_turn]

theorem donor_first_event_enabled :
    EventEnabled flagProgram eastFrame initialConfig (.solo donor) := by
  change SoloEnabled flagProgram eastFrame initialConfig donor
  unfold SoloEnabled
  rw [donor_first_turn_is_stay]
  trivial

/-- Writing the flag does not move either particle. -/
theorem after_write_shapes : afterDonorWrite.shape = initialConfig.shape := by
  change soloShapes initialConfig.shape eastFrame donor
    (turn flagProgram eastFrame initialConfig donor).command.soloAction = initialConfig.shape
  rw [donor_first_turn_is_stay]
  funext i
  by_cases hi : i = donor
  · subst i
    simp [soloShapes, Command.soloAction, moveFrom]
  · simp [soloShapes, hi]

@[simp] theorem after_shape_donor : afterDonorWrite.shape donor = donorShape := by
  rw [after_write_shapes]
  rfl

@[simp] theorem after_shape_recipient :
    afterDonorWrite.shape recipient = recipientShape := by
  rw [after_write_shapes]
  rfl

theorem after_write_flag (s : Slot) : afterDonorWrite.flags donor s = true := by
  change writeOwn initialConfig.flags donor
    (fun u => some ((turn flagProgram eastFrame initialConfig donor).flags u)) donor s = true
  rw [donor_first_turn]
  simp [writeOwn]

theorem after_write_physically_valid : afterDonorWrite.PhysicallyValid := by
  exact step_physicallyValid flagProgram eastFrame initialConfig (.solo donor)
    donor_first_event_enabled initial_physically_valid

/-- These concrete valid ports face across the edge from node 2 to node 1. -/
theorem after_write_facing : Faces (afterDonorWrite.particles eastFrame recipient)
    (afterDonorWrite.particles eastFrame donor) (false, 3) (true, 0) := by
  change Faces ⟨afterDonorWrite.shape recipient, eastFrame recipient⟩
    ⟨afterDonorWrite.shape donor, eastFrame donor⟩ (false, 3) (true, 0)
  rw [after_shape_recipient, after_shape_donor]
  refine ⟨recipient_west_valid, donor_east_valid, ?_, ?_⟩
  · change some (n2 + dirVec 3) = some n1
    decide
  · change some n2 = some n2
    rfl

theorem donor_write_makes_recipient_observe_true :
    (observe afterDonorWrite eastFrame recipient).incoming (false, 3) = some true := by
  change incoming (afterDonorWrite.particles eastFrame)
    afterDonorWrite.flags recipient (false, 3) = some true
  rw [incoming_eq_some (afterDonorWrite.particles eastFrame) afterDonorWrite.flags
    after_write_physically_valid.2 after_write_physically_valid.1
    recipient donor (false, 3) (true, 0) (by decide) after_write_facing]
  rw [after_write_flag]

theorem after_donor_tail :
    (observe afterDonorWrite eastFrame donor).tailDirection = some 0 := by
  change localTail (afterDonorWrite.shape donor) (eastFrame donor) = some 0
  rw [after_shape_donor]
  exact donor_local_tail

theorem after_recipient_tail :
    (observe afterDonorWrite eastFrame recipient).tailDirection = none := by
  change localTail (afterDonorWrite.shape recipient) (eastFrame recipient) = none
  rw [after_shape_recipient]
  exact recipient_local_tail

theorem after_donor_outgoing :
    (observe afterDonorWrite eastFrame donor).outgoing (true, 0) = some true := by
  classical
  change (if Valid (afterDonorWrite.shape donor) (eastFrame donor) (true, 0)
    then some (afterDonorWrite.flags donor (true, 0)) else none) = some true
  rw [after_shape_donor]
  change (if Valid donorShape ⟨0, false⟩ (true, 0)
    then some (afterDonorWrite.flags donor (true, 0)) else none) = some true
  rw [if_pos donor_east_valid, after_write_flag]

theorem donor_requests_handover :
    (turn flagProgram eastFrame afterDonorWrite donor).command = .handoverContract true := by
  change (flagProgram.compute (afterDonorWrite.state donor)
    (observe afterDonorWrite eastFrame donor)).command = .handoverContract true
  simp [flagProgram, after_donor_tail, after_donor_outgoing]

theorem recipient_requests_handover :
    (turn flagProgram eastFrame afterDonorWrite recipient).command = .handoverExpand 3 := by
  change (flagProgram.compute (afterDonorWrite.state recipient)
    (observe afterDonorWrite eastFrame recipient)).command = .handoverExpand 3
  simp [flagProgram, after_recipient_tail, donor_write_makes_recipient_observe_true]

theorem paired_event_enabled :
    PairEnabled flagProgram eastFrame afterDonorWrite donor recipient := by
  refine ⟨true, 3, donor_requests_handover, recipient_requests_handover, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_⟩
    · rw [after_shape_donor]
      exact ⟨n1, rfl⟩
    · rw [after_shape_recipient]
      rfl
    · rw [after_shape_recipient, after_shape_donor]
      change lattice.Adj n2 n1
      exact ⟨3, by decide⟩
  · rw [after_shape_recipient, after_shape_donor]
    change n2 + dirVec 3 = n1
    decide

theorem final_shapes :
    (step flagProgram eastFrame afterDonorWrite (.pair donor recipient)).shape donor =
        ⟨n0, none⟩ ∧
      (step flagProgram eastFrame afterDonorWrite (.pair donor recipient)).shape recipient =
        ⟨n1, some n2⟩ := by
  simp only [step_pair_shapes flagProgram eastFrame afterDonorWrite donor recipient true
    donor_requests_handover]
  constructor
  · rw [Handover.transfer_donor _ donor recipient true (by decide), after_shape_donor]
    rfl
  · rw [Handover.transfer_recipient _ donor recipient true (by decide),
      after_shape_donor, after_shape_recipient]
    rfl

theorem final_physically_valid :
    (step flagProgram eastFrame afterDonorWrite (.pair donor recipient)).PhysicallyValid := by
  exact step_physicallyValid flagProgram eastFrame afterDonorWrite (.pair donor recipient)
    paired_event_enabled after_write_physically_valid

end MobilityMatters.Matter.EdgeFlags.Examples
