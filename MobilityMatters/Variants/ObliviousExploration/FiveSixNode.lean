module

public import MobilityMatters.Variants.ObliviousExploration.FiveTerminating

@[expose] public section

/-!
# Five robots on the six-node ring

The Tower Module and Tower-chain Module of Lamani--Potop-Butucaru--Tixeuil,
arXiv:0910.0832v1, Algorithms 3--4, specialize particularly simply to six
nodes. Every tower-free placement has one hole. Only its antipodal robot
creates a tower; then the isolated robot enters the hole and stops.

This file concerns the complete six-node instance. The arbitrary-size Block
Module and the asynchronous transport are separate obligations.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), non-vacuity witness only; proves no row. `every_fair_execution` is used by `Survey.ObliviousExploration.GeneratedRing.fiveSix_fair`, hence `fiveSix_async` and `ring_met`, the non-vacuity witness of the generated model `Models.model_ring` (it accompanies the lower-bound rows `GeneratedRing.lb_lamani_ring`, `lb_devismes_ring` and `lb_flocchini_ring`); `program` is also used by `FiveSixNative`. It bears on record `oblivious-exploration/ring/result/Lamani2010Ring` (`Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1`) only as the six-node instance. No theorem proves this row: it needs every ring size in the row's class, and the Block Module (Algorithms 1--2), phase composition and the arbitrary-size asynchronous transport are not formalized. Since hub task 99 (25 Nov 2026) the record `oblivious-exploration/ring-ssync/result/Lamani2010Ring` (`obligation_Lamani2010Ring_ring_ssync_0`) is the four-robot Exploration-odd row on odd `n > 7` (Appendix A, Algorithm 5, at most 4 robots); the five-robot Block Module results and the six-node instance lie outside its class and bound, so this file does not bear on it.
-/

namespace MobilityMatters.Variants.ObliviousExploration.FiveSixNode

open MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration
open FiveTerminating

def centreView (n : ℕ) : RingView n := fun x => if x = 3 then 0 else 1

open Classical in
/-- The symmetric tower-free five-block permits either direction at its centre.
The frame chooses that direction; there is no shared chirality. -/
noncomputable def rule (n : ℕ) (v : RingView n) : RingStep :=
  if n = 6 ∧ v = centreView n then .forward else towerPhaseRule n v

noncomputable abbrev program : ObliviousRingProgram where
  robots := 5
  initPos := fun _ _ _ => 0
  compute := rule

private theorem forall_six (P : ZMod 6 → Prop) :
    (∀ x, P x) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩
  · intro h x
    fin_cases x <;> tauto

private theorem moving_six (v : RingView 6) :
    MovingSignature 6 v ↔ v = signature 6 1 := by
  constructor
  · rintro ⟨d,hd,hn,hv⟩
    have : d=1 := by omega
    simpa [this] using hv
  · intro hv
    exact ⟨1,by omega,by omega,hv⟩

/-- Counts in coordinates centred at the initial block's middle robot.
Stages are before tower creation, after it, and after entry into the hole. -/
def profile (stage : Fin 3) (direction : Bool) (x : ZMod 6) : ℕ :=
  if stage = 0 then if x=3 then 0 else 1
  else if x = ringSign 6 direction then 2
  else if x=0 ∨ x=(if stage=1 then 3 else 2*ringSign 6 direction) then 0
  else 1

def profileView (stage : Fin 3) (direction : Bool) (root : ZMod 6)
    (frame : Bool) : RingView 6 :=
  fun x => min (profile stage direction (root+ringSign 6 frame*x)) 2

private theorem neg_three : (-3 : ZMod 6)=3 := by decide

private theorem profile_initial_zero : profile 0 true 0=1 := by decide

private theorem profile_middle_walker (direction : Bool) :
    profile 1 direction (2*ringSign 6 direction)=1 := by
  cases direction <;> decide

private theorem eq_six_iff (x y : ZMod 6) : x=y ↔ x.val=y.val :=
  (ZMod.val_injective 6).eq_iff.symm

/-- These six residue cases evaluate full anonymous views, rather than a
transition supplied as an assumption about the algorithm. -/
theorem rule_initial (direction frame : Bool) (root : ZMod 6) :
    rule 6 (profileView 0 direction root frame) =
      if root=0 then .forward else .stay := by
  fin_cases root <;> cases frame <;>
    simp +decide [rule, profileView, profile, centreView, towerPhaseRule,
      moving_six, funext_iff, forall_six, signature, mirror, ringSign] <;>
      first
      | rfl
      | intro h
        change (_ : Fin 6) = (0 : Fin 6) at h
        have hv := congrArg Fin.val h
        norm_num at hv

/-- Scalar count conservation at the two geometric moves. These are twelve
closed residue facts each, not enumeration of protocols or executions. -/
private theorem centre_profile_balance (direction : Bool) (x : ZMod 6) :
    profile 1 direction x + (if x = 0 then 1 else 0) =
      profile 0 true x + (if x = ringSign 6 direction then 1 else 0) := by
  revert direction x
  decide

private theorem walker_profile_balance (direction : Bool) (x : ZMod 6) :
    profile 2 direction x + (if x = 2 * ringSign 6 direction then 1 else 0) =
      profile 1 direction x + (if x = 3 then 1 else 0) := by
  revert direction x
  decide

theorem rule_middle (direction frame : Bool) (root : ZMod 6) :
    rule 6 (profileView 1 direction root frame) =
      if root=2*ringSign 6 direction then
        (if frame=direction then .forward else .backward) else .stay := by
  fin_cases root <;> cases direction <;> cases frame <;>
    simp +decide [rule, profileView, profile, centreView, towerPhaseRule,
      moving_six, funext_iff, forall_six, signature, mirror, ringSign]

theorem rule_terminal (direction frame : Bool) (root : ZMod 6) :
    rule 6 (profileView 2 direction root frame) = .stay := by
  fin_cases root <;> cases direction <;> cases frame <;>
    simp +decide [rule, profileView, profile, centreView, towerPhaseRule,
      moving_six, funext_iff, forall_six, signature, mirror, ringSign]

def CountProfile (pos : Fin 5 → ZMod 6) (centre : ZMod 6)
    (stage : Fin 3) (direction : Bool) : Prop :=
  ∀ x, ringCount pos (centre+x) = profile stage direction x

def configuration (pos : Fin 5 → ZMod 6) :
    Configuration (obliviousRingSystem 6 5 .weak) Unit :=
  fun i => ((pos i,()),())

theorem actual_view {pos : Fin 5 → ZMod 6} {centre : ZMod 6}
    {stage : Fin 3} {direction : Bool} (hp : CountProfile pos centre stage direction)
    (frames : Fin 5 → Bool) (i : Fin 5) :
    (obliviousRingSystem 6 5 .weak).look frames
      (fun j => (configuration pos j).1) i =
      profileView stage direction (pos i-centre) (frames i) := by
  funext x
  change min (ringCount pos (pos i+ringSign 6 (frames i)*x)) 2 = _
  have he : pos i+ringSign 6 (frames i)*x =
      centre+(pos i-centre+ringSign 6 (frames i)*x) := by ring
  rw [he,hp]
  rfl

theorem count_one_unique {pos : Fin 5 → ZMod 6} {x : ZMod 6}
    (h : ringCount pos x = 1) : ∃! i, pos i=x := by
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i,?_,?_⟩
  · have : i ∈ Finset.univ.filter (fun j => pos j=x) := by rw [hi]; simp
    simpa using this
  · intro j hj
    have : j ∈ Finset.univ.filter (fun j => pos j=x) := by simpa using hj
    simpa [hi] using this

theorem initial_profile (pos : Fin 5 → ZMod 6) (hinj : Function.Injective pos) :
    ∃ centre, CountProfile pos centre 0 true := by
  let occupied := Finset.univ.image pos
  have hc : occupied.card=5 := by
    simp [occupied, Finset.card_image_of_injective _ hinj]
  have hcom : (occupiedᶜ).card=1 := by
    rw [Finset.card_compl,hc]
    norm_num
  obtain ⟨hole,hhole⟩ := Finset.card_eq_one.mp hcom
  have hmem (x : ZMod 6) : x ∈ occupied ↔ x≠hole := by
    have : x ∉ occupied ↔ x=hole := by
      rw [← Finset.mem_compl,hhole]
      simp
    tauto
  have hcount (x : ZMod 6) : ringCount pos x = if x=hole then 0 else 1 := by
    by_cases hx : x=hole
    · subst x
      have hnone : ∀ i, pos i≠hole := by
        intro i hi
        have hm : hole ∈ occupied := Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩
        exact (hmem hole).mp hm rfl
      simp [ringCount,hnone]
    · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ((hmem x).mpr hx)
      have he : Finset.univ.filter (fun j => pos j=x) = {i} := by
        ext j
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun hj => hinj (hj.trans hi.symm), fun hj => hj ▸ hi⟩
      simp [ringCount,he,hx]
  refine ⟨hole-3,fun x => ?_⟩
  rw [hcount]
  have he : hole-3+x=hole ↔ x=3 := by constructor <;> intro h <;> linear_combination h
  simp [profile,he]

private theorem ringCount_sum (pos : Fin 5 → ZMod 6) (x : ZMod 6) :
    ringCount pos x = ∑ j : Fin 5, if pos j=x then 1 else 0 := by
  symm
  exact Finset.sum_boole _ _

/-- Replacing one robot's position changes exactly its contribution to counts. -/
theorem count_update (pos : Fin 5 → ZMod 6) (i : Fin 5) (y x : ZMod 6) :
    ringCount (Function.update pos i y) x + (if pos i=x then 1 else 0) =
      ringCount pos x + (if y=x then 1 else 0) := by
  rw [ringCount_sum,ringCount_sum]
  rw [← Finset.sum_erase_add _ (fun j => if pos j=x then 1 else 0) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => if Function.update pos i y j=x then 1 else 0)
      (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i,
      if Function.update pos i y j=x then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, if pos j=x then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he,Function.update_self]
  omega

theorem profile_after_centre {pos : Fin 5 → ZMod 6} {centre : ZMod 6}
    (hp : CountProfile pos centre 0 true) (i : Fin 5) (hi : pos i=centre)
    (direction : Bool) :
    CountProfile (Function.update pos i (centre+ringSign 6 direction)) centre 1 direction := by
  intro x
  have hc := count_update pos i (centre+ringSign 6 direction) (centre+x)
  rw [hi,hp] at hc
  have h0 : centre=centre+x ↔ x=0 := by
    constructor
    · intro h
      exact (add_left_cancel (show centre+0=centre+x by simpa using h)).symm
    · intro h
      simp [h]
  have h1 : centre+ringSign 6 direction=centre+x ↔ x=ringSign 6 direction := by
    exact add_left_cancel_iff.trans eq_comm
  simp only [h0,h1] at hc
  have hb := centre_profile_balance direction x
  omega

theorem profile_after_walker {pos : Fin 5 → ZMod 6} {centre : ZMod 6}
    {direction : Bool} (hp : CountProfile pos centre 1 direction)
    (i : Fin 5) (hi : pos i=centre+2*ringSign 6 direction) :
    CountProfile (Function.update pos i (centre+3)) centre 2 direction := by
  intro x
  have hc := count_update pos i (centre+3) (centre+x)
  rw [hi,hp] at hc
  have h0 : centre+2*ringSign 6 direction=centre+x ↔ x=2*ringSign 6 direction := by
    exact add_left_cancel_iff.trans eq_comm
  have h1 : centre+3=centre+x ↔ x=3 := by
    exact add_left_cancel_iff.trans eq_comm
  simp only [h0,h1] at hc
  have hb := walker_profile_balance direction x
  omega

theorem profile_terminal_step {pos : Fin 5 → ZMod 6} {centre : ZMod 6}
    {direction : Bool} (hp : CountProfile pos centre 2 direction)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    step (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak)
      active frames (configuration pos) = configuration pos := by
  classical
  funext i
  by_cases ha : i ∈ active
  · have hv := actual_view hp frames i
    have hr := rule_terminal direction (frames i) (pos i-centre)
    simp only [step,ha,ite_true]
    change (((obliviousRingSystem 6 5 .weak).move frames
      (fun j => (configuration pos j).1) i
      (rule 6 ((obliviousRingSystem 6 5 .weak).look frames
        (fun j => (configuration pos j).1) i)),()),()) = _
    rw [hv,hr]
    rfl
  · exact step_inactive _ _ _ _ _ ha

open Classical in
theorem profile_initial_step {pos : Fin 5 → ZMod 6} {centre : ZMod 6}
    (hp : CountProfile pos centre 0 true) (i : Fin 5) (hi : pos i=centre)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    step (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak)
      active frames (configuration pos) =
      configuration (if i ∈ active then
        Function.update pos i (centre+ringSign 6 (frames i)) else pos) := by
  have hc : ringCount pos centre=1 := by
    simpa only [add_zero,profile_initial_zero] using hp 0
  obtain ⟨j,hj,huniq⟩ := count_one_unique hc
  have hpos (k : Fin 5) : pos k=centre ↔ k=i := by
    constructor
    · intro hk
      exact (huniq k hk).trans (huniq i hi).symm
    · intro hk
      simpa [hk] using hi
  funext k
  have hv := actual_view hp frames k
  have hr := rule_initial true (frames k) (pos k-centre)
  have he : pos k-centre=0 ↔ k=i := by rw [sub_eq_zero,hpos]
  simp only [he] at hr
  by_cases ha : k ∈ active
  · simp only [step,ha,ite_true]
    change (((obliviousRingSystem 6 5 .weak).move frames
      (fun j => (configuration pos j).1) k
      (rule 6 ((obliviousRingSystem 6 5 .weak).look frames
        (fun j => (configuration pos j).1) k)),()),()) = _
    rw [hv,hr]
    by_cases hk : k=i
    · subst k
      simp [ha,configuration,hi,obliviousRingSystem]
    · by_cases hai : i ∈ active <;>
        simp [hk,hai,configuration,Function.update_of_ne hk,obliviousRingSystem]
  · simp only [step,ite_eq_right ha]
    by_cases hai : i ∈ active
    · have hk : k≠i := by intro hk; exact ha (hk ▸ hai)
      simp [hai,configuration,Function.update_of_ne hk]
    · simp [hai]

open Classical in
theorem profile_middle_step {pos : Fin 5 → ZMod 6} {centre : ZMod 6}
    {direction : Bool} (hp : CountProfile pos centre 1 direction)
    (i : Fin 5) (hi : pos i=centre+2*ringSign 6 direction)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    step (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak)
      active frames (configuration pos) =
      configuration (if i ∈ active then Function.update pos i (centre+3) else pos) := by
  have hc : ringCount pos (centre+2*ringSign 6 direction)=1 := by
    exact (hp _).trans (profile_middle_walker direction)
  obtain ⟨j,hj,huniq⟩ := count_one_unique hc
  have hpos (k : Fin 5) : pos k=centre+2*ringSign 6 direction ↔ k=i := by
    constructor
    · intro hk
      exact (huniq k hk).trans (huniq i hi).symm
    · intro hk
      simpa [hk] using hi
  funext k
  have hv := actual_view hp frames k
  have hr := rule_middle direction (frames k) (pos k-centre)
  have he : pos k-centre=2*ringSign 6 direction ↔ k=i := by
    rw [sub_eq_iff_eq_add]
    simpa [add_comm] using hpos k
  simp only [he] at hr
  by_cases ha : k ∈ active
  · simp only [step,ha,ite_true]
    change (((obliviousRingSystem 6 5 .weak).move frames
      (fun j => (configuration pos j).1) k
      (rule 6 ((obliviousRingSystem 6 5 .weak).look frames
        (fun j => (configuration pos j).1) k)),()),()) = _
    rw [hv,hr]
    by_cases hk : k=i
    · subst k
      simp only [ite_true,ite_eq_left ha,configuration,Function.update_self]
      apply Prod.ext
      · apply Prod.ext
        · change (match (if frames i=direction then RingStep.forward else .backward) with
            | .stay => pos i
            | .forward => pos i+ringSign 6 (frames i)
            | .backward => pos i-ringSign 6 (frames i)) = centre+3
          rw [hi]
          cases direction <;> cases hf : frames i <;>
            norm_num [hf,ringSign] <;> ring_nf <;> simp only [neg_three]
        · rfl
      · rfl
    · by_cases hai : i ∈ active <;>
        simp [hk,hai,configuration,Function.update_of_ne hk,obliviousRingSystem]
  · simp only [step,ite_eq_right ha]
    by_cases hai : i ∈ active
    · have hk : k≠i := by intro hk; exact ha (hk ▸ hai)
      simp [hai,configuration,Function.update_of_ne hk]
    · simp [hai]

private theorem wait_for
    (e : Execution (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak))
    (hf : e.sched.Fair) (base : ℕ)
    (c : Configuration (obliviousRingSystem 6 5 .weak) Unit) (i : Fin 5)
    (hc : e.conf base=c)
    (hstay : ∀ active frames, i ∉ active →
      step (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak)
        active frames c=c) :
    ∃ t ≥ base, e.conf t=c ∧ i ∈ e.sched t := by
  classical
  have hex : ∃ k, i ∈ e.sched (base+k) := by
    obtain ⟨t,ht,hi⟩ := hf i base
    exact ⟨t-base,by simpa [Nat.add_sub_of_le ht] using hi⟩
  let k := Nat.find hex
  have hk : i ∈ e.sched (base+k) := Nat.find_spec hex
  have hconf : ∀ j ≤ k, e.conf (base+j)=c := by
    intro j
    induction j with
    | zero => simpa using hc
    | succ j ih =>
      intro hj
      have hnot : i ∉ e.sched (base+j) := by
        intro h
        have hle := Nat.find_min' hex h
        change k ≤ j at hle
        omega
      rw [Nat.add_succ,e.step_eq,ih (by omega),hstay _ _ hnot]
  exact ⟨base+k,by omega,hconf k le_rfl,hk⟩

private theorem constant_after
    (e : Execution (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak))
    (base : ℕ) {pos : Fin 5 → ZMod 6} {centre : ZMod 6} {direction : Bool}
    (hc : e.conf base=configuration pos) (hp : CountProfile pos centre 2 direction) :
    ∀ t ≥ base, e.conf t=e.conf base := by
  have h : ∀ k, e.conf (base+k)=configuration pos := by
    intro k
    induction k with
    | zero => simpa using hc
    | succ k ih =>
      rw [Nat.add_succ,e.step_eq,ih]
      exact profile_terminal_step hp _ _
  intro t ht
  rw [hc]
  simpa [Nat.add_sub_of_le ht] using h (t-base)

/-- Every fair source execution, from every tower-free placement on six nodes,
visits the initially empty node and reaches an absorbing tower-chain. -/
theorem every_fair_execution
    (pos : Fin 5 → ZMod 6) (hinj : Function.Injective pos)
    (e : Execution (obliviousRingSystem 6 5 .weak) (program.toAlgorithm 6 .weak))
    (hi : e.conf 0=initialConfiguration (obliviousRingSystem 6 5 .weak)
      (program.toAlgorithm 6 .weak) pos) (hf : e.sched.Fair) :
    SourceOperational.RoundGoal .terminating e := by
  obtain ⟨centre,hp⟩ := initial_profile pos hinj
  have hcentre : ringCount pos centre=1 := by
    simpa only [add_zero,profile_initial_zero] using hp 0
  obtain ⟨i,hci,_⟩ := count_one_unique hcentre
  have hi' : e.conf 0=configuration pos := hi
  obtain ⟨t0,_,ht0,ha0⟩ := wait_for e hf 0 (configuration pos) i hi' (by
    intro active frames ha
    have hs := profile_initial_step hp i hci active frames
    simpa only [ite_eq_right ha] using hs)
  let direction := e.adv t0 i
  let pos1 := Function.update pos i (centre+ringSign 6 direction)
  have hp1 : CountProfile pos1 centre 1 direction := profile_after_centre hp i hci direction
  have ht1 : e.conf (t0+1)=configuration pos1 := by
    rw [e.step_eq,ht0]
    have hs := profile_initial_step hp i hci (e.sched t0) (e.adv t0)
    simpa only [ite_eq_left ha0] using hs
  have hwalker : ringCount pos1 (centre+2*ringSign 6 direction)=1 := by
    exact (hp1 _).trans (profile_middle_walker direction)
  obtain ⟨j,hj,_⟩ := count_one_unique hwalker
  obtain ⟨t1,_,ht1',ha1⟩ := wait_for e hf (t0+1) (configuration pos1) j ht1 (by
    intro active frames ha
    have hs := profile_middle_step hp1 j hj active frames
    simpa only [ite_eq_right ha] using hs)
  let pos2 := Function.update pos1 j (centre+3)
  have hp2 : CountProfile pos2 centre 2 direction := profile_after_walker hp1 j hj
  have ht2 : e.conf (t1+1)=configuration pos2 := by
    rw [e.step_eq,ht1']
    have hs := profile_middle_step hp1 j hj (e.sched t1) (e.adv t1)
    simpa only [ite_eq_left ha1] using hs
  refine ⟨?_,⟨t1+1,constant_after e (t1+1) ht2 hp2⟩⟩
  change ∀ v : ZMod 6, ∃ t i, (e.conf t i).1.1=v
  intro v
  by_cases hv : v=centre+3
  · refine ⟨t1+1,j,?_⟩
    rw [ht2]
    change pos2 j=v
    simp [pos2,hv]
  · have hc : ringCount pos v=1 := by
      have h := hp (v-centre)
      have he : centre+(v-centre)=v := by ring
      have hne : v-centre≠3 := by
        intro heq
        apply hv
        linear_combination heq
      simpa [he,profile,hne] using h
    obtain ⟨k,hk,_⟩ := count_one_unique hc
    refine ⟨0,k,?_⟩
    rw [hi']
    exact hk

/-- Complete SSYNC source task on the six-node instance. -/
theorem source_ssync (w : ObliviousRingInstance) (hn : w.n=6) :
    SourceOperational.SourceRoundTask program w .weak IsSSync .terminating := by
  change SourceOperational.AlgorithmRoundTask IsSSync .terminating
    (program.toAlgorithm w.n .weak)
  rw [hn]
  intro pos hp e hi hs
  exact every_fair_execution pos hp e hi hs.2

theorem source_fsync (w : ObliviousRingInstance) (hn : w.n=6) :
    SourceOperational.SourceRoundTask program w .weak IsFSync .terminating := by
  exact SourceOperational.AlgorithmRoundTask.fsync_of_ssync (by norm_num) (source_ssync w hn)

end MobilityMatters.Variants.ObliviousExploration.FiveSixNode
