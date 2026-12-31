module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeConvergence
public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeExecution

@[expose] public section

/-!
# Both physical orientations of the legitimate cycle

The signed canonical trace is proof data. The native view and physical move
equalities below are derived from count reindexing and reflection. They give
the concrete step relation used to prove recurrence of every fair legitimate
suffix, rather than inferring universal correctness from one successful run.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). It is imported by `CorrectedThreeSource`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

def orientPosition {n : ℕ} (same : Bool) (x : ZMod n) : ZMod n :=
  if same then x else -x

def signedFrame (same frame : Bool) : Bool := if same then frame else !frame

@[simp] theorem orientPosition_twice {n : ℕ} (same : Bool) (x : ZMod n) :
    orientPosition same (orientPosition same x) = x := by
  cases same <;> simp [orientPosition]

theorem ringCount_neg {n : ℕ} (pos : Fin 3 → ZMod n) (y : ZMod n) :
    ringCount (fun i => -pos i) (-y) = ringCount pos y := by
  simp only [ringCount,neg_inj]

/-- Count views commute with the actual robot reindexing and global
reflection; only the observer's own frame is reversed. -/
theorem nativeLook_signed {n : ℕ} (d : Multiplicity)
    (pos canonical : Fin 3 → ZMod n) (σ : Equiv.Perm (Fin 3)) (same frame : Bool)
    (hpos : (fun i => pos (σ i)) = fun i => orientPosition same (canonical i))
    (i : Fin 3) :
    (obliviousRingSystem n 3 d).look (fun _ => frame) (fun j => (pos j, ())) (σ i) =
      (obliviousRingSystem n 3 d).look (fun _ => signedFrame same frame)
        (fun j => (canonical j, ())) i := by
  funext x
  change multiplicityReading d (ringCount pos (pos (σ i)+ringSign n frame*x)) =
    multiplicityReading d (ringCount canonical
      (canonical i+ringSign n (signedFrame same frame)*x))
  rw [congrFun hpos i, ←ringCount_permute pos σ, hpos]
  cases same with
  | true => rfl
  | false =>
    change multiplicityReading d (ringCount (fun j => -canonical j)
      (-canonical i+ringSign n frame*x)) =
        multiplicityReading d (ringCount canonical (canonical i+ringSign n (!frame)*x))
    have he : -canonical i+ringSign n frame*x =
        -(canonical i+ringSign n (!frame)*x) := by
      cases frame <;> simp [ringSign] <;> ring
    rw [he,ringCount_neg]

theorem applyCommand_signed {n : ℕ} (origin : ZMod n) (same frame : Bool)
    (cmd : RingStep) :
    RingAsyncBatches.applyCommand (orientPosition same origin) frame cmd =
      orientPosition same (RingAsyncBatches.applyCommand origin (signedFrame same frame) cmd) := by
  cases same <;> cases frame <;> cases cmd <;>
    simp [orientPosition,signedFrame,RingAsyncBatches.applyCommand,ringSign] <;> ring

theorem legitimateGaps_asymmetric (n : ℕ) (hn : 10≤n) (phase i : Fin 3) :
    (rootedGaps (legitimateGaps n hn phase) i).first ≠
      (rootedGaps (legitimateGaps n hn phase) i).last := by
  fin_cases phase <;> fin_cases i <;>
    dsimp [legitimateGaps,rootedGaps,Gaps.rotate] <;> omega

/-- The unique legitimate mover has the same physical command for every
independently chosen local frame. -/
theorem legitimate_physical_command (n : ℕ) (hn : 10≤n) (d : Multiplicity)
    (phase i : Fin 3) (base : ZMod n) (frame : Bool) :
    physicalCommand frame (compute n ((obliviousRingSystem n 3 d).look
      (fun _ => frame) (fun j => (positions (legitimateGaps n hn phase) base j, ())) i)) =
      if i=phase then .backward else .stay := by
  rw [nativeLook_framed]
  change framedCommand (legitimateGaps n hn phase) i frame = _
  rw [framedCommand_eq_of_asymmetric _ i frame (legitimateGaps_asymmetric n hn phase i),
    legitimate_actions]

theorem legitimate_fresh_target (n : ℕ) (hn : 10≤n) (d : Multiplicity)
    (phase i : Fin 3) (base : ZMod n) (frame : Bool) :
    RingAsyncBatches.applyCommand (positions (legitimateGaps n hn phase) base i) frame
      (compute n ((obliviousRingSystem n 3 d).look (fun _ => frame)
        (fun j => (positions (legitimateGaps n hn phase) base j, ())) i)) =
      if i=phase then positions (legitimateGaps n hn phase) base i-1
        else positions (legitimateGaps n hn phase) base i := by
  rw [applyCommand_physical,legitimate_physical_command]
  by_cases hi : i=phase <;> simp [hi,RingAsyncBatches.applyCommand,ringSign]

/-- A fresh native move from a canonical state agrees with its next actual
canonical step for every frame, including frames opposite to its chirality. -/
theorem canonical_fresh_target (n : ℕ) (hn : 10≤n) (d : Multiplicity)
    (base : ZMod n) (q : ℕ) (i : Fin 3) (frame : Bool) :
    RingAsyncBatches.applyCommand (canonicalTrace n hn base q i).1.1 frame
      (compute n ((obliviousRingSystem n 3 d).look (fun _ => frame)
        (fun j => (canonicalTrace n hn base q j).1) i)) =
      (canonicalTrace n hn base (q+1) i).1.1 := by
  rw [canonicalTrace_next]
  by_cases h0 : q%3=0
  · simp only [canonicalTrace,ite_eq_left h0]
    rw [canonicalStep_positions]
    exact legitimate_fresh_target n hn d 0 i _ frame
  · by_cases h1 : q%3=1
    · simp only [canonicalTrace,ite_eq_right h0,ite_eq_left h1]
      rw [canonicalStep_positions]
      exact legitimate_fresh_target n hn d 1 i _ frame
    · simp only [canonicalTrace,ite_eq_right h0,ite_eq_right h1]
      rw [canonicalStep_positions]
      exact legitimate_fresh_target n hn d 2 i _ frame

noncomputable def signedTracePositions (n : ℕ) (hn : 10≤n) (base : ZMod n)
    (same : Bool) (q : ℕ) : Fin 3 → ZMod n :=
  fun i => orientPosition same (canonicalTrace n hn base q i).1.1

/-- Every current fresh destination in either chiral class is exactly the
next signed canonical position, derived from the native full count view. -/
theorem signed_fresh_target (n : ℕ) (hn : 10≤n) (d : Multiplicity)
    (pos : Fin 3 → ZMod n) (σ : Equiv.Perm (Fin 3))
    (base : ZMod n) (same : Bool) (q : ℕ)
    (hpos : (fun i => pos (σ i)) = signedTracePositions n hn base same q)
    (i : Fin 3) (frame : Bool) :
    RingAsyncBatches.applyCommand (pos (σ i)) frame
      (compute n ((obliviousRingSystem n 3 d).look (fun _ => frame)
        (fun j => (pos j, ())) (σ i))) = signedTracePositions n hn base same (q+1) i := by
  have hcf : (fun j => ((canonicalTrace n hn base q j).1.1, ())) =
      fun j => (canonicalTrace n hn base q j).1 := by
    funext j
    exact Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _)
  have hv := (nativeLook_signed d pos (fun j => (canonicalTrace n hn base q j).1.1)
    σ same frame hpos i).trans (congrArg (fun cf => (obliviousRingSystem n 3 d).look
      (fun _ => signedFrame same frame) cf i) hcf)
  have hp := congrFun hpos i
  have ht := congrArg₂ (fun (origin : ZMod n) (view : RingView n) =>
    RingAsyncBatches.applyCommand origin frame (compute n view)) hp hv
  exact ht.trans ((applyCommand_signed _ same frame _).trans
    (congrArg (orientPosition same) (canonical_fresh_target n hn d base q i
      (signedFrame same frame))))

/-- A held nonstay command has an actual fresh physical destination in some
current frame. This is derived from PendingEligible and the native view, not
assumed as a trajectory correctness premise. -/
theorem batch_nonstay_fresh_target {n : ℕ} {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool) (hs : BatchInvariant σ s)
    (i : Fin 3) (hm : batchCommand s active i≠.stay) :
    ∃ frame : Bool,
      ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf i).1.1 =
        RingAsyncBatches.applyCommand (s.core.conf i).1.1 frame
          (compute n ((obliviousRingSystem n 3 d).look (fun _ => frame)
            (fun j => (s.core.conf j).1) i)) := by
  obtain ⟨hcache,g,base,hpos,hpending⟩ := hs
  obtain ⟨j,rfl⟩ := σ.surjective i
  obtain ⟨frame,hcmd⟩ := batchCommand_eligible g σ s active hpending j hm
  refine ⟨frame,?_⟩
  have hv := nativeLook_state s g base σ hpos (fun _ => frame) j
  have ha := hcmd.trans (congrArg (fun v => physicalCommand frame (compute n v)) hv).symm
  exact (batch_positions s active frames hcache (σ j)).trans
    ((congrArg (fun cmd => RingAsyncBatches.applyCommand (s.core.conf (σ j)).1.1 true cmd) ha).trans
      (applyCommand_physical (s.core.conf (σ j)).1.1 frame _).symm)

theorem batch_nonstay_signed_target (n : ℕ) (hn : 10≤n) (d : Multiplicity)
    (ρ σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool) (hs : BatchInvariant ρ s)
    (base : ZMod n) (same : Bool) (q : ℕ)
    (hpos : (fun i => (s.core.conf (σ i)).1.1) = signedTracePositions n hn base same q)
    (i : Fin 3) (hm : batchCommand s active (σ i)≠.stay) :
    ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf (σ i)).1.1 =
      signedTracePositions n hn base same (q+1) i := by
  obtain ⟨frame,hfresh⟩ := batch_nonstay_fresh_target ρ s active frames hs (σ i) hm
  have hcf : (fun j => (s.core.conf j).1) = fun j => ((s.core.conf j).1.1, ()) := by
    funext j
    exact Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _)
  have hv := congrArg (fun cf => (obliviousRingSystem n 3 d).look
    (fun _ => frame) cf (σ i)) hcf
  exact hfresh.trans ((congrArg (fun v => RingAsyncBatches.applyCommand
    (s.core.conf (σ i)).1.1 frame (compute n v)) hv).trans
      (signed_fresh_target n hn d (fun j => (s.core.conf j).1.1) σ base same q hpos i frame))

theorem batch_stay_position {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (active : Set (Fin 3))
    (frames : Fin 3 → Bool) (hs : RingAsyncBatches.CacheValid program s)
    (i : Fin 3) (hstay : batchCommand s active i=.stay) :
    ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf i).1.1 =
      (s.core.conf i).1.1 := by
  have hb := batch_positions s active frames hs i
  exact hb.trans (by rw [hstay]; rfl)

theorem signedTrace_other_still (n : ℕ) (hn : 10≤n) (base : ZMod n)
    (same : Bool) (q : ℕ) (i : Fin 3) (hi : i≠mover q) :
    signedTracePositions n hn base same (q+1) i = signedTracePositions n hn base same q i :=
  congrArg (orientPosition same) (canonicalTrace_other_still n hn base q i hi)

/-- Every actual legitimate batch physically stutters or advances the next
signed canonical step. Its cached commands and arbitrary frames are retained;
there is no fresh-round scheduling premise. -/
theorem actual_signed_step (n : ℕ) (hn : 10≤n) (d : Multiplicity)
    (ρ σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool) (hs : BatchInvariant ρ s)
    (base : ZMod n) (same : Bool) (q : ℕ)
    (hpos : (fun i => (s.core.conf (σ i)).1.1) = signedTracePositions n hn base same q) :
    (fun i => ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf (σ i)).1.1) =
      signedTracePositions n hn base same q ∨
    (fun i => ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf (σ i)).1.1) =
      signedTracePositions n hn base same (q+1) := by
  have hquiet (i : Fin 3) (hi : i≠mover q) :
      ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf (σ i)).1.1 =
        signedTracePositions n hn base same q i := by
    by_cases hm : batchCommand s active (σ i)=.stay
    · exact (batch_stay_position s active frames hs.1 (σ i) hm).trans (congrFun hpos i)
    · exact (batch_nonstay_signed_target n hn d ρ σ s active frames hs base same q hpos i hm).trans
        (signedTrace_other_still n hn base same q i hi)
  by_cases hm : batchCommand s active (σ (mover q))=.stay
  · left
    funext i
    by_cases hi : i=mover q
    · subst i
      exact (batch_stay_position s active frames hs.1 (σ (mover q)) hm).trans
        (congrFun hpos (mover q))
    · exact hquiet i hi
  · right
    funext i
    by_cases hi : i=mover q
    · subst i
      exact batch_nonstay_signed_target n hn d ρ σ s active frames hs base same q hpos (mover q) hm
    · exact (hquiet i hi).trans (signedTrace_other_still n hn base same q i hi).symm

/-- Count actual physical changes; simultaneous phase-only events contribute
zero. The counter is proof bookkeeping and is not robot memory. -/
noncomputable def physicalCounter {α : Type*} (actual : ℕ → α) (initial : ℕ) : ℕ → ℕ
  | 0 => initial
  | t+1 => if actual (t+1)=actual t then physicalCounter actual initial t
      else physicalCounter actual initial t+1

theorem physicalCounter_unit {α : Type*} (actual : ℕ → α) (initial t : ℕ) :
    physicalCounter actual initial (t+1)=physicalCounter actual initial t ∨
      physicalCounter actual initial (t+1)=physicalCounter actual initial t+1 := by
  simp only [physicalCounter]
  split_ifs <;> simp

theorem physicalCounter_represents {α : Type*} (actual canonical : ℕ → α) (initial : ℕ)
    (hzero : actual 0=canonical initial)
    (hstep : ∀ t q, actual t=canonical q →
      actual (t+1)=canonical q ∨ actual (t+1)=canonical (q+1)) :
    ∀ t, actual t=canonical (physicalCounter actual initial t) := by
  intro t
  induction t with
  | zero => exact hzero
  | succ t ih =>
    by_cases hs : actual (t+1)=actual t
    · simpa only [physicalCounter,ite_eq_left hs] using hs.trans ih
    · rcases hstep t (physicalCounter actual initial t) ih with hstay|hadvance
      · exact (hs (hstay.trans ih.symm)).elim
      · simpa only [physicalCounter,ite_eq_right hs] using hadvance

theorem signedTrace_per_robot (n : ℕ) (hn : 10≤n) (base : ZMod n)
    (same : Bool) (i : Fin 3) (v : ZMod n) :
    ∀ m, ∃ s≥m, signedTracePositions n hn base same s i=v := by
  intro m
  obtain ⟨s,hs,hv⟩ := canonicalExecution_per_robot n hn base i (orientPosition same v) m
  refine ⟨s,hs,?_⟩
  change orientPosition same (canonicalTrace n hn base s i).1.1=v
  change (canonicalTrace n hn base s i).1.1=orientPosition same v at hv
  rw [hv,orientPosition_twice]

/-- Every fair actual suffix already represented by either legitimate cycle
visits every node infinitely often by each robot. Its step relation and
counter are derived from native cached commands above. -/
theorem fair_signed_cycle_per_robot {n : ℕ} (hn : 10≤n) (hdiv : ¬3∣n)
    (d : Multiplicity) (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool)
    (hf : RingAsyncBatches.Fair (program.toAlgorithm n d) cfg active frames)
    (ρ : Equiv.Perm (Fin 3))
    (hinvariant : ∀t, BatchInvariant ρ
      (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t))
    (T : ℕ) (σ : Equiv.Perm (Fin 3)) (base : ZMod n) (same : Bool) (initial : ℕ)
    (hstart : (fun i => ((RingAsyncBatches.trace (program.toAlgorithm n d)
      cfg active frames T).core.conf (σ i)).1.1) = signedTracePositions n hn base same initial) :
    ∀ i : Fin 3, ∀ v : ZMod n, ∀ threshold : ℕ, ∃ t≥threshold,
      ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t).core.conf i).1.1=v := by
  let e := RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames
  let actual : ℕ → Fin 3 → ZMod n := fun t i => ((e (T+t)).core.conf (σ i)).1.1
  let canonical := signedTracePositions n hn base same
  let counter := physicalCounter actual initial
  have hzero : actual 0=canonical initial := hstart
  have hstep : ∀t q, actual t=canonical q →
      actual (t+1)=canonical q ∨ actual (t+1)=canonical (q+1) := by
    intro t q hq
    exact actual_signed_step n hn d ρ σ (e (T+t)) (active (T+t)) (frames (T+t))
      (hinvariant (T+t)) base same q hq
  have hrep : ∀t,actual t=canonical (counter t) :=
    physicalCounter_represents actual canonical initial hzero hstep
  have hunit : ∀t,counter (t+1)=counter t ∨ counter (t+1)=counter t+1 :=
    physicalCounter_unit actual initial
  have hprogress : ∀U,∃u≥U,actual u≠actual U := by
    intro U
    obtain ⟨u,hu,hchange⟩ := fair_physical_changes_cofinal hn hdiv d cfg active frames hf (T+U)
      (batchInvariant_exclusive ρ (e (T+U)) (hinvariant (T+U)))
    refine ⟨u-T,by omega,?_⟩
    intro heq
    apply hchange
    have htime : T+(u-T)=u := by omega
    funext r
    obtain ⟨j,rfl⟩ := σ.surjective r
    apply Prod.ext
    · apply Prod.ext
      · have hp := congrFun heq j
        change ((e (T+(u-T))).core.conf (σ j)).1.1=((e (T+U)).core.conf (σ j)).1.1 at hp
        simpa only [htime] using hp
      · exact @Subsingleton.elim Unit inferInstance _ _
    · exact @Subsingleton.elim Unit inferInstance _ _
  intro i v threshold
  obtain ⟨j,rfl⟩ := σ.surjective i
  obtain ⟨u,hu,hvisit⟩ := RingRankProgress.recurrent_of_unit_retiming actual canonical counter
    hrep hunit hprogress (fun pos => pos j=v) (signedTrace_per_robot n hn base same j v) threshold
  exact ⟨T+u,by omega,hvisit⟩


theorem exists_sorted_frameGaps {n : ℕ} (g : Gaps n) :
    ∃ (i : Fin 3) (frame : Bool),
      (frameGaps g i frame).first ≤ (frameGaps g i frame).middle ∧
      (frameGaps g i frame).middle ≤ (frameGaps g i frame).last := by
  by_cases hab : g.first ≤ g.middle
  · by_cases hbc : g.middle ≤ g.last
    · exact ⟨0, true, hab, hbc⟩
    · by_cases hac : g.first ≤ g.last
      · refine ⟨1, false, ?_⟩
        change g.first≤g.last ∧ g.last≤g.middle
        exact ⟨hac,by omega⟩
      · refine ⟨2, true, ?_⟩
        change g.last≤g.first ∧ g.first≤g.middle
        exact ⟨by omega,hab⟩
  · by_cases hac : g.first ≤ g.last
    · refine ⟨2, false, ?_⟩
      change g.middle≤g.first ∧ g.first≤g.last
      exact ⟨by omega,hac⟩
    · by_cases hbc : g.middle ≤ g.last
      · refine ⟨1, true, ?_⟩
        change g.middle≤g.last ∧ g.last≤g.first
        exact ⟨hbc,by omega⟩
      · refine ⟨0, false, ?_⟩
        change g.last≤g.middle ∧ g.middle≤g.first
        exact ⟨by omega,by omega⟩

theorem sorted_legitimate_eq {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (hs : g.first ≤ g.middle ∧ g.middle ≤ g.last)
    (hl : Legitimate g.first g.middle g.last) :
    ∃ phase : Fin 3, g = legitimateGaps n hn phase := by
  have ht := g.total
  have hsh : (g.first=0 ∧ g.middle=2 ∧ g.last=n-5) ∨
      (g.first=1 ∧ g.middle=2 ∧ g.last=n-6) ∨
      (g.first=0 ∧ g.middle=3 ∧ g.last=n-6) := by
    unfold Legitimate leastGap pairMin at hl
    omega
  rcases hsh with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact ⟨0, Gaps.ext ha hb hc⟩
  · exact ⟨1, Gaps.ext ha hb hc⟩
  · exact ⟨2, Gaps.ext ha hb hc⟩

theorem legitimate_frameGaps {n : ℕ} (g : Gaps n) (i : Fin 3) (frame : Bool) :
    Legitimate (frameGaps g i frame).first (frameGaps g i frame).middle
      (frameGaps g i frame).last ↔ Legitimate g.first g.middle g.last := by
  cases frame with
  | true => exact legitimate_rooted g i
  | false => exact ((legitimate_reverse _ _ _).symm.trans (legitimate_rooted g i))

theorem legitimate_normalization {n : ℕ} (hn : 10 ≤ n) (g : Gaps n)
    (hl : Legitimate g.first g.middle g.last) :
    ∃ (i : Fin 3) (frame : Bool) (phase : Fin 3),
      frameGaps g i frame = legitimateGaps n hn phase := by
  obtain ⟨i,frame,hs⟩ := exists_sorted_frameGaps g
  obtain ⟨phase,hphase⟩ := sorted_legitimate_eq hn (frameGaps g i frame) hs
    ((legitimate_frameGaps g i frame).mpr hl)
  exact ⟨i,frame,phase,hphase⟩

def rootRobotPermutation (i : Fin 3) : Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, rotateIndex, rotateIndex.trans rotateIndex] i

theorem positions_rooted {n : ℕ} (g : Gaps n) (base : ZMod n) (i : Fin 3) :
    positions (rootedGaps g i) (positions g base i) =
      fun j => positions g base (rootRobotPermutation i j) := by
  fin_cases i
  · rfl
  · exact positions_rotate g base
  · exact positions_rotate_twice g base

theorem positions_reverse_swap {n : ℕ} (g : Gaps n) (base : ZMod n) :
    (fun i => positions g.reverse base ((Equiv.swap 1 2) i)) =
      fun i => -positions g (-base) i := by
  have hsum : ((g.first+g.middle+g.last+3 : ℕ) : ZMod n)=0 := by
    rw [g.total]
    simp
  push_cast at hsum
  funext i
  fin_cases i
  · simp [positions,Gaps.reverse,Equiv.swap_apply_def]
  · simp [positions,Gaps.reverse]
    linear_combination hsum
  · simp [positions,Gaps.reverse]
    linear_combination hsum

def canonicalOrigin {n : ℕ} (phase : Fin 3) (base : ZMod n) : ZMod n :=
  if phase=0 then base else base+1

theorem canonicalTrace_phase (n : ℕ) (hn : 10≤n) (phase : Fin 3) (base : ZMod n) :
    canonicalTrace n hn (canonicalOrigin phase base) phase.val =
      configuration (legitimateGaps n hn phase) base := by
  fin_cases phase <;> simp [canonicalTrace,canonicalOrigin]

/-- Every legitimate tower-free placement lies on one of the two actual
canonical cycles, up to a fixed permutation of hidden robot indices. -/
theorem positions_legitimate_signed {n : ℕ} (hn : 10≤n) (g : Gaps n)
    (base : ZMod n) (hl : Legitimate g.first g.middle g.last) :
    ∃ (σ : Equiv.Perm (Fin 3)) (origin : ZMod n) (same : Bool) (initial : ℕ),
      (fun i => positions g base (σ i)) = signedTracePositions n hn origin same initial := by
  obtain ⟨root,frame,phase,hgap⟩ := legitimate_normalization hn g hl
  let r := positions g base root
  have hr := positions_rooted g base root
  cases frame with
  | true =>
    change rootedGaps g root=legitimateGaps n hn phase at hgap
    refine ⟨rootRobotPermutation root,canonicalOrigin phase r,true,phase.val,?_⟩
    funext i
    have hp := congrFun hr i
    rw [hgap] at hp
    change positions g base (rootRobotPermutation root i) =
      (canonicalTrace n hn (canonicalOrigin phase r) phase.val i).1.1
    rw [canonicalTrace_phase]
    exact hp.symm
  | false =>
    change (rootedGaps g root).reverse=legitimateGaps n hn phase at hgap
    have hroot : rootedGaps g root=(legitimateGaps n hn phase).reverse :=
      congrArg Gaps.reverse hgap
    refine ⟨(Equiv.swap 1 2).trans (rootRobotPermutation root),
      canonicalOrigin phase (-r),false,phase.val,?_⟩
    funext i
    have hp := congrFun hr ((Equiv.swap 1 2) i)
    rw [hroot] at hp
    have hs := congrFun (positions_reverse_swap (legitimateGaps n hn phase) r) i
    change positions g base (rootRobotPermutation root ((Equiv.swap 1 2) i)) =
      orientPosition false (canonicalTrace n hn (canonicalOrigin phase (-r)) phase.val i).1.1
    rw [canonicalTrace_phase]
    exact hp.symm.trans hs

theorem fair_legitimate_cycle_per_robot {n : ℕ} (hn : 10≤n) (hdiv : ¬3∣n)
    (d : Multiplicity) (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool)
    (hf : RingAsyncBatches.Fair (program.toAlgorithm n d) cfg active frames)
    (T : ℕ) (g : Gaps n) (base : ZMod n) (σ : Equiv.Perm (Fin 3))
    (hpos : positions g base = fun i => ((RingAsyncBatches.trace
      (program.toAlgorithm n d) cfg active frames T).core.conf (σ i)).1.1)
    (hinvariant : ∀t, BatchInvariant σ
      (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t))
    (hl : Legitimate g.first g.middle g.last) :
    ∀ i : Fin 3, ∀ v : ZMod n, ∀ threshold : ℕ, ∃ t≥threshold,
      ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t).core.conf i).1.1=v := by
  obtain ⟨π,origin,same,initial,hnorm⟩ := positions_legitimate_signed hn g base hl
  apply fair_signed_cycle_per_robot hn hdiv d cfg active frames hf σ hinvariant T
    (π.trans σ) origin same initial
  funext i
  exact (congrFun hpos (π i)).symm.trans (congrFun hnorm i)

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
