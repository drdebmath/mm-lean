module

public import MobilityMatters.Variants.ObliviousExploration.CorrectedThreeBatchGeometry
public import MobilityMatters.Survey.ObliviousExploration.RingBatchCache

@[expose] public section

/-!
# Pending physical commands in actual simultaneous batches

Pending promises include Compute as well as Move. In particular a Look taken
in the same batch as another robot's Move observes the common prestate. The
batch induction must first establish these new promises in that prestate and
then retain them through the physical moves by source non-interference.

**Survey linkage (artifact audit, hub task 335, 21 Nov 2026).** Classification (b), supporting lemma file of the corrected three-robot exclusive perpetual exploration chain. The chain ends in `CorrectedThreeSource.correctedThree_sourceTask`, which is used by `Survey.ObliviousExploration.GeneratedRing.correctedThree_solves` and `exclusive_met`. Those prove `Survey.ObliviousExploration.GeneratedRingUpper.berard_generated`, i.e. record `oblivious-exploration/ring-exclusive-perpetual/result/Berard2016Formal` (`Claims.oblivious_exploration.obligation_Berard2016Formal_ring_exclusive_perpetual_1`), and `blin_generated`, i.e. record `.../result/Blin2010Exclusive` (`obligation_Blin2010Exclusive_ring_exclusive_perpetual_0`). They are also the non-vacuity witness of the Blin lower-bound rows in `GeneratedRing`. It is imported by `CorrectedThreeSafety`.
-/

namespace MobilityMatters.Variants.ObliviousExploration.CorrectedThree

open Classical MobilityMatters.Common MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration

/-- The latent computed command at Compute, or the actual held command at
Move, expressed in the fixed proof orientation using the saved Look frame. -/
noncomputable def pendingPhysical {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (i : Fin 3) : Option RingStep :=
  match s.phase i with
  | .look => none
  | .compute => (s.core.snap i).map (fun v =>
      physicalCommand (s.lookFrame i) (compute n v))
  | .move => (s.core.act i).map (physicalCommand (s.lookFrame i))

/-- The physical command committed by an actual selected Move actor. Every
other actor, including selected Look and Compute actors, stays physically. -/
noncomputable def batchCommand {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (active : Set (Fin 3))
    (i : Fin 3) : RingStep :=
  if i∈active ∧ s.phase i=.move then (pendingPhysical s i).getD .stay else .stay

/-- All latent and held nonstay commands are authorized by some current local
frame. Symmetric Doubt commands keep their actual adversarial direction. -/
def PendingEligible {n : ℕ} {d : Multiplicity} (g : Gaps n)
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit) : Prop :=
  ∀ i cmd, pendingPhysical s (σ i)=some cmd → cmd≠.stay →
    ∃ frame, cmd=framedCommand g i frame

/-- The fixed permutation records cyclic robot order; it is proof data and
is never available to the anonymous oblivious program. -/
def BatchInvariant {n : ℕ} {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit) : Prop :=
  RingAsyncBatches.CacheValid program s ∧
    ∃ (g : Gaps n) (base : ZMod n),
      positions g base = (fun i => (s.core.conf (σ i)).1.1) ∧ PendingEligible g σ s

/-- In a freshly ready state no robot holds a pending physical command, so
PendingEligible holds for every gap vector and every cyclic order. -/
theorem ready_pendingEligible {n : ℕ} {d : Multiplicity} (g : Gaps n)
    (σ : Equiv.Perm (Fin 3))
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit) :
    PendingEligible g σ (RingAsyncBatches.ready cfg) := by
  intro i cmd hcmd _
  simp [pendingPhysical, RingAsyncBatches.ready] at hcmd

/-- Every tower-free source start has a genuine invariant witness before any
Look; no placement or initial promise is chosen by the program. -/
theorem ready_batchInvariant {n : ℕ} (hn : 3≤n) (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (hinj : Function.Injective (fun i => (cfg i).1.1)) :
    ∃ σ : Equiv.Perm (Fin 3), BatchInvariant σ (RingAsyncBatches.ready cfg) := by
  obtain ⟨g,base,σ,hpos⟩ := exists_gap_representation hn (fun i => (cfg i).1.1) hinj
  exact ⟨σ, RingAsyncBatches.ready_cacheValid program cfg,
    g, base, hpos, ready_pendingEligible g σ cfg⟩

/-- The physical batch commands inherit eligibility from the pending-command
invariant, without refreshing the snapshots or changing their saved frames. -/
theorem batchCommand_eligible {n : ℕ} {d : Multiplicity} (g : Gaps n)
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (hp : PendingEligible g σ s)
    (i : Fin 3) (hcmd : batchCommand s active (σ i)≠.stay) :
    ∃ frame, batchCommand s active (σ i)=framedCommand g i frame := by
  unfold batchCommand at hcmd ⊢
  by_cases hselected : σ i∈active ∧ s.phase (σ i)=.move
  · rw [ite_eq_left hselected] at hcmd ⊢
    cases hc : pendingPhysical s (σ i) with
    | none => simp [hc] at hcmd
    | some cmd =>
      have he := hp i cmd hc (by simpa [hc] using hcmd)
      simpa [hc] using he
  · rw [ite_eq_right hselected] at hcmd
    exact (hcmd rfl).elim

/-- Phase-only bookkeeping: all promises still pending after a batch belong
to robots that did not perform a physical Move in that batch. -/
theorem pending_after_not_mover {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (active : Set (Fin 3))
    (frames : Fin 3 → Bool) (i : Fin 3) (cmd : RingStep)
    (hc : pendingPhysical
      (RingAsyncBatches.step (program.toAlgorithm n d) active frames s) i = some cmd) :
    batchCommand s active i=.stay := by
  by_cases hi : i∈active
  · cases hp : s.phase i with
    | look => simp [batchCommand, hi, hp]
    | compute => simp [batchCommand, hi, hp]
    | move =>
      simp [pendingPhysical, RingAsyncBatches.step, hi, hp,
        RingAsyncBatches.Phase.next] at hc
  · simp [batchCommand, hi]

/-- Applying a command in a robot's own frame equals applying its physical
command (via physicalCommand) in the fixed orientation (frame true), from the
same origin. Proved by cases on the frame bit and the command. -/
theorem applyCommand_physical {n : ℕ} (origin : ZMod n) (frame : Bool)
    (cmd : RingStep) :
    RingAsyncBatches.applyCommand origin frame cmd =
      RingAsyncBatches.applyCommand origin true (physicalCommand frame cmd) := by
  cases frame <;> cases cmd <;>
    simp [RingAsyncBatches.applyCommand, physicalCommand, flipStep, ringSign,
      sub_eq_add_neg]

/-- Every actual batch has precisely the physical update described by its
held commands, from the robots' current own positions. This includes stale
stay commands, whose old observation cannot teleport the robot. -/
theorem batch_positions {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (active : Set (Fin 3))
    (frames : Fin 3 → Bool) (hs : RingAsyncBatches.CacheValid program s) (i : Fin 3) :
    ((RingAsyncBatches.step (program.toAlgorithm n d) active frames s).core.conf i).1.1 =
      RingAsyncBatches.applyCommand (s.core.conf i).1.1 true (batchCommand s active i) := by
  by_cases hi : i∈active
  · cases hp : s.phase i with
    | look =>
      simp [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
        RingAsyncBatches.Phase.event, Async.AState.run, batchCommand,
        RingAsyncBatches.applyCommand]
    | compute =>
      cases hv : s.core.snap i <;>
        simp [RingAsyncBatches.step, RingAsyncBatches.actorUpdate, hi, hp,
          RingAsyncBatches.Phase.event, Async.AState.run, hv, batchCommand,
          ObliviousRingProgram.toAlgorithm, Function.update, RingAsyncBatches.applyCommand,
          obliviousRingSystem, program] <;> split_ifs <;> rfl
    | move =>
      obtain ⟨a,ha,hpos⟩ := RingAsyncBatches.move_current_origin program s active frames hs i hi hp
      rw [hpos]
      simpa [batchCommand, pendingPhysical, hi, hp, ha, obliviousRingSystem, program] using
        applyCommand_physical (s.core.conf i).1.1 (s.lookFrame i) a
  · simp [RingAsyncBatches.step, batchCommand, hi, RingAsyncBatches.applyCommand,
      obliviousRingSystem, program]
    split_ifs with hselected
    · exact (hi hselected).elim
    · rfl

/-- If the gap vector g and base node represent the robot positions under the
cyclic order σ, the native Look of robot σ i under adversarial frames adv is
the reading of the gaps framed by i and adv (σ i). The state's memory component
is Unit, so the configuration projection is rewritten to positions only. -/
theorem nativeLook_state {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (g : Gaps n) (base : ZMod n)
    (σ : Equiv.Perm (Fin 3))
    (hpos : positions g base = fun i => (s.core.conf (σ i)).1.1)
    (adv : Fin 3 → Bool) (i : Fin 3) :
    (obliviousRingSystem n 3 d).look adv (fun j => (s.core.conf j).1) (σ i) =
      reading (frameGaps g i (adv (σ i))) := by
  have hcf : (fun j => (s.core.conf j).1) =
      fun j => ((s.core.conf j).1.1, ()) := by
    funext j
    exact Prod.ext rfl (@Subsingleton.elim Unit inferInstance _ _)
  rw [hcf]
  exact nativeLook_of_representation d (fun j => (s.core.conf j).1.1) g base σ hpos adv i

/-- A Compute preserves its latent physical command exactly. Its old saved
Look frame is used even when the current adversarial frame has changed. -/
theorem compute_pending_unchanged {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (active : Set (Fin 3))
    (frames : Fin 3 → Bool) (hs : RingAsyncBatches.CacheValid program s)
    (i : Fin 3) (hi : i∈active) (hp : s.phase i=.compute) :
    pendingPhysical (RingAsyncBatches.step (program.toAlgorithm n d) active frames s) i =
      pendingPhysical s i := by
  have hc := hs i
  simp only [RingAsyncBatches.CacheAt, hp] at hc
  obtain ⟨cf,_hseen,hsnap,_hown⟩ := hc
  simp [pendingPhysical, RingAsyncBatches.step, RingAsyncBatches.actorUpdate,
    hi, hp, RingAsyncBatches.Phase.next, RingAsyncBatches.Phase.event, Async.AState.run,
    hsnap, ObliviousRingProgram.toAlgorithm, program]
  rfl

/-- All post-batch promises are already eligible in the physical prestate.
This explicitly handles a new Look simultaneous with other robots' moves.
The geometric non-interference theorem subsequently transports these promises
to the post-move gaps; it is not assumed by this engine bookkeeping lemma. -/
theorem pending_after_eligible_prestate {n : ℕ} {d : Multiplicity}
    (s : RingAsyncBatches.State n 3 d Unit) (g : Gaps n) (base : ZMod n)
    (σ : Equiv.Perm (Fin 3))
    (hpos : positions g base = fun i => (s.core.conf (σ i)).1.1)
    (hs : RingAsyncBatches.CacheValid program s) (he : PendingEligible g σ s)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool)
    (i : Fin 3) (cmd : RingStep)
    (hc : pendingPhysical
      (RingAsyncBatches.step (program.toAlgorithm n d) active frames s) (σ i)=some cmd)
    (hne : cmd≠.stay) :
    (∃ frame, cmd=framedCommand g i frame) ∧ batchCommand s active (σ i)=.stay := by
  refine ⟨?_,pending_after_not_mover s active frames (σ i) cmd hc⟩
  by_cases hi : σ i∈active
  · cases hp : s.phase (σ i) with
    | look =>
      refine ⟨frames (σ i), ?_⟩
      have hv := nativeLook_state s g base σ hpos frames i
      simp [pendingPhysical, RingAsyncBatches.step, RingAsyncBatches.actorUpdate,
        hi, hp, RingAsyncBatches.Phase.next, RingAsyncBatches.Phase.event,
        Async.AState.run, Function.update] at hc
      rw [hv] at hc
      exact (Option.some.inj hc).symm
    | compute =>
      rw [compute_pending_unchanged s active frames hs (σ i) hi hp] at hc
      exact he i cmd hc hne
    | move =>
      simp [pendingPhysical, RingAsyncBatches.step, hi, hp,
        RingAsyncBatches.Phase.next] at hc
  · apply he i cmd _ hne
    simpa [pendingPhysical, RingAsyncBatches.step, hi] using hc

/-- The source invariant is preserved by every actual simultaneous product of
Look, Compute and Move events. In particular its physical eligibility field is
proved from execution, rather than supplied as a source correctness premise. -/
theorem step_batchInvariant {n : ℕ} (hn : 10≤n) {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (active : Set (Fin 3)) (frames : Fin 3 → Bool) (hs : BatchInvariant σ s) :
    BatchInvariant σ (RingAsyncBatches.step (program.toAlgorithm n d) active frames s) := by
  obtain ⟨hcache,g,base,hpos,hpending⟩ := hs
  let cmds : Fin 3 → RingStep := fun i => batchCommand s active (σ i)
  have hc : PhysicalBatchEligible g cmds := by
    intro i hne
    exact batchCommand_eligible g σ s active hpending i hne
  obtain ⟨g',base',hnew,hretain,_hempty⟩ := simultaneous_geometry hn g base cmds hc
  refine ⟨RingAsyncBatches.step_cacheValid program s active frames hcache,
    g',base',?_,?_⟩
  · funext i
    have hpoint := congrFun hnew i
    rw [congrFun hpos i] at hpoint
    have hb := batch_positions s active frames hcache (σ i)
    change (_ : ZMod n) = _ at hb
    exact hpoint.trans hb.symm
  · intro i cmd hcmd hne
    obtain ⟨helig,hstay⟩ := pending_after_eligible_prestate s g base σ hpos hcache hpending
      active frames i cmd hcmd hne
    exact hretain i cmd (fun _ => helig) hstay hne

/-- A fixed initial cyclic ordering witnesses the invariant at every state of
every initialized actual batch trace, without any scheduler restriction. -/
theorem trace_batchInvariant {n : ℕ} (hn : 10≤n) (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (hinj : Function.Injective (fun i => (cfg i).1.1))
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ t,
      BatchInvariant σ (RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t) := by
  obtain ⟨σ,hready⟩ := ready_batchInvariant (by omega : 3≤n) d cfg hinj
  refine ⟨σ,?_⟩
  intro t
  induction t with
  | zero => exact hready
  | succ t ih => exact step_batchInvariant hn σ _ (active t) (frames t) ih

/-- BatchInvariant implies node exclusivity: the robots occupy pairwise distinct
nodes, since their positions are the injective gap-representation positions
g, base permuted by σ. -/
theorem batchInvariant_exclusive {n : ℕ} {d : Multiplicity}
    (σ : Equiv.Perm (Fin 3)) (s : RingAsyncBatches.State n 3 d Unit)
    (hs : BatchInvariant σ s) : Function.Injective (fun i => (s.core.conf i).1.1) := by
  obtain ⟨_hcache,g,base,hpos,_hpend⟩ := hs
  intro i j he
  obtain ⟨i,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl⟩ := σ.surjective j
  apply congrArg σ
  apply positions_injective g base
  change (_ : ZMod n) = _ at he
  simpa only [hpos] using he

/-- Node exclusivity is an invariant of the actual unrestricted batch engine;
it does not occur among its scheduler or environment assumptions. -/
theorem trace_exclusive {n : ℕ} (hn : 10≤n) (d : Multiplicity)
    (cfg : Configuration (obliviousRingSystem n 3 d) Unit)
    (hinj : Function.Injective (fun i => (cfg i).1.1))
    (active : Schedule.RoundSchedule (Fin 3)) (frames : ℕ → Fin 3 → Bool) (t : ℕ) :
    Function.Injective (fun i =>
      ((RingAsyncBatches.trace (program.toAlgorithm n d) cfg active frames t).core.conf i).1.1) := by
  obtain ⟨σ,hs⟩ := trace_batchInvariant hn d cfg hinj active frames
  exact batchInvariant_exclusive σ _ (hs t)

end MobilityMatters.Variants.ObliviousExploration.CorrectedThree
