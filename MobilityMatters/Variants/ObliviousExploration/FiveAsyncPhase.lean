module

public import MobilityMatters.Variants.ObliviousExploration.FiveTerminating
public import MobilityMatters.Survey.ObliviousExploration.RingBatchCache

@[expose] public section

/-!
# The five-robot tower-chain phase under asynchronous batches

The phase starts at distance one with all robots ready for Look. Every batch
reads its pre-event state, and a Move uses the frame saved at that robot's Look.
The snapshot invariants below are consequences of the actual engine updates.
They are not a supplied simulation or progress premise.

The generic one-step invariant also exposes the handoff needed by a setup proof.
Fixed robots may retain old snapshots that compute stay and old stay commands.
The walker must be ready for Look, or have a current phase snapshot and saved
configuration. A pending stay from before tower creation requires an additional
draining argument; it is not silently declared to be a fresh snapshot here.

Coverage includes the preceding five-node block. The phase by itself never
visits node one, so this file makes no phase-only complete-coverage claim.

**Survey linkage (artifact audit, hub task 336, 21 Nov 2026).** Classification (c), a result in its own phase model (a normalized phase state from a fixed phase start, not an arbitrary start of the generated model). It bears on record `oblivious-exploration/ring/result/Lamani2010Ring` (`Claims.oblivious_exploration.obligation_Lamani2010Ring_ring_1`). No theorem proves this row: it needs every ring size in the row's class, and the Block Module (Algorithms 1--2), phase composition and the arbitrary-size asynchronous transport are not formalized. Since hub task 99 (25 Nov 2026) the record `oblivious-exploration/ring-ssync/result/Lamani2010Ring` (`obligation_Lamani2010Ring_ring_ssync_0`) is the four-robot Exploration-odd row on odd `n > 7` (Appendix A, Algorithm 5, at most 4 robots); the five-robot Block Module results and the six-node instance lie outside its class and bound, so this file does not bear on it. The missing bridge is: the Block Module bringing every tower-free start to the phase start, the pending-stay draining argument above, and the transfer from these batch traces to the generated run class. No module imports this file other than `MobilityMatters` (the root).
-/

namespace MobilityMatters.Variants.ObliviousExploration.FiveAsyncPhase

open Classical MobilityMatters.Common MobilityMatters.Schedule
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ObliviousExploration
open FiveTerminating

noncomputable abbrev algorithm (n : ℕ) :
    Algorithm (obliviousRingSystem n 5 .weak) Unit := towerPhaseProgram.toAlgorithm n .weak

abbrev PhaseState (n : ℕ) := RingAsyncBatches.State n 5 .weak Unit

def physical (n d : ℕ) : Fin 5 → ZMod n × Unit :=
  fun j => (phaseConfiguration n d j).1

/-- Fixed robots may hold views of earlier phase configurations: all such
views compute stay. Their current position is supplied by the generic cache. -/
def FixedCache {n : ℕ} (s : PhaseState n) : Prop := ∀ i : Fin 5, i≠4 →
  (s.phase i=.compute → ∃ v, s.core.snap i=some v ∧ towerPhaseRule n v=.stay) ∧
  (s.phase i=.move → s.core.act i=some .stay)

/-- The walker cannot change position while its own cycle is pending. Since
all other robots stay, its saved whole configuration remains current. -/
def WalkerCache {n : ℕ} (d : ℕ) (s : PhaseState n) : Prop :=
  match s.phase 4 with
  | .look => True
  | .compute => s.core.seen 4=some (physical n d) ∧
      s.core.snap 4=some (phaseView n d 4 (s.lookFrame 4))
  | .move => s.core.seen 4=some (physical n d) ∧
      s.core.snap 4=some (phaseView n d 4 (s.lookFrame 4)) ∧
      s.core.act 4=some (towerPhaseRule n (phaseView n d 4 (s.lookFrame 4)))

/-- Explicit structural state at the phase boundary. Initialization proves
every field; no field assumes exploration, termination, fairness or a rank law. -/
structure Invariant (n d : ℕ) (s : PhaseState n) : Prop where
  lower : 1≤d
  upper : d+4≤n
  configuration : s.core.conf=phaseConfiguration n d
  cache : RingAsyncBatches.CacheValid towerPhaseProgram s
  fixed : FixedCache s
  walker : WalkerCache d s

theorem ready_invariant {n : ℕ} (hn : 6≤n) :
    Invariant n 1 (RingAsyncBatches.ready (phaseConfiguration n 1)) := by
  refine ⟨by omega,by omega,rfl,RingAsyncBatches.ready_cacheValid _ _,?_,?_⟩
  · intro i hi
    constructor <;> intro h <;> cases h
  · trivial

noncomputable def walkerMove {n : ℕ} (s : PhaseState n) (active : Set (Fin 5)) : Prop :=
  (4 : Fin 5)∈active ∧ s.phase 4=.move

noncomputable def nextDistance {n : ℕ} (d : ℕ) (s : PhaseState n)
    (active : Set (Fin 5)) : ℕ :=
  if walkerMove s active ∧ d+4<n then d+1 else d

theorem nextDistance_bounds {n d : ℕ} {s : PhaseState n}
    (hd : 1≤d) (hu : d+4≤n) (active : Set (Fin 5)) :
    1≤nextDistance d s active ∧ nextDistance d s active+4≤n := by
  unfold nextDistance
  split_ifs <;> omega

private theorem node_equality {n : ℕ}
    (a b : (ZMod n × Unit) × Unit) (h : a.1.1=b.1.1) : a=b := by
  apply Prod.ext
  · exact Prod.ext h (Subsingleton.elim _ _)
  · exact Subsingleton.elim _ _

theorem fixed_position_unchanged {n d : ℕ} {s : PhaseState n} (hs : Invariant n d s)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) (i : Fin 5) (hi : i≠4) :
    (RingAsyncBatches.step (algorithm n) active frames s).core.conf i=s.core.conf i := by
  by_cases ha : i∈active
  · cases hp : s.phase i with
    | look =>
      simp [RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,RingAsyncBatches.Phase.event,Async.AState.run]
    | compute =>
      obtain ⟨v,hv,_⟩ := (hs.fixed i hi).1 hp
      simp [RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,RingAsyncBatches.Phase.event,
        Async.AState.run,hv,algorithm,ObliviousRingProgram.toAlgorithm,towerPhaseProgram,
        Function.update]
      apply node_equality
      rfl
    | move =>
      obtain ⟨a,ha',hm⟩ := RingAsyncBatches.move_current_origin towerPhaseProgram s active frames hs.cache i ha hp
      have hact := (hs.fixed i hi).2 hp
      have he : a=.stay := Option.some.inj (ha'.symm.trans hact)
      apply node_equality
      change ((RingAsyncBatches.step (algorithm n) active frames s).core.conf i).1.1 =
        RingAsyncBatches.applyCommand (s.core.conf i).1.1 (s.lookFrame i) a at hm
      subst a
      exact hm
  · exact RingAsyncBatches.inactive_conf _ _ _ _ _ ha

theorem walker_position_update {n d : ℕ} {s : PhaseState n} (hn : 6≤n) (hs : Invariant n d s)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    ((RingAsyncBatches.step (algorithm n) active frames s).core.conf 4).1.1=
      phasePositions n (nextDistance d s active) 4 := by
  by_cases ha : (4 : Fin 5)∈active
  · cases hp : s.phase 4 with
    | look =>
      have hd : nextDistance d s active=d := by simp [nextDistance,walkerMove,hp]
      simp [RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,RingAsyncBatches.Phase.event,Async.AState.run,hd,
        hs.configuration,phaseConfiguration]
      rfl
    | compute =>
      have hd : nextDistance d s active=d := by simp [nextDistance,walkerMove,hp]
      have hw := hs.walker
      simp only [WalkerCache,hp] at hw
      simp [RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,RingAsyncBatches.Phase.event,Async.AState.run,hd,
        hw.2,hs.configuration,phaseConfiguration,algorithm,ObliviousRingProgram.toAlgorithm,towerPhaseProgram,
        Function.update]
      rfl
    | move =>
      have hw := hs.walker
      simp only [WalkerCache,hp] at hw
      obtain ⟨hseen,hsnap,hact⟩ := hw
      have hm := RingAsyncBatches.move_saved_command (algorithm n) active frames s 4 ha hp
        (towerPhaseRule n (phaseView n d 4 (s.lookFrame 4))) (physical n d) hact hseen
      by_cases hd : d+4<n
      · have hdist : nextDistance d s active=d+1 := by
          simp [nextDistance,walkerMove,ha,hp,hd]
        rw [hdist]
        exact hm.trans (native_move_walker hn hs.lower (by omega) s.lookFrame)
      · have hdist : nextDistance d s active=d := by simp [nextDistance,hd]
        have ht : d+4=n := by have hu:=hs.upper; omega
        have hr := phaseRule_terminal hn hs.lower ht (s.lookFrame 4)
        rw [hdist]
        simpa [hr,obliviousRingSystem,physical,phaseConfiguration] using hm
  · have hd : nextDistance d s active=d := by simp [nextDistance,walkerMove,ha]
    have h := RingAsyncBatches.inactive_conf (algorithm n) active frames s 4 ha
    rw [hd]
    simpa [hs.configuration,phaseConfiguration] using congrArg (fun x => x.1.1) h

theorem configuration_step {n d : ℕ} {s : PhaseState n} (hn : 6≤n) (hs : Invariant n d s)
    (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    (RingAsyncBatches.step (algorithm n) active frames s).core.conf=
      phaseConfiguration n (nextDistance d s active) := by
  funext i
  apply node_equality
  by_cases hi : i=4
  · subst i
    exact walker_position_update hn hs active frames
  · have h := fixed_position_unchanged hs active frames i hi
    have hnode : ((RingAsyncBatches.step (algorithm n) active frames s).core.conf i).1.1 =
        phasePositions n d i := by
      have hp := congrArg (fun x => x.1.1) h
      have hc := congrArg (fun cf => (cf i).1.1) hs.configuration
      exact hp.trans hc
    apply hnode.trans
    fin_cases i <;> simp_all [phasePositions] <;> rfl

theorem look_phaseConfiguration (n d : ℕ) (frames : Fin 5 → Bool) (i : Fin 5) :
    (obliviousRingSystem n 5 .weak).look frames (physical n d) i =
      phaseView n d i (frames i) := rfl

theorem look_of_invariant {n d : ℕ} {s : PhaseState n} (hs : Invariant n d s)
    (frames : Fin 5 → Bool) (i : Fin 5) :
    (obliviousRingSystem n 5 .weak).look frames (fun j => (s.core.conf j).1) i =
      phaseView n d i (frames i) := by
  have hphysical : (fun j => (s.core.conf j).1)=physical n d :=
    congrArg (fun cf => fun j => (cf j).1) hs.configuration
  exact (congrArg (fun cf => (obliviousRingSystem n 5 .weak).look frames cf i) hphysical).trans
    (look_phaseConfiguration n d frames i)

theorem fixed_cache_step {n d : ℕ} {s : PhaseState n} (hn : 6≤n)
    (hs : Invariant n d s) (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    FixedCache (RingAsyncBatches.step (algorithm n) active frames s) := by
  intro i hi
  by_cases ha : i∈active
  · cases hp : s.phase i with
    | look =>
      simp only [RingAsyncBatches.phase_step,ite_eq_left ha,hp,RingAsyncBatches.Phase.next,
        reduceCtorEq,true_implies,false_implies,and_true]
      refine ⟨phaseView n d i (frames i),?_,phaseRule_stationary hn hs.lower hs.upper i hi _⟩
      have h := (RingAsyncBatches.look_snapshot (algorithm n) active frames s i ha hp).1
      exact h.trans (congrArg some (look_of_invariant hs frames i))
    | compute =>
      simp only [RingAsyncBatches.phase_step,ite_eq_left ha,hp,RingAsyncBatches.Phase.next,
        reduceCtorEq,true_implies,false_implies,true_and]
      obtain ⟨v,hv,hr⟩ := (hs.fixed i hi).1 hp
      simp [RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,
        RingAsyncBatches.Phase.event,Async.AState.run,hv,algorithm,
        ObliviousRingProgram.toAlgorithm,towerPhaseProgram,hr]
    | move =>
      simp [RingAsyncBatches.phase_step,ha,hp,RingAsyncBatches.Phase.next]
  · simpa [RingAsyncBatches.step,ha] using hs.fixed i hi

theorem walker_cache_step {n d : ℕ} {s : PhaseState n}
    (hs : Invariant n d s) (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    WalkerCache (nextDistance d s active)
      (RingAsyncBatches.step (algorithm n) active frames s) := by
  by_cases ha : (4 : Fin 5)∈active
  · cases hp : s.phase 4 with
    | look =>
      have hd : nextDistance d s active=d := by simp [nextDistance,walkerMove,hp]
      rw [hd]
      simp only [WalkerCache,RingAsyncBatches.phase_step,ite_eq_left ha,hp,
        RingAsyncBatches.Phase.next]
      constructor
      · simp [RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,
          RingAsyncBatches.Phase.event,Async.AState.run,hs.configuration]
        rfl
      · have h := (RingAsyncBatches.look_snapshot (algorithm n) active frames s 4 ha hp).1
        have hf := (RingAsyncBatches.look_snapshot (algorithm n) active frames s 4 ha hp).2
        rw [hf]
        exact h.trans (congrArg some (look_of_invariant hs frames 4))
    | compute =>
      have hd : nextDistance d s active=d := by simp [nextDistance,walkerMove,hp]
      have hw := hs.walker
      simp only [WalkerCache,hp] at hw
      obtain ⟨hseen,hsnap⟩ := hw
      rw [hd]
      simp [WalkerCache,RingAsyncBatches.step,RingAsyncBatches.actorUpdate,ha,hp,
        RingAsyncBatches.Phase.next,RingAsyncBatches.Phase.event,Async.AState.run,
        hseen,hsnap,algorithm,ObliviousRingProgram.toAlgorithm,towerPhaseProgram]
      exact ⟨rfl,rfl,rfl⟩
    | move =>
      simp [WalkerCache,RingAsyncBatches.phase_step,ha,hp,RingAsyncBatches.Phase.next]
  · have hd : nextDistance d s active=d := by simp [nextDistance,walkerMove,ha]
    rw [hd]
    simpa [WalkerCache,RingAsyncBatches.step,ha] using hs.walker

/-- Actual native simultaneous updates preserve the phase and pending caches.
Only a completed Move of the walker can advance the phase distance. -/
theorem invariant_step {n d : ℕ} {s : PhaseState n} (hn : 6≤n)
    (hs : Invariant n d s) (active : Set (Fin 5)) (frames : Fin 5 → Bool) :
    Invariant n (nextDistance d s active)
      (RingAsyncBatches.step (algorithm n) active frames s) := by
  have hb := nextDistance_bounds (s:=s) hs.lower hs.upper active
  refine ⟨hb.1,hb.2,configuration_step hn hs active frames,?_,
    fixed_cache_step hn hs active frames,walker_cache_step hs active frames⟩
  exact RingAsyncBatches.step_cacheValid towerPhaseProgram s active frames hs.cache

noncomputable def state (n : ℕ) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) : ℕ → PhaseState n :=
  RingAsyncBatches.trace (algorithm n) (phaseConfiguration n 1) active frames

/-- This schedule is extracted from actual completed walker cycles. It is a
derived proof device; the source execution still contains all pending phases. -/
noncomputable def moveSchedule (n : ℕ) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) : RoundSchedule (Fin 5) := fun t =>
  if walkerMove (state n active frames t) (active t) then Set.univ else ∅

theorem mem_moveSchedule (n : ℕ) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) (t : ℕ) (i : Fin 5) :
    i∈moveSchedule n active frames t ↔ walkerMove (state n active frames t) (active t) := by
  simp [moveSchedule]

theorem moveSchedule_fair (n : ℕ) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool)
    (hf : RingAsyncBatches.Fair (algorithm n) (phaseConfiguration n 1) active frames) :
    (moveSchedule n active frames).Fair := by
  intro i T
  obtain ⟨t,ht,ha,hp⟩ := hf 4 T
  refine ⟨t,ht,(mem_moveSchedule n active frames t i).mpr ?_⟩
  exact ⟨ha,hp⟩

/-- The exact phase distance and all pending-view obligations are derived by
induction from clean Look initialization and native simultaneous updates. -/
theorem state_invariant {n : ℕ} (hn : 6≤n) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) (t : ℕ) :
    Invariant n (phaseDistance n (moveSchedule n active frames) t)
      (state n active frames t) := by
  induction t with
  | zero =>
    have hd : phaseDistance n (moveSchedule n active frames) 0=1 := by
      simp only [phaseDistance,remaining]
      omega
    rw [hd]
    exact ready_invariant hn
  | succ t ih =>
    have hs := invariant_step hn ih (active t) (frames t)
    have hd : phaseDistance n (moveSchedule n active frames) (t+1)=
        nextDistance (phaseDistance n (moveSchedule n active frames) t)
          (state n active frames t) (active t) := by
      rw [phaseDistance_succ hn]
      simp only [mem_moveSchedule,nextDistance]
    rw [hd]
    exact hs

theorem state_configuration {n : ℕ} (hn : 6≤n) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) (t : ℕ) :
    (state n active frames t).core.conf=
      phaseConfiguration n (phaseDistance n (moveSchedule n active frames) t) :=
  (state_invariant hn active frames t).configuration

/-- Configuration equality is a theorem of the actual native batch trace,
not a hypothesis identifying asynchronous executions with fresh rounds. -/
theorem physical_trace_eq {n : ℕ} (hn : 6≤n) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool) :
    (fun t => (state n active frames t).core.conf)=
      (phaseExecution hn (moveSchedule n active frames) (fun _ _ => true)).conf := by
  funext t
  exact state_configuration hn active frames t

theorem covers_with_history {n : ℕ} (hn : 6≤n) (active : RoundSchedule (Fin 5))
    (frames : ℕ → Fin 5 → Bool)
    (hf : RingAsyncBatches.Fair (algorithm n) (phaseConfiguration n 1) active frames)
    (v : ZMod n) :
    v∈priorBlock n ∨ ∃ t i, ((state n active frames t).core.conf i).1.1=v := by
  have h := phaseExecution_covers_with_history hn (moveSchedule n active frames)
    (moveSchedule_fair n active frames hf) (fun _ _ => true) v
  rw [← physical_trace_eq hn active frames] at h
  exact h

/-- Every actual fair phase execution makes exactly `n-5` physical moves and
eventually stays constant. Fairness counts completed source Move phases, with
arbitrary stale snapshots of fixed robots and arbitrary simultaneous actors. -/
theorem terminates_with_exact_moves {n : ℕ} (hn : 6≤n)
    (active : RoundSchedule (Fin 5)) (frames : ℕ → Fin 5 → Bool)
    (hf : RingAsyncBatches.Fair (algorithm n) (phaseConfiguration n 1) active frames) :
    ∃ T, totalMoves (fun t => (state n active frames t).core.conf) T=n-5 ∧
      ∀ t≥T, (state n active frames t).core.conf=(state n active frames T).core.conf := by
  have h := phaseExecution_terminates_with_exact_moves hn (moveSchedule n active frames)
    (moveSchedule_fair n active frames hf) (fun _ _ => true)
  rw [← physical_trace_eq hn active frames] at h
  exact h

end MobilityMatters.Variants.ObliviousExploration.FiveAsyncPhase
