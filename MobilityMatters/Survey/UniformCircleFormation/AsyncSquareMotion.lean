module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

@[expose] public section

/-!
# Segment motions with destinations fixed at Look

| Source | Lean statement | Status |
| --- | --- | --- |
| Mamino2016Square §2, generated plane event runs | `motionRun_of_eventRun` | PROVED |

The replay preserves the positions at every event and every completed cycle.
It uses the generated model's non-rigid distance of 1. The snapshot is centered
on the observing robot before applying the local rule.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.SquareMotion

open MobilityMatters.Assemble.Plane
open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
open MobilityMatters.Survey.UniformCircleFormation.Models

noncomputable def viewTarget (act : Finset P → P) (v : View .none) : P := by
  classical
  exact v.own + act (v.seen.image fun p => p - v.own)

noncomputable def worldTarget (act : Finset P → P) (F : Frame) (x : Config 4)
    (i : Fin 4) : P := by
  classical
  let own := F.toLocal (x i)
  exact F.toGlobal (own + act (Finset.univ.image fun j => F.toLocal (x j) - own))

structure MotionState where
  pos : Config 4
  pending : Fin 4 → Option P

/-- Book the stopped endpoint at Look, even if computing or moving starts later.
A completion is recorded only by Arrive. -/
inductive MotionStep (act : Finset P → P) :
    MotionState → Option (Fin 4) → MotionState → Prop
  | idle (s) : MotionStep act s none s
  | book (s) (i : Fin 4) (F : Frame) (τ : ℝ) (h : s.pending i = none) :
      MotionStep act s none
        { s with
          pending := Function.update s.pending i
            (some (stopPoint (s.pos i) (worldTarget act F s.pos i) τ 1)) }
  | progress (s) (i : Fin 4) (p q : P) (h : s.pending i = some p)
      (hq : q ∈ segment ℝ (s.pos i) p) :
      MotionStep act s none { s with pos := Function.update s.pos i q }
  | arrive (s) (i : Fin 4) (p : P) (h : s.pending i = some p) :
      MotionStep act s (some i)
        { pos := Function.update s.pos i p, pending := Function.update s.pending i none }

structure MotionRun (act : Finset P → P) where
  state : ℕ → MotionState
  completed : ℕ → Option (Fin 4)
  init : ∀ i, (state 0).pending i = none
  step : ∀ t, MotionStep act (state t) (completed t) (state (t + 1))

def MotionRun.pos {act : Finset P → P} (r : MotionRun act) (t : ℕ) : Config 4 :=
  (r.state t).pos

def MotionRun.Fair {act : Finset P → P} (r : MotionRun act) : Prop :=
  ∀ i T, ∃ t ≥ T, r.completed t = some i

private theorem squareReplaySupport (F : Frame) (x : Config 4) (i : Fin 4) :
    Common.Multiplicity.observe .none (visiblePositions .unlimited F x i) =
      Finset.univ.image (fun j => F.toLocal (x j)) := by
  classical
  ext p
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, -, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst j
      exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨hj, trivial⟩, rfl⟩

noncomputable abbrev squareReplaySystem (act : Finset P → P) :=
  PlaneAlgo.system axes_async (localAlgo 4 (viewTarget act))

noncomputable def squareReplayStop {L : Type} (act : Finset P → P)
    (a : PlaneAdv 4) (cf : Fin 4 → P × L) (i : Fin 4) : P :=
  stopPoint (cf i).1 (worldTarget act (a.frames i) (fun j => (cf j).1) i) (a.travel i) 1

private theorem squareReplayEndpoint (act : Finset P → P) (a : PlaneAdv 4)
    (cf : Fin 4 → P × (squareReplaySystem act).Light) (i : Fin 4)
    (st : planeState axes_async.memory) :
    (squareReplaySystem act).move a cf i
      ((PlaneAlgo.algorithm axes_async (localAlgo 4 (viewTarget act))).compute st
        ((squareReplaySystem act).look a cf i)).2.2 =
      squareReplayStop act a cf i := by
  classical
  let F := a.frames i
  let x : Config 4 := fun j => (cf j).1
  change stopPoint (x i) (F.toGlobal (F.toLocal (x i) +
    act ((Common.Multiplicity.observe .none (visiblePositions .unlimited F x i)).image
      (fun p => p - F.toLocal (x i))))) (a.travel i) 1 =
    stopPoint (x i) (worldTarget act F x i) (a.travel i) 1
  simp only [worldTarget, squareReplaySupport, Finset.image_image]
  rfl

open MobilityMatters.Assemble.PlaneEvents in
noncomputable def squareReplayState (act : Finset P → P)
    (s : EState (squareReplaySystem act) (planeState axes_async.memory)) : MotionState where
  pos i := (s.conf i).1.1
  pending i := by
    rcases s.phase i with _ | ⟨a, cf⟩ | p
    · exact none
    · exact some (squareReplayStop act a cf i)
    · exact some p

open MobilityMatters.Assemble.PlaneEvents in
def squareReplayCompleted (act : Finset P → P)
    (s : EState (squareReplaySystem act) (planeState axes_async.memory))
    (e : Ev 4 P) : Option (Fin 4) :=
  match e with
  | .arrive i => by
    rcases s.phase i with _ | ⟨_, _⟩ | _
    · exact none
    · exact none
    · exact some i
  | _ => none

private theorem squareReplayStateEq {s u : MotionState}
    (hp : ∀ i, s.pos i = u.pos i) (hm : ∀ i, s.pending i = u.pending i) :
    s = u := by
  cases s with
  | mk sp sm =>
    cases u with
    | mk up um =>
      have ep : sp = up := funext hp
      have em : sm = um := funext hm
      subst up
      subst um
      rfl

private theorem squareReplayUpdatePos {L S : Type} (c : Fin 4 → (P × L) × S)
    (i j : Fin 4) (v : (P × L) × S) :
    (Function.update c i v j).1.1 =
      Function.update (fun k => (c k).1.1) i v.1.1 j := by
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

private theorem squareReplayComputePos {L S : Type} (c : Fin 4 → (P × L) × S)
    (i j : Fin 4) (l : L) (st : S) :
    (Function.update c i (((c i).1.1, l), st) j).1.1 = (c j).1.1 := by
  rw [squareReplayUpdatePos]
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

open MobilityMatters.Assemble.PlaneEvents in
private theorem squareReplayStep (act : Finset P → P)
    (s : EState (squareReplaySystem act) (planeState axes_async.memory))
    (adv : PlaneAdv 4) (e : Ev 4 P) :
    MotionStep act (squareReplayState act s) (squareReplayCompleted act s e)
      (squareReplayState act (s.run
        (PlaneAlgo.algorithm axes_async (localAlgo 4 (viewTarget act)))
        (planePaths axes_async (localAlgo 4 (viewTarget act))) adv e)) := by
  classical
  cases e with
  | idle => exact MotionStep.idle _
  | look i =>
    change MotionStep act (squareReplayState act s) none _
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | p
    · have hnone : (squareReplayState act s).pending i = none := by
        simp [squareReplayState, hph]
      convert (MotionStep.book (act := act) (squareReplayState act s) i
        (adv.frames i) (adv.travel i) hnone) using 1
      apply squareReplayStateEq
      · intro j
        simp only [EState.run, hph, squareReplayState]
        rfl
      · intro j
        by_cases hj : j = i
        · subst j
          simp [EState.run, hph, squareReplayState, squareReplayStop, EState.seen]
        · simp [EState.run, hph, squareReplayState, Function.update_apply, hj]
    · simpa only [EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
    · simpa only [EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
  | compute i =>
    change MotionStep act (squareReplayState act s) none _
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | p
    · simpa only [EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
    · convert (MotionStep.idle (act := act) (squareReplayState act s)) using 1
      apply squareReplayStateEq
      · intro j
        simp only [EState.run, hph, squareReplayState]
        exact squareReplayComputePos s.conf i j _ _
      · intro j
        by_cases hj : j = i
        · subst j
          simp [EState.run, hph, squareReplayState]
          exact congrArg some (squareReplayEndpoint act a cf i (s.conf i).2)
        · simp [EState.run, hph, squareReplayState, Function.update_apply, hj]
    · simpa only [EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
  | progress i q =>
    change MotionStep act (squareReplayState act s) none _
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | p
    · simpa only [EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
    · simpa only [EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
    · simp only [EState.run, hph]
      split_ifs with hq
      · have hp : (squareReplayState act s).pending i = some p := by
          simp [squareReplayState, hph]
          rfl
        have hseg : q ∈ segment ℝ ((squareReplayState act s).pos i) p := hq
        convert (MotionStep.progress (act := act) (squareReplayState act s) i p q hp hseg)
          using 1
        apply squareReplayStateEq
        · intro j
          exact squareReplayUpdatePos s.conf i j _
        · intro j
          rfl
      · exact MotionStep.idle _
  | arrive i =>
    rcases hph : s.phase i with _ | ⟨a, cf⟩ | p
    · simpa only [squareReplayCompleted, EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
    · simpa only [squareReplayCompleted, EState.run, hph] using
        (MotionStep.idle (act := act) (squareReplayState act s))
    · simp only [squareReplayCompleted, EState.run, hph]
      have hp : (squareReplayState act s).pending i = some p := by
        simp [squareReplayState, hph]
        rfl
      convert (MotionStep.arrive (act := act) (squareReplayState act s) i p hp) using 1
      apply squareReplayStateEq
      · intro j
        exact squareReplayUpdatePos s.conf i j _
      · intro j
        by_cases hj : j = i <;> simp [squareReplayState, Function.update_apply, hj]

theorem motionRun_of_eventRun {act : Finset P → P}
    (r : PlaneEventRun axes_async (localAlgo 4 (viewTarget act))) :
    ∃ m : MotionRun act, m.pos = r.posAt ∧ (r.Fair → m.Fair) := by
  let m : MotionRun act :=
    { state := fun t => squareReplayState act (r.state t)
      completed := fun t => squareReplayCompleted act (r.state t) (r.ev t)
      init := by
        intro i
        simp [squareReplayState, Assemble.PlaneEvents.ERun.state]
      step := fun t => squareReplayStep act (r.state t) (r.adv t) (r.ev t) }
  refine ⟨m, rfl, ?_⟩
  intro hfair i T
  obtain ⟨t, ht, hev, p, hph⟩ := hfair i T
  refine ⟨t, ht, ?_⟩
  change squareReplayCompleted act (r.state t) (r.ev t) = some i
  simp [squareReplayCompleted, hev, hph]

end MobilityMatters.Survey.UniformCircleFormation.SquareMotion

