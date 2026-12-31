module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
public import MobilityMatters.Survey.Gathering.Shared.DupBrStep
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisSight

@[expose] public section

/-!
# The *Compute* of `bhagatProg` in global coordinates

Hub task #1169 (part of #1164, #772), subtask: the step rule of the event runs of the program
`bhagatProg` in the generated model `crash_one_axis_opaque` (ASYNC events, one-axis frames,
non-rigid `δ = 1`, opaque points).  At every *Compute* of robot `i` holding the snapshot `cf`, the
robot starts moving to the non-rigid stop (minimum step `1`) on the way from its current position
to the destination `bdestB b` of its position and the positions of **all** robots in the
snapshot, for one of the two tie-breaks `b`.

Ingredients: the snapshot was taken at a *Look* of the same robot with the adversary's choice of
that time (so the frame meets `framesOkRun`, and the robot has not moved since); frame transport
`BhagatCrashOneAxisProgram.toGlobal_bdest`; the sight lemma (sibling subtask
`BhagatCrashOneAxisSight.bdestB_sight`: import it once it exists, or prove the needed fact here).
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisRule

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

/-- **One event keeps the snapshot invariant**: a robot holding a snapshot holds one taken with an
adversary's choice of the predicate `Q`, and its own entry is its current position (it has not
moved since its *Look*). -/
theorem br_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (Q : sys.Adv → Prop) (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (H : ∀ i a cf, s.phase i = .looked a cf → Q a ∧ (cf i).1 = (s.conf i).1.1)
    (hadv : Q adv) :
    ∀ i a cf, (s.run alg paths adv e).phase i = .looked a cf →
      Q a ∧ (cf i).1 = ((s.run alg paths adv e).conf i).1.1 := MobilityMatters.Survey.Gathering.Shared.DupBrStep.br_step Q s adv e H hadv

/-- **Run invariant**: a robot holding a snapshot took it with one of the adversary's choices of
the run, and its own entry of the snapshot is its current position. -/
theorem br_inv {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ (cf i).1 = ((r.state t).conf i).1.1 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    exact br_step (fun a => ∃ m, a = r.adv m) (r.state t) (r.adv t) (r.ev t) ih ⟨t, rfl⟩

/-- The positions an opaque robot sees, as a set: the images in its frame of its own position and
of the positions of the robots in sight. -/
theorem br_seen {k : ℕ} (V : MobilityMatters.Plane.Visibility)
    (sg : Config k → Fin k → Fin k → Prop) (F : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (sightPositions V sg F c i) =
      (insert (c i) ((sightRobots V sg c i).image c)).image F.toLocal := by
  apply Finset.ext
  intro x
  rw [Common.Multiplicity.observe_none_mem]
  simp only [sightPositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨c i, Or.inl rfl, rfl⟩
    · exact ⟨c j, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨y, (rfl | ⟨j, hj, rfl⟩), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, rfl⟩

/-- **What an opaque robot sees suffices**: the destination from its own position and the
positions of the robots in sight is the destination from all the positions. -/
theorem br_sight {k : ℕ} (c : Config k) (i : Fin k) (b : Bool) :
    bdestB b (c i) (insert (c i) ((sightRobots MobilityMatters.Plane.Visibility.unlimited
      (fun c i j => SeesOpaque c i j) c i).image c)) =
      bdestB b (c i) (Finset.univ.image c) := by
  apply BhagatCrashOneAxisSight.bdestB_sight c i _ b
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with hx | ⟨j, -, hx⟩
    · rw [hx]
      exact Finset.mem_image_of_mem c (Finset.mem_univ i)
    · rw [← hx]
      exact Finset.mem_image_of_mem c (Finset.mem_univ j)
  · intro j hj
    by_cases hji : j = i
    · rw [hji]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem c ?_)
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hji, trivial⟩, hj⟩

/-- **The destination of `bhagatProg`, in global coordinates**: in a frame of the one-axis
agreement, the destination computed from what an opaque robot sees is `bdestB b` of its position
and all the positions, for one tie-break `b`. -/
theorem br_move {k : ℕ} (adv : PlaneAdv k) (c : Config k) (i : Fin k)
    (h01 : (adv.frames i).R 0 1 = 0) (h11 : (adv.frames i).R 1 1 = 1) :
    ∃ b : Bool, (adv.frames i).toGlobal (bdest ((adv.frames i).toLocal (c i))
      (Common.Multiplicity.observe .none (sightPositions MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (adv.frames i) c i))) =
      bdestB b (c i) (Finset.univ.image c) := by
  obtain ⟨b, hb⟩ := toGlobal_bdest (adv.frames i) h01 h11 (c i)
    (insert (c i) ((sightRobots MobilityMatters.Plane.Visibility.unlimited
      (fun c i j => SeesOpaque c i j) c i).image c))
  exact ⟨b, by rw [br_seen, hb, br_sight]⟩

theorem compute_rule {k : ℕ} {F : Multiset P}
    (r : PlaneEventRun axes_crash_one_axis_opaque ((bhagatProg.run k).at F))
    (hfr : parts_crash_one_axis_opaque.framesOkRun axes_crash_one_axis_opaque
      ((bhagatProg.run k).at F) r.adv) :
    ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1) := by
  intro t i a cf hev hph
  obtain ⟨⟨m, hm⟩, hpos⟩ := br_inv r t i a cf hph
  obtain ⟨adv, rfl⟩ : ∃ adv : PlaneAdv k,
      (adv : (PlaneAlgo.system axes_crash_one_axis_opaque ((bhagatProg.run k).at F)).Adv) = a :=
    ⟨a, rfl⟩
  have hR : (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1 := by
    have h := hfr m i
    rw [← hm] at h
    exact mem_oneAxisFrames_similarity.1 h
  obtain ⟨b, hb⟩ := br_move adv (fun j => ((cf j).1 : P)) i hR.1 hR.2
  refine ⟨b, adv.travel i, ?_⟩
  have hp : r.posAt t i = (cf i).1 := hpos.symm
  rw [hp]
  show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  rw [hev]
  simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self]
  show Assemble.PlaneEvents.Phase.moving
      (sys := PlaneAlgo.system axes_crash_one_axis_opaque ((bhagatProg.run k).at F))
      (stopPoint (cf i).1 ((adv.frames i).toGlobal
        (bdest ((adv.frames i).toLocal (cf i).1) (Common.Multiplicity.observe .none
          (sightPositions MobilityMatters.Plane.Visibility.unlimited
            (fun c i j => SeesOpaque c i j) (adv.frames i) (fun j => ((cf j).1 : P)) i))))
        (adv.travel i) 1) = _
  exact congrArg (fun x => Assemble.PlaneEvents.Phase.moving
    (sys := PlaneAlgo.system axes_crash_one_axis_opaque ((bhagatProg.run k).at F))
    (stopPoint (cf i).1 x (adv.travel i) 1)) hb

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisRule
