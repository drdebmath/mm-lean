module

public import MobilityMatters.Survey.Gathering.LimitedCompassProgram
public import MobilityMatters.Survey.Gathering.LimitedCompassGeom

@[expose] public section

/-!
# The *Compute* of `flProg` in global coordinates (event runs of `model_limited_compass`)

Hub task #914 split, piece D.  At every *Compute* of robot `i` holding the snapshot `cf`, the robot
starts moving to `flDest` of its current position and the positions of **all** robots in the
snapshot.  Template: `BhagatCrashOneAxisRule.lean` (`br_step`, `br_inv`, `br_seen`, `br_move`,
`compute_rule`).  Ingredients: the snapshot was taken at a *Look* of the same robot with an
adversary's choice (`framesOkRun`: compass frames, `R = 1`, and scale 1 by the known unit), the
robot has not moved since; `toGlobal_flDest`; transparent `Visibility.limited 1`: the seen robots
are those within distance 1, so `flDest_far` drops the rest; `stopPoint_flDest`.

| Source | Lean name | Status |
| --- | --- | --- |
| Flocchini et al. (2005), §3 pp. 154–156 and Lemma 4.1 p. 157 | `compute_rule` | PROVED (event rule for minimum move distance `δ = V = 1`) |

`snapshot_step`, `snapshot_invariant`, `seen_positions` and `global_destination` are public helpers
shared with `LimitedCompassNonRigid` (one proof each); `Rows/LimitedCompassRigidTime` uses only
`seen_positions` and `global_destination`.
-/

namespace MobilityMatters.Survey.Gathering.LimitedCompassRule
open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.Models MobilityMatters.Survey.Gathering.LimitedCompassProgram

/-- A held snapshot satisfies the predicate on Look choices and records the holder's current
position. One event preserves both facts. -/
theorem snapshot_step {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (Q : sys.Adv → Prop) (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos)
    (H : ∀ i a cf, s.phase i = .looked a cf → Q a ∧ (cf i).1 = (s.conf i).1.1)
    (hadv : Q adv) :
    ∀ i a cf, (s.run alg paths adv e).phase i = .looked a cf →
      Q a ∧ (cf i).1 = ((s.run alg paths adv e).conf i).1.1 := by
  intro i a cf h
  cases e with
  | idle => exact H i a cf h
  | look j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
        exact ⟨hadv, rfl⟩
      · rw [Function.update_of_ne hij] at h
        exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
  | compute j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hij] at h
        obtain ⟨hq, he⟩ := H i a cf h
        exact ⟨hq, he.trans (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
          (Function.update_of_ne hij _ _).symm)⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
  | progress j q =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      split_ifs at h ⊢
      · try dsimp only at h ⊢
        have hij : i ≠ j := by
          rintro rfl
          rw [hj] at h
          cases h
        obtain ⟨hq, he⟩ := H i a cf h
        exact ⟨hq, he.trans (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
          (Function.update_of_ne hij _ _).symm)⟩
      · exact H i a cf h
  | arrive j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact H i a cf h
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hij] at h
        obtain ⟨hq, he⟩ := H i a cf h
        exact ⟨hq, he.trans (congrArg (fun x : (sys.Pos × sys.Light) × S => x.1.1)
          (Function.update_of_ne hij _ _).symm)⟩

theorem snapshot_invariant {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      (∃ m, a = r.adv m) ∧ (cf i).1 = ((r.state t).conf i).1.1 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    exact snapshot_step (fun a => ∃ m, a = r.adv m) (r.state t) (r.adv t) (r.ev t) ih ⟨t, rfl⟩

/-- The position view consists of the holder's point and the points within visibility range,
expressed in the frame of the Look. -/
theorem seen_positions {k : ℕ} (frame : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions (.limited 1) frame c i) =
      (insert (c i) ((visibleRobots (.limited 1) c i).image c)).image frame.toLocal := by
  apply Finset.ext
  intro x
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨c i, Or.inl rfl, rfl⟩
    · exact ⟨c j, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨y, (rfl | ⟨j, hj, rfl⟩), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, hj, rfl⟩

theorem global_destination {k : ℕ} (frame : Frame) (c : Config k) (i : Fin k)
    (hR : frame.R = 1) (hs : frame.scale = 1) :
    frame.toGlobal (flDest (frame.toLocal (c i))
      (Common.Multiplicity.observe .none (visiblePositions (.limited 1) frame c i))) =
      flDest (c i) (Finset.univ.image c) := by
  rw [seen_positions, toGlobal_flDest frame hR hs]
  apply LimitedCompassGeom.flDest_far
  intro x hd
  simp only [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, _, rfl⟩)
    · exact ⟨i, Finset.mem_univ i, rfl⟩
    · exact ⟨j, Finset.mem_univ j, rfl⟩
  · rintro ⟨j, _, rfl⟩
    by_cases hji : j = i
    · subst j
      exact Or.inl rfl
    · refine Or.inr ⟨j, ?_, rfl⟩
      have hdist : dist (c i) (c j) ≤ 1 := by rwa [dist_comm]
      simp only [visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hji, hdist⟩

theorem compute_rule {k : ℕ} {F : Multiset P}
    (r : PlaneEventRun axes_limited_compass ((flProg.run k).at F))
    (hfr : parts_limited_compass.framesOkRun axes_limited_compass
      ((flProg.run k).at F) r.adv) :
    ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      (r.state (t + 1)).phase i =
        .moving (flDest (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) := by
  intro t i a cf hev hph
  obtain ⟨⟨m, hm⟩, hpos⟩ := snapshot_invariant r t i a cf hph
  let adv : PlaneAdv k := a
  have hframe : (adv.frames i).similarity ∈ Common.Plane.compassFrames := by
    have h := (PlaneUnit.withUnit.left hfr) m i
    rw [← hm] at h
    exact h
  have hscale : (adv.frames i).scale = 1 := by
    have hall : ∀ t j, ((show PlaneAdv k from r.adv t).frames j).scale = 1 :=
      PlaneUnit.withUnit.holds hfr
    simpa only [adv, hm] using hall m i
  have hdest := global_destination (adv.frames i) (fun j => ((cf j).1 : P)) i
    (mem_compassFrames_similarity.mp hframe) hscale
  have hp : r.posAt t i = (cf i).1 := hpos.symm
  rw [hp]
  show ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = _
  rw [hev]
  simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self]
  show Assemble.PlaneEvents.Phase.moving
    (sys := PlaneAlgo.system axes_limited_compass ((flProg.run k).at F))
    (stopPoint (cf i).1 ((adv.frames i).toGlobal
      (flDest ((adv.frames i).toLocal (cf i).1) (Common.Multiplicity.observe .none
        (visiblePositions (.limited 1) (adv.frames i) (fun j => ((cf j).1 : P)) i))))
      (adv.travel i) 1) = _
  rw [hdest]
  exact congrArg (Assemble.PlaneEvents.Phase.moving
    (sys := PlaneAlgo.system axes_limited_compass ((flProg.run k).at F)))
    (LimitedCompassGeom.stopPoint_flDest (cf i).1
      (Finset.univ.image fun j => ((cf j).1 : P)) (adv.travel i))

end MobilityMatters.Survey.Gathering.LimitedCompassRule
