module

public import MobilityMatters.Assemble.Plane.Landmarks
public import MobilityMatters.Survey.PartitioningPlane.Goal

@[expose] public section

/-!
# The goal of the family `partitioning-plane` (variant `k-epf`)

The `n` robots, starting on distinct points, partition themselves into `k` groups of exactly
`n / k` robots, each group at its own **fixed point**, and stay there
(`Survey.PartitioningPlane.Goal`, the `k`-EPF problem of [Bhagat2021kCircle] §1 and §6 p. 22).
Hub task 724 (Step 2 of the contract approved on 4 Dec 2026).

**The fixed points.**  They are the **pattern** of the instance (`w.2.pattern`), a set: the start
condition asks for `Nodup`.  They are points of the global plane, "pre-fixed and visible to all
the robots like landmarks" ([Bhagat2021kCircle] §1 p. 1): a model of the family delivers them
with `Assemble/Plane/Landmarks.lean` (`composeLandmarkT`), which hands each robot, at every
*Look*, the fixed points in the frame of that *Look*.  The goal reads them in global
coordinates, as `Survey.PartitioningPlane.Goal` does (`points`).

**The start.**  `0 < |F|`, `|F| ∣ n` and `0 < n` ([Bhagat2021kCircle] §2 p. 4: `n = km`,
`m > 0`), with the fixed points distinct.  The distinct start of the robots ("placed at distinct
positions", §2 p. 4) is **not** stated here: it is the variant's start condition
`StartCondition.distinct` (`Assumptions/Model/Start.lean`, hub task 374), which guards this start
condition in the readings' `wellFormed` (coordinator ruling of 4 Dec 2026, condition 1); with it
an instance is a `Survey.PartitioningPlane.Instance` (`instanceOf`).  The class of Thm 4 p. 23
(not `C(0) ∈ I5` with `n / |F|` odd) is the instance class of the rows, not part of the start.

**The goal on a run.**  `Survey.PartitioningPlane.Goal (points pat)` on the positions of the
robots.  It already says that the robots *stay* (a configuration constant from some time on), so
the goal from the time `T` on is the same goal for every `T`.  The family has only fault-free
variants: the goal is read on all the robots whatever the faults meaning (it does not go through
`ifNone`, which is an arbitrary function of a faults meaning), so the bridge lemmas hold
unconditionally.

| source | Lean name | status |
|---|---|---|
| [Bhagat2021kCircle] §6 p. 22, `k`-EPF | `meaning` (`holdsRun`, `holdsEv`), `holdsEv_iff`, `holdsRun_iff` | PROVED |
| [Bhagat2021kCircle] §2 p. 4, `n = km`, `m > 0`, distinct fixed points | `meaning` (`start`) | DEFINED |
| [Bhagat2021kCircle] §2 p. 4, distinct start (with `StartCondition.distinct`) | `instanceOf`, `instanceOf_goal_iff` | PROVED |
| sanity: the idle program meets the goal on an admitted instance | `idle_landmark_solves`, `idle_landmark_meets` | PROVED |
| sanity: not every run meets the goal | `not_holdsEv_together` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.Assumptions.Family.Partitioning.Goal

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.PartitioningPlane (eastOne twoRobots trivialPoints trivialRun
  togetherRun)

noncomputable section

/-- The **fixed points** of an instance: the points of its pattern. -/
def points (pat : Multiset P) : Finset P := pat.toFinset

/-- With distinct fixed points, there are as many as the pattern has points. -/
theorem points_card {pat : Multiset P} (h : pat.Nodup) :
    (points pat).card = Multiset.card pat :=
  Multiset.toFinset_card_of_nodup h

/-- The **goal of the family `partitioning-plane`** on the positions of `n` robots, for the
pattern `pat` of the instance: `k`-EPF at the fixed points of `pat`. -/
def partition {n : ℕ} (pos : ℕ → Config n) (pat : Multiset P) : Prop :=
  Survey.PartitioningPlane.Goal (points pat) pos

/-- **The goal of the family `partitioning-plane`**, for the goal record `goal`. -/
def meaning (_goal : PlaneGoal) : Family.Goal.Meaning where
  start _ _ w := w.2.pattern.Nodup ∧ 0 < Multiset.card w.2.pattern ∧
    Multiset.card w.2.pattern ∣ w.1 ∧ 0 < w.1
  holdsRun _ {_} {k} {_} e pat :=
    partition (fun t i => (e.conf t i).1.1 : ℕ → Config k) pat
  holdsRunFrom _ {_} {k} {_} e pat _ :=
    partition (fun t i => (e.conf t i).1.1 : ℕ → Config k) pat
  holdsEv _ {_} pos _ _ pat := partition pos pat
  holdsEvFrom _ {_} pos _ _ pat _ := partition pos pat

/-! ## The bridge to the survey's goal -/

/-- **Bridge (event runs)**: the goal on the positions of an event run is
`Survey.PartitioningPlane.Goal` for the fixed points of the pattern. -/
theorem holdsEv_iff (g : PlaneGoal) (F : Model.Faults.Meaning) {k : ℕ} (pos : ℕ → Config k)
    (C : Set (Fin k)) (d : Fin k → ℕ) (pat : Multiset P) :
    (meaning g).holdsEv F pos C d pat ↔ Survey.PartitioningPlane.Goal pat.toFinset pos := Iff.rfl

/-- The goal from any time on is the goal. -/
theorem holdsEvFrom_iff (g : PlaneGoal) (F : Model.Faults.Meaning) {k : ℕ} (pos : ℕ → Config k)
    (C : Set (Fin k)) (d : Fin k → ℕ) (pat : Multiset P) (T : ℕ) :
    (meaning g).holdsEvFrom F pos C d pat T ↔ Survey.PartitioningPlane.Goal pat.toFinset pos :=
  Iff.rfl

/-- **Bridge (round runs)**: the goal on a round run is `Survey.PartitioningPlane.Goal` on its
positions. -/
theorem holdsRun_iff (g : PlaneGoal) (F : Model.Faults.Meaning) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (pat : Multiset P) :
    (meaning g).holdsRun F e pat ↔
      Survey.PartitioningPlane.Goal pat.toFinset (fun t i => (e.conf t i).1.1) := Iff.rfl

/-- The goal on a round run from any time on is the goal. -/
theorem holdsRunFrom_iff (g : PlaneGoal) (F : Model.Faults.Meaning) {axes : PlaneAxes} {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (pat : Multiset P) (T : ℕ) :
    (meaning g).holdsRunFrom F e pat T ↔
      Survey.PartitioningPlane.Goal pat.toFinset (fun t i => (e.conf t i).1.1) := Iff.rfl

/-- **The instance of the survey** of a world that meets the start condition, guarded by the
distinct start (`StartCondition.distinct`): the start of the world, the fixed points of its
pattern. -/
def instanceOf (g : PlaneGoal) (axes : PlaneAxes) (vis : Model.Visibility.Meaning)
    (w : PlaneWorld) (h : StartCondition.distinct.guard w.2.start ((meaning g).start axes vis w)) :
    Survey.PartitioningPlane.Instance w.1 where
  start := w.2.start
  points := points w.2.pattern
  hk := by rw [points_card h.2.1]; exact h.2.2.1
  divides := by rw [points_card h.2.1]; exact h.2.2.2.1
  hn := h.2.2.2.2
  distinct := h.1

/-- The instance of a world has the fixed points of the world's pattern. -/
theorem instanceOf_points (g : PlaneGoal) (axes : PlaneAxes) (vis : Model.Visibility.Meaning)
    (w : PlaneWorld) (h : StartCondition.distinct.guard w.2.start ((meaning g).start axes vis w)) :
    (instanceOf g axes vis w h).points = w.2.pattern.toFinset ∧
      (instanceOf g axes vis w h).points.card = Multiset.card w.2.pattern :=
  ⟨rfl, points_card h.2.1⟩

/-- **Bridge (instances)**: on the positions of a run from the start of the world, the goal is
the survey's goal of the instance of the world. -/
theorem instanceOf_goal_iff (g : PlaneGoal) (axes : PlaneAxes) (vis : Model.Visibility.Meaning)
    (w : PlaneWorld) (h : StartCondition.distinct.guard w.2.start ((meaning g).start axes vis w))
    (F : Model.Faults.Meaning) (pos : ℕ → Config w.1) (C : Set (Fin w.1)) (d : Fin w.1 → ℕ)
    (h0 : pos 0 = w.2.start) :
    (meaning g).holdsEv F pos C d w.2.pattern ↔ (instanceOf g axes vis w h).goal pos :=
  ⟨fun hg => ⟨h0, hg⟩, fun hg => hg.2⟩

/-! ## Sanity -/

/-- The two fixed points of the trivial instance of the survey, as a pattern. -/
def trivialPattern : Multiset P := Survey.PartitioningPlane.origin ::ₘ {eastOne}

theorem points_trivialPattern : points trivialPattern = trivialPoints := by
  ext x
  simp [points, trivialPattern, trivialPoints]

/-- The **trivial world**: two robots on the two fixed points. -/
def trivialWorld : PlaneWorld := ⟨2, ⟨twoRobots, trivialPattern⟩⟩

/-- The trivial world meets the start condition, and its start is distinct. -/
theorem start_trivial (g : PlaneGoal) (axes : PlaneAxes) (vis : Model.Visibility.Meaning) :
    StartCondition.distinct.guard trivialWorld.2.start ((meaning g).start axes vis trivialWorld) :=
  ⟨Survey.PartitioningPlane.twoRobots_injective,
    Multiset.nodup_cons.2 ⟨by simp [Survey.PartitioningPlane.origin_ne_eastOne],
      Multiset.nodup_singleton _⟩, by simp [trivialPattern, trivialWorld],
      by simp [trivialPattern, trivialWorld], by simp [trivialWorld]⟩

/-- **The goal reading can be met**: the robots of the trivial world standing still. -/
theorem holdsEv_trivial (g : PlaneGoal) (F : Model.Faults.Meaning) (C : Set (Fin 2))
    (d : Fin 2 → ℕ) : (meaning g).holdsEv F trivialRun C d trivialPattern := by
  show Survey.PartitioningPlane.Goal (points trivialPattern) trivialRun
  rw [points_trivialPattern]
  exact Survey.PartitioningPlane.goal_trivial

/-- **The goal reading is not trivial**: two robots standing together at the origin never meet
it. -/
theorem not_holdsEv_together (g : PlaneGoal) (F : Model.Faults.Meaning) (C : Set (Fin 2))
    (d : Fin 2 → ℕ) : ¬ (meaning g).holdsEv F togetherRun C d trivialPattern := by
  show ¬ Survey.PartitioningPlane.Goal (points trivialPattern) togetherRun
  rw [points_trivialPattern]
  exact Survey.PartitioningPlane.not_goal_togetherRun

/-- **Engine sanity (solves)**: on the trivial world, the idle program meets the goal in every
admitted landmark event run of every parts with this goal. -/
theorem idle_landmark_solves (X : Parts) (axes : PlaneAxes) (g : PlaneGoal)
    (hX : X.goal = meaning g) :
    (X.landmarkEvents axes).solves 2 (PlaneProgram.ofAlgo (idlePlaneAlgo axes 2)) trivialWorld := by
  intro h r d hadm
  have hpos : r.posAt = trivialRun := by
    funext t i
    rw [LandmarkEventRun.idle_pos r t i]
    show ((r.c₀ i).1.1 : P) = twoRobots i
    rw [hadm.1]
    rfl
  show X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt trivialPattern
  rw [hX, hpos]
  exact holdsEv_trivial g _ _ _

/-- **Engine sanity (meets)**: on the trivial world, the idle program has an admitted landmark
event run, and it meets the goal. -/
theorem idle_landmark_meets (X : Parts) (axes : PlaneAxes) (g : PlaneGoal)
    (hX : X.goal = meaning g) :
    (X.landmarkEvents axes).meets 2 (PlaneProgram.ofAlgo (idlePlaneAlgo axes 2)) trivialWorld := by
  obtain ⟨r, d, hadm, -⟩ := X.exists_landmark_idle_run axes trivialWorld rfl
  exact ⟨rfl, r, d, hadm, idle_landmark_solves X axes g hX rfl r d hadm⟩

/-- **Engine sanity (not every program)**: no program meets the goal on the trivial world in a run
whose robots stand together at the origin. -/
theorem not_landmark_together (X : Parts) (axes : PlaneAxes) (g : PlaneGoal)
    (hX : X.goal = meaning g) (prog : PlaneProgram axes 2)
    (r : LandmarkEventRun axes prog trivialPattern) (d : LandmarkEventCrash r)
    (htog : r.posAt = togetherRun) :
    ¬ X.goal.holdsEv X.faults r.posAt d.crashed d.crashAt trivialWorld.2.pattern := by
  rw [hX, htog]
  exact not_holdsEv_together g _ _ _

end

end MobilityMatters.Assemble.Plane.Assumptions.Family.Partitioning.Goal
