module

public import MobilityMatters.Plane.LCM
public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The distance-based defected view (hub task 815)

The runtime of the **distance-based `(N, K)`-defected model** of [Kim2023Gathering]
(OPODIS 2022, LIPIcs 253:14), Def. 1 and Section 2 (pp. 14:3-14:5), read as in the source
contract of hub task #854 (approved 8 Dec 2026). The plane engine's Look shows every robot in
sight (`sightPositions`); this file adds the defected Look as a family runtime, reused by the
generated model `Survey/Gathering/Models/DefectedDistanceFsync.lean`.

* Robots: `n` identical oblivious point robots, co-location allowed (p. 14:3 "We allow two or
  more robots to occupy the same point"); starts are arbitrary (Def. 2, p. 14:5).
* Look (`DistanceView`, `observe`): robot `i` sees its own point, whether another robot shares it
  (`accompanied`), and the points of `min K m` robots off its point (`m` the number of such
  robots), chosen among the closest ones; ties are broken by the adversary, per robot and per
  round (p. 14:4). Weak multiplicity is counted among the seen robots only (Def. 1).
* Frames: a similarity per robot and per round (reflections allowed), origin at the robot;
  re-chosen every round (engine finding D1, hub task 322: upper rows are in a model with more
  adversary choices than the source's fixed frames; impossibilities are weaker).
* Compute/Move: a program is a map `Obs → P` (local destination), no colours; FSYNC rigid
  rounds (`RoundStep`), every robot moves to its destination.
* Goal (Def. 2): eventually all robots are at one point and no robot moves (`GatheredFrom`);
  `Solves` quantifies over every adversarial run; time = rounds (`GathersWithin`), uniform over
  runs. `someRun_isRun` shows runs exist, so `Solves` is not vacuous.

| item | Lean | status |
|---|---|---|
| Def. 1 distance-based view | `DistanceView`, `observe` | definition |
| runs exist | `exists_distanceView`, `someRun_isRun` | PROVED |
| model builder | `defectedModel` | definition |
-/

namespace MobilityMatters.Survey.Gathering.DefectedView

open MobilityMatters.Plane
open MobilityMatters.Formalization

noncomputable section
open Classical

/-- A configuration of `n` robots: the point of the plane each robot occupies. -/
abbrev Config (n : ℕ) := Fin n → P

/-- The robots that are **off the point of robot `i`**: those at a point other than `c i`.
The defected Look chooses the robots it shows among these (Def. 1). -/
def offRobots {n : ℕ} (c : Config n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => c j ≠ c i)

/-- **The distance-based defected view** (Def. 1, p. 14:4): `S` is a set of robots off the
point of `i`, of size `min K m` (`m` the number of such robots), and no robot left out is
closer to `i` than a robot shown. Ties between equally close robots are left to the adversary,
which picks `S` per robot and per round. -/
structure DistanceView {n : ℕ} (K : ℕ) (c : Config n) (i : Fin n) (S : Finset (Fin n)) :
    Prop where
  /-- only robots off the point of `i` are shown -/
  sub : S ⊆ offRobots c i
  /-- exactly `min K m` robots are shown -/
  card : S.card = min K (offRobots c i).card
  /-- a shown robot is at least as close to `i` as every robot left out -/
  closest : ∀ j ∈ S, ∀ l ∈ offRobots c i, l ∉ S → dist (c i) (c j) ≤ dist (c i) (c l)

/-- What a robot observes in a defected Look: whether another robot shares its point, and the
shown points in its local coordinates, each marked by weak multiplicity among the shown robots. -/
structure Obs where
  /-- another robot is at the observer's own point -/
  accompanied : Bool
  /-- the shown points (local coordinates), each with whether two or more shown robots occupy it -/
  seen : Finset (P × Bool)

/-- The observation of robot `i` in frame `F` when the adversary shows the robots `S`: the
`accompanied` flag reads all robots, while the points and their multiplicity marks are read on
`S` only. -/
def observe {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) (S : Finset (Fin n)) : Obs where
  accompanied := decide (∃ j, j ≠ i ∧ c j = c i)
  seen := S.image (fun j => (F.toLocal (c j), decide (1 < (S.filter (fun l => c l = c j)).card)))

/-- An oblivious program: the local destination computed from an observation (no colours). -/
abbrev Program := Obs → P

/-- **One FSYNC rigid round**: the adversary chooses, for every robot, a frame centred at the
robot and a distance-based view `S i`; every robot moves to the global point of its
program's local destination. -/
def RoundStep {n : ℕ} (K : ℕ) (alg : Program) (c c' : Config n) : Prop :=
  ∃ (F : Fin n → Frame) (S : Fin n → Finset (Fin n)),
    (∀ i, (F i).origin = c i) ∧ (∀ i, DistanceView K c i (S i)) ∧
    ∀ i, c' i = (F i).toGlobal (alg (observe (F i) c i (S i)))

/-- A run of the program from `start`: it begins at `start` and every round is a `RoundStep`. -/
def IsRun {n : ℕ} (K : ℕ) (alg : Program) (start : Config n) (pos : ℕ → Config n) : Prop :=
  pos 0 = start ∧ ∀ t, RoundStep K alg (pos t) (pos (t + 1))

/-- All robots are at one point. -/
def Gathered {n : ℕ} (c : Config n) : Prop := ∀ i j, c i = c j

/-- The run is gathered at round `T` and does not change from round `T` on (Def. 2). -/
def GatheredFrom {n : ℕ} (pos : ℕ → Config n) (T : ℕ) : Prop :=
  Gathered (pos T) ∧ ∀ t, T ≤ t → pos t = pos T

/-- Every run from `start` is gathered and still from round `T` on: the uniform time bound. -/
def GathersWithin {n : ℕ} (K : ℕ) (alg : Program) (start : Config n) (T : ℕ) : Prop :=
  ∀ pos, IsRun K alg start pos → GatheredFrom pos T

/-- Every run from `start` eventually gathers and stays still (Def. 2); the round may depend
on the run. -/
def Gathers {n : ℕ} (K : ℕ) (alg : Program) (start : Config n) : Prop :=
  ∀ pos, IsRun K alg start pos → ∃ T, GatheredFrom pos T

/-- An instance: a team size `n` and an arbitrary start configuration (Def. 2). -/
structure World where
  n : ℕ
  start : Config n

/-- The **model builder** of the distance-based defected variants: an algorithm is a `Program`,
an instance a `World`; it solves the instance when it `Gathers`, the team and size are `n`,
the time is the least uniform round bound, and instances with fewer than `minTeam` robots
are not admitted. `K` gives the view size for each team size. -/
def defectedModel (assumptions : Assumptions) (K : ℕ → ℕ) (minTeam : ℕ) : Model where
  assumptions := assumptions
  World := World
  Algo := Program
  goal alg w := Gathers (K w.n) alg w.start
  Solves alg w := Gathers (K w.n) alg w.start
  team w := w.n
  size w := w.n
  edges _ := 0
  degree _ := 0
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time alg w := sInf {T | GathersWithin (K w.n) alg w.start T}
  admits _ w := minTeam ≤ w.n
  timeBounded alg w := ∃ T, GathersWithin (K w.n) alg w.start T
  teamAt _ w := w.n

/-- The local origin of a frame denotes the frame's global origin. With frames centred at the
robot (`RoundStep`), a program that returns `0` keeps the robot where it is
(used by `roundStep_stay`). -/
theorem toGlobal_zero (F : Frame) : F.toGlobal 0 = F.origin := by
  simp [Frame.toGlobal]

/-- The frame with the global axes and unit, centred at `p`: the frame `exists_roundStep`
gives every robot. -/
def frameAt (p : P) : Frame := { compassFrame with origin := p }

/-- **A distance-based view always exists**: some set of `min K m` robots off the point of `i`
is closest. Proof: take such a set with the least sum of distances to `i`; swapping in a
closer robot would lower the sum. -/
theorem exists_distanceView {n : ℕ} (K : ℕ) (c : Config n) (i : Fin n) :
    ∃ S, DistanceView K c i S := by
  set off := offRobots c i
  set m := min K off.card
  have hne : (off.powersetCard m).Nonempty := Finset.powersetCard_nonempty.2 (min_le_right _ _)
  obtain ⟨S, hS, hmin⟩ :=
    (off.powersetCard m).exists_min_image (fun S => ∑ j ∈ S, dist (c i) (c j)) hne
  rw [Finset.mem_powersetCard] at hS
  refine ⟨S, hS.1, hS.2, ?_⟩
  intro j hj l hl hlS
  by_contra hlt
  rw [not_le] at hlt
  have hlE : l ∉ S.erase j := fun h => hlS (Finset.mem_of_mem_erase h)
  have hS' : insert l (S.erase j) ∈ off.powersetCard m := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset hl ((Finset.erase_subset _ _).trans hS.1), ?_⟩
    rw [Finset.card_insert_of_notMem hlE, Finset.card_erase_of_mem hj, ← hS.2]
    have := Finset.card_pos.2 ⟨j, hj⟩
    omega
  have h1 := hmin _ hS'
  have h2 : ∑ x ∈ insert l (S.erase j), dist (c i) (c x) =
      dist (c i) (c l) + ∑ x ∈ S.erase j, dist (c i) (c x) := Finset.sum_insert hlE
  have h3 := Finset.add_sum_erase S (fun x => dist (c i) (c x)) hj
  linarith

/-- **Every configuration has a next round**: with the frames `frameAt` and views from
`exists_distanceView`, every program makes a `RoundStep`. -/
theorem exists_roundStep {n : ℕ} (K : ℕ) (alg : Program) (c : Config n) :
    ∃ c', RoundStep K alg c c' := by
  choose S hS using fun i => exists_distanceView K c i
  exact ⟨fun i => (frameAt (c i)).toGlobal (alg (observe (frameAt (c i)) c i (S i))),
    fun i => frameAt (c i), S, fun _ => rfl, hS, fun _ => rfl⟩

/-- A run of the program from `start`, built round by round from `exists_roundStep`. -/
def someRun {n : ℕ} (K : ℕ) (alg : Program) (start : Config n) : ℕ → Config n
  | 0 => start
  | t + 1 => Classical.choose (exists_roundStep K alg (someRun K alg start t))

/-- **Runs exist**: `someRun` is a run, so `Gathers` and `GathersWithin` do not hold vacuously. -/
theorem someRun_isRun {n : ℕ} (K : ℕ) (alg : Program) (start : Config n) :
    IsRun K alg start (someRun K alg start) :=
  ⟨rfl, fun t => Classical.choose_spec (exists_roundStep K alg (someRun K alg start t))⟩

/-- A program whose destination is always the local origin `0` leaves every robot in place
for one round, whatever frames and views the adversary chooses. -/
theorem roundStep_stay {n K : ℕ} {alg : Program} {c c' : Config n} (hz : ∀ o, alg o = 0)
    (h : RoundStep K alg c c') : c' = c := by
  obtain ⟨F, S, hF, -, hn⟩ := h
  funext i
  rw [hn i, hz, toGlobal_zero, hF]

/-- In every run of a program whose destination is always `0`, the robots stay at `start`
forever (the idle program never moves). -/
theorem isRun_stay {n K : ℕ} {alg : Program} {start : Config n} {pos : ℕ → Config n}
    (hz : ∀ o, alg o = 0) (h : IsRun K alg start pos) (t : ℕ) : pos t = start := by
  induction t with
  | zero => exact h.1
  | succ t ih => exact (roundStep_stay hz (h.2 t)).trans ih

/-- If another robot shares the point of `i`, the observation's `accompanied` flag is `true`. -/
theorem observe_accompanied_true {n : ℕ} {F : Frame} {c : Config n} {i : Fin n}
    {S : Finset (Fin n)} (h : ∃ j, j ≠ i ∧ c j = c i) : (observe F c i S).accompanied = true := by
  simp only [observe, decide_eq_true_eq]
  exact h

/-- If no other robot shares the point of `i`, the observation's `accompanied` flag is `false`. -/
theorem observe_accompanied_false {n : ℕ} {F : Frame} {c : Config n} {i : Fin n}
    {S : Finset (Fin n)} (h : ¬ ∃ j, j ≠ i ∧ c j = c i) :
    (observe F c i S).accompanied = false := by
  simp only [observe, decide_eq_false_iff_not]
  exact h

/-- The points of an observation, multiplicity marks dropped, are the local coordinates of the
shown robots. -/
theorem observe_seen_fst {n : ℕ} (F : Frame) (c : Config n) (i : Fin n) (S : Finset (Fin n)) :
    (observe F c i S).seen.image Prod.fst = S.image (fun j => F.toLocal (c j)) := by
  simp only [observe, Finset.image_image]
  rfl

end

end MobilityMatters.Survey.Gathering.DefectedView

