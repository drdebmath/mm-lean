module

public import MobilityMatters.Survey.Convergence.Goal
public import MobilityMatters.Formalization.Claims.Convergence.LimitedSsync
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous

@[expose] public section

/-!
# The model of the variant `limited-ssync` of the family `convergence`

Hand-written leaf model (hub task 370; contract of audit #189, items C3-C5) of
[Ando1999Convergence]: H. Ando, Y. Oasa, I. Suzuki, M. Yamashita, *Distributed memoryless point
convergence algorithm for mobile robots with limited visibility*, IEEE Transactions on Robotics
and Automation 15(5), 1999, pp. 818-828.  The model is `model_limited_ssync`.

**The model of the paper and its reading here.**

* p. 821, A1 "A robot is a point", A2 "Robots do not obstruct the view of other robots", A3
  "Collision of robots is ignored": `body = point`, `opacity = transparent`.  Under A2 a robot
  sees exactly the robots within distance `V` (p. 819, conditions 1-2): `visibility = limited`.
* p. 821, A4 "Each robot executes infinitely many phases", A5 "The time duration needed to
  complete a phase is negligibly small", so "a phase is regarded as an atomic instantaneous
  event"; two robots may "execute a phase simultaneously": `scheduler = ssync` (atomic rounds, a
  nonempty set of robots in every round, fair).
* A robot reaches the destination it computes (p. 819, action 3) and "sensor and control
  mechanisms are accurate" (p. 821, A6): `movement = rigid`, `faults = none`.  The bound on the
  length of a move (p. 819) is a condition the paper's algorithm meets; the model does not impose
  it.
* "memoryless" (p. 819): `memory = oblivious`.  The robots are homogeneous and share no
  coordinate system: `ids = anonymous`, `frames = none`.  The algorithm uses the set of the visible
  positions only: `multiplicity = none`.
* **`V` is known**: the algorithm keeps every visible robot in the disc of radius `V / 2` about
  the midpoint (p. 821, condition 2).  Distances are measured in units of `V`, so the
  visibility radius is `1`, and `unit = known`: the frames of the robots have scale `1`.  The
  adversary may still choose a new rotation, reflection and translation at every activation
  (engine finding PE-frames-per-activation), which is more than the paper lets it do.
* **Any start**: the algorithm "works correctly starting from any initial distribution" (p. 819).
  The team is any `n ≥ 2` (`GatherAny`); one robot is not an instance of the model.

**The goal.**  "A point convergence algorithm should then move all robots in each connected
component of this graph toward a single point" (p. 819), the graph being the mutual visibility
graph of the *initial* distribution; Theorem 1 (p. 822) states that the algorithm solves this
problem.  The goal is `GoalLimitedSsync 1` of `Survey/Convergence/Goal.lean`.  Two groups may have
the same limit point, since components may merge (p. 821).

**The goal from the time `T` on.**  Both tail readings of `Family.Goal.Meaning` receive the whole
run (`holdsRunFrom` the run, `holdsEvFrom` the positions from time `0`), so the initial
configuration is available there: the groups are those of the configuration at time `0`, and the
tail from `T` of each of them must converge (`GoalFrom`).  This holds for one `T` exactly when it
holds for every `T` (`goalFrom_iff`), so the time bound of the model is solvability; a numeric
time row over this model is not stated, as for the variant `async`.

| source | Lean name | status |
|---|---|---|
| [Ando1999Convergence] p. 821, A1-A6; pp. 820-821, `V` known | `axes_limited_ssync`, `parts_limited_ssync`, `model_limited_ssync` | DEFINED |
| the assumptions are the survey's | `model_limited_ssync_assumptions` | PROVED |
| p. 819, p. 822: every initial group converges to a point | `goalMeaning` (`holdsRun`, `holdsEv`) | DEFINED |
| the goal from `T` on, with the initial groups | `GoalFrom`, `goalMeaning` (`holdsRunFrom`, `holdsEvFrom`) | DEFINED |
| the goal from `T` on is the goal | `goalFrom_iff` | PROVED |
| Theorem 1 p. 822 (survey result) | `Ando1999Convergence_limited_ssync_0_at_model` | STATED ONLY |
| survey optimality, colours | `optimal_colours_limited_ssync_at_model` | STATED ONLY |
| sanity: an admitted world for every team `n ≥ 2` | `togetherWorld`, `admits_all` | PROVED |
| sanity: the idle program solves exactly the instances whose groups are points | `idle_solves_iff` | PROVED |
| sanity: a program that meets the goal | `idle_solves_together` | PROVED |
| sanity: idle robots at distance `1` fail | `idle_fails_near` | PROVED |
| sanity: two robots at any distance above `1` do not refute the goal | `idle_solves_far` | PROVED |
| sanity: point convergence (`Goal`) fails on that run | `far_not_goal` | PROVED |

[Ando1999Convergence]: https://doi.org/10.1109/70.795787
-/

namespace MobilityMatters.Survey.Convergence.LimitedSsyncModel

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions

noncomputable section

/-! ## The goal, with the groups of the initial configuration -/

/-- **The goal from the time `T` on**: every group of the visibility graph of the *initial*
configuration `c 0` converges to a point of its own along the tail of the run from `T`.  The
groups are not those of the configuration at time `T`, which may be larger. -/
def GoalFrom {n : ℕ} (V : ℝ) (c : ℕ → Config n) (T : ℕ) : Prop :=
  ∀ K : Finset (Fin n), K.Nonempty →
    (∀ i ∈ K, ∀ j ∈ K, SameGroup V (c 0) i j) →
    GroupConverges (fun t => c (T + t)) K

/-- A group converges along a tail of a run exactly when it converges along the run. -/
theorem groupConverges_tail_iff {n : ℕ} (c : ℕ → Config n) (K : Finset (Fin n)) (T : ℕ) :
    GroupConverges (fun t => c (T + t)) K ↔ GroupConverges c K := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun ε hε => ?_⟩
    obtain ⟨S, hS⟩ := hp ε hε
    refine ⟨T + S, fun t ht i hi => ?_⟩
    have h : dist (c (T + (t - T)) i) p < ε := hS (t - T) (by omega) i hi
    rwa [show T + (t - T) = t by omega] at h
  · rintro ⟨p, hp⟩
    refine ⟨p, fun ε hε => ?_⟩
    obtain ⟨S, hS⟩ := hp ε hε
    exact ⟨S, fun t ht i hi => hS (T + t) (by omega) i hi⟩

/-- **The goal from any time `T` on is the goal of the variant.** -/
theorem goalFrom_iff {n : ℕ} (V : ℝ) (c : ℕ → Config n) (T : ℕ) :
    GoalFrom V c T ↔ GoalLimitedSsync V c :=
  forall_congr' fun K => imp_congr_right fun _ => imp_congr_right fun _ =>
    groupConverges_tail_iff c K T

/-- **The per-group goal of the family `convergence`** at visibility radius `V`: any start, and
`GoalLimitedSsync V` on the positions of a round run or of an event run.  The variant is
failure-free, so the two readings of `ifNone` are the same goal. -/
def goalMeaning (V : ℝ) : Family.Goal.Meaning where
  start _ _ _ := True
  holdsRun F {_} {k} {_} e _ :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (GoalLimitedSsync V pos) (GoalLimitedSsync V pos)
  holdsRunFrom F {_} {k} {_} e _ T :=
    let pos : ℕ → Config k := fun t i => (e.conf t i).1.1
    F.ifNone (GoalFrom V pos T) (GoalFrom V pos T)
  holdsEv F {_} pos _ _ _ :=
    F.ifNone (GoalLimitedSsync V pos) (GoalLimitedSsync V pos)
  holdsEvFrom F {_} pos _ _ _ T :=
    F.ifNone (GoalFrom V pos T) (GoalFrom V pos T)

/-! ## The model -/

/-- The **axes** of the variant "Limited visibility, SSYNC, rigid moves": point robots, SSYNC,
rigid moves, transparent, no fault; visibility radius `1` (the unit of distance is `V`), and the
unit **known** ([Ando1999Convergence] pp. 820-821: the algorithm uses `V`).  The other axes have
their level-0 value. -/
def axes_limited_ssync : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .limited 1
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known

/-- The **goal record** of the variant: the family `convergence`, any team.  The per-group reading
is in `goalMeaning`, the goal field of `parts_limited_ssync`. -/
def goal_limited_ssync : PlaneGoal where
  family := .convergence
  reading := .goal
  measure := .rounds
  team := .any

/-- The **meanings of the assumptions** of the variant, and its per-group goal at radius `1`. -/
def parts_limited_ssync : Compose.Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.Ssync.meaning
  memory := Model.Memory.Oblivious.meaning
  frames := Model.Frames.None.meaning
  movement := Model.Movement.Rigid.meaning
  multiplicity := Model.Multiplicity.None.meaning
  visibility := Model.Visibility.Limited.meaning 1
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.None.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := goalMeaning 1

/-- The parts fit the type layer of the axes: the programs and the runs read the same light
access, state, multiplicity, visibility, movement, opacity and sight as the parts. -/
theorem parts_limited_ssync_fits : parts_limited_ssync.Fits axes_limited_ssync where
  access := rfl
  state := rfl
  level := rfl
  visibility := rfl
  movement := rfl
  opacity := rfl
  sight := fun _ _ _ => rfl

/-- The **model** of the variant "Limited visibility, SSYNC, rigid moves" of the family
`convergence` ([Ando1999Convergence]): see the module docstring.  The team is supplied by the
instance, and the program is uniform across teams. -/
def model_limited_ssync : Formalization.Model :=
  Compose.composeT axes_limited_ssync goal_limited_ssync parts_limited_ssync rfl

/-- The **assumptions** of the model are the ones the survey records for the variant. -/
theorem model_limited_ssync_assumptions :
    model_limited_ssync.assumptions = Claims.convergence.assumptions_limited_ssync := by
  decide

/-- The team belongs to the instance. -/
theorem model_limited_ssync_teamAt (u : model_limited_ssync.Algo)
    (w : model_limited_ssync.World) :
    model_limited_ssync.teamAt u w = model_limited_ssync.team w := rfl

/-! ## The survey's rows over the model (stated only) -/

/-- **[Ando1999Convergence] Theorem 1** (p. 822), the survey's result row over the model: some
program with `0` colours solves every instance.  STATED ONLY: the proof is a follow-up task. -/
def Ando1999Convergence_limited_ssync_0_at_model : Prop :=
  Claims.convergence.obligation_Ando1999Convergence_limited_ssync_0 model_limited_ssync
    model_limited_ssync_assumptions

/-- **The survey's optimality row for the colours**, over the model.  STATED ONLY: its upper half
is the result row. -/
def optimal_colours_limited_ssync_at_model : Prop :=
  Claims.convergence.obligation_optimal_colours_limited_ssync model_limited_ssync
    model_limited_ssync_assumptions

/-! ## The goal on a run that never moves -/

/-- Being in one visibility group is symmetric. -/
theorem sameGroup_symm {n : ℕ} {V : ℝ} {c : Config n} {i j : Fin n} (h : SameGroup V c i j) :
    SameGroup V c j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      change dist _ _ ≤ V
      rw [dist_comm]
      exact hbc

/-- **The goal on a run that never moves** holds exactly when every visibility group stands on one
point. -/
theorem goalLimitedSsync_const_iff {n : ℕ} (V : ℝ) (c : Config n) :
    GoalLimitedSsync V (fun _ => c) ↔ ∀ i j, SameGroup V c i j → c i = c j := by
  constructor
  · intro h i j hij
    have hK := h {i, j} ⟨i, by simp⟩ (by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact hij
      · exact sameGroup_symm hij
      · exact Relation.ReflTransGen.refl)
    obtain ⟨p, hp⟩ := hK
    by_contra hne
    have hd : 0 < dist (c i) (c j) := dist_pos.mpr hne
    obtain ⟨T, hT⟩ := hp _ (half_pos hd)
    have hi : dist (c i) p < dist (c i) (c j) / 2 := hT T le_rfl i (by simp)
    have hj : dist (c j) p < dist (c i) (c j) / 2 := hT T le_rfl j (by simp)
    have := dist_triangle_right (c i) (c j) p
    linarith
  · intro h K ⟨a, ha⟩ hK
    refine ⟨c a, fun ε hε => ⟨0, fun _ _ i hi => ?_⟩⟩
    change dist (c i) (c a) < ε
    rw [h i a (hK i hi a ha), dist_self]
    exact hε

/-! ## The idle program and its runs -/

/-- **The idle program**: every robot stays where it is. -/
def idleU : model_limited_ssync.Algo :=
  (⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_limited_ssync 0)),
    Parts.uniform_admissible parts_limited_ssync axes_limited_ssync goal_limited_ssync rfl _⟩ :
    UniformAlgo (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync)
      goal_limited_ssync)

/-- In a fault-free round run of the idle program no robot ever moves. -/
theorem idle_round_pos {k : ℕ}
    (e : PlaneRun axes_limited_ssync (idlePlaneAlgo axes_limited_ssync k)) (h : NoFaults e)
    (t : ℕ) (i : Fin k) : (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      by_cases hi : i ∈ e.sched t
      · rw [h t i, step_active_position _ _ _ _ _ hi]
        exact congrArg Prod.fst
          (Prod.ext (idlePlaneAlgo_stay axes_limited_ssync k (e.adv t)
            (fun j => (e.conf t j).1) i (e.conf t i).2) rfl :
            (_, (e.conf t i).1.2) = (e.conf t i).1)
      · rw [e.inactive_unchanged (h t i) hi]

/-- The fully synchronous run of an algorithm from the configuration `c₀`, every robot measuring
in the global frame. -/
def syncRun {k : ℕ} (alg : PlaneAlgo axes_limited_ssync k)
    (c₀ : Configuration (PlaneAlgo.system axes_limited_ssync alg)
      (planeState axes_limited_ssync.memory)) : PlaneRun axes_limited_ssync alg where
  conf t := Nat.rec c₀ (fun _ c => step (PlaneAlgo.system axes_limited_ssync alg)
    (PlaneAlgo.algorithm axes_limited_ssync alg) Set.univ (compassAdv k) c) t
  sched _ := Set.univ
  adv _ := compassAdv k

/-- **Every program has an admitted run on every instance** of the model: the fully synchronous
run in the global frame. -/
theorem syncRun_admitted {k : ℕ} (hk : 0 < k) (prog : PlaneProgram axes_limited_ssync k)
    (w : PlaneInstance k) :
    Admitted (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync) prog rfl w
      (syncRun (prog.at w.pattern)
        (PlaneInstance.initialConf axes_limited_ssync (prog.at w.pattern) rfl w)) := by
  refine ⟨rfl, ⟨fun _ => ⟨⟨0, hk⟩, Set.mem_univ _⟩, ?_⟩, ?_, fun _ _ => rfl⟩
  · intro i T
    exact ⟨T, le_rfl, Set.mem_univ i⟩
  · refine Parts.frames_of_one parts_limited_ssync ?_ (fun _ _ => rfl)
    intro t i
    exact Subgroup.mem_top _

/-- The uniform run of the idle program on a team the family allows is the idle algorithm. -/
theorem idle_uniformRun (k : ℕ) (hk : TeamOk goal_limited_ssync.team k) :
    uniformRun axes_limited_ssync goal_limited_ssync
      (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync)
      (parts_limited_ssync.admitsIdle axes_limited_ssync goal_limited_ssync rfl) idleU () k =
    ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes_limited_ssync k),
      parts_limited_ssync.admitsIdle axes_limited_ssync goal_limited_ssync rfl k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

/-- **What the idle program solves**: exactly the instances in which every visibility group of the
start stands on one point. -/
theorem idle_solves_iff (w : model_limited_ssync.World) :
    model_limited_ssync.Solves idleU w ↔
      ∀ i j, SameGroup 1 w.1.2.start i j → w.1.2.start i = w.1.2.start j := by
  change (compose axes_limited_ssync goal_limited_ssync parts_limited_ssync).Solves
    (uniformRun axes_limited_ssync goal_limited_ssync
      (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync)
      (parts_limited_ssync.admitsIdle axes_limited_ssync goal_limited_ssync rfl) idleU () w.1.1) w
    ↔ _
  rw [idle_uniformRun _ w.2.1, ← goalLimitedSsync_const_iff]
  have hne : ¬ (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync).events :=
    fun h => Model.Scheduler.Ssync.eventGuard_iff.mp h.1
  refine (solves_iff_runs _ hne _ w).trans ?_
  have hpos : ∀ e : PlaneRun axes_limited_ssync (idlePlaneAlgo axes_limited_ssync w.1.1),
      Admitted (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync)
        (PlaneProgram.ofAlgo (idlePlaneAlgo axes_limited_ssync w.1.1)) rfl w.1.2 e →
      (fun t i => (e.conf t i).1.1 : ℕ → Config w.1.1) = fun _ => w.1.2.start := by
    intro e he
    funext t i
    exact (idle_round_pos e he.2.2.2 t i).trans (congrArg (fun c => (c i).1.1) he.1)
  constructor
  · rintro ⟨-, hs⟩
    obtain ⟨e, he⟩ : ∃ e, Admitted
        (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync)
        (PlaneProgram.ofAlgo (idlePlaneAlgo axes_limited_ssync w.1.1)) rfl w.1.2 e :=
      ⟨_, syncRun_admitted (teamOk_pos w.2.1) _ w.1.2⟩
    have hg : GoalLimitedSsync 1 (fun t i => (e.conf t i).1.1 : ℕ → Config w.1.1) := hs rfl e he
    rwa [hpos e he] at hg
  · intro hg
    refine ⟨rfl, fun _ e he => ?_⟩
    change GoalLimitedSsync 1 (fun t i => (e.conf t i).1.1 : ℕ → Config w.1.1)
    rw [hpos e he]
    exact hg

/-! ## Sanity of the model -/

/-- Every program admits every instance (the team comes from the instance). -/
theorem admits_all (u : model_limited_ssync.Algo) (w : model_limited_ssync.World) :
    model_limited_ssync.admits u w :=
  composeT_admits parts_limited_ssync rfl u w

/-- The instance of `n ≥ 2` robots, all at the origin. -/
def togetherWorld (n : ℕ) (hn : 2 ≤ n) : model_limited_ssync.World :=
  ⟨⟨n, ⟨fun _ => origin, 0⟩⟩, ⟨hn, trivial, trivial⟩⟩

/-- The start of two robots at the origin and at the point `(d, 0)`. -/
def pairStart (d : ℝ) : Config 2 := ![!₂[0, 0], !₂[d, 0]]

/-- The two robots of `pairStart d` are at distance `|d|`. -/
theorem dist_pairStart (d : ℝ) : dist (pairStart d 0) (pairStart d 1) = |d| := by
  change dist (!₂[0, 0] : P) (!₂[d, 0] : P) = |d|
  rw [dist_planePoints, zero_sub, abs_neg]

/-- The instance of two robots at distance `|d|`. -/
def pairWorld (d : ℝ) : model_limited_ssync.World :=
  ⟨⟨2, ⟨pairStart d, 0⟩⟩, ⟨le_rfl, trivial, trivial⟩⟩

/-- **A program that meets the goal on an admitted world**: the idle program, on any number of
robots that start on one point. -/
theorem idle_solves_together (n : ℕ) (hn : 2 ≤ n) :
    model_limited_ssync.admits idleU (togetherWorld n hn) ∧
      model_limited_ssync.Solves idleU (togetherWorld n hn) :=
  ⟨admits_all _ _, (idle_solves_iff _).mpr fun _ _ _ => rfl⟩

/-- **A program that fails on an admitted world**: idle robots at distance `1` see each other, so
they are one group, and they stay apart. -/
theorem idle_fails_near :
    model_limited_ssync.admits idleU (pairWorld 1) ∧
      ¬ model_limited_ssync.Solves idleU (pairWorld 1) := by
  refine ⟨admits_all _ _, fun h => ?_⟩
  have hd : dist (pairStart 1 0) (pairStart 1 1) = 1 := by rw [dist_pairStart, abs_one]
  have h01 : pairStart 1 0 = pairStart 1 1 :=
    (idle_solves_iff (pairWorld 1)).mp h (0 : Fin 2) (1 : Fin 2)
      (Relation.ReflTransGen.single hd.le)
  rw [h01, dist_self] at hd
  exact zero_ne_one hd

/-- At distance above `1` each of two robots is a group of its own. -/
theorem sameGroup_pairStart_eq {d : ℝ} (hd : 1 < |d|) {i j : Fin 2}
    (h : SameGroup 1 (pairStart d) i j) : i = j := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
      refine ih.trans ?_
      have hbc' : dist (pairStart d b) (pairStart d c) ≤ 1 := hbc
      have h01 := dist_pairStart d
      fin_cases b <;> fin_cases c
      · rfl
      · exact absurd (h01 ▸ hbc') (not_le.mpr hd)
      · exact absurd (h01 ▸ dist_comm (pairStart d 1) (pairStart d 0) ▸ hbc') (not_le.mpr hd)
      · rfl

/-- **Two robots at distance above `1` do not refute the goal**: they are two groups, and the idle
program solves the instance. -/
theorem idle_solves_far {d : ℝ} (hd : 1 < |d|) :
    model_limited_ssync.admits idleU (pairWorld d) ∧
      model_limited_ssync.Solves idleU (pairWorld d) :=
  ⟨admits_all _ _, (idle_solves_iff _).mpr fun _ _ h =>
    congrArg (pairStart d) (sameGroup_pairStart_eq hd h)⟩

/-- On the same run the goal of the family (one limit point for all the robots) fails: the
per-group reading is needed. -/
theorem far_not_goal {d : ℝ} (hd : 1 < |d|) : ¬ Goal (fun _ => pairStart d) := by
  intro h
  obtain ⟨T, hT⟩ := goal_mutuallyClose h one_pos
  have h01 := hT T le_rfl 0 1
  rw [dist_pairStart] at h01
  exact absurd h01 (not_le.mpr hd)

end

end MobilityMatters.Survey.Convergence.LimitedSsyncModel
