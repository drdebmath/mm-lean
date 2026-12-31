module

public import MobilityMatters.Common.Goals
public import MobilityMatters.Common.Memory
public import MobilityMatters.Common.Multiplicity
public import MobilityMatters.Common.Round
public import MobilityMatters.Common.Schedule
public import MobilityMatters.Formalization.TeamFromInstance
public import MobilityMatters.Plane.Robots
public import MobilityMatters.Specs.Plane
public import MobilityMatters.Common.Measures

@[expose] public section

/-!
**How to read "PENDING" in this file.**  The notes below were written together with the
goal of the family, before its models.  An entry marked PENDING was missing at that
time and may exist now.  The current models of the family are in
`MobilityMatters/Survey/Convergence/Models.lean`.
-/

/-!
# Convergence: the goal of the family, and its measures

The survey's family `convergence` (`data/problems/convergence.json`) is the family of
**mobile robots in the plane** that must get **arbitrarily close** to one another.
The survey's statement is: "$n$ robots start at arbitrary points.  For every
$\varepsilon > 0$ there must be a time after which all robots stay within distance
$\varepsilon$ of each other (equivalently, of a common limit point).  Robots never
need to coincide."  Convergence was introduced together with **gathering** as its
relaxation ([Suzuki1999Formation]); it is the task of the *flock* that squeezes ever
closer together without ever landing on one spot.

The **robots** are points of the plane, they are **identical**, **silent** and
**oblivious** (nothing survives from one **Look–Compute–Move** cycle to the next), each
of them has its own **local coordinate system**, and the **scheduler** decides when
each robot is **activated**.  The two classic algorithms of the family are

* the **centre of gravity**: every robot computes the average of the positions it sees
  and moves towards it; the convex hull of the robots never grows, and in ASYNC it
  shrinks to a point ([Cohen2005Gravitational]);
* the **smallest enclosing circle** of the visible robots, with the "stay within
  $V/2$ of the midpoint" rule that keeps the neighbours together: with limited
  visibility the robots fall apart into **groups**, and each group converges to a point
  of its own ([Ando1999Convergence], Theorem 1).

This file gives the **goal** of the family, once, its **measures**, once, and its
**defaults**, once.  It is built on

* `MobilityMatters.Common.Goals`, the temporal vocabulary shared by every model
  (`FirstTime`, the time of first success, on which the time measure of the family is
  built);
* `MobilityMatters.Common.Round`, the Look–Compute–Move engine, whose executions are
  the runs the goal is stated about;
* the **spec predicate** of the family, `Specs.Converges`
  (`MobilityMatters/Specs/Plane.lean`, tagged `-- problem: convergence`), which is
  reused rather than restated.

## The goals

The family has one goal, read in three ways, one per **variant** of the family:

| goal | statement | Lean |
|---|---|---|
| convergence | the robots get arbitrarily close to one common limit point | `Goal` (= `Specs.Converges`) |
| convergence, unlimited visibility and ASYNC | the same | `GoalAsync` |
| convergence, limited visibility and ASYNC | the same | `GoalLimitedAsync` |
| convergence, limited visibility and SSYNC | every **group** of the visibility graph converges to a point of its own | `GoalLimitedSsync` |

The first three coincide: what changes from one variant to the next is what the robots
*may do* (what they see, when they are activated, how far they move), not what they
*must achieve* (`goals_agree`).  The fourth is the reading of the survey's variant
"Limited visibility, SSYNC, rigid moves", whose summary reads: "With limited
visibility, semi-synchronous oblivious robots whose moves reach their computed
destination converge within each connected component of the visibility graph"
([Ando1999Convergence], Theorem 1).  Point convergence implies it
(`goal_imp_goalLimitedSsync`), and it implies point convergence when the visibility
graph of the initial configuration is connected (`goalLimitedSsync_imp_goal`).

## The measures

* **Time**: "rounds (FSYNC, SSYNC) or epochs (ASYNC) until the task is done; 'finite'
  when only solvability is known" (`convergence.json`, `measures`).  A converging run
  is never *done*: the task is done only **to accuracy $\varepsilon$**.  The round
  measure is therefore the first round in which the robots are within $\varepsilon$ of
  each other (`ClosingTime`), or the first round in which they are within
  $\varepsilon$ of their limit point (`ConvergenceTime`).  The **epoch** measure of the
  asynchronous scheduler is `MobilityMatters/Survey/Convergence/AsyncTime.lean` (hub
  task 166): `epochsTo r ε`, the epochs until the robots stay within `ε` of each other,
  and `EpochBound` over the model `model_async`.  It is not wired into the generated
  model, whose own time column is uninformative (the goal from time `T` on is the
  convergence of the tail).
* **Colours**: "colours of the light per robot (0 for oblivious robots)".  It is the
  measure `colours` of `MobilityMatters/Common/Memory.lean` (the cardinality of the
  light type); every variant of the family is **oblivious**, so the survey records
  "0 colours" for all of them.

## The variants of the family, and the Lean component of each assumption

The second column is what the survey's data records for the variant
(`data/problems/convergence.json`); the axes the variant does not mention take the
value of the **defaults** below.  The JSON records only the axes that a variant fixes:
the **scheduler** of the variant `async`, and the **visibility** of the variants
`limited-ssync` and `limited-async`, come from the *title* of the variant and from the
paper it cites.  The **scheduler** of the variant `limited-async` is **not** full ASYNC:
its sources assume **bounded asynchrony**.  [Katreniak2011Convergence] (p. 128) assumes
a "k-bounded" scheduler ("from the moment one robot observes the current situation to
the moment it finishes its movement, no other robot performs more than k starts of the
full activation cycles"), and its Theorem 7 (p. 135) is for `k = 1`;
[Kirkpatrick2024Separating] (§2.3.1, arXiv p. 10) assumes k-ASYNC for any fixed `k`, and
asks in §8 (Question 2, arXiv p. 37) whether full ASYNC can be solved, an **open**
question.  The plane engine has no bounded-asynchrony scheduler (engine finding PE5,
hub task 189): the variant's assumption list omits the scheduler, which the engine reads
as its level-0 value, full ASYNC; so the result rows of `limited-async` are recorded
NOT STATED until a k-ASYNC scheduler exists.  Both sources also assume a **connected
start**: "with the initial visibility graph being connected" ([Katreniak2011Convergence],
p. 128), "starting from an arbitrary connected configuration"
([Kirkpatrick2024Separating], §2.4, arXiv p. 10); the family's start condition (`True`)
does not record it, and with a disconnected start the goal `GoalLimitedAsync` fails for
every algorithm.  The variant `limited-ssync` assumes the visibility radius **`V`
known** ([Ando1999Convergence], p. 820-821: each move keeps every visible robot within
`V/2` of the midpoint), the survey's "$V$ known".  The last column gives, for every axis, the Lean
component that realises the value: an existing definition of `Common`, `Plane` or
`Specs`, or PENDING with the layer file it will come from.  The parameters that a
component needs are written next to it: `Plane.SeesLimited` needs the visibility
radius `V`, and `Plane.NonRigidMove` needs the minimum move `δ > 0`.

| variant | assumptions recorded by the survey | Lean components |
|---|---|---|
| `async` (the **standard** variant) | body=point; visibility=unlimited; opacity=transparent; faults=none | goal `GoalAsync`; body=point→`Plane.PointConfig`; visibility=unlimited→`Plane.SeesUnlimited`; opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=async→`Schedule.IsAsync`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=strong (fixed by the source, [Cohen2005Gravitational] p. 1518, **not recorded** by the survey); algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; the **model** → `model_async`, `MobilityMatters/Survey/Convergence/Models/Async.lean` (generated, hub task 123) |
| `limited-ssync` | opacity=transparent; faults=none; scheduler=ssync; body=point; movement=rigid | goal `GoalLimitedSsync`; body=point→`Plane.PointConfig`; visibility=limited→`Plane.SeesLimited` (V); opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=ssync→`Schedule.IsSSync`; movement=rigid→`Plane.RigidMove`; memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; unit=**known** (`V` known, [Ando1999Convergence] p. 820-821); the **model** → **PENDING** `MobilityMatters/Survey/Convergence/Models/LimitedSsync.lean`, to be generated with the per-group goal `GoalLimitedSsync` and the unit known |
| `limited-async` | opacity=transparent; faults=none; body=point | goal `GoalLimitedAsync`; start=**connected** visibility graph (sources; **PENDING** in the engine); body=point→`Plane.PointConfig`; visibility=limited→`Plane.SeesLimited` (V); opacity=transparent→`Plane.SeesTransparent`; faults=none→`Plane.PlaneNoFaults`; scheduler=**k-ASYNC** (sources; **PENDING**: the engine has none, and its level-0 reading async→`Schedule.IsAsync` is full ASYNC, the open case); memory=oblivious→`Plane.OBLOT`; frames=none→`Plane.NoAgreement`; movement=non-rigid→`Plane.NonRigidMove` (δ); multiplicity=none→`Common.Multiplicity.none`; algorithm=deterministic→`Plane.DeterministicCompute`; ids=anonymous→`Plane.AnonymousRobots`; the **model** → **PENDING** `MobilityMatters/Survey/Convergence/Models/LimitedAsync.lean`, to be generated once a k-ASYNC scheduler and a connected start exist |

Components of the family that are still missing are marked **PENDING**: the models of
the variants `limited-ssync` and `limited-async` (with the engine's k-ASYNC scheduler,
connected start and per-group goal that they need, above), and

* the **converse** of `goal_mutuallyClose`: the survey's statement reads "all robots
  stay within distance $\varepsilon$ of each other (equivalently, of a common limit
  point)", and the two readings are equivalent by compactness of the plane
  (Bolzano--Weierstrass); that argument belongs to
  `MobilityMatters/Specs/Plane.lean`, next to `Specs.Converges`.

The **look–compute–move system of the plane** is `Plane.planeSystem`
(`MobilityMatters/Plane/LCM.lean`); the goal of the family is stated here over the
generic engine of `Common/Round.lean`, and the plane's executions are read off with
`ExecConverges`.

[Suzuki1999Formation]: https://doi.org/10.1109/ROBOT.1999.828795
[Cohen2005Gravitational]: https://doi.org/10.1007/978-3-540-30552-1_3
[Ando1999Convergence]: https://doi.org/10.1109/ROBOT.1999.828827
[Katreniak2011Convergence]: https://doi.org/10.1007/978-3-642-22212-2_12
[Kirkpatrick2024Separating]: https://doi.org/10.1007/s00446-024-00463-7
-/

namespace MobilityMatters.Survey.Convergence

open MobilityMatters.Common (System Algorithm Execution Configuration)
open MobilityMatters.Goals
open MobilityMatters.Plane
open MobilityMatters.Specs

variable {n : ℕ}

/-! ## The run -/

/-- The **positions** of the entities of an execution, round by round: the run that
the goal of the family is about. -/
def execPositions {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) : ℕ → ι → sys.Pos :=
  fun t i => (e.conf t i).1.1

/-! ## The goal of the family -/

/-- **Convergence**, for a run of entities at points of a metric space: the entities
get arbitrarily close to one common limit point.

This is the form of the family's goal that the Look–Compute–Move engine of
`Common/Round.lean` produces, and it does not mention the plane. -/
def ConvergesAt {ι α : Type*} [MetricSpace α] (c : ℕ → ι → α) : Prop :=
  ∃ p, ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i, dist (c t i) p < ε

/-- **Convergence**: the robots get arbitrarily close to one common limit point.

This is the goal of the survey's family `convergence`, written once.  It is the spec
predicate `Specs.Converges` of `MobilityMatters/Specs/Plane.lean` (tagged
`-- problem: convergence`), which the survey's statement fixes: "For every
$\varepsilon > 0$ there must be a time after which all robots stay within distance
$\varepsilon$ of each other (equivalently, of a common limit point)".  The limit point
is not fixed in advance: it is the existential `p` below. -/
-- problem: convergence
def Goal (c : ℕ → Config n) : Prop := Specs.Converges c

/-- The goal of the family, read on a run of entities at points of a metric space: the
goal of the plane is the goal of the generic engine. -/
theorem goal_iff_convergesAt {c : ℕ → Config n} : Goal c ↔ ConvergesAt c := Iff.rfl

/-! ## The goals of the variants -/

/-- **The goal of the variant `async`** (the standard variant of the family): the
robots converge to one common limit point.  The centre-of-gravity algorithm of
[Cohen2005Gravitational] achieves it for any `n` of oblivious robots in ASYNC with
unlimited visibility. -/
-- problem: convergence
def GoalAsync (c : ℕ → Config n) : Prop := Specs.Converges c

/-- **The goal of the variant `limited-async`**: the robots converge to one common
limit point, although each of them sees only the robots within its visibility radius.
This is the goal of [Katreniak2011Convergence] (under 1-ASYNC) and of
[Kirkpatrick2024Separating] (under any bounded asynchrony); the open question of
[Kirkpatrick2024Separating] asks whether it is solvable in full ASYNC. -/
-- problem: convergence
def GoalLimitedAsync (c : ℕ → Config n) : Prop := Specs.Converges c

/-- Two robots are in the same **visibility group** of the configuration `c` with
visibility radius `V` when a chain of robots, each seeing the next, links them: they
belong to the same connected component of the visibility graph of `c`.  The relation
is `Plane.SeesLimited`, the value of the `visibility` axis of the plane layer. -/
def SameGroup (V : ℝ) (c : Config n) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => Plane.SeesLimited V c x y) i j

/-- **Convergence of a group of robots**: the robots of the group `K` get arbitrarily
close to one common limit point of their own. -/
def GroupConverges (c : ℕ → Config n) (K : Finset (Fin n)) : Prop :=
  ∃ p, ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i ∈ K, dist (c t i) p < ε

/-- **The goal of the variant `limited-ssync`**: every group of the visibility graph of
the *initial* configuration converges to a point of its own.

This is the reading of the survey's variant "Limited visibility, SSYNC, rigid moves",
whose summary reads: "With limited visibility, semi-synchronous oblivious robots whose
moves reach their computed destination converge within each connected component of
the visibility graph" ([Ando1999Convergence], Theorem 1).  The groups are the sets of
robots that the visibility graph links together; the limit point of a group is not
required to differ from the limit point of another group. -/
-- problem: convergence
def GoalLimitedSsync (V : ℝ) (c : ℕ → Config n) : Prop :=
  ∀ K : Finset (Fin n), K.Nonempty →
    (∀ i ∈ K, ∀ j ∈ K, SameGroup V (c 0) i j) →
    GroupConverges c K

/-- The goal of the variant `async` is the goal of the family. -/
theorem goalAsync_iff {c : ℕ → Config n} : GoalAsync c ↔ Goal c := Iff.rfl

/-- The goal of the variant `limited-async` is the goal of the family. -/
theorem goalLimitedAsync_iff {c : ℕ → Config n} : GoalLimitedAsync c ↔ Goal c := Iff.rfl

/-- **Point convergence implies component-wise convergence**: if all the robots converge
to one limit point, then every group of them converges to that point.  This is why the
two readings of the goal of the family do not contradict each other. -/
theorem goal_imp_goalLimitedSsync {V : ℝ} {c : ℕ → Config n} (h : Goal c) :
    GoalLimitedSsync V c := by
  obtain ⟨p, hp⟩ := h
  intro K _hK _hgroup
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hp ε hε
  exact ⟨T, fun t ht i _hi => hT t ht i⟩

/-- **Component-wise convergence implies point convergence when there is only one
group**: if the visibility graph of the initial configuration is connected -- every two
robots are linked by a chain of robots that see each other -- then all the robots
converge to one and the same point. -/
theorem goalLimitedSsync_imp_goal {V : ℝ} {c : ℕ → Config n} {hn : 0 < n}
    (h : GoalLimitedSsync V c) (hone : ∀ i j : Fin n, SameGroup V (c 0) i j) :
    Goal c := by
  have hK : GroupConverges c (Finset.univ : Finset (Fin n)) := by
    refine h (Finset.univ : Finset (Fin n)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩ ?_
    intro i _hi j _hj
    exact hone i j
  obtain ⟨p, hp⟩ := hK
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨T, hT⟩ := hp ε hε
  exact ⟨T, fun t ht i => hT t ht i (Finset.mem_univ i)⟩

/-- The three goals of the three variants: the two of them are the goal of the family,
and the third is the component-wise goal, which the goal of the family implies. -/
theorem goals_agree {V : ℝ} {c : ℕ → Config n} :
    GoalAsync c ↔ GoalLimitedAsync c ∧ (Goal c → GoalLimitedSsync V c) := by
  constructor
  · intro h
    exact ⟨h, fun h' => goal_imp_goalLimitedSsync h'⟩
  · rintro ⟨h, _⟩
    exact h

/-! ## The measures -/

/-- The **mutual distance** of a configuration: every two of its robots are within
distance `ε` of each other.  This is the first half of the survey's statement of the
family: "For every $\varepsilon > 0$ there must be a time after which all robots stay
within distance $\varepsilon$ of each other". -/
def MutuallyClose (cfg : Config n) (ε : ℝ) : Prop :=
  ∀ i j : Fin n, dist (cfg i) (cfg j) ≤ ε

/-- **Convergence implies mutual closeness**: the robots that converge to one limit
point are, from some round on, within any given distance of each other. -/
theorem goal_mutuallyClose {c : ℕ → Config n} (h : Goal c) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t ≥ T, MutuallyClose (c t) ε := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨T, hT⟩ := hp (ε / 2) (half_pos hε)
  refine ⟨T, fun t ht i j => ?_⟩
  have h1 : dist (c t i) p < ε / 2 := hT t ht i
  have h2 : dist (c t j) p < ε / 2 := hT t ht j
  have h2' : dist p (c t j) < ε / 2 := by rw [dist_comm]; exact h2
  have h3 : dist (c t i) (c t j) < ε := by
    calc dist (c t i) (c t j) ≤ dist (c t i) p + dist p (c t j) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  exact le_of_lt h3

/-- The robots that converge do get within `ε` of each other: the closing time of the
family is well defined whenever the goal holds. -/
theorem exists_mutuallyClose {c : ℕ → Config n} (h : Goal c) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, MutuallyClose (c t) ε := by
  obtain ⟨T, hT⟩ := goal_mutuallyClose h hε
  exact ⟨T, hT T le_rfl⟩

/-- The **closing time**: the first round in which the robots are within distance `ε`
of each other.  This is the survey's `time` measure -- "rounds (FSYNC, SSYNC) or
epochs (ASYNC) until the task is done" -- read for a task that is never *done* but only
approached: the task is done to accuracy `ε` from that round on.  The survey writes
"finite" for every result of this family, because only the solvability of the task is
analysed ([Cohen2005Gravitational]; [Ando1999Convergence]). -/
noncomputable abbrev ClosingTime (c : ℕ → Config n) (ε : ℝ)
    (h : ∃ t, MutuallyClose (c t) ε) : ℕ :=
  Measures.firstTime (P := fun cfg => MutuallyClose cfg ε) (c := c) h

/-- In the round of the closing time the robots are within distance `ε` of each other. -/
theorem closingTime_spec {c : ℕ → Config n} {ε : ℝ} {h : ∃ t, MutuallyClose (c t) ε} :
    MutuallyClose (c (ClosingTime c ε h)) ε :=
  Measures.firstTime_spec (P := fun cfg => MutuallyClose cfg ε) (c := c) (h := h)

/-- The closing time is the least round in which the robots are within distance `ε` of
each other. -/
theorem closingTime_le {c : ℕ → Config n} {ε : ℝ} {h : ∃ t, MutuallyClose (c t) ε}
    {t : ℕ} (ht : MutuallyClose (c t) ε) : ClosingTime c ε h ≤ t :=
  Measures.firstTime_le (P := fun cfg => MutuallyClose cfg ε) (c := c) (h := h) ht

/-- The closing time of a run whose robots are already within distance `ε` of each
other in round `0` is `0`. -/
theorem closingTime_eq_zero {c : ℕ → Config n} {ε : ℝ} {h : ∃ t, MutuallyClose (c t) ε}
    (h0 : MutuallyClose (c 0) ε) : ClosingTime c ε h = 0 :=
  (Measures.firstTime_eq_zero_iff (P := fun cfg => MutuallyClose cfg ε) (c := c) (h := h)).2 h0

/-- **The closing time grows with the accuracy demanded**: the robots that are within
`ε` of each other are within `ε'` of each other whenever `ε ≤ ε'`. -/
theorem closingTime_mono {c : ℕ → Config n} {ε ε' : ℝ} {h : ∃ t, MutuallyClose (c t) ε}
    {h' : ∃ t, MutuallyClose (c t) ε'} (hε : ε ≤ ε') : ClosingTime c ε' h' ≤ ClosingTime c ε h := by
  refine Measures.firstTime_mono (c := c) (P := fun cfg => MutuallyClose cfg ε)
    (Q := fun cfg => MutuallyClose cfg ε') (hp := h) (hq := h') ?_
  intro cfg hcfg i j
  exact le_trans (hcfg i j) hε

/-- The **time of convergence around the limit point `p`**: the first round in which
every robot is within distance `ε` of `p`.  This is the closing time read on the
limit point that the goal names. -/
noncomputable abbrev ConvergenceTime (c : ℕ → Config n) (p : P) (ε : ℝ)
    (h : ∃ t, ∀ i, dist (c t i) p < ε) : ℕ :=
  Measures.firstTime (P := fun cfg : Config n => ∀ i : Fin n, dist (cfg i) p < ε) (c := c) h

/-- In the round of the convergence time every robot is within distance `ε` of the
limit point `p`. -/
theorem convergenceTime_spec {c : ℕ → Config n} {p : P} {ε : ℝ}
    {h : ∃ t, ∀ i, dist (c t i) p < ε} :
    ∀ i, dist (c (ConvergenceTime c p ε h) i) p < ε :=
  Measures.firstTime_spec (P := fun cfg : Config n => ∀ i : Fin n, dist (cfg i) p < ε)
    (c := c) (h := h)

/-- The convergence time is the least round in which every robot is within distance
`ε` of the limit point `p`. -/
theorem convergenceTime_le {c : ℕ → Config n} {p : P} {ε : ℝ}
    {h : ∃ t, ∀ i, dist (c t i) p < ε} {t : ℕ}
    (ht : ∀ i, dist (c t i) p < ε) : ConvergenceTime c p ε h ≤ t :=
  Measures.firstTime_le (P := fun cfg : Config n => ∀ i : Fin n, dist (cfg i) p < ε)
    (c := c) (h := h) ht

/-- **The convergence time around the limit point bounds the closing time**: the
robots that are within distance `ε` of the limit point are within distance `2 ε` of
each other, so the task is done to accuracy `2 ε` no later than it is done to accuracy
`ε` around the limit point. -/
theorem closingTime_le_convergenceTime {c : ℕ → Config n} {p : P} {ε : ℝ}
    {h : ∃ t, ∀ i, dist (c t i) p < ε} {h2 : ∃ t, MutuallyClose (c t) (2 * ε)} :
    ClosingTime c (2 * ε) h2 ≤ ConvergenceTime c p ε h := by
  have hclose : MutuallyClose (c (ConvergenceTime c p ε h)) (2 * ε) := by
    intro i j
    have hi : dist (c (ConvergenceTime c p ε h) i) p < ε :=
      convergenceTime_spec (h := h) i
    have hj : dist (c (ConvergenceTime c p ε h) j) p < ε :=
      convergenceTime_spec (h := h) j
    have hj' : dist p (c (ConvergenceTime c p ε h) j) < ε := by rw [dist_comm]; exact hj
    have hlt : dist (c (ConvergenceTime c p ε h) i) (c (ConvergenceTime c p ε h) j) < 2 * ε := by
      calc dist (c (ConvergenceTime c p ε h) i) (c (ConvergenceTime c p ε h) j)
          ≤ dist (c (ConvergenceTime c p ε h) i) p
              + dist p (c (ConvergenceTime c p ε h) j) := dist_triangle _ _ _
        _ < ε + ε := by linarith
        _ = 2 * ε := by ring
    exact le_of_lt hlt
  exact closingTime_le (h := h2) hclose

/-- The **colours** measure of the family: the number of colours of the light that
each robot carries.  It is the measure `colours` of `MobilityMatters/Common/Memory.lean`
(the cardinality of the light type).  Every variant of the family is **oblivious** --
the family records no `memory` value, and the level-0 value of that axis is
`oblivious` -- so the light of the robots is the unit type; the survey counts *no*
colour for an oblivious robot, and records "0 colours" for every result of the
family. -/
abbrev Colours {L : Type*} [Fintype L] : ℕ := Common.colours (L := L)

/-- The robots of the family are **oblivious**: their light is the unit type, which
carries one colour; the survey counts *no* colour for an oblivious robot. -/
theorem colours_oblivious : Colours (L := Unit) = 1 := Common.colours_unit

/-! ## The defaults of the family -/

/-- The **default assumptions** of the family `convergence`: the survey's `standard`
values -- those of the variant `async`, which the survey marks `standard` -- together
with the value of each axis that no variant of the family records.  Those are the
level-0 values of the axes of the plane model: `scheduler = async` (the title of the
standard variant), `memory = oblivious`, `frames = none`, `movement = non-rigid`,
`multiplicity = none`, `algorithm = deterministic` and `ids = anonymous`. -/
def defaultAssumptions : Formalization.Assumptions :=
  [("body", "point"), ("visibility", "unlimited"), ("opacity", "transparent"),
    ("faults", "none"), ("scheduler", "async"), ("memory", "oblivious"),
    ("frames", "none"), ("movement", "non-rigid"), ("multiplicity", "none"),
    ("algorithm", "deterministic"), ("ids", "anonymous")]

/-- The **ignored axes** of the family: it ignores none.  Every axis of the plane model
is either recorded by one of the three variants of the family or fixed by the
defaults above (`data/problems/convergence.json`, `ignore_axes`). -/
def ignoredAxes : Formalization.Assumptions := []

/-! ## The trivial instances -/

/-- The **origin** of the plane. -/
def origin : P := !₂[0, 0]

/-- The point one unit to the east of the origin. -/
def eastOne : P := !₂[1, 0]

/-- The distance between the origin and the point one unit to the east of it. -/
theorem dist_origin_eastOne : dist origin eastOne = 1 := by
  show dist (!₂[0, 0] : P) (!₂[1, 0] : P) = 1
  have h2 : dist (!₂[0, 0] : P) (!₂[1, 0] : P) ^ 2 = 1 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    norm_num
  have h0 : 0 ≤ dist (!₂[0, 0] : P) (!₂[1, 0] : P) := dist_nonneg
  nlinarith

/-- The origin and the point one unit to the east of it are two different points. -/
theorem origin_ne_eastOne : origin ≠ eastOne := by
  intro h
  have hd : dist origin eastOne = 0 := by rw [h, dist_self]
  rw [dist_origin_eastOne] at hd
  norm_num at hd

/-- The **trivial instance** of the family: all the robots stand at one and the same
point of the plane, and stay there. -/
def togetherRun (p : P) : ℕ → Config n := fun _ _ => p

/-- The run in which the two robots stand together at the origin in the first round
and **swap** their places in every round from then on: they are one unit apart from
the second round on, and so they never converge to a common point. -/
def swapRun (t : ℕ) : Config 2 :=
  if t = 0 then (fun _ => origin)
  else fun i => if i.val = 0 then (if t % 2 = 0 then origin else eastOne)
                else (if t % 2 = 0 then eastOne else origin)

/-! ## Sanity: the goals can be met -/

/-- **Convergence is satisfiable**: all the robots at one point for ever is a
converging run. -/
theorem goal_of_togetherRun (p : P) : Goal (togetherRun (n := n) p) := by
  refine ⟨p, fun ε hε => ⟨0, fun t ht i => ?_⟩⟩
  simpa [togetherRun, dist_self] using hε

/-- **Convergence is satisfiable** on a constant run of a configuration whose robots all
stand at one and the same point. -/
theorem goal_of_const {cfg : Config n} (h : ∃ p, ∀ i, cfg i = p) : Goal (constRun cfg) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun ε hε => ⟨0, fun t ht i => ?_⟩⟩
  have hi : constRun cfg t i = p := by simp [constRun, hp i]
  simpa [hi, dist_self] using hε

/-- **The goal of the variant `async` is satisfiable**: the same trivial instance
satisfies it. -/
theorem goalAsync_of_togetherRun (p : P) : GoalAsync (togetherRun (n := n) p) :=
  goal_of_togetherRun p

/-- **The goal of the variant `limited-async` is satisfiable**: the same trivial
instance satisfies it. -/
theorem goalLimitedAsync_of_togetherRun (p : P) : GoalLimitedAsync (togetherRun (n := n) p) :=
  goal_of_togetherRun p

/-- **The goal of the variant `limited-ssync` is satisfiable**: the same trivial
instance satisfies it -- every group of it converges to the point at which the robots
stand. -/
theorem goalLimitedSsync_of_togetherRun {V : ℝ} (p : P) :
    GoalLimitedSsync V (togetherRun (n := n) p) := by
  intro K _hK _hgroup
  refine ⟨p, fun ε hε => ⟨0, fun t ht i _hi => ?_⟩⟩
  simpa [togetherRun, dist_self] using hε

/-! ## Sanity: the goals are not trivial -/

/-- The two robots that swap places are one unit apart, from the second round on. -/
theorem dist_swapRun (t : ℕ) (ht : 0 < t) : dist (swapRun t 0) (swapRun t 1) = 1 := by
  have ht0 : t ≠ 0 := Nat.ne_of_gt ht
  have h0 : swapRun t 0 = if t % 2 = 0 then origin else eastOne := by simp [swapRun, ht0]
  have h1 : swapRun t 1 = if t % 2 = 0 then eastOne else origin := by simp [swapRun, ht0]
  rw [h0, h1]
  split_ifs with h
  · exact dist_origin_eastOne
  · exact (dist_comm origin eastOne).symm ▸ dist_origin_eastOne

/-- **Convergence is not trivial**: two robots that swap their places never converge to
a common point, since they are one unit apart from the second round on. -/
theorem not_goal_swapRun : ¬ Goal swapRun := by
  rintro ⟨p, hp⟩
  obtain ⟨T, hT⟩ := hp (1 / 2) (by norm_num)
  obtain ⟨t, htT, ht1⟩ : ∃ t, T ≤ t ∧ 1 ≤ t := ⟨max T 1, le_max_left _ _, by omega⟩
  have h0 : dist (swapRun t 0) p < 1 / 2 := hT t htT 0
  have h1 : dist (swapRun t 1) p < 1 / 2 := hT t htT 1
  have h1' : dist p (swapRun t 1) < 1 / 2 := by rw [dist_comm]; exact h1
  have htri : dist (swapRun t 0) (swapRun t 1)
      ≤ dist (swapRun t 0) p + dist p (swapRun t 1) := dist_triangle _ _ _
  rw [dist_swapRun t ht1] at htri
  linarith

/-- **The goal of the variant `async` is not trivial**: the same run does not satisfy
it. -/
theorem not_goalAsync_swapRun : ¬ GoalAsync swapRun :=
  fun h => not_goal_swapRun h

/-- **The goal of the variant `limited-async` is not trivial**: the same run does not
satisfy it. -/
theorem not_goalLimitedAsync_swapRun : ¬ GoalLimitedAsync swapRun :=
  fun h => not_goal_swapRun h

/-- **The goal of the variant `limited-ssync` is not trivial**: in the first round the
two robots that swap places stand together at the origin, so they are in the same
visibility group for any visibility radius, and that group never converges to a
point. -/
theorem not_goalLimitedSsync_swapRun {V : ℝ} (hV : 0 ≤ V) :
    ¬ GoalLimitedSsync V swapRun := by
  intro h
  have hK : GroupConverges swapRun (Finset.univ : Finset (Fin 2)) := by
    refine h (Finset.univ : Finset (Fin 2)) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ ?_
    intro i _hi j _hj
    refine Relation.ReflTransGen.tail Relation.ReflTransGen.refl ?_
    have hi0 : swapRun 0 i = origin := by simp [swapRun]
    have hj0 : swapRun 0 j = origin := by simp [swapRun]
    rw [Plane.SeesLimited, hi0, hj0, dist_self]
    exact hV
  obtain ⟨p, hp⟩ := hK
  obtain ⟨T, hT⟩ := hp (1 / 2) (by norm_num)
  obtain ⟨t, htT, ht1⟩ : ∃ t, T ≤ t ∧ 1 ≤ t := ⟨max T 1, le_max_left _ _, by omega⟩
  have h0 : dist (swapRun t 0) p < 1 / 2 := hT t htT 0 (Finset.mem_univ 0)
  have h1 : dist (swapRun t 1) p < 1 / 2 := hT t htT 1 (Finset.mem_univ 1)
  have h1' : dist p (swapRun t 1) < 1 / 2 := by rw [dist_comm]; exact h1
  have htri : dist (swapRun t 0) (swapRun t 1)
      ≤ dist (swapRun t 0) p + dist p (swapRun t 1) := dist_triangle _ _ _
  rw [dist_swapRun t ht1] at htri
  linarith

/-! ## The goal on an execution of the Look–Compute–Move engine -/

/-- **Convergence** in an execution of a Look–Compute–Move system: the entities get
arbitrarily close to one common limit point. -/
def ExecConverges {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) [MetricSpace sys.Pos] : Prop :=
  ConvergesAt (execPositions e)

/-- The goal of the family on an execution of the Look–Compute–Move engine is the
convergence of the positions of its entities. -/
theorem execConverges_iff {ι : Type*} {sys : System ι} {S : Type*} {alg : Algorithm sys S}
    (e : Execution sys alg) [MetricSpace sys.Pos] :
    ExecConverges e ↔ ConvergesAt (execPositions e) := Iff.rfl

/-- A toy Look–Compute–Move system: two robots on the natural numbers, without lights.
Each of them sees the position of the other one, and its action is a displacement to
the right. -/
def toySystem : System (Fin 2) where
  Pos := ℕ
  Light := Unit
  Snap := Fin 2 → ℕ
  Act := ℕ
  Adv := Unit
  look := fun _ c _ => fun j => (c j).1
  move := fun _ c i a => ((c i).1 : ℕ) + a

/-- The toy algorithm: every robot walks one step to the right in every round. -/
def toyAlg : Algorithm toySystem ℕ where
  init := 0
  initLight := ()
  compute := fun s _ => (s + 1, (), (1 : ℕ))

/-- The configuration of the toy execution: in round `t` both robots stand at `t`, and
have been active for `t` rounds. -/
def toyConf (t : ℕ) : Configuration toySystem ℕ := fun _ => (((t : ℕ), ()), t)

/-- A fully synchronous execution of the toy system: in every round both robots take
one step to the right. -/
def toyExec : Execution toySystem toyAlg where
  conf := toyConf
  sched := fun _ => Set.univ
  adv := fun _ => ()
  step_eq := by
    intro t
    funext i
    simp [Common.step, toySystem, toyAlg, toyConf]

/-- The **positions** of the entities of the toy execution. -/
def toyPositions (t : ℕ) : Fin 2 → ℕ := fun i => (toyExec.conf t i).1.1

/-- In round `t` both robots of the toy execution stand at `t`. -/
theorem toyExec_position (t : ℕ) (i : Fin 2) : toyPositions t i = t := rfl

/-- The toy execution of this file does **not** converge: the two robots walk to the
right for ever, so they get further away from every fixed point.  This is why the goal
of the family is a statement about the *limit* of the run, and not about a round in
which the task is done. -/
theorem toyExec_not_converges : ¬ ConvergesAt (α := ℕ) toyPositions := by
  intro h
  obtain ⟨p, hp⟩ := h
  obtain ⟨T, hT⟩ := hp 1 (by norm_num)
  have h0 : dist (toyPositions T 0) p < 1 := hT T le_rfl 0
  have h1 : dist (toyPositions (T + 1) 0) p < 1 := hT (T + 1) (by omega) 0
  rw [toyExec_position] at h0 h1
  rw [Nat.dist_eq] at h0 h1
  obtain ⟨ea0, eb0⟩ := abs_lt.mp h0
  obtain ⟨ea1, eb1⟩ := abs_lt.mp h1
  have hT1 : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by rw [Nat.cast_add]; norm_num
  rw [hT1] at eb1
  have hpT : T < p := by
    have hlt : (T : ℝ) < (p : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt
  have hpT1 : p < T + 1 := by
    have hlt : (p : ℝ) < ((T + 1 : ℕ) : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt
  have hpEq : p = T := by omega
  rw [hpEq] at h1
  have habs : |((T + 1 : ℕ) : ℝ) - (T : ℝ)| = 1 := by rw [hT1]; simp
  have hlt : (1 : ℝ) < 1 := by linarith
  exact absurd hlt (by norm_num)

end MobilityMatters.Survey.Convergence
