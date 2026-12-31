module

public import MobilityMatters.Assemble.Search.Compose
public import MobilityMatters.Search.PolygonGeometry
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Crash
public import MobilityMatters.Assemble.Search.Assumptions.Model.Faults.Byzantine
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Equal
public import MobilityMatters.Assemble.Search.Assumptions.Model.Speeds.Distinct
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Any
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Disk
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Triangle
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Square
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Line
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.Rays
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.TriangleBoundary
public import MobilityMatters.Assemble.Search.Assumptions.Family.Domain.SquareBoundary
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.One
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.Two
public import MobilityMatters.Assemble.Search.Assumptions.Family.Exits.Any

@[expose] public section

/-!
# Facts about composed search models

Canonical geometric instances retain the reference engine's field values, hence are
 definitionally equal at each concrete domain and exit count. Well-formedness and
 admission below read the assumption parts directly; no reference engine is imported.
 The expectation-of-a-constant lemma is already supplied by Search.Core.
-/
namespace MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Search MobilityMatters.Formalization Classical

lemma linePoint_eq {p : EuclideanSpace ℝ (Fin 2)} (h : p 1 = 0) :
    p = !₂[p 0, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · simp [h]

/-- **The half-plane of the points with a non-negative first coordinate is convex**. -/
lemma halfPlane_convex : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} := by
  intro x hx y hy a b ha hb hab
  have hx0 : 0 ≤ x 0 := hx
  have hy0 : 0 ≤ y 0 := hy
  show 0 ≤ (a • x + b • y) 0
  have hcoord : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcoord]
  nlinarith [mul_nonneg ha hx0, mul_nonneg hb hy0]

/-- **The unit triangle is in the half-plane of the points with a non-negative first
coordinate**. -/
lemma unitTriangle_sub_halfPlane : unitTriangle ⊆ {p | 0 ≤ p 0} := by
  show convexHull ℝ ({!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]} :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆ {p | 0 ≤ p 0}
  rw [Convex.convexHull_subset_iff halfPlane_convex]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

/-- **A vertex of the unit triangle is on its boundary**: it is in the closed triangle,
and the points just outside it approach it. -/
lemma vertex_mem_frontier_unitTriangle : !₂[0, 0] ∈ frontier unitTriangle := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨?_, ?_⟩
  · have hmem : !₂[0, 0] ∈ unitTriangle := by
      apply subset_convexHull
      simp
    exact subset_closure hmem
  · rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨!₂[-ε / 2, 0], ?_⟩
    refine ⟨?_, ?_⟩
    · intro hmem
      have h := unitTriangle_sub_halfPlane hmem
      have h0 : 0 ≤ (!₂[-ε / 2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 := h
      have hval : (!₂[-ε / 2, 0] : EuclideanSpace ℝ (Fin 2)).ofLp 0 = -ε / 2 := rfl
      rw [hval] at h0
      linarith
    · rw [dist_line]
      have : |(-ε / 2 : ℝ) - 0| < ε := by
        rw [abs_lt]
        constructor <;> linarith
      simpa [dist_comm] using this

/-- **The origin is on the line**. -/
lemma zero_mem_lineAxis : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lineAxis := by
  simp [lineAxis]

/-- **The origin is in the star of two rays**. -/
lemma zero_mem_starPlane (m : ℕ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ starPlane m := by
  refine ⟨0, 0, ?_, le_rfl⟩
  show (0 : EuclideanSpace ℝ (Fin 2)) = rayPoint m 0 0
  rw [show rayPoint m 0 0 = !₂[0, 0] by simp [rayPoint]]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-! ### The instances of the model -/

/-- The **hidden point** of an instance of the domain `d`: the exit, the target or the
treasure the instance hides. -/
noncomputable def hiddenOf (d : SearchDomain) : EuclideanSpace ℝ (Fin 2) :=
  match d with
  | .any => !₂[1, 0]
  | .disk => !₂[1, 0]
  | .triangle => !₂[0, 0]
  | .square => !₂[0, 0]
  | .line => !₂[2, 0]
  | .rays => rayPoint 2 0 1
  | .segment => !₂[0, 0]
  | .circle => !₂[1 / (2 * Real.pi), 0]
  | .graph => !₂[0, 0]
  | .triangleBoundary => !₂[0, 0]
  | .squareBoundary => !₂[0, 0]

/-- A **second exit** of the domain `d`, for the variants whose domain has two exits: an
exit of the domain (`ExitOn`) other than the hidden point. -/
noncomputable def secondExitOf (d : SearchDomain) : EuclideanSpace ℝ (Fin 2) :=
  match d with
  | .any => !₂[-1, 0]
  | .disk => !₂[-1, 0]
  | .line => !₂[-2, 0]
  | .rays => !₂[2, 0]
  | .circle => !₂[-(1 / (2 * Real.pi)), 0]
  | .triangle => !₂[1, 0]
  | .square => !₂[1, 0]
  | .segment => !₂[1, 0]
  | .graph => !₂[1, 0]
  | .triangleBoundary => !₂[1, 0]
  | .squareBoundary => !₂[1, 0]

/-- The **exits** of an instance of the domain `d` with the number of exits `e`. -/
noncomputable def exitsOf (d : SearchDomain) (e : Exits) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  match e with
  | .any => {hiddenOf d}
  | .one => {hiddenOf d}
  | .two => {hiddenOf d, secondExitOf d}

/-- The **domain** of an instance of the domain `d`. -/
noncomputable def domainOf (d : SearchDomain) : Set (EuclideanSpace ℝ (Fin 2)) :=
  match d with
  | .any => unitDisk
  | .disk => unitDisk
  | .triangle => unitTriangle
  | .square => unitSquare
  | .line => lineAxis
  | .rays => starPlane 2
  | .segment => segmentPlane 1
  | .circle => circlePlane 1
  | .graph => unitDisk
  | .triangleBoundary => unitTriangle
  | .squareBoundary => unitSquare

/-- The **start** of an instance of the domain `d`: the centre of the disk, the origin
of the line, the junction of the star, the centroid of the square and of the triangle,
a corner of the square and of the triangle for the boundary starts, a point of the
fence. -/
noncomputable def startOf (d : SearchDomain) : EuclideanSpace ℝ (Fin 2) :=
  match d with
  | .any => 0
  | .disk => 0
  | .triangle => Survey.EvacuationPolygons.triangleCentroid
  | .square => Survey.EvacuationPolygons.squareCentroid
  | .line => 0
  | .rays => 0
  | .segment => !₂[0, 0]
  | .circle => !₂[1 / (2 * Real.pi), 0]
  | .graph => !₂[0, 0]
  | .triangleBoundary => !₂[0, 0]
  | .squareBoundary => !₂[0, 0]

/-- An **instance** of the family, with `k` robots, for the domain `d` and the number of
exits `e`.  The adversary makes no robot faulty, every robot has speed `1`, and the
known distance between the exits is the distance between the hidden point and the second
exit. -/
noncomputable def instanceOf (d : SearchDomain) (e : Exits) (k : ℕ) : SearchInstance where
  k := k
  carrySpeed := 1
  hidden := hiddenOf d
  exits := exitsOf d e
  domain := domainOf d
  start := startOf d
  fence := domainOf d
  queen := 0
  active := 0
  rays := 2
  ray := 0
  radius := 1
  len := 1
  faulty := ∅
  crashed := 0
  sep := dist (hiddenOf d) (secondExitOf d)

/-- **The zero of the plane is the origin of the line**. -/
lemma zero_eq_linePoint : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- **The point `(1, 0)` is on the boundary of the unit disk**. -/
lemma diskExit_one : DiskExit (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [DiskExit, Metric.mem_sphere, zero_eq_linePoint, dist_line]
  norm_num

/-- **The point `(-1, 0)` is on the boundary of the unit disk**. -/
lemma diskExit_neg_one : DiskExit (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) := by
  rw [DiskExit, Metric.mem_sphere, zero_eq_linePoint, dist_line]
  norm_num

/-- **The point `(1, 0)` is the hidden point of the star of two rays**: the first ray of
the star, at distance `1` from the junction. -/
lemma rayPoint_one : rayPoint 2 0 1 = !₂[1, 0] := by
  simp only [rayPoint]
  (congr 1; norm_num)

/-- **The point `(2, 0)` is on the first ray of the star of two rays.** -/
lemma rayPoint_two : rayPoint 2 0 2 = !₂[2, 0] := by
  simp only [rayPoint]
  (congr 1; norm_num)

/-- **The hidden point of an instance is never the second exit**: the exits of an
instance with two exits are two *distinct* points. -/
lemma hiddenOf_ne_secondExitOf (d : SearchDomain) : hiddenOf d ≠ secondExitOf d := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have hp : 0 < Real.pi⁻¹ * 2⁻¹ := by positivity
  cases d <;>
    simp only [hiddenOf, secondExitOf] at h0 <;>
    first
      | (rw [rayPoint_one] at h0)
      | skip
  all_goals simp at h0
  all_goals linarith


/-- The team condition read directly from the robot part. -/
def RobotsOk (P : Parts) (k : ℕ) : Prop := P.robots.ok k

/-- Assemble well-formedness from the meanings of the parts. The canonical
instance has empty faults, unit speeds and weight, and queen and active robot zero. -/
theorem wellFormed_instanceOf (P : Parts) (d : SearchDomain) (e : Exits) (k : ℕ)
    (hk : RobotsOk P k) (hpos : 1 ≤ k)
    (hex : P.exits.ok P.domain.exitOn (instanceOf d e k))
    (hdom : P.domain.ok (instanceOf d e k))
    (hs : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1))
    (hw : P.goal.weightOk (instanceOf d e k)) :
    WellFormed P (instanceOf d e k) :=
  ⟨hk, hex, hdom, hpos, hpos, by simp [instanceOf], hs, hw⟩

/-- A strategy admits a world with its own team whenever such a well-formed
instance has been supplied. This holds for arbitrary assumption parts. -/
theorem assemble_admits_some_instance (axes : SearchAxes) (goal : SearchGoal) (P : Parts)
    (alg : (assemble axes goal P).Algo) (w : SearchInstance)
    (hw : WellFormed P w) (hk : w.k = alg.val.k) :
    ∃ world, (assemble axes goal P).admits alg world := ⟨⟨w, hw⟩, hk⟩

/-- The speed profile is the one supplied by the speed and domain parts. -/
theorem WellFormed.speedProfile {P : Parts} {w : SearchInstance} (h : WellFormed P w) :
    P.speeds.profile (P.domain.speedRange P.goal.everyRobot) w.speeds := h.2.2.2.2.2.2.1

/-- The goal part supplies the weight condition. -/
theorem WellFormed.weightOk {P : Parts} {w : SearchInstance} (h : WellFormed P w) :
    P.goal.weightOk w := h.2.2.2.2.2.2.2

/-- Faults fit the variant's budget. -/
theorem WellFormed.card_faulty {P : Parts} {w : SearchInstance} (h : WellFormed P w) :
    w.faulty.card ≤ P.budget := h.2.2.2.2.2.1


/-! ### Parts-level facts for the proof files migrated in task 89 (search lane)

The reference engine's helper lemmas, restated over the meanings of the parts.  Each reads only
the meaning files; none reads the value of an axis. -/

open MobilityMatters.Assemble.Search.Assumptions

/-- **The hidden point of an instance of the line is the point of the line at its first
coordinate**. -/
lemma hidden_eq_linePoint {w : SearchInstance} (h : w.hidden 1 = 0) :
    w.hidden = !₂[w.hidden 0, 0] := linePoint_eq h

/-- **The distance from the start to the hidden point of an instance of the line is the
distance to the target**. -/
lemma dist_start_hidden (w : SearchInstance) (h0 : w.start = 0) (h1 : w.hidden 1 = 0) :
    dist w.start w.hidden = |w.hidden 0| := by
  rw [h0, dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  rw [h1, abs_zero]
  norm_num [Real.sqrt_sq_eq_abs, abs_of_nonneg (abs_nonneg _)]

/-- **The exits of an instance with one exit**: a single exit. -/
theorem exitsOf_card_one (d : SearchDomain) : (exitsOf d Exits.one).card = 1 := by
  simp [exitsOf]

/-- **The hidden point of an instance is one of its exits**. -/
theorem mem_exitsOf (d : SearchDomain) (e : Exits) : hiddenOf d ∈ exitsOf d e := by
  cases e <;> simp [exitsOf]

/-- **The instance of the line meets the domain condition of the line.** -/
theorem line_ok_instanceOf (e : Exits) (k : ℕ) :
    Family.Domain.Line.meaning.ok (instanceOf .line e k) := by
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · simp [instanceOf, hiddenOf]
  · simp [instanceOf, hiddenOf, LineExit]
  · exact mem_exitsOf SearchDomain.line e

/-- **The instance with one exit meets the exits condition `one`**, in every domain. -/
theorem exitsOne_ok_instanceOf (D : Family.Domain.Meaning) (d : SearchDomain) (k : ℕ) :
    Family.Exits.One.meaning.ok D.exitOn (instanceOf d .one k) := by
  show Problems.OneExit (exitsOf d .one)
  simp only [Problems.OneExit]
  exact exitsOf_card_one d

/-- **The robots start in the domain of the line.** -/
theorem line_startIn : Family.Domain.Line.meaning.StartIn := by
  intro w h
  rw [h.2.2.1, h.2.2.2.1]
  exact zero_mem_lineAxis

/-- **The robots start in the domain of the disk.** -/
theorem disk_startIn : Family.Domain.Disk.meaning.StartIn := by
  intro w h
  rw [h.2.1, h.2.2.1]
  simp only [unitDisk, Metric.mem_closedBall]
  rw [zero_eq_linePoint, dist_line]
  norm_num

/-- **The robots start in the domain of the triangle.** -/
theorem triangle_startIn : Family.Domain.Triangle.meaning.StartIn := by
  intro w h
  rw [h.2.2.2, h.2.1]
  exact Survey.EvacuationPolygons.triangleCentroid_mem_unitTriangle

/-- **The robots start in the domain of the square.** -/
theorem square_startIn : Family.Domain.Square.meaning.StartIn := by
  intro w h
  rw [h.2.2.2, h.2.1]
  exact Survey.EvacuationPolygons.squareCentroid_mem_unitSquare

/-- **The robots start in the domain of the star of rays.** -/
theorem rays_startIn : Family.Domain.Rays.meaning.StartIn := by
  intro w h
  rw [h.2.2.2.2.1, h.2.2.2.2.2.1]
  exact zero_mem_starPlane w.rays

/-- **The robots start in the domain on the boundary of the triangle.** -/
theorem triangleBoundary_startIn : Family.Domain.TriangleBoundary.meaning.StartIn :=
  fun _ h => h.1.start_mem

/-- **The robots start in the domain on the boundary of the square.** -/
theorem squareBoundary_startIn : Family.Domain.SquareBoundary.meaning.StartIn := by
  intro w h
  rw [h.2.1]
  exact h.1.1.1

/-- **The robots start in the domain `any`.** -/
theorem any_startIn : Family.Domain.Any.meaning.StartIn := fun _ h => interior_subset h.1.2.2.1

/-- The **idle strategy**: every robot of the team stays at the start of the instance (the
reference engine's `idleStrategy`, verbatim). -/
noncomputable def idleStrategy (k : ℕ) : SearchStrategy where
  k := k
  speed := fun _ => 1
  senders := ∅
  coins := fun _ => 0
  γ := fun w _ _i _ => w.start
  T := 0
  reports := fun w _ _t => if w.start = w.hidden then some w.hidden else none

/-- **The idle strategy is admissible** for parts whose team admits `k`, whose goal has the
common start, whose speeds are `equal` or `distinct`, whose robots start in the domain, whose
faults are `none`, `crash` or `byzantine`, and whose randomness accepts a coin-free strategy. -/
theorem idleStrategy_admissible (P : Parts) {k : ℕ} (hk : P.robots.ok k)
    (hstart : P.goal.startOk = Goal.commonStart)
    (hspeeds : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    (hdomain : P.domain.StartIn)
    (hfaults : P.faults = Model.Faults.None.meaning ∨ P.faults = Model.Faults.Crash.meaning ∨
      P.faults = Model.Faults.Byzantine.meaning)
    (hcoins : P.algorithm.AdmitsCoinFree) :
    Admissible P (idleStrategy k) := by
  have hrel : ∀ (w : SearchInstance) (i : Fin k),
      Reliable (fun _ _ => w.start : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) w.hidden
        (fun _ _ => if w.start = w.hidden then some w.hidden else none :
          Fin k → ℝ → Option (EuclideanSpace ℝ (Fin 2))) i := by
    intro w i
    constructor
    · intro t ht
      have ht' : w.start = w.hidden := ht
      simp [ht']
    · intro t y ht
      by_cases hc : w.start = w.hidden
      · simp [hc] at ht
        exact ht.symm
      · simp [hc] at ht
  have hsame : P.faults.SameStart := by
    rcases hfaults with h | h | h <;> rw [h]
    · exact Model.Faults.None.sameStart
    · exact Model.Faults.Crash.sameStart
    · exact Model.Faults.Byzantine.sameStart
  refine ⟨hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hstart]
    intro r i
    rfl
  · intro w hw
    rcases hspeeds with hsp | hsp
    · rw [hsp]
      intro i s t hs hst
      show dist (w.start : EuclideanSpace ℝ (Fin 2)) w.start ≤ 1 * (t - s)
      rw [dist_self]
      simp [hst]
    · have hprof := hw.speedProfile
      rw [hsp] at hprof ⊢
      have hpos : ∀ i, 0 < w.speeds i := hprof.1
      refine ⟨fun i => hpos i.val, ?_⟩
      intro i s t hs hst
      show dist (w.start : EuclideanSpace ℝ (Fin 2)) w.start ≤ w.speeds i.val * (t - s)
      rw [dist_self]
      exact mul_nonneg (hpos i.val).le (by linarith)
  · intro w hw r i t ht
    show w.start ∈ w.domain
    exact hdomain w hw.2.2.1
  · intro w w' hw hw' hshape r i s hne
    have hst : w.start = w'.start := hsame w w' hshape
    have heq : (idleStrategy k).γ w r i s = (idleStrategy k).γ w' r i s := by
      simp only [idleStrategy]
      exact hst
    exact absurd hne (fun h => h heq)
  · intro w hw
    rcases hfaults with h | h | h <;> rw [h]
    · intro i
      exact hrel w i
    · refine ⟨fun i _ => hrel w i, ?_⟩
      intro i _ t y hy
      have hy' : (if w.start = w.hidden then some w.hidden else none) = some y := by
        simpa [idleStrategy] using hy
      by_cases hc : w.start = w.hidden
      · simp [hc] at hy'
        exact hy'.symm
      · simp [hc] at hy'
    · intro i _
      exact hrel w i
  · exact hcoins _ (fun _ _ _ _ _ => rfl)
  · rcases hspeeds with hsp | hsp <;> rw [hsp]
    · intro _ i
      rfl
    · intro h
      exact absurd h (by decide)

/-- The strategy with the **deadline of the parts** in place of its claimed bound (the reference
engine's `taskStrategy`, at the readings of the parts). -/
noncomputable abbrev taskStrategyOf (P : Parts) (alg : SearchStrategy) (w : SearchInstance) :
    SearchStrategy :=
  withDeadline alg (P.goal.deadline P.domain P.speeds alg w)

/-- The **measure of the parts** (the reference engine's `taskMeasure`). -/
noncomputable abbrev measureOf (P : Parts) : SearchStrategy → SearchInstance → ℝ :=
  P.goal.measure P.domain P.speeds

/-- The **task within the claimed bound** of the parts (the reference engine's `TaskWithin`). -/
abbrev withinOf (P : Parts) : SearchStrategy → SearchInstance → Prop :=
  P.goal.within P.algorithm

/-- **The found clause** of the communication condition of fault-free parts: two runs of
instances of the same shape agree until some robot has found the hidden point of one of them. -/
theorem CommOk.found_of_none {P : Parts} (hf : P.faults = Model.Faults.None.meaning)
    {alg : SearchStrategy} {w w' : SearchInstance} (h : CommOk P alg w w')
    (hshape : SameShape w w') (r : Fin alg.k → ℝ) (i : Fin alg.k) (s : ℝ)
    (hne : alg.γ w r i s ≠ alg.γ w' r i s) :
    ∃ (j : Fin alg.k) (u : ℝ), 0 ≤ u ∧ u ≤ s ∧ (Found alg w j u ∨ Found alg w' j u) := by
  unfold CommOk at h
  rw [hf] at h
  obtain ⟨j, u, hu0, hus, ⟨-, hf'⟩ | ⟨-, hf'⟩⟩ := h hshape r i s hne
  · exact ⟨j, u, hu0, hus, Or.inl hf'⟩
  · exact ⟨j, u, hu0, hus, Or.inr hf'⟩

/-- **An algorithm whose team the parts admit admits an instance of the line** (the reference
engine's `assemble_admits_some_instance`, at the domain `line` with one exit): the instance
`instanceOf .line .one` with the team of the algorithm. -/
theorem admits_line_instance (axes : SearchAxes) (goal : SearchGoal) {P : Parts}
    (alg : (assemble axes goal P).Algo) (hk : P.robots.ok alg.1.k) (hpos : 1 ≤ alg.1.k)
    (hd : P.domain = Family.Domain.Line.meaning) (he : P.exits = Family.Exits.One.meaning)
    (hs : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1))
    (hw : P.goal.weightOk (instanceOf .line .one alg.1.k)) :
    ∃ w, (assemble axes goal P).admits alg w := by
  refine assemble_admits_some_instance axes goal P alg (instanceOf .line .one alg.1.k)
    (wellFormed_instanceOf P .line .one alg.1.k hk hpos ?_ ?_ hs hw) rfl
  · rw [he]; exact exitsOne_ok_instanceOf _ _ _
  · rw [hd]; exact line_ok_instanceOf _ _

/-- **A unit-speed motion is a legal motion at a speed at least `1`.** -/
theorem speedBounded_of_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : ℝ}
    (h : SpeedBounded 1 γ) (hv : 1 ≤ v) : SpeedBounded v γ := by
  intro s t hs hst
  have := h s t hs hst
  nlinarith

/-- **A unit-speed strategy meets the speed condition** of parts whose speeds are `equal` or
`distinct`, when, with distinct speeds, every speed of the instance is at least `1`. -/
theorem speedOk_of_unit {P : Parts}
    (hs : P.speeds = Model.Speeds.Equal.meaning ∨ P.speeds = Model.Speeds.Distinct.meaning)
    {alg : SearchStrategy} {w : SearchInstance}
    (h : ∀ i, SpeedBounded 1 (alg.γ w alg.coins i))
    (hv : P.speeds = Model.Speeds.Distinct.meaning → ∀ i, 1 ≤ w.speeds i) : P.speeds.ok alg w := by
  rcases hs with hs | hs
  · rw [hs]; exact h
  · have hv' := hv hs
    rw [hs]
    exact ⟨fun i => lt_of_lt_of_le one_pos (hv' i.val),
      fun i => speedBounded_of_one (h i) (hv' i.val)⟩

/-- **On the disk every speed of a well-formed instance with distinct speeds is at least `1`**:
the speeds are `1` and `v ≥ 1` [Lamprou2020Fast], or all `1`. -/
theorem one_le_speeds_disk {P : Parts} {w : SearchInstance} (hw : WellFormed P w)
    (hd : P.domain = Family.Domain.Disk.meaning) (hs : P.speeds = Model.Speeds.Distinct.meaning)
    (i : ℕ) : 1 ≤ w.speeds i := by
  have h := hw.speedProfile
  rw [hs, hd] at h
  obtain ⟨-, h⟩ := h
  cases hb : P.goal.everyRobot <;> rw [hb] at h
  · exact (h i).symm ▸ le_rfl
  · obtain ⟨h0, h1, h2⟩ := h
    rcases i with _ | _ | i
    · rw [h0]
    · exact h1
    · rw [h2 _ (by omega)]

/-- **The instance of the disk meets the domain condition of the disk.** -/
theorem disk_ok_instanceOf (e : Exits) (k : ℕ) :
    Family.Domain.Disk.meaning.ok (instanceOf .disk e k) :=
  ⟨diskExit_one, rfl, rfl, mem_exitsOf SearchDomain.disk e⟩

/-- **An algorithm whose team the parts admit admits an instance with one exit** (the reference
engine's `assemble_admits_some_instance`, at a domain `d` whose instance meets the domain
condition of the parts). -/
theorem admits_instanceOf_one (axes : SearchAxes) (goal : SearchGoal) {P : Parts}
    (alg : (assemble axes goal P).Algo) (d : SearchDomain) (hk : P.robots.ok alg.1.k)
    (hpos : 1 ≤ alg.1.k) (he : P.exits = Family.Exits.One.meaning)
    (hdom : P.domain.ok (instanceOf d .one alg.1.k))
    (hs : P.speeds.profile (P.domain.speedRange P.goal.everyRobot) (fun _ => 1))
    (hw : P.goal.weightOk (instanceOf d .one alg.1.k)) :
    ∃ w, (assemble axes goal P).admits alg w := by
  refine assemble_admits_some_instance axes goal P alg (instanceOf d .one alg.1.k)
    (wellFormed_instanceOf P d .one alg.1.k hk hpos ?_ hdom hs hw) rfl
  rw [he]; exact exitsOne_ok_instanceOf _ _ _

#print axioms wellFormed_instanceOf
#print axioms assemble_admits_some_instance
end MobilityMatters.Assemble.Search.Compose
