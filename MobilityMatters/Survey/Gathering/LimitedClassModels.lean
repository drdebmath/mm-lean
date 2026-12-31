module

public import MobilityMatters.Formalization.Framework.InitialDiameter
public import MobilityMatters.Assemble.Plane.InitialDiameter
public import MobilityMatters.Assemble.Plane.ProgramClasses
public import MobilityMatters.Survey.Gathering.Models.LimitedCompassRigid
public import MobilityMatters.Survey.Gathering.Models.LimitedOneAxis
public import MobilityMatters.Survey.Gathering.Models.LimitedFsync
public import MobilityMatters.Formalization.Claims.Gathering.LimitedCompassRigid
public import MobilityMatters.Formalization.Claims.Gathering.LimitedOneAxis
public import MobilityMatters.Formalization.Claims.Gathering.LimitedFsync
public import MobilityMatters.Survey.Scattering.Goal

@[expose] public section

/-!
# The class models of the limited-visibility gathering variants (task #45, step 2a, 15 Nov 2026)

NOT GENERATED. Additive sibling models, with the initial Euclidean diameter `Δ₀`
(`ModelWithDelta0`), for the time bounds in `Δ₀` of three variants of `gathering` (coordinator
approval of task #45). The generated models `model_limited_compass_rigid`,
`model_limited_one_axis` and `model_limited_fsync` are not changed by this file; each class model
is the composition of the variant's generated parts on the generated axes with the **known unit of
distance** (`axes_*_known`, correction (d) of 16 Nov 2026, since hub task #98 (25 Nov 2026) the
generated axes themselves: [Poudel2021TimeOptimal] p.4 "Robots
agree on the unit of distance measure"; [Castenow2022Unifying] p.23:2, frames only "rotated and
inverted", and the absolute threshold `c = 1/2` of Definition 3, p.23:8), restricted to a program
class (`Model.onPrograms`; `*_toModel`, PROVED by `rfl`), with `delta0 w = worldDelta0 w` (the
diameter of the initial configuration).

* `model_limited_compass_rigid_square`, `model_limited_one_axis_square`: the square-confined
  programs (`SquareMove`), half-side `squareHalfSide = 1/√10`: the paper's `2 × 2` square at the
  viewing range `√10` ([Poudel2021TimeOptimal] p.4), rescaled to the model's radius `1`. The two
  variants are `async`, and their runs are the event runs (`limited_*_events`, PROVED), which is
  what `SquareMove` reads.
* `model_limited_fsync_hull`: the hull-confined programs (`HullConfined`,
  [Castenow2022Unifying] Theorem 4, p.23:9).

**The unit and the class are in the assumptions** (corrections (a) and (d) of 16 Nov 2026): each
class model carries the generated list of its variant followed by `("unit", "known")` and
`("programs", "square-confined")` or `("programs", "hull-confined")` (`assumptions_limited_compass_rigid_square`,
`assumptions_limited_one_axis_square`, `assumptions_limited_fsync_hull`), so that a statement whose
hypothesis is that list cannot be met by the unrestricted generated model. The survey records the
class as a precondition of the bounds.

**The class of starts** (correction (b)): Theorems 1 and 3 of [Poudel2021TimeOptimal] assume a
start connected at the *square* connectivity range (p.4: "the square connectivity range of √2", the
`2 × 2` square, Chebyshev distance `1` at viewing range `√10`, that is `squareHalfSide` at the
model's unit). The generated models admit every start connected at the visibility radius `1`, a
wider class. `squareStart_limited_compass_rigid` and `squareStart_limited_one_axis` are the starts
square-connected at `squareHalfSide` (`SquareConnectedStart`); the statements of
[Poudel2021TimeOptimal] are stated on them.

Non-vacuity (PROVED): `Δ₀` is unbounded on the instances every program admits
(`*_delta0_unbounded`), and on the square-connected starts (`*_delta0_unbounded_on`, which also
shows that the class is inhabited): `k` robots on a line at spacing `1/4` have a connected
visibility graph at radius `1`, are square-connected at `squareHalfSide` (`1/4 ≤ 1/√10`), and have
`Δ₀ ≥ (k - 1)/4`. Not formalised: a solver in either class (`Model.ProgramsMet`).

| item | Lean | status |
|---|---|---|
| known-unit axes | `axes_limited_compass_rigid_known`, `axes_limited_one_axis_known`, `axes_limited_fsync_known` | DEFINED |
| class lists | `assumptions_limited_compass_rigid_square`, `assumptions_limited_one_axis_square`, `assumptions_limited_fsync_hull` | DEFINED |
| models | `model_limited_compass_rigid_square`, `model_limited_one_axis_square`, `model_limited_fsync_hull` | DEFINED |
| classes of starts | `squareStart_limited_compass_rigid`, `squareStart_limited_one_axis` | DEFINED |
| relation | `*_assumptions`, `*_toModel`, `limited_compass_rigid_events`, `limited_one_axis_events` | PROVED |
| non-vacuity | `*_delta0_unbounded`, `*_delta0_unbounded_on`, `lineConfig_squareConnected` | PROVED |
-/
namespace MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.ProgramClasses
noncomputable section

/-- The half-side of the square of [Poudel2021TimeOptimal] (p.4: a `2 × 2` square at the viewing
range `√10`) at the model's visibility radius `1`. -/
def squareHalfSide : ℝ := 1 / Real.sqrt 10

/-! ## The known unit of distance (correction (d) of 16 Nov 2026)

Until hub task #98 (25 Nov 2026) the generated axes left the unit of distance at its default
`variable` (`PlaneAxes.unit`, `Assemble/Plane/Core.lean`), so the adversary could rescale a robot's
frame at every *Look*. The papers fix the unit:
* [Poudel2021TimeOptimal] p.4: "Robots agree on the unit of distance measure";
* [Castenow2022Unifying] p.23:2: the local coordinate system "can be arbitrarily rotated and
  inverted" (no scaling), and the collapsing threshold of Definition 3 (p.23:8, "we fix c = 1/2")
  is an absolute distance.
The class models are therefore built on the generated axes with `unit := .known` (every frame has
scale `1`; rotations and reflections are still the adversary's), with the parts unchanged: the
parts read the unit from the axes (`Compose.Parts.readings`, `Compose.Parts.framesOkRun`). Since
hub task #98 the generator routes the same unit (`PLANE_UNIT_ROUTING`), so the generated models
also have the known unit and `axes_*_known` equals the generated axes (the record update is the
identity); the names and the `_known_eq` lemmas are kept for their callers. The `("unit", "known")`
pair of the class lists is kept for continuity: the generated lists do not record the unit (it is
not a survey assumption, `axesToAssumptions`). -/

/-- The axes of `limited_compass_rigid` with the **known unit of distance**. -/
def axes_limited_compass_rigid_known : PlaneAxes :=
  { axes_limited_compass_rigid with unit := .known }

/-- The axes of `limited_one_axis` with the **known unit of distance**. -/
def axes_limited_one_axis_known : PlaneAxes :=
  { axes_limited_one_axis with unit := .known }

/-- The axes of `limited_fsync` with the **known unit of distance**. -/
def axes_limited_fsync_known : PlaneAxes :=
  { axes_limited_fsync with unit := .known }

/-- The **assumptions of the square-confined model** of `limited_compass_rigid`: the generated
list of the variant, the known unit (p.4) and the class of programs ([Poudel2021TimeOptimal] p.4). -/
def assumptions_limited_compass_rigid_square : Assumptions :=
  Claims.gathering.assumptions_limited_compass_rigid ++
    [("unit", "known"), ("programs", "square-confined")]

/-- The **assumptions of the square-confined model** of `limited_one_axis`: the generated list of
the variant, the known unit (p.4) and the class of programs ([Poudel2021TimeOptimal] p.4). -/
def assumptions_limited_one_axis_square : Assumptions :=
  Claims.gathering.assumptions_limited_one_axis ++
    [("unit", "known"), ("programs", "square-confined")]

/-- The **assumptions of the hull-confined model** of `limited_fsync`: the generated list of the
variant, the known unit (p.23:2) and the class of programs ([Castenow2022Unifying] Theorem 4,
p.23:9). -/
def assumptions_limited_fsync_hull : Assumptions :=
  Claims.gathering.assumptions_limited_fsync ++
    [("unit", "known"), ("programs", "hull-confined")]

/-- **The square-confined model of `limited_compass_rigid`**, with `Δ₀` and the known unit. The
time bounds of [Poudel2021TimeOptimal] (p.1, 2, 4; Theorem 3 p.21) are stated over it. -/
def model_limited_compass_rigid_square : ModelWithDelta0 where
  toModel := { squareModel axes_limited_compass_rigid_known goal_limited_compass_rigid
    parts_limited_compass_rigid rfl squareHalfSide with
    assumptions := assumptions_limited_compass_rigid_square }
  delta0 w := worldDelta0 w.1

/-- **The square-confined model of `limited_one_axis`**, with `Δ₀` and the known unit, on the
variant's goal (gathering at a point). The bounds of [Poudel2021TimeOptimal] for this variant are on
the relaxed goal, over `model_limited_one_axis_segment` (`Survey/Gathering/LimitedOneAxisSegment.lean`). -/
def model_limited_one_axis_square : ModelWithDelta0 where
  toModel := { squareModel axes_limited_one_axis_known goal_limited_one_axis
    parts_limited_one_axis rfl squareHalfSide with
    assumptions := assumptions_limited_one_axis_square }
  delta0 w := worldDelta0 w.1

/-- **The hull-confined model of `limited_fsync`**, with `Δ₀` and the known unit. The time bounds
of [Castenow2022Unifying] (Theorems 4 and 5, p.23:9) are stated over it. `HullConfined` asks for
hull confinement on **every** view and pattern input, not only on the views of admitted runs; the
extra views come from no admitted run, so Theorem 4 still implies the lower bound over this class,
and a λ-contracting protocol (defined on every configuration) is in it. -/
def model_limited_fsync_hull : ModelWithDelta0 where
  toModel := { hullModel axes_limited_fsync_known goal_limited_fsync parts_limited_fsync rfl with
    assumptions := assumptions_limited_fsync_hull }
  delta0 w := worldDelta0 w.1

theorem model_limited_compass_rigid_square_assumptions :
    model_limited_compass_rigid_square.assumptions = assumptions_limited_compass_rigid_square := rfl
theorem model_limited_one_axis_square_assumptions :
    model_limited_one_axis_square.assumptions = assumptions_limited_one_axis_square := rfl
theorem model_limited_fsync_hull_assumptions :
    model_limited_fsync_hull.assumptions = assumptions_limited_fsync_hull := rfl

/-- The **square-connected starts** of `model_limited_compass_rigid_square` (Theorem 3 of
[Poudel2021TimeOptimal], p.21, with the square connectivity range of p.4). -/
def squareStart_limited_compass_rigid (w : model_limited_compass_rigid_square.World) : Prop :=
  SquareConnectedStart squareHalfSide w.1

/-- The **square-connected starts** of `model_limited_one_axis_square` (Theorem 1 of
[Poudel2021TimeOptimal], p.4). -/
def squareStart_limited_one_axis (w : model_limited_one_axis_square.World) : Prop :=
  SquareConnectedStart squareHalfSide w.1

/-- The class models are the composed models of the variants' parts on the axes with the known
unit, restricted to the classes, with the unit and the class in the assumptions. (The generated
models are the same composition on the generated axes, which also have the known unit since hub
task #98, without the restriction.) -/
theorem model_limited_compass_rigid_square_toModel :
    model_limited_compass_rigid_square.toModel = { (Compose.composeT
      axes_limited_compass_rigid_known goal_limited_compass_rigid parts_limited_compass_rigid
        rfl).onPrograms
      (fun u : Compose.UniformAlgo (parts_limited_compass_rigid.readings
        axes_limited_compass_rigid_known goal_limited_compass_rigid) goal_limited_compass_rigid =>
        SquareMove parts_limited_compass_rigid axes_limited_compass_rigid_known
          goal_limited_compass_rigid squareHalfSide u.1) with
      assumptions := assumptions_limited_compass_rigid_square } := rfl
theorem model_limited_one_axis_square_toModel :
    model_limited_one_axis_square.toModel = { (Compose.composeT
      axes_limited_one_axis_known goal_limited_one_axis parts_limited_one_axis rfl).onPrograms
      (fun u : Compose.UniformAlgo (parts_limited_one_axis.readings axes_limited_one_axis_known
        goal_limited_one_axis) goal_limited_one_axis =>
        SquareMove parts_limited_one_axis axes_limited_one_axis_known
          goal_limited_one_axis squareHalfSide u.1) with
      assumptions := assumptions_limited_one_axis_square } := rfl
theorem model_limited_fsync_hull_toModel :
    model_limited_fsync_hull.toModel = { (Compose.composeT
      axes_limited_fsync_known goal_limited_fsync parts_limited_fsync rfl).onPrograms
      (fun u : Compose.UniformAlgo (parts_limited_fsync.readings axes_limited_fsync_known
        goal_limited_fsync) goal_limited_fsync => HullConfined u.1) with
      assumptions := assumptions_limited_fsync_hull } := rfl

/-- The known-unit axes are the generated ones with `unit := .known` (since hub task #98 the
generated axes already have it, so the update changes nothing). -/
theorem axes_limited_compass_rigid_known_eq :
    axes_limited_compass_rigid_known = { axes_limited_compass_rigid with unit := .known } := rfl
theorem axes_limited_one_axis_known_eq :
    axes_limited_one_axis_known = { axes_limited_one_axis with unit := .known } := rfl
theorem axes_limited_fsync_known_eq :
    axes_limited_fsync_known = { axes_limited_fsync with unit := .known } := rfl

/-- The async variants run on event runs (the class `SquareMove` reads those). -/
theorem limited_compass_rigid_events :
    (parts_limited_compass_rigid.readings axes_limited_compass_rigid_known
      goal_limited_compass_rigid).events := by
  refine ⟨?_, rfl⟩; show PlaneScheduler.async = .async; rfl
theorem limited_one_axis_events :
    (parts_limited_one_axis.readings axes_limited_one_axis_known goal_limited_one_axis).events := by
  refine ⟨?_, rfl⟩; show PlaneScheduler.async = .async; rfl

/-! ## Non-vacuity: lines of robots -/

/-- The point `(x, 0)`. -/
def linePoint (x : ℝ) : P := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, 0]

theorem dist_linePoint (x y : ℝ) : dist (linePoint x) (linePoint y) = |x - y| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [linePoint, Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- `k` robots on the `x`-axis at spacing `1/4`. -/
def lineConfig (k : ℕ) : Config k := fun i => linePoint ((i : ℝ) / 4)

/-- A graph on `Fin k` in which every robot is joined to the next one is connected. -/
theorem connected_of_adj_succ {k : ℕ} (G : SimpleGraph (Fin k)) (hk : 0 < k)
    (hadj : ∀ m (hm : m + 1 < k), G.Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩) : G.Connected := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hreach : ∀ m (hm : m < k), G.Reachable ⟨0, hk⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hadj m hm).reachable
  exact ⟨fun u v => (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩

theorem lineConfig_connected (k : ℕ) (hk : 0 < k) :
    (Survey.Scattering.visibilityGraph 1 (lineConfig k)).Connected := by
  refine connected_of_adj_succ _ hk (fun m hm => ?_)
  rw [Survey.Scattering.visibilityGraph, SimpleGraph.fromRel_adj]
  refine ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
  show dist (lineConfig k _) (lineConfig k _) ≤ 1
  simp only [lineConfig, dist_linePoint]
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem quarter_le_squareHalfSide : (1 : ℝ) / 4 ≤ squareHalfSide := by
  unfold squareHalfSide
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : Real.sqrt 10 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

/-- The line of `k` robots at spacing `1/4` is **square-connected** at `squareHalfSide`. -/
theorem lineConfig_squareConnected (k : ℕ) (hk : 0 < k) :
    SquareConnected squareHalfSide (lineConfig k) := by
  refine connected_of_adj_succ _ hk (fun m hm => ⟨by simp [Fin.ext_iff], ?_, ?_⟩)
  · simp only [lineConfig, linePoint]
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_zero]
    have := quarter_le_squareHalfSide
    push_cast
    rw [abs_le]; constructor <;> linarith
  · simp only [lineConfig, linePoint]
    simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply, Matrix.cons_val_one]
    have := quarter_le_squareHalfSide
    simp; linarith

theorem lineConfig_delta0 (k : ℕ) (hk : 0 < k) :
    ((k : ℝ) - 1) / 4 ≤ configDelta0 (lineConfig k) := by
  have h := dist_le_configDelta0 (lineConfig k) ⟨k - 1, by omega⟩ ⟨0, hk⟩
  simp only [lineConfig, dist_linePoint] at h
  refine le_trans (le_of_eq ?_) (le_trans (le_abs_self _) h)
  have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp [this]

/-- The instance of the line of `k` robots. -/
def lineWorld (k : ℕ) : PlaneWorld := ⟨k, { start := lineConfig k, pattern := 0 }⟩


/-- The team-from-instance run of a program on an allowed team has that team. -/
theorem uniformRun_fst (axes : PlaneAxes) (goal : PlaneGoal) (R : Compose.Readings axes)
    (hidle : R.AdmitsIdle goal) (u : Compose.UniformAlgo R goal) (k : ℕ)
    (hk : TeamOk goal.team k) : (Compose.uniformRun axes goal R hidle u () k).1 = k := by
  unfold Compose.uniformRun
  have key : ∀ (p : Prop) [Decidable p] (f : p → (Compose.modelOf axes goal R).Algo)
      (g : ¬ p → (Compose.modelOf axes goal R).Algo), p → (∀ h, (f h).1 = k) →
      (dite p f g).1 = k := by
    intro p _ f g hp hf
    rw [dite_eq_left hp]; exact hf hp
  classical
  exact key _ _ _ hk (fun _ => rfl)

theorem lineWorld_delta0 (k : ℕ) (hk : 0 < k) : ((k : ℝ) - 1) / 4 ≤ worldDelta0 (lineWorld k) :=
  lineConfig_delta0 k hk

/-- A natural number of robots whose line has `Δ₀ ≥ N`, at least two. -/
theorem exists_team (N : ℝ) : ∃ k : ℕ, 2 ≤ k ∧ N ≤ ((k : ℝ) - 1) / 4 := by
  obtain ⟨m, hm⟩ := exists_nat_ge (4 * N + 1)
  refine ⟨m + 2, by omega, ?_⟩
  push_cast; linarith

theorem model_limited_compass_rigid_square_delta0_unbounded :
    model_limited_compass_rigid_square.Delta0Unbounded := by
  intro alg N
  obtain ⟨k, hk, hN⟩ := exists_team N
  refine ⟨⟨lineWorld k, hk, trivial, lineConfig_connected k (by omega)⟩, ?_,
    hN.trans (lineWorld_delta0 k (by omega))⟩
  exact uniformRun_fst _ _ _ _ alg.1 k hk

theorem model_limited_one_axis_square_delta0_unbounded :
    model_limited_one_axis_square.Delta0Unbounded := by
  intro alg N
  obtain ⟨k, hk, hN⟩ := exists_team N
  refine ⟨⟨lineWorld k, hk, trivial, lineConfig_connected k (by omega)⟩, ?_,
    hN.trans (lineWorld_delta0 k (by omega))⟩
  exact uniformRun_fst _ _ _ _ alg.1 k hk

theorem model_limited_fsync_hull_delta0_unbounded :
    model_limited_fsync_hull.Delta0Unbounded := by
  intro alg N
  obtain ⟨k, hk, hN⟩ := exists_team N
  refine ⟨⟨lineWorld k, hk, trivial, lineConfig_connected k (by omega)⟩, ?_,
    hN.trans (lineWorld_delta0 k (by omega))⟩
  exact uniformRun_fst _ _ _ _ alg.1 k hk

theorem model_limited_compass_rigid_square_delta0_unbounded_on :
    model_limited_compass_rigid_square.Delta0UnboundedOn squareStart_limited_compass_rigid := by
  intro alg N
  obtain ⟨k, hk, hN⟩ := exists_team N
  refine ⟨⟨lineWorld k, hk, trivial, lineConfig_connected k (by omega)⟩, ?_,
    lineConfig_squareConnected k (by omega), hN.trans (lineWorld_delta0 k (by omega))⟩
  exact uniformRun_fst _ _ _ _ alg.1 k hk

theorem model_limited_one_axis_square_delta0_unbounded_on :
    model_limited_one_axis_square.Delta0UnboundedOn squareStart_limited_one_axis := by
  intro alg N
  obtain ⟨k, hk, hN⟩ := exists_team N
  refine ⟨⟨lineWorld k, hk, trivial, lineConfig_connected k (by omega)⟩, ?_,
    lineConfig_squareConnected k (by omega), hN.trans (lineWorld_delta0 k (by omega))⟩
  exact uniformRun_fst _ _ _ _ alg.1 k hk

end
end MobilityMatters.Survey.Gathering.Models
