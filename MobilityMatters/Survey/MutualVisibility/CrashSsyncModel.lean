module

public import MobilityMatters.Assemble.Plane.MobilityFault
public import MobilityMatters.Formalization.Claims.MutualVisibility.CrashSsync

@[expose] public section

/-!
# The model of the variant `crash_ssync` of the family `mutual-visibility`

Hand-written leaf module of hub task 6908 (contract approved by the coordinator, 24 Dec 2026):
opaque point robots with lights, non-rigid fair SSYNC, a common movement budget, a fixed reference
point (beacon) `P*` seen in every Look, and any number of mobility faults.

**Source.** [Shukla2026BudgetConstrained] Theorem 1, p. 20: "There exists a collision-free
deterministic algorithm that solves the mutual visibility problem in O(n) epochs for SSYNC robots
with non-rigid, budget-constrained movements under the FALL light model using only 12 light colors
and tolerating an arbitrary number of mobility faults."  Model pp. 4-6, problem definition p. 6.
Quantifiers: ∃ one program (n unknown, p. 4) ∀ n ≥ 3, distinct start, `P*` outside the initial hull,
budget `B > 0`, `δ > 0` ∀ fault set and fault times, fair SSYNC schedule, frames, non-rigid stops
∃ `T` at which the goal holds; `T` is O(n) epochs, the constant independent of `B`, `δ` and `P*`.

| source | Lean name | status |
|---|---|---|
| pp. 4-6 instance: n ≥ 3, distinct start, `P*` strictly outside the hull (p. 5), `B`, `δ` | `CSWorld` | DEFINITION |
| p. 5 Look: visible robots with lights, `P*`, own remaining budget | `CSView`, `csView` | DEFINITION |
| pp. 4-5 one deterministic anonymous program, the light its only memory | `CSAlgo` | DEFINITION |
| p. 5 a faulty robot computes and recolours, does not move, spends nothing | `csStep` | DEFINITION |
| pp. 2-6 non-rigid fair SSYNC, faults "at any stage" (p. 5) | `CSAdmitted` | DEFINITION |
| p. 6 goal, Lemma 21 (p. 19), Lemma 23 (budget), termination (p. 15) | `CSGoalFrom`, `CSSolves` | DEFINITION |
| p. 2 epochs | `CSTimeBound` | DEFINITION |
| the model | `model_crash_ssync`, `model_crash_ssync_assumptions` | DEFINITION; list PROVED |
| Theorem 1, p. 20, with Lemma 10, p. 15 (at most four moves) | `shuklaTheorem1` | STATED ONLY |
| row `obligation_Shukla2026BudgetConstrained_crash_ssync_0` | `csRowShukla` | STATED ONLY |
| that row follows from Theorem 1 as stated here | `cs_row_of_theorem1` | PROVED (CONDITIONAL: `shuklaTheorem1`) |
| row `obligation_lb_DiLuna2017Mutual_crash_ssync_0` | `cs_lb_row` | PROVED: own argument through mobility faults; the source's fault-free bound is NOT STATED; rests on the reading that faulty robots terminate too; without it the bound is open here |
| [DiLuna2017Mutual] Section 7, p. 55, fault-free one-colour bound | none | NOT STATED |
| row `obligation_optimal_colours_crash_ssync` | `csRowOptimalColours` | STATED ONLY (lower half PROVED, upper half not) |
| that row follows from Theorem 1 as stated here | `cs_optimal_of_theorem1` | PROVED (CONDITIONAL: `shuklaTheorem1`) |
| (ours) the half-turn about a robot moves `P*` | `cs_halfTurn_moves_beacon` | PROVED |
| (ours) every instance has an admitted run, for every program and fault set | `csSyncAdv_admitted` | PROVED |
| (ours) a program that solves the triangle within one epoch and fails on three collinear robots | `csHaltNow_solves`, `csHaltNow_bound`, `csHaltNow_fails` | PROVED (evidence for no row) |

**Measures.** `size` and `team` are the number of robots; `colours` is the number of lights and
`bits` its binary logarithm (rounded up), the light being the only memory; `time` is the least number
of epochs after which the goal holds in every admitted run (`timeBounded` says that there is one).
`edges` and `degree` are 0 because there is no graph; `agents` is 0 because a program is not tied to
a team: the team is read from the instance (`teamAt`).

**Readings approved in the contract.**
* Every robot terminates, faulty ones included: a faulty robot cannot tell that it is faulty (p. 5)
  and runs the termination rule of p. 15.  The problem definition (p. 6) asks only for sight at `T`,
  so the upper row is stronger here than p. 6.
* The observers are the robots not immobile at `T` (p. 6); the targets are all other robots.
* Frames are chosen anew at every activation, reflections and units included (p. 5, "its current
  local coordinate system").  If the authors mean one fixed frame per robot, the upper row is stronger
  than the source.  The proof of `cs_lb_row` uses one fixed common frame, so it holds in both readings.
* Collision-free means that the paths of two robots in one round are disjoint segments (Lemma 21),
  which is stricter than distinct positions between rounds.
* The budget is a duty of the program: moves are not clipped, and a run that overspends misses the
  goal.  Only distance actually travelled is debited.

**Other deviations.** A fault strikes between two rounds or cuts the current move short.  Visible
robots at one point with one light count once (a collision breaks the goal anyway).  An epoch counts
a terminated robot as active when it is scheduled.

**No exclusions.** The model excludes no start.  The half-turn argument of hub task 6891
(`MobilityAsync/ExclusionCounterexample.lean`) needs a half-turn about a robot that keeps every view;
here it would have to fix `P*`, which `cs_halfTurn_moves_beacon` rules out.  That the upper row is
true at this model is not shown.

**The one-colour bound.** [DiLuna2017Mutual] Section 7 is fault-free and gives the robots no extra
information.  Fault-free runs of this model still show `P*` and the remaining budget, which can act as
memory, and the source's argument has the gap recorded in `Variants/MutualVisibility/Lights.lean`; so
its bound is bound to no reading of this model.

**Finding on the printed algorithm** (by hand, checked with exact arithmetic, NOT in Lean; it concerns
the printed rules, not the existence claim of Theorem 1).  G1, p. 8 against Lemma 20, p. 19: the ends
of a three-robot line with a faulty middle robot can step to a new common line that contains `P*`, and
the later radial moves never leave it.  G2, p. 10 and p. 15: on a four-robot line with faulty ends the
ends can reach their last colour before the inner robots act, which then have no rule.  The numbers
are in the notes of hub task 6908.  The 12-colour program is a later task.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane
open MobilityMatters.Plane

noncomputable section
open Classical

/-- An instance ([Shukla2026BudgetConstrained], pp. 4-6).  The program is given neither the team,
nor the initial budget, nor `δ`. -/
structure CSWorld where
  /-- The number of robots. -/
  k : ℕ
  /-- At least three robots (p. 6). -/
  three : 3 ≤ k
  /-- The initial positions. -/
  start : Config k
  /-- The initial positions are distinct. -/
  inj : Function.Injective start
  /-- The fixed reference point `P*`. -/
  beacon : P
  /-- `P*` is outside the initial convex hull (p. 5). -/
  outside : beacon ∉ convexHull ℝ (Set.range start)
  /-- The common movement budget `B`. -/
  budget : ℝ
  /-- The budget is positive. -/
  budget_pos : 0 < budget
  /-- The least distance covered by a move that is stopped early. -/
  δ : ℝ
  /-- `δ` is positive. -/
  δ_pos : 0 < δ

/-- What a Look returns, in the robot's local coordinates. -/
structure CSView (c : ℕ) where
  /-- The robot's own position. -/
  own : P
  /-- The robot's own light. -/
  ownLight : Fin c
  /-- Positions and lights of the robot itself and of the robots it sees, without multiplicity. -/
  seen : Finset (P × Fin c)
  /-- The reference point `P*`, never hidden (p. 5). -/
  beacon : P
  /-- The robot's remaining budget in its unit of length (p. 5). -/
  left : ℝ

/-- A program: deterministic, the same for every robot and every team, with no memory but the
light (pp. 4-5). -/
structure CSAlgo where
  /-- The number of colours. -/
  c : ℕ
  /-- The colour of every robot at the start. -/
  init : Fin c
  /-- The new colour and the destination, in local coordinates. -/
  compute : CSView c → Fin c × P
  /-- Whether the robot terminates at this view. -/
  halt : CSView c → Bool

/-- A configuration between two rounds. -/
structure CSState (k c : ℕ) where
  /-- The positions. -/
  pos : Config k
  /-- The lights. -/
  light : Fin k → Fin c
  /-- The remaining budgets. -/
  left : Fin k → ℝ
  /-- The robots that have terminated. -/
  halted : Fin k → Prop

/-- The choices of the adversary. -/
structure CSAdv (k : ℕ) where
  /-- The robots active in each round. -/
  active : ℕ → Set (Fin k)
  /-- The local frame of each robot in each round. -/
  frames : ℕ → Fin k → Frame
  /-- The fraction of the planned segment that a moving robot covers. -/
  reach : ℕ → Fin k → ℝ
  /-- The robots with a mobility fault, and when it strikes. -/
  faults : MobilityMatters.Assemble.PlaneEvents.MobilityData k

/-- The view of robot `i` in the frame `F`: opaque robots block sight, `P*` is always seen. -/
def csView {k c : ℕ} (b : P) (F : Frame) (s : CSState k c) (i : Fin k) : CSView c where
  own := F.toLocal (s.pos i)
  ownLight := s.light i
  seen := (Finset.univ.filter fun j => j = i ∨ SeesOpaque s.pos i j).image
    fun j => (F.toLocal (s.pos j), s.light j)
  beacon := F.toLocal b
  left := F.scale * s.left i

/-- The destination that robot `i` computes, in global coordinates. -/
def csDest {k : ℕ} (alg : CSAlgo) (b : P) (F : Frame) (s : CSState k alg.c) (i : Fin k) : P :=
  F.toGlobal (alg.compute (csView b F s i)).2

/-- One SSYNC round.  An active robot that has not terminated looks; it either terminates for ever,
keeping its colour and place, or sets its light and moves.  An immobile robot recolours but does not
move.  The distance travelled is taken from the budget, so an immobile robot spends nothing (p. 5). -/
def csStep {k : ℕ} (alg : CSAlgo) (b : P) (a : CSAdv k) (t : ℕ) (s : CSState k alg.c) :
    CSState k alg.c :=
  let v := fun i => csView b (a.frames t i) s i
  let acts := fun i => i ∈ a.active t ∧ ¬ s.halted i ∧ alg.halt (v i) = false
  let pos' : Config k := fun i =>
    if acts i ∧ ¬ a.faults.Immobile t i then
      AffineMap.lineMap (s.pos i) (csDest alg b (a.frames t i) s i) (a.reach t i)
    else s.pos i
  { pos := pos'
    light := fun i => if acts i then (alg.compute (v i)).1 else s.light i
    left := fun i => s.left i - dist (s.pos i) (pos' i)
    halted := fun i => s.halted i ∨ (i ∈ a.active t ∧ alg.halt (v i) = true) }

/-- The run of a program on an instance: full budgets, equal lights, no robot terminated at time 0. -/
def csRun (alg : CSAlgo) (w : CSWorld) (a : CSAdv w.k) : ℕ → CSState w.k alg.c
  | 0 => ⟨w.start, fun _ => alg.init, fun _ => w.budget, fun _ => False⟩
  | t + 1 => csStep alg w.beacon a t (csRun alg w a t)

/-- The admitted adversaries: every round activates some robot, every robot is active infinitely
often, and a move reaches its destination or covers at least `δ`.  Only in the round in which its
fault strikes may a robot stop anywhere on its segment (p. 5, "at any stage"). -/
def CSAdmitted (alg : CSAlgo) (w : CSWorld) (a : CSAdv w.k) : Prop :=
  (∀ t, (a.active t).Nonempty) ∧ (∀ i T, ∃ t ≥ T, i ∈ a.active t) ∧
  ∀ t i, a.reach t i ∈ Set.Icc (0 : ℝ) 1 ∧
    ((i ∈ a.faults.faulty ∧ a.faults.faultAt i = t + 1) ∨
      let s := csRun alg w a t
      let d := csDest alg w.beacon (a.frames t i) s i
      NonRigidMove w.δ (s.pos i) d (AffineMap.lineMap (s.pos i) d (a.reach t i)))

/-- The goal at time `T`: (1) in every round the paths of two robots are disjoint (Lemma 21, p. 19);
(2) no robot ever spends more than its budget; (3) at `T` every robot, faulty ones included, has
terminated; (4) every robot not immobile at `T` sees every other robot, faulty or not (p. 6). -/
def CSGoalFrom (alg : CSAlgo) (w : CSWorld) (a : CSAdv w.k) (T : ℕ) : Prop :=
  let r := csRun alg w a
  (∀ t i j, i ≠ j → Disjoint (segment ℝ ((r t).pos i) ((r (t + 1)).pos i))
      (segment ℝ ((r t).pos j) ((r (t + 1)).pos j))) ∧
  (∀ t i, 0 ≤ (r t).left i) ∧ (∀ i, (r T).halted i) ∧
  ∀ i, ¬ a.faults.Immobile T i → ∀ j, j ≠ i → SeesOpaque (r T).pos i j

/-- The program solves the instance: every admitted run reaches the goal. -/
def CSSolves (alg : CSAlgo) (w : CSWorld) : Prop :=
  ∀ a, CSAdmitted alg w a → ∃ T, CSGoalFrom alg w a T

/-- `m` epochs suffice: the goal holds at every `T` such that `[0, T]` contains `m` epochs. -/
def CSTimeBound (alg : CSAlgo) (w : CSWorld) (m : ℕ) : Prop :=
  ∀ a, CSAdmitted alg w a → ∀ T, EpochsBetween a.active m 0 T → CSGoalFrom alg w a T

/-- The model of the variant `crash_ssync` (see the module docstring for the measures). -/
def model_crash_ssync : Model where
  assumptions := [("body", "point"), ("faults", "mobility"), ("memory", "lights"),
    ("scheduler", "ssync"), ("visibility", "unlimited")]
  World := CSWorld
  Algo := CSAlgo
  goal := CSSolves
  Solves := CSSolves
  team w := w.k
  size w := w.k
  edges _ := 0
  degree _ := 0
  agents _ := 0
  teamAt _ w := w.k
  colours a := a.c
  bits a _ := Nat.clog 2 a.c
  time a w := sInf {m | CSTimeBound a w m}
  timeBounded a w := ∃ m, CSTimeBound a w m

/-- The assumptions of the model are those the survey records for the variant. -/
theorem model_crash_ssync_assumptions : model_crash_ssync.assumptions = Claims.mutual_visibility.assumptions_crash_ssync := rfl

/-- The half-turn about a robot's initial position moves `P*`, because `P*` is outside the initial
hull; so the half-turn argument of hub task 6891 does not apply to this model. -/
theorem cs_halfTurn_moves_beacon (w : CSWorld) (b : Fin w.k) :
    Equiv.pointReflection (w.start b) w.beacon ≠ w.beacon := by
  intro h
  have : w.beacon = w.start b := by
    ext x
    have := congrArg (fun p : P => p x) h
    simp [Equiv.pointReflection_apply] at this
    linarith
  exact w.outside (this ▸ subset_convexHull ℝ _ ⟨b, rfl⟩)

/-! Static runs -/

/-- The adversary that activates every robot in every round, with one fixed common frame and full
moves; the robots of `f` are faulty from the start. -/
def csSyncAdv (k : ℕ) (f : Set (Fin k)) : CSAdv k :=
  ⟨fun _ => Set.univ, fun _ _ => compassFrame, fun _ _ => 1, ⟨f, fun _ => 0⟩⟩

/-- That adversary is admitted, for every program, instance and fault set. -/
theorem csSyncAdv_admitted (alg : CSAlgo) (w : CSWorld) (f : Set (Fin w.k)) :
    CSAdmitted alg w (csSyncAdv w.k f) := by
  refine ⟨fun t => ⟨⟨0, by have := w.three; omega⟩, trivial⟩, fun i T => ⟨T, le_rfl, trivial⟩,
    fun t i => ⟨by simp [csSyncAdv], Or.inr ?_⟩⟩
  simp only [csSyncAdv, AffineMap.lineMap_apply_one]
  exact ⟨right_mem_segment ℝ _ _, Or.inl rfl⟩

/-- With all robots faulty from the start nobody moves and nothing is spent. -/
theorem cs_allFaulty_static (alg : CSAlgo) (w : CSWorld) (t : ℕ) :
    (csRun alg w (csSyncAdv w.k Set.univ) t).pos = w.start ∧
    (csRun alg w (csSyncAdv w.k Set.univ) t).left = fun _ => w.budget := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have hi : ∀ i, (csSyncAdv w.k Set.univ).faults.Immobile t i := fun i => ⟨trivial, Nat.zero_le _⟩
    simp only [csRun, csStep, hi, not_true, and_false, ite_false, dist_self, sub_zero]
    exact ⟨ih.1, ih.2⟩

/-- With one colour, every robot of a program that solves the instance terminates at its first view:
if all robots are faulty from the start, no view ever changes, and all of them must terminate.  This
uses clause (3) of `CSGoalFrom` for faulty robots. -/
theorem cs_halts_first (alg : CSAlgo) (hc : alg.c ≤ 1) (w : CSWorld) (hs : CSSolves alg w)
    (i : Fin w.k) :
    alg.halt (csView w.beacon compassFrame (csRun alg w (csSyncAdv w.k Set.univ) 0) i) = true := by
  obtain ⟨T, -, -, hh, -⟩ := hs _ (csSyncAdv_admitted alg w Set.univ)
  by_contra hne
  have hsub : Subsingleton (Fin alg.c) := by
    rw [Fin.subsingleton_iff_le_one]; exact hc
  have hv : ∀ t, csView w.beacon compassFrame (csRun alg w (csSyncAdv w.k Set.univ) t) i =
      csView w.beacon compassFrame (csRun alg w (csSyncAdv w.k Set.univ) 0) i := by
    intro t
    have hl : (csRun alg w (csSyncAdv w.k Set.univ) t).light =
        (csRun alg w (csSyncAdv w.k Set.univ) 0).light := Subsingleton.elim _ _
    simp only [csView, (cs_allFaulty_static alg w t).1, (cs_allFaulty_static alg w t).2, hl]
    rfl
  have : ∀ t, ¬ (csRun alg w (csSyncAdv w.k Set.univ) t).halted i := by
    intro t
    induction t with
    | zero => exact id
    | succ t ih =>
      rintro (h | ⟨-, h⟩)
      · exact ih h
      · exact hne ((congrArg alg.halt (hv t)).symm.trans h)
  exact this T (hh i)

/-! Two worlds -/

/-- A point above all robots is outside their convex hull. -/
theorem cs_outside_of_gt {k : ℕ} {s : Config k} {b : P} (h : ∀ i, (s i) 1 < b 1) :
    b ∉ convexHull ℝ (Set.range s) := by
  have hc : Convex ℝ {p : P | p 1 < b 1} := by
    intro x hx y hy a c ha hc hac
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
    rcases ha.eq_or_lt with rfl | ha
    · have : c = 1 := by linarith
      subst this; linarith
    · have h1 := mul_lt_mul_of_pos_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy.le hc
      have h3 : a * b 1 + c * b 1 = b 1 := by rw [← add_mul, hac, one_mul]
      linarith
  intro hb
  have : b 1 < b 1 := convexHull_min (Set.range_subset_iff.2 h) hc hb
  exact lt_irrefl _ this

/-- Three robots at the corners of a triangle. -/
def csTriS : Config 3 := ![!₂[0, 0], !₂[1, 0], !₂[0, 1]]
/-- The triangle with a fourth robot, hidden from robot 0 by robot 1. -/
def csHidS : Config 4 := ![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[2, 0]]
/-- Three collinear robots. -/
def csLinS : Config 3 := ![!₂[0, 0], !₂[1, 0], !₂[2, 0]]
/-- The reference point of the three example instances. -/
def csBeacon : P := !₂[5, 5]

/-- The robots of the triangle are at distinct positions. -/
theorem csTriS_inj : Function.Injective csTriS := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  have h1 := congrArg (fun p : P => p 1) h
  fin_cases i <;> fin_cases j <;> simp [csTriS] at h0 h1 ⊢

/-- The four robots are at distinct positions. -/
theorem csHidS_inj : Function.Injective csHidS := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  have h1 := congrArg (fun p : P => p 1) h
  fin_cases i <;> fin_cases j <;> simp [csHidS] at h0 h1 ⊢

/-- The three collinear robots are at distinct positions. -/
theorem csLinS_inj : Function.Injective csLinS := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  fin_cases i <;> fin_cases j <;> simp [csLinS] at h0 ⊢

/-- The instance on the triangle, with budget 1 and `δ = 1`. -/
def csTriW : CSWorld := ⟨3, le_rfl, csTriS, csTriS_inj, csBeacon,
  cs_outside_of_gt (by intro i; fin_cases i <;> simp [csTriS, csBeacon]), 1, one_pos, 1, one_pos⟩
/-- The instance with the hidden fourth robot, with the same `P*` and budget. -/
def csHidW : CSWorld := ⟨4, by omega, csHidS, csHidS_inj, csBeacon,
  cs_outside_of_gt (by intro i; fin_cases i <;> simp [csHidS, csBeacon]), 1, one_pos, 1, one_pos⟩
/-- The instance on three collinear robots. -/
def csLinW : CSWorld := ⟨3, le_rfl, csLinS, csLinS_inj, csBeacon,
  cs_outside_of_gt (by intro i; fin_cases i <;> simp [csLinS, csBeacon]), 1, one_pos, 1, one_pos⟩

/-- Coordinates of an open segment. -/
theorem cs_seg_coord {x y z : P} (h : z ∈ openSegment ℝ x y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b = 1 ∧ z 0 = a * x 0 + b * y 0 ∧ z 1 = a * x 1 + b * y 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  exact ⟨a, b, ha, hb, hab, by simp, by simp⟩

/-- In the triangle every robot sees every other robot. -/
theorem csTriS_sees (i j : Fin 3) (hij : j ≠ i) : SeesOpaque csTriS i j := by
  intro l hli hlj h
  obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := cs_seg_coord h
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [csTriS] at * <;> linarith

/-- Robot 0 sees robots 1 and 2 also when the fourth robot is present. -/
theorem csHidS_sees (j : Fin 4) (hj : j = 1 ∨ j = 2) : SeesOpaque csHidS 0 j := by
  intro l hli hlj h
  obtain ⟨a, b, ha, hb, hab, h0, h1⟩ := cs_seg_coord h
  rcases hj with rfl | rfl <;> fin_cases l <;> simp [csHidS] at *
  linarith

/-- Robot 0 does not see the fourth robot. -/
theorem csHidS_hidden : ¬ SeesOpaque csHidS 0 3 := by
  intro h
  refine h 1 (by decide) (by decide) ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext x; fin_cases x <;> simp [csHidS]

/-- The two ends of the line do not see each other. -/
theorem csLinS_hidden : ¬ SeesOpaque csLinS 0 2 := by
  intro h
  refine h 1 (by decide) (by decide) ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext x; fin_cases x <;> simp [csLinS]

/-- Robot 0 has the same first view with and without the hidden fourth robot. -/
theorem cs_view_eq (alg : CSAlgo) :
    csView csBeacon compassFrame (csRun alg csTriW (csSyncAdv 3 Set.univ) 0) (0 : Fin 3) =
    csView csBeacon compassFrame (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) 0) (0 : Fin 4) := by
  have hs : ((Finset.univ.filter fun j : Fin 3 => j = 0 ∨ SeesOpaque csTriS 0 j).image
      fun j => (compassFrame.toLocal (csTriS j), alg.init)) =
    ((Finset.univ.filter fun j : Fin 4 => j = 0 ∨ SeesOpaque csHidS 0 j).image
      fun j => (compassFrame.toLocal (csHidS j), alg.init)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, -, rfl⟩
      fin_cases j
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (csHidS_sees 1 (Or.inl rfl)), rfl⟩
      · exact ⟨2, Or.inr (csHidS_sees 2 (Or.inr rfl)), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      fin_cases j
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr (csTriS_sees 0 1 (by decide)), rfl⟩
      · exact ⟨2, Or.inr (csTriS_sees 0 2 (by decide)), rfl⟩
      · rcases hj with h | h
        · exact absurd h (by decide)
        · exact absurd h csHidS_hidden
  show CSView.mk _ _ _ _ _ = CSView.mk _ _ _ _ _
  congr 1

/-- A robot of four other than robot 0 is robot 1, 2 or 3. -/
theorem cs_mem123 : ∀ i : Fin 4, i ≠ 0 → i ∈ ({1, 2, 3} : Set (Fin 4)) := by
  intro i hi
  fin_cases i <;> simp at hi ⊢

/-- No one-colour program solves both the triangle and the instance with the hidden robot.  Robot 0
terminates at its first view of the triangle (`cs_halts_first`), hence also in the second instance;
with the other three robots faulty from the start nothing moves, and it never sees robot 3. -/
theorem cs_one_colour_fails (alg : CSAlgo) (hc : alg.c ≤ 1) :
    ¬ (CSSolves alg csTriW ∧ CSSolves alg csHidW) := by
  rintro ⟨h3, h4⟩
  have hh : alg.halt (csView csBeacon compassFrame
      (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) 0) (0 : Fin 4)) = true :=
    (congrArg alg.halt (cs_view_eq alg)).symm.trans (cs_halts_first alg hc csTriW h3 (0 : Fin 3))
  obtain ⟨T, -, -, -, hsee⟩ := h4 _ (csSyncAdv_admitted alg csHidW ({1, 2, 3} : Set (Fin 4)))
  have hinv : ∀ t, (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) t).pos = csHidS ∧
      (t ≠ 0 → (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) t).halted (0 : Fin 4)) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, fun h => absurd rfl h⟩
    | succ t ih =>
      have h0 : alg.halt (csView csBeacon compassFrame
          (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) t) (0 : Fin 4)) = true ∨
          (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) t).halted (0 : Fin 4) := by
        by_cases ht : t = 0
        · subst ht; exact Or.inl hh
        · exact Or.inr (ih.2 ht)
      refine ⟨?_, fun _ => ?_⟩
      · funext i
        show (if _ then _ else (csRun alg csHidW (csSyncAdv 4 {1, 2, 3}) t).pos i) = _
        rw [ite_eq_right, ih.1]
        rintro ⟨⟨-, h1, h2⟩, h3⟩
        by_cases hi : i = (0 : Fin 4)
        · subst hi
          rcases h0 with h | h
          · exact Bool.false_ne_true (h2.symm.trans h)
          · exact h1 h
        · refine h3 ⟨?_, Nat.zero_le _⟩
          exact cs_mem123 i hi
      · rcases h0 with h | h
        · exact Or.inr ⟨trivial, h⟩
        · exact Or.inl h
  have h0 : ¬ (csSyncAdv 4 {1, 2, 3}).faults.Immobile T (0 : Fin 4) := by
    rintro ⟨h, -⟩
    change (0 : Fin 4) ∈ ({1, 2, 3} : Set (Fin 4)) at h
    simp at h
  have := hsee (0 : Fin 4) h0 (3 : Fin 4) (Fin.ne_of_val_ne (by norm_num))
  exact csHidS_hidden ((congrArg (fun p : Config 4 => SeesOpaque p 0 3) (hinv T).1).mp this)

/-- **The one-colour row, at the model**: no program with one colour solves every instance.
Own argument through mobility faults; the source's fault-free bound ([DiLuna2017Mutual], Section 7,
p. 55) is NOT STATED.  It rests on the reading that faulty robots terminate too; without it the bound
is open here.  The proof uses one fixed common frame throughout. -/
theorem cs_lb_row : Claims.mutual_visibility.obligation_lb_DiLuna2017Mutual_crash_ssync_0
    model_crash_ssync model_crash_ssync_assumptions := by
  rintro ⟨alg, C, -, hc, -, -, hs⟩
  exact cs_one_colour_fails alg (hc csTriW ⟨⟨trivial, trivial⟩, trivial⟩)
    ⟨hs csTriW ⟨⟨trivial, trivial⟩, trivial⟩, hs csHidW ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-! Witnesses -/

/-- The one-colour program that terminates at its first Look.  It is evidence for no row. -/
def csHaltNow : CSAlgo := ⟨1, 0, fun v => (0, v.own), fun _ => true⟩

/-- Under `csHaltNow` no robot moves and nothing is spent. -/
theorem csHaltNow_static (w : CSWorld) (a : CSAdv w.k) (t : ℕ) :
    (csRun csHaltNow w a t).pos = w.start ∧ (csRun csHaltNow w a t).left = fun _ => w.budget := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have h : ∀ v, csHaltNow.halt v = true := fun _ => rfl
    simp only [csRun, csStep, h, Bool.true_eq_false, and_false, false_and, ite_false, dist_self,
      sub_zero]
    exact ⟨ih.1, ih.2⟩

/-- On the triangle `csHaltNow` reaches the goal within one epoch, under all faults and schedules. -/
theorem csHaltNow_bound : CSTimeBound csHaltNow csTriW 1 := by
  rintro a - T ⟨u, ⟨-, hu⟩, huT⟩
  change u ≤ T at huT
  have hp := fun t => (csHaltNow_static csTriW a t).1
  refine ⟨fun t i j hij => ?_, fun t i => ?_, fun i => ?_, fun i _ j hj => ?_⟩
  · simp only [hp, segment_same]
    exact Set.disjoint_singleton.2 fun h => hij (csTriW.inj h)
  · rw [(csHaltNow_static csTriW a t).2]; exact csTriW.budget_pos.le
  · obtain ⟨r, -, hr, hi⟩ := hu i
    have key : ∀ t, r + 1 ≤ t → (csRun csHaltNow csTriW a t).halted i := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact Or.inr ⟨hi, rfl⟩
      | succ t _ ih => exact Or.inl ih
    exact key T (by omega)
  · rw [hp]; exact csTriS_sees i j hj

/-- The model has an instance with a solver: `csHaltNow` solves the triangle. -/
theorem csHaltNow_solves : model_crash_ssync.Solves csHaltNow csTriW := by
  intro a ha
  obtain ⟨T, hT⟩ := exists_epochsBetween (σ := a.active) (fun i t => ha.2.1 i t) 1 0
  exact ⟨T, csHaltNow_bound a ha T hT⟩

/-- The goal can be missed: `csHaltNow` fails on three collinear robots, without any fault. -/
theorem csHaltNow_fails : ¬ model_crash_ssync.Solves csHaltNow csLinW := by
  intro h
  obtain ⟨T, -, -, -, hsee⟩ := h _ (csSyncAdv_admitted csHaltNow csLinW ∅)
  have := hsee (0 : Fin 3) (by rintro ⟨h, -⟩; exact h) (2 : Fin 3)
    (Fin.ne_of_val_ne (by norm_num))
  rw [(csHaltNow_static csLinW _ T).1] at this
  exact csLinS_hidden this

/-- [Shukla2026BudgetConstrained] Theorem 1, p. 20, with the four moves of Lemma 10, p. 15, all at
one program: at most 12 colours, every instance solved, O(n) epochs, and at most four moves per
robot.  STATED ONLY. -/
def shuklaTheorem1 : Prop :=
  ∃ alg : CSAlgo, alg.c ≤ 12 ∧ (∀ w, CSSolves alg w) ∧
    (∃ C : ℕ, ∀ w : CSWorld, ∃ m ≤ C * w.k + C, CSTimeBound alg w m) ∧
    ∀ (w : CSWorld) (a : CSAdv w.k), CSAdmitted alg w a → ∀ i,
      {t | (csRun alg w a (t + 1)).pos i ≠ (csRun alg w a t).pos i}.encard ≤ 4

/-- The row `obligation_Shukla2026BudgetConstrained_crash_ssync_0` at the model: Theorem 1 without
the number of moves.  STATED ONLY. -/
def csRowShukla : Prop :=
  Claims.mutual_visibility.obligation_Shukla2026BudgetConstrained_crash_ssync_0
    model_crash_ssync model_crash_ssync_assumptions

/-- The row `obligation_optimal_colours_crash_ssync` at the model.  STATED ONLY: its lower half is
`cs_lb_row`, its upper half is `csRowShukla`. -/
def csRowOptimalColours : Prop :=
  Claims.mutual_visibility.obligation_optimal_colours_crash_ssync
    model_crash_ssync model_crash_ssync_assumptions

/-- Theorem 1 as stated here implies the survey's row. -/
theorem cs_row_of_theorem1 (h : shuklaTheorem1) : csRowShukla := by
  obtain ⟨alg, hc, hs, ⟨C, hC⟩, -⟩ := h
  refine ⟨alg, 0, ⟨csTriW, trivial, csTriW.three⟩, fun _ _ => hc, trivial, ⟨⟨C, fun w _ => ?_⟩,
    fun w _ => ?_⟩, fun w _ => hs w⟩
  · obtain ⟨m, hm, hb⟩ := hC w
    exact (Nat.sInf_le hb).trans hm
  · obtain ⟨m, -, hb⟩ := hC w
    exact ⟨m, hb⟩

/-- Theorem 1 as stated here implies the optimality row, whose lower half is proved. -/
theorem cs_optimal_of_theorem1 (h : shuklaTheorem1) : csRowOptimalColours :=
  ⟨cs_row_of_theorem1 h, cs_lb_row⟩

end

end MobilityMatters.Survey.MutualVisibility.Models
