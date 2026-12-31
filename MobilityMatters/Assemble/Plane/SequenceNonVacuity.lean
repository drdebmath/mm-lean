module

public import MobilityMatters.Assemble.Plane.Sequence
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal

@[expose] public section

/-!
# Non-vacuity of the model `lights-async` of `pattern-sequences` (hub task 92, item 2a)

Some admitted instance with a repetition (`μ(S) > 1`) or a contraction is **solved** by some
luminous program, in every admitted ASYNC non-rigid event run ([Das2020Luminous] Thm 17,
p. 90596, gives such protocols).  `modelLA` is the model the generator will emit for the variant
(`seqModel` with the axes and parts of `lights-async`, coordinator's step 2b).

**The witness** (hub task 3301).  Three robots start at `a0 = (-1,0)`, `b0 = (1,0)`, `y1 = (0,3)`
(distinct points); the sequence is `⟨A, B, A, B⟩` with `A = {a0, b0, y1}`, `B = {a0, b0, y2}`,
`y2 = (0,2)`: `μ(S) = 2` (`muS_seqS`), no contraction.  Two consecutive sets are not directly
similar: in `B` some point sees the two others at squared distances in the ratio `4 : 5`, in `A`
none does, and a direct similarity scales every squared distance by `r²` (`phi_image`,
`not_sim_AB`, `not_sim_BA`).

**The program** (`stepCore`, two colours, `OFF = 0`): a robot whose two other robots are at equal
distance from it is the mover; with colour `0` it goes to `o + (m - o)/3` and shows `1`, with
colour `1` to `o + (o - m)/2` and shows `0` (`o` its position, `m` the midpoint of the two
others); every other robot stays and shows `0`.  The targets are affine in the view, so the
target in global coordinates is `y2` (from `y1`) or `y1` (from `y2`) whatever the frame, its
scale and its orientation (`core_c1`, `core_c4`, `core_static`); chirality is not used.  The two
targets are at distance `1 = δ`, so the non-rigid stop is the target (`stopPoint_near`).

**Every admitted event run** (`solves_run`): the invariant `AB` (the robots at `a0`, `b0` never
move, whatever their snapshots) and the six phases `HA`/`HB` of the mover hold after every event
(`static_step`, `stepA`, `stepB`, `inv_all`), for every frame, travel and order of the events; the
fairness of `Parts.eventAdmitted` (no robot crashes: budget `0`; no robot terminates) makes the
mover complete infinitely many cycles, which alternate between resting at `y1` (colour `0`:
set `A`) and at `y2` (colour `1`: set `B`) (`next_A`, `next_B`), so `GoalSetDirect` holds on
`r.posAt` with strictly increasing event times (`alt`).

| source | Lean name | status |
|---|---|---|
| non-vacuity of `lights-async` | `nonvacuous_lights_async` | PROVED (witness above; `μ(S) = 2`) |
| the program is admitted (LUMI, deterministic) | `admissible_LA` | PROVED |
| the program solves the instance in every admitted event run | `solves_run`, `seqSolves_LA` | PROVED |
| `A`, `B` not directly similar; `μ(⟨A,B,A,B⟩) = 2` | `not_sim_AB`, `not_sim_BA`, `muS_seqS` | PROVED |
| [Das2020Luminous] Thm 17 (the general protocols) | — | NOT FORMALISED (only one instance is solved here) |

Not simulated: the `lcm` simulator does not run user programs; the Lean proof covers every
admitted run.
-/

namespace MobilityMatters.Assemble.Plane.Sequence.NonVacuity

open MobilityMatters.Assemble.Plane MobilityMatters.Formalization MobilityMatters.Assemble.Plane.Sequence

/-- The axes of `lights-async`. -/
def axesLA : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .chirality
  movement := .nonRigid 1
  multiplicity := .weak
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["multiplicity"]

/-- The goal record of `lights-async` (assumptions only). -/
def goalLA : PlaneGoal where
  family := .patternFormation
  reading := .direct
  measure := .rounds
  team := .any

/-- The parts of `lights-async`. -/
noncomputable def partsLA : MobilityMatters.Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.Chirality.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.NonRigid.meaning 1
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Weak.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.PatternFormation.Goal.meaning goalLA

/-- The model of `lights-async`. -/
noncomputable def modelLA : Model :=
  seqModel axesLA goalLA partsLA .direct

abbrev Pt := MobilityMatters.Plane.P

def sqd (x y : Pt) : ℝ := (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2

def a0 : Pt := !₂[-1, 0]
def b0 : Pt := !₂[1, 0]
def y1 : Pt := !₂[0, 3]
def y2 : Pt := !₂[0, 2]

@[simp] theorem a0_0 : a0 0 = -1 := by simp [a0]
@[simp] theorem a0_1 : a0 1 = 0 := by simp [a0]
@[simp] theorem b0_0 : b0 0 = 1 := by simp [b0]
@[simp] theorem b0_1 : b0 1 = 0 := by simp [b0]
@[simp] theorem y1_0 : y1 0 = 0 := by simp [y1]
@[simp] theorem y1_1 : y1 1 = 3 := by simp [y1]
@[simp] theorem y2_0 : y2 0 = 0 := by simp [y2]
@[simp] theorem y2_1 : y2 1 = 2 := by simp [y2]

theorem pt_ext {x y : Pt} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

theorem sqd_eq_zero {x y : Pt} (h : sqd x y = 0) : x = y := by
  unfold sqd at h
  have h0 : (x 0 - y 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  have h1 : (x 1 - y 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
  exact pt_ext (by nlinarith [pow_eq_zero_iff (n := 2) (a := x 0 - y 0) two_ne_zero |>.mp h0])
    (by nlinarith [pow_eq_zero_iff (n := 2) (a := x 1 - y 1) two_ne_zero |>.mp h1])

theorem toLocal_0 (F : MobilityMatters.Plane.Frame) (x : Pt) :
    (F.toLocal x) 0 = F.scale * (F.R 0 0 * (x 0 - F.origin 0) + F.R 0 1 * (x 1 - F.origin 1)) := by
  simp [MobilityMatters.Plane.Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem toLocal_1 (F : MobilityMatters.Plane.Frame) (x : Pt) :
    (F.toLocal x) 1 = F.scale * (F.R 1 0 * (x 0 - F.origin 0) + F.R 1 1 * (x 1 - F.origin 1)) := by
  simp [MobilityMatters.Plane.Frame.toLocal, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem frame_orth (F : MobilityMatters.Plane.Frame) :
    F.R 0 0 ^ 2 + F.R 1 0 ^ 2 = 1 ∧ F.R 0 1 ^ 2 + F.R 1 1 ^ 2 = 1 ∧
      F.R 0 0 * F.R 0 1 + F.R 1 0 * F.R 1 1 = 0 := by
  have h := F.orthogonal
  have e00 := congrFun (congrFun h 0) 0
  have e11 := congrFun (congrFun h 1) 1
  have e01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e11 e01
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem sqd_toLocal (F : MobilityMatters.Plane.Frame) (x y : Pt) :
    sqd (F.toLocal x) (F.toLocal y) = F.scale ^ 2 * sqd x y := by
  obtain ⟨h1, h2, h3⟩ := frame_orth F
  simp only [sqd, toLocal_0, toLocal_1]
  linear_combination (F.scale ^ 2 * (x 0 - y 0) ^ 2) * h1 + (F.scale ^ 2 * (x 1 - y 1) ^ 2) * h2
    + (2 * F.scale ^ 2 * (x 0 - y 0) * (x 1 - y 1)) * h3

theorem toLocal_injective (F : MobilityMatters.Plane.Frame) : Function.Injective F.toLocal := by
  intro x y h
  have := congrArg F.toGlobal h
  rwa [MobilityMatters.Plane.Frame.toGlobal_toLocal, MobilityMatters.Plane.Frame.toGlobal_toLocal] at this

theorem stopPoint_near (p D : Pt) (τ : ℝ) (h : dist p D ≤ 1) :
    MobilityMatters.Plane.stopPoint p D τ 1 = D := by
  unfold MobilityMatters.Plane.stopPoint
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have hd : 0 ≤ dist p D := dist_nonneg
    have : τ < 1 := lt_of_not_ge h1
    nlinarith [h2.1, h2.2]
  · have hd : dist p D = 1 := le_antisymm h h3.2
    rw [hd, div_one, one_smul]; abel
  · rfl

theorem stopPoint_self (p : Pt) (τ δ : ℝ) : MobilityMatters.Plane.stopPoint p p τ δ = p := by
  have := MobilityMatters.Plane.stopPoint_mem_segment p p τ δ
  rwa [segment_same, Set.mem_singleton_iff] at this

theorem dist_y1_y2 : dist y1 y2 = 1 := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two]; norm_num [Real.dist_eq]

theorem dist_y2_y1 : dist y2 y1 = 1 := by rw [dist_comm]; exact dist_y1_y2

def seg : Set Pt := segment ℝ y1 y2

theorem seg_coords {p : Pt} (hp : p ∈ seg) : p 0 = 0 ∧ 2 ≤ p 1 ∧ p 1 ≤ 3 := by
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hp
  simp
  constructor <;> linarith

theorem y1_mem : y1 ∈ seg := left_mem_segment ℝ y1 y2
theorem y2_mem : y2 ∈ seg := right_mem_segment ℝ y1 y2

theorem seg_progress {p q y : Pt} (hp : p ∈ seg) (hy : y ∈ seg) (hq : q ∈ segment ℝ p y) :
    q ∈ seg :=
  (convex_segment y1 y2).segment_subset hp hy hq


/-- The frame-free *Compute*: own position `o`, own light `l`, occupied points `S`. -/
noncomputable def stepCore (o : Pt) (l : Option (Fin 2)) (S : Finset Pt) :
    (ℕ → Bool) × Fin 2 × Pt :=
  open Classical in
  if ∀ x ∈ S, ∀ y ∈ S, x ≠ o → y ≠ o → sqd o x = sqd o y then
    if l = some 0 then (fun _ => false, 1, o + (1 / 3 : ℝ) • ((1 / 2 : ℝ) • ((∑ x ∈ S, x) - o) - o))
    else (fun _ => false, 0, o + (1 / 2 : ℝ) • (o - (1 / 2 : ℝ) • ((∑ x ∈ S, x) - o)))
  else (fun _ => false, 0, o)

/-- The program on a view of a luminous robot with weak multiplicity detection. -/
noncomputable def stepV (v : MobilityMatters.Plane.LightView .weak (Fin 2) 3) :
    (ℕ → Bool) × Fin 2 × Pt :=
  stepCore v.own v.ownLight (v.seen.image Prod.fst)

noncomputable def prog : SeqProgram axesLA 3 where
  c := 2
  init := fun _ => false
  initLight := (0 : Fin 2)
  compute := fun _ v => stepV v

noncomputable abbrev Sys (D : SeqData) := PlaneAlgo.system axesLA (prog.at D)

theorem image_fst_observe (m : Multiset Pt) :
    (MobilityMatters.Common.Multiplicity.observe .weak m).image Prod.fst = m.toFinset := by
  simp [MobilityMatters.Common.Multiplicity.observe, Finset.image_image, Function.comp_def]

theorem visible_toFinset (F : MobilityMatters.Plane.Frame) (c : MobilityMatters.Plane.Config 3)
    (i : Fin 3) :
    (MobilityMatters.Plane.visiblePositions .unlimited F c i).toFinset =
      Finset.univ.image (fun j => F.toLocal (c j)) := by
  ext x
  simp only [MobilityMatters.Plane.visiblePositions, MobilityMatters.Plane.visibleRobots,
    MobilityMatters.Plane.Visibility.Sees, MobilityMatters.Plane.SeesUnlimited, and_true,
    Multiset.toFinset_cons, Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map,
    Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨j, -, rfl⟩)
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; exact Or.inl rfl
    · exact Or.inr ⟨j, hj, rfl⟩

theorem out_eq (D : SeqData) (st : ℕ → Bool) (adv : MobilityMatters.Plane.PlaneAdv 3)
    (cf : Fin 3 → Pt × Fin 2) (i : Fin 3) :
    (PlaneAlgo.algorithm axesLA (prog.at D)).compute st ((Sys D).look adv cf i) =
      stepCore ((adv.frames i).toLocal (cf i).1) (some (cf i).2)
        (Finset.univ.image (fun j => (adv.frames i).toLocal (cf j).1)) := by
  show stepV _ = _
  unfold stepV
  congr 1
  show ((MobilityMatters.Common.Multiplicity.observe .weak
    (MobilityMatters.Plane.visiblePositions .unlimited (adv.frames i) (fun j => (cf j).1) i)).image
      Prod.fst) = _
  rw [image_fst_observe, visible_toFinset]

theorem move_eq (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3)
    (cf : Fin 3 → Pt × Fin 2) (i : Fin 3) (z : Pt) :
    (Sys D).move adv cf i z =
      MobilityMatters.Plane.stopPoint (cf i).1 ((adv.frames i).toGlobal z) (adv.travel i) 1 := rfl


/-- The configuration seen by a robot: `a0`, `b0` with colour `0`, and the third robot. -/
def cfg (p : Pt) (l : Fin 2) : Fin 3 → Pt × Fin 2 := ![(a0, 0), (b0, 0), (p, l)]

theorem cfg_inj {p : Pt} (hp : p 0 = 0) (l : Fin 2) : Function.Injective fun j => (cfg p l j).1 := by
  intro j k h
  have h0 := congrArg (fun x : Pt => x 0) h
  fin_cases j <;> fin_cases k <;> simp [cfg, hp] at h0 ⊢ <;> norm_num at h0

theorem test_iff (F : MobilityMatters.Plane.Frame) (g : Fin 3 → Pt) (i : Fin 3) :
    (∀ x ∈ Finset.univ.image (fun j => F.toLocal (g j)),
      ∀ y ∈ Finset.univ.image (fun j => F.toLocal (g j)),
        x ≠ F.toLocal (g i) → y ≠ F.toLocal (g i) →
          sqd (F.toLocal (g i)) x = sqd (F.toLocal (g i)) y) ↔
      (∀ j k, g j ≠ g i → g k ≠ g i → sqd (g i) (g j) = sqd (g i) (g k)) := by
  have hs : F.scale ^ 2 ≠ 0 := pow_ne_zero 2 F.scale_pos.ne'
  simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, (toLocal_injective F).ne_iff, sqd_toLocal]
  constructor
  · intro h j k hj hk; exact mul_left_cancel₀ hs (h j k hj hk)
  · intro h j k hj hk; rw [h j k hj hk]

theorem sum_image3 (F : MobilityMatters.Plane.Frame) (g : Fin 3 → Pt) (hg : Function.Injective g) :
    ∑ x ∈ Finset.univ.image (fun j => F.toLocal (g j)), x =
      F.toLocal (g 0) + F.toLocal (g 1) + F.toLocal (g 2) := by
  rw [Finset.sum_image (fun j _ k _ h => hg (toLocal_injective F h)), Fin.sum_univ_three]

/-- The *Compute* of the robot at `y1` with colour `0`: colour `1`, and it stops at `y2`. -/
theorem core_c1 (F : MobilityMatters.Plane.Frame) (τ : ℝ) :
    (stepCore (F.toLocal (cfg y1 0 2).1) (some (cfg y1 0 2).2)
      (Finset.univ.image (fun j => F.toLocal (cfg y1 0 j).1))).2.1 = 1 ∧
    MobilityMatters.Plane.stopPoint (cfg y1 0 2).1 (F.toGlobal (stepCore (F.toLocal (cfg y1 0 2).1)
      (some (cfg y1 0 2).2) (Finset.univ.image (fun j => F.toLocal (cfg y1 0 j).1))).2.2) τ 1
        = y2 := by
  have ht : ∀ x ∈ Finset.univ.image (fun j => F.toLocal (cfg y1 0 j).1),
      ∀ y ∈ Finset.univ.image (fun j => F.toLocal (cfg y1 0 j).1),
        x ≠ F.toLocal (cfg y1 0 2).1 → y ≠ F.toLocal (cfg y1 0 2).1 →
          sqd (F.toLocal (cfg y1 0 2).1) x = sqd (F.toLocal (cfg y1 0 2).1) y := by
    rw [test_iff F (fun j => (cfg y1 0 j).1) 2]
    intro j k hj hk
    fin_cases j <;> fin_cases k <;> simp [cfg, sqd] at hj hk ⊢ <;> norm_num
  have hsum := sum_image3 F (fun j => (cfg y1 0 j).1) (cfg_inj (by simp) 0)
  simp only [stepCore, ite_cond_eq_true _ _ (eq_true ht), hsum]
  have hz : (cfg y1 0 2).1 = y1 := rfl
  simp only [cfg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte] at *
  refine ⟨by first | trivial | rfl, ?_⟩
  have hl : F.toLocal y1 + (1 / 3 : ℝ) • ((1 / 2 : ℝ) •
      (F.toLocal a0 + F.toLocal b0 + F.toLocal y1 - F.toLocal y1) - F.toLocal y1) =
        F.toLocal y2 := by
    apply pt_ext <;> simp [toLocal_0, toLocal_1] <;> ring
  rw [hl, MobilityMatters.Plane.Frame.toGlobal_toLocal]
  exact stopPoint_near _ _ _ dist_y1_y2.le

/-- The *Compute* of the robot at `y2` with colour `1`: colour `0`, and it stops at `y1`. -/
theorem core_c4 (F : MobilityMatters.Plane.Frame) (τ : ℝ) :
    (stepCore (F.toLocal (cfg y2 1 2).1) (some (cfg y2 1 2).2)
      (Finset.univ.image (fun j => F.toLocal (cfg y2 1 j).1))).2.1 = 0 ∧
    MobilityMatters.Plane.stopPoint (cfg y2 1 2).1 (F.toGlobal (stepCore (F.toLocal (cfg y2 1 2).1)
      (some (cfg y2 1 2).2) (Finset.univ.image (fun j => F.toLocal (cfg y2 1 j).1))).2.2) τ 1
        = y1 := by
  have ht : ∀ x ∈ Finset.univ.image (fun j => F.toLocal (cfg y2 1 j).1),
      ∀ y ∈ Finset.univ.image (fun j => F.toLocal (cfg y2 1 j).1),
        x ≠ F.toLocal (cfg y2 1 2).1 → y ≠ F.toLocal (cfg y2 1 2).1 →
          sqd (F.toLocal (cfg y2 1 2).1) x = sqd (F.toLocal (cfg y2 1 2).1) y := by
    rw [test_iff F (fun j => (cfg y2 1 j).1) 2]
    intro j k hj hk
    fin_cases j <;> fin_cases k <;> simp [cfg, sqd] at hj hk ⊢ <;> norm_num
  have hsum := sum_image3 F (fun j => (cfg y2 1 j).1) (cfg_inj (by simp) 1)
  have hne : (some (cfg y2 1 2).2 : Option (Fin 2)) ≠ some 0 := by simp [cfg]
  simp only [stepCore, ite_cond_eq_true _ _ (eq_true ht), hsum, ite_cond_eq_false _ _ (eq_false hne)]
  simp only [cfg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte] at *
  refine ⟨by first | trivial | rfl, ?_⟩
  have hl : F.toLocal y2 + (1 / 2 : ℝ) • (F.toLocal y2 - (1 / 2 : ℝ) •
      (F.toLocal a0 + F.toLocal b0 + F.toLocal y2 - F.toLocal y2)) = F.toLocal y1 := by
    apply pt_ext <;> simp [toLocal_0, toLocal_1] <;> ring
  rw [hl, MobilityMatters.Plane.Frame.toGlobal_toLocal]
  exact stopPoint_near _ _ _ dist_y2_y1.le

/-- The *Compute* of the robots at `a0` and `b0`: colour `0`, and they stay. -/
theorem core_static (F : MobilityMatters.Plane.Frame) (τ : ℝ)
    (i : Fin 3) (hi : i ≠ 2) {p : Pt} (hp : p ∈ seg) (l : Fin 2) :
    (stepCore (F.toLocal (cfg p l i).1) (some (cfg p l i).2)
      (Finset.univ.image (fun j => F.toLocal (cfg p l j).1))).2.1 = 0 ∧
    MobilityMatters.Plane.stopPoint (cfg p l i).1 (F.toGlobal (stepCore (F.toLocal (cfg p l i).1)
      (some (cfg p l i).2) (Finset.univ.image (fun j => F.toLocal (cfg p l j).1))).2.2) τ 1
        = (cfg p l i).1 := by
  obtain ⟨hp0, hp1, -⟩ := seg_coords hp
  have ht : ¬ ∀ x ∈ Finset.univ.image (fun j => F.toLocal (cfg p l j).1),
      ∀ y ∈ Finset.univ.image (fun j => F.toLocal (cfg p l j).1),
        x ≠ F.toLocal (cfg p l i).1 → y ≠ F.toLocal (cfg p l i).1 →
          sqd (F.toLocal (cfg p l i).1) x = sqd (F.toLocal (cfg p l i).1) y := by
    rw [test_iff F (fun j => (cfg p l j).1) i]
    intro h
    fin_cases i
    · have := h 1 2 (by simp [cfg]; intro e; have := congrArg (fun x : Pt => x 0) e; simp at this; norm_num at this)
        (by simp [cfg]; intro e; have := congrArg (fun x : Pt => x 0) e; simp [hp0] at this)
      simp [cfg, sqd, hp0] at this; nlinarith
    · have := h 0 2 (by simp [cfg]; intro e; have := congrArg (fun x : Pt => x 0) e; simp at this; norm_num at this)
        (by simp [cfg]; intro e; have := congrArg (fun x : Pt => x 0) e; simp [hp0] at this)
      simp [cfg, sqd, hp0] at this; nlinarith
    · exact absurd rfl hi
  simp only [stepCore, ite_cond_eq_false _ _ (eq_false ht)]
  refine ⟨by first | trivial | rfl, ?_⟩
  rw [MobilityMatters.Plane.Frame.toGlobal_toLocal]
  exact stopPoint_self _ _ _

theorem out_c1 (D : SeqData) (st : ℕ → Bool) (adv : MobilityMatters.Plane.PlaneAdv 3) :
    @Eq (Fin 2) ((PlaneAlgo.algorithm axesLA (prog.at D)).compute st
      ((Sys D).look adv (cfg y1 0) 2)).2.1 1 ∧
    @Eq Pt ((Sys D).move adv (cfg y1 0) 2 ((PlaneAlgo.algorithm axesLA (prog.at D)).compute st
      ((Sys D).look adv (cfg y1 0) 2)).2.2) y2 := by
  have h := core_c1 (adv.frames 2) (adv.travel 2)
  rw [← out_eq D st adv (cfg y1 0) 2] at h
  exact ⟨h.1, (move_eq D adv _ _ _).trans h.2⟩

theorem out_c4 (D : SeqData) (st : ℕ → Bool) (adv : MobilityMatters.Plane.PlaneAdv 3) :
    @Eq (Fin 2) ((PlaneAlgo.algorithm axesLA (prog.at D)).compute st
      ((Sys D).look adv (cfg y2 1) 2)).2.1 0 ∧
    @Eq Pt ((Sys D).move adv (cfg y2 1) 2 ((PlaneAlgo.algorithm axesLA (prog.at D)).compute st
      ((Sys D).look adv (cfg y2 1) 2)).2.2) y1 := by
  have h := core_c4 (adv.frames 2) (adv.travel 2)
  rw [← out_eq D st adv (cfg y2 1) 2] at h
  exact ⟨h.1, (move_eq D adv _ _ _).trans h.2⟩

theorem out_static (D : SeqData) (st : ℕ → Bool) (adv : MobilityMatters.Plane.PlaneAdv 3)
    (i : Fin 3) (hi : i ≠ 2) {p : Pt} (hp : p ∈ seg) (l : Fin 2) :
    @Eq (Fin 2) ((PlaneAlgo.algorithm axesLA (prog.at D)).compute st
      ((Sys D).look adv (cfg p l) i)).2.1 0 ∧
    @Eq Pt ((Sys D).move adv (cfg p l) i ((PlaneAlgo.algorithm axesLA (prog.at D)).compute st
      ((Sys D).look adv (cfg p l) i)).2.2) (cfg p l i).1 := by
  have h := core_static (adv.frames i) (adv.travel i) i hi hp l
  rw [← out_eq D st adv (cfg p l) i] at h
  exact ⟨h.1, (move_eq D adv _ _ _).trans h.2⟩

/-! ## One event -/

noncomputable abbrev St (D : SeqData) :=
  MobilityMatters.Assemble.PlaneEvents.EState (Sys D) (planeState axesLA.memory)

noncomputable abbrev Ph (D : SeqData) := MobilityMatters.Assemble.PlaneEvents.Phase (Sys D)

/-- The effect of one event. -/
noncomputable def runE (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D)
    (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) : St D :=
  s.run (PlaneAlgo.algorithm axesLA (prog.at D)) (MobilityMatters.Assemble.PlaneEvents.planePaths
    axesLA (prog.at D)) adv ev

theorem plain (D : SeqData) :
    (MobilityMatters.Assemble.PlaneEvents.planePaths axesLA (prog.at D)).Plain :=
  MobilityMatters.Assemble.PlaneEvents.planePaths_plain (PlaneAlgo.noKeep_of_axes _ rfl)

theorem run_other (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D)
    (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) (j : Fin 3) (h : ev.robot ≠ some j) :
    (runE D adv s ev).conf j = s.conf j ∧ (runE D adv s ev).phase j = s.phase j := by
  cases ev with
  | idle => exact ⟨rfl, rfl⟩
  | look i =>
    have hij : j ≠ i := by rintro rfl; exact h rfl
    simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> simp [Function.update, hij]
  | compute i =>
    have hij : j ≠ i := by rintro rfl; exact h rfl
    simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> simp [Function.update, hij]
  | progress i q =>
    have hij : j ≠ i := by rintro rfl; exact h rfl
    simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> (try split) <;> simp [Function.update, hij]
  | arrive i =>
    have hij : j ≠ i := by rintro rfl; exact h rfl
    simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
    split <;> simp [Function.update, hij]

theorem look_idle (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (h : s.phase i = .idle) :
    (runE D adv s (.look i)).conf = s.conf ∧ (runE D adv s (.look i)).phase i = .looked adv s.seen := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run, h]
  try simp [Function.update]

theorem look_busy (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (h : s.phase i ≠ .idle) : runE D adv s (.look i) = s := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
  try (split <;> first | rfl | exact absurd ‹_› h)

theorem compute_looked (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (a : MobilityMatters.Plane.PlaneAdv 3) (cf : Fin 3 → Pt × Fin 2)
    (h : s.phase i = .looked a cf) :
    ((runE D adv s (.compute i)).conf i).1.1 = (s.conf i).1.1 ∧
    ((runE D adv s (.compute i)).conf i).1.2 =
      ((PlaneAlgo.algorithm axesLA (prog.at D)).compute (s.conf i).2 ((Sys D).look a cf i)).2.1 ∧
    (runE D adv s (.compute i)).phase i = .moving ((Sys D).move a cf i
      ((PlaneAlgo.algorithm axesLA (prog.at D)).compute (s.conf i).2 ((Sys D).look a cf i)).2.2) := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run, h]
  simp only [Function.update, dite_true]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | exact plain D _ _ _

theorem compute_idle (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (h : ∀ a cf, s.phase i ≠ .looked a cf) : runE D adv s (.compute i) = s := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
  try (split <;> first | rfl | exact absurd ‹_› (h _ _))

theorem progress_moving (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (q y : Pt) (h : s.phase i = .moving y) :
    (runE D adv s (.progress i q)).phase i = s.phase i ∧
    ((runE D adv s (.progress i q)).conf i).1.2 = (s.conf i).1.2 ∧
    (((runE D adv s (.progress i q)).conf i).1.1 = (s.conf i).1.1 ∨
      @id Pt ((runE D adv s (.progress i q)).conf i).1.1 ∈ segment ℝ (@id Pt (s.conf i).1.1) y) := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run, h]
  split_ifs with hq
  · simp only [Function.update, dite_true]
    refine ⟨?_, ?_, Or.inr hq⟩ <;> first | trivial | rfl | exact h
  · refine ⟨?_, ?_, Or.inl ?_⟩ <;> first | trivial | rfl | exact h

theorem progress_still (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (q : Pt) (h : ∀ y, s.phase i ≠ .moving y) : runE D adv s (.progress i q) = s := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
  try (split <;> first | rfl | exact absurd ‹_› (h _))

theorem arrive_moving (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (y : Pt) (h : s.phase i = .moving y) :
    (runE D adv s (.arrive i)).phase i = .idle ∧
    ((runE D adv s (.arrive i)).conf i).1.2 = (s.conf i).1.2 ∧
    ((runE D adv s (.arrive i)).conf i).1.1 = y := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run, h]
  simp only [Function.update, dite_true]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | exact h

theorem arrive_still (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D) (i : Fin 3)
    (h : ∀ y, s.phase i ≠ .moving y) : runE D adv s (.arrive i) = s := by
  simp only [runE, MobilityMatters.Assemble.PlaneEvents.EState.run]
  try (split <;> first | rfl | exact absurd ‹_› (h _))

/-! ## The invariant -/

/-- The phase of a robot that stays at `x`. -/
def PhOK (D : SeqData) (x : Pt) (ph : Ph D) : Prop :=
  ph = .idle ∨ (∃ (a : MobilityMatters.Plane.PlaneAdv 3) (p : Pt) (l : Fin 2), p ∈ seg ∧
    ph = .looked a (cfg p l)) ∨ ph = .moving x

/-- The two robots at `a0` and `b0`. -/
def AB (D : SeqData) (s : St D) : Prop :=
  @Eq (Pt × Fin 2) (s.conf 0).1 (a0, 0) ∧ @Eq (Pt × Fin 2) (s.conf 1).1 (b0, 0) ∧
    PhOK D a0 (s.phase 0) ∧ PhOK D b0 (s.phase 1)

/-- The third robot on its way from `y1` (colour `0`) to `y2` (colour `1`). -/
def HA (D : SeqData) (c : Pt × Fin 2) (ph : Ph D) : Prop :=
  (ph = .idle ∧ c = (y1, 0)) ∨
    ((∃ a : MobilityMatters.Plane.PlaneAdv 3, ph = .looked a (cfg y1 0)) ∧ c = (y1, 0)) ∨
    (ph = .moving y2 ∧ c.1 ∈ seg ∧ c.2 = 1)

/-- The third robot on its way from `y2` (colour `1`) back to `y1` (colour `0`). -/
def HB (D : SeqData) (c : Pt × Fin 2) (ph : Ph D) : Prop :=
  (ph = .idle ∧ c = (y2, 1)) ∨
    ((∃ a : MobilityMatters.Plane.PlaneAdv 3, ph = .looked a (cfg y2 1)) ∧ c = (y2, 1)) ∨
    (ph = .moving y1 ∧ c.1 ∈ seg ∧ c.2 = 0)

theorem phase_ne_idle_looked {D : SeqData} {a : MobilityMatters.Plane.PlaneAdv 3}
    {cf : Fin 3 → Pt × Fin 2} : (MobilityMatters.Assemble.PlaneEvents.Phase.looked a cf : Ph D) ≠ MobilityMatters.Assemble.PlaneEvents.Phase.idle := fun e => by cases e

theorem phase_ne_idle_moving {D : SeqData} {y : Pt} : (MobilityMatters.Assemble.PlaneEvents.Phase.moving y : Ph D) ≠ MobilityMatters.Assemble.PlaneEvents.Phase.idle :=
  fun e => by cases e

theorem phase_ne_looked_idle {D : SeqData} (a : MobilityMatters.Plane.PlaneAdv 3)
    (cf : Fin 3 → (Sys D).Pos × (Sys D).Light) : (MobilityMatters.Assemble.PlaneEvents.Phase.idle : Ph D) ≠ MobilityMatters.Assemble.PlaneEvents.Phase.looked a cf := fun e => by cases e

theorem phase_ne_looked_moving {D : SeqData} {y : Pt} (a : MobilityMatters.Plane.PlaneAdv 3)
    (cf : Fin 3 → (Sys D).Pos × (Sys D).Light) : (MobilityMatters.Assemble.PlaneEvents.Phase.moving y : Ph D) ≠ MobilityMatters.Assemble.PlaneEvents.Phase.looked a cf :=
  fun e => by cases e

theorem phase_ne_moving_idle {D : SeqData} (y : (Sys D).Pos) : (MobilityMatters.Assemble.PlaneEvents.Phase.idle : Ph D) ≠ MobilityMatters.Assemble.PlaneEvents.Phase.moving y :=
  fun e => by cases e

theorem phase_ne_moving_looked {D : SeqData} {a : MobilityMatters.Plane.PlaneAdv 3}
    {cf : Fin 3 → Pt × Fin 2} (y : (Sys D).Pos) : (MobilityMatters.Assemble.PlaneEvents.Phase.looked a cf : Ph D) ≠ MobilityMatters.Assemble.PlaneEvents.Phase.moving y :=
  fun e => by cases e

theorem seen_eq {D : SeqData} {s : St D} (h : AB D s) {p : Pt} {l : Fin 2}
    (hc : @Eq (Pt × Fin 2) (s.conf 2).1 (p, l)) : s.seen = cfg p l := by
  funext j
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact hc

theorem static_step (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D)
    (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) (i : Fin 3) (hi : i ≠ 2) (x : Pt)
    (hx : ∀ p l, (cfg p l i).1 = x) (hconf : @Eq (Pt × Fin 2) (s.conf i).1 (x, 0))
    (hph : PhOK D x (s.phase i)) (hseen : ∃ p l, p ∈ seg ∧ s.seen = cfg p l) :
    @Eq (Pt × Fin 2) ((runE D adv s ev).conf i).1 (x, 0) ∧ PhOK D x ((runE D adv s ev).phase i) := by
  by_cases hr : ev.robot = some i
  swap
  · obtain ⟨h1, h2⟩ := run_other D adv s ev i hr
    rw [h1, h2]; exact ⟨hconf, hph⟩
  cases ev with
  | idle => exact absurd hr (by simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot])
  | look j =>
    obtain rfl : j = i := Option.some.inj hr
    rcases hph with h | ⟨a, p, l, hp, h⟩ | h
    · obtain ⟨h1, h2⟩ := look_idle D adv s j h
      obtain ⟨p, l, hp, hs⟩ := hseen
      rw [h1, h2, hs]; exact ⟨hconf, Or.inr (Or.inl ⟨adv, p, l, hp, rfl⟩)⟩
    · rw [look_busy D adv s j (by rw [h]; exact phase_ne_idle_looked)]
      exact ⟨hconf, Or.inr (Or.inl ⟨a, p, l, hp, h⟩)⟩
    · rw [look_busy D adv s j (by rw [h]; exact phase_ne_idle_moving)]
      exact ⟨hconf, Or.inr (Or.inr h)⟩
  | compute j =>
    obtain rfl : j = i := Option.some.inj hr
    rcases hph with h | ⟨a, p, l, hp, h⟩ | h
    · rw [compute_idle D adv s j (fun a cf => by rw [h]; exact phase_ne_looked_idle a cf)]
      exact ⟨hconf, Or.inl h⟩
    · obtain ⟨h1, h2, h3⟩ := compute_looked D adv s j a (cfg p l) h
      obtain ⟨o1, o2⟩ := out_static D (s.conf j).2 a j hi hp l
      refine ⟨Prod.ext (h1.trans (congrArg Prod.fst hconf)) (h2.trans o1), Or.inr (Or.inr ?_)⟩
      rw [h3]
      exact congrArg _ (o2.trans (hx p l))
    · rw [compute_idle D adv s j (fun a cf => by rw [h]; exact phase_ne_looked_moving a cf)]
      exact ⟨hconf, Or.inr (Or.inr h)⟩
  | progress j q =>
    obtain rfl : j = i := Option.some.inj hr
    rcases hph with h | ⟨a, p, l, hp, h⟩ | h
    · rw [progress_still D adv s j q (fun y => by rw [h]; exact phase_ne_moving_idle y)]
      exact ⟨hconf, Or.inl h⟩
    · rw [progress_still D adv s j q (fun y => by rw [h]; exact phase_ne_moving_looked y)]
      exact ⟨hconf, Or.inr (Or.inl ⟨a, p, l, hp, h⟩)⟩
    · obtain ⟨h1, h2, h3⟩ := progress_moving D adv s j q x h
      have hpos : @Eq Pt (s.conf j).1.1 x := congrArg Prod.fst hconf
      refine ⟨Prod.ext ?_ (h2.trans (congrArg Prod.snd hconf)), by rw [h1]; exact Or.inr (Or.inr h)⟩
      rcases h3 with h3 | h3
      · exact h3.trans hpos
      · have hid : @id Pt (s.conf j).1.1 = x := hpos
        rw [hid, segment_same, Set.mem_singleton_iff] at h3
        exact h3
  | arrive j =>
    obtain rfl : j = i := Option.some.inj hr
    rcases hph with h | ⟨a, p, l, hp, h⟩ | h
    · rw [arrive_still D adv s j (fun y => by rw [h]; exact phase_ne_moving_idle y)]
      exact ⟨hconf, Or.inl h⟩
    · rw [arrive_still D adv s j (fun y => by rw [h]; exact phase_ne_moving_looked y)]
      exact ⟨hconf, Or.inr (Or.inl ⟨a, p, l, hp, h⟩)⟩
    · obtain ⟨h1, h2, h3⟩ := arrive_moving D adv s j x h
      exact ⟨Prod.ext h3 (h2.trans (congrArg Prod.snd hconf)), Or.inl h1⟩

/-- The event completes a cycle of the third robot. -/
def Comp (D : SeqData) (s : St D) (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) : Prop :=
  ev = .arrive 2 ∧ ∃ y, s.phase 2 = .moving y

theorem memseg {x : Pt} {y : Pt} (h : x = y) (hy : y ∈ seg) : x ∈ seg := h ▸ hy

theorem stepA (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D)
    (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) (hab : AB D s)
    (h : HA D (s.conf 2).1 (s.phase 2)) :
    (Comp D s ev → (runE D adv s ev).phase 2 = .idle ∧
      @Eq (Pt × Fin 2) ((runE D adv s ev).conf 2).1 (y2, 1)) ∧
    (¬ Comp D s ev → HA D ((runE D adv s ev).conf 2).1 ((runE D adv s ev).phase 2)) := by
  by_cases hr : ev.robot = some 2
  swap
  · obtain ⟨h1, h2⟩ := run_other D adv s ev 2 hr
    refine ⟨fun hc => absurd (by rw [hc.1]; rfl) hr, fun _ => ?_⟩
    rw [h1, h2]; exact h
  cases ev with
  | idle => exact absurd hr (by simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot])
  | look j =>
    obtain rfl : j = 2 := Option.some.inj hr
    refine ⟨fun hc => (by cases hc.1), fun _ => ?_⟩
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · obtain ⟨h1, h2⟩ := look_idle D adv s 2 hph
      right; left
      refine ⟨⟨adv, ?_⟩, ?_⟩
      · rw [h2, seen_eq hab hc]
      · rw [h1]; exact hc
    · rw [look_busy D adv s 2 (by rw [hph]; exact phase_ne_idle_looked)]
      exact Or.inr (Or.inl ⟨⟨a, hph⟩, hc⟩)
    · rw [look_busy D adv s 2 (by rw [hph]; exact phase_ne_idle_moving)]
      exact Or.inr (Or.inr ⟨hph, hp, hl⟩)
  | compute j =>
    obtain rfl : j = 2 := Option.some.inj hr
    refine ⟨fun hc => (by cases hc.1), fun _ => ?_⟩
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · rw [compute_idle D adv s 2 (fun a cf => by rw [hph]; exact phase_ne_looked_idle a cf)]
      exact Or.inl ⟨hph, hc⟩
    · obtain ⟨h1, h2, h3⟩ := compute_looked D adv s 2 a (cfg y1 0) hph
      obtain ⟨o1, o2⟩ := out_c1 D (s.conf 2).2 a
      right; right
      refine ⟨?_, memseg (h1.trans (congrArg Prod.fst hc)) y1_mem, h2.trans o1⟩
      rw [h3]; exact congrArg _ o2
    · rw [compute_idle D adv s 2 (fun a cf => by rw [hph]; exact phase_ne_looked_moving a cf)]
      exact Or.inr (Or.inr ⟨hph, hp, hl⟩)
  | progress j q =>
    obtain rfl : j = 2 := Option.some.inj hr
    refine ⟨fun hc => (by cases hc.1), fun _ => ?_⟩
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · rw [progress_still D adv s 2 q (fun y => by rw [hph]; exact phase_ne_moving_idle y)]
      exact Or.inl ⟨hph, hc⟩
    · rw [progress_still D adv s 2 q (fun y => by rw [hph]; exact phase_ne_moving_looked y)]
      exact Or.inr (Or.inl ⟨⟨a, hph⟩, hc⟩)
    · obtain ⟨h1, h2, h3⟩ := progress_moving D adv s 2 q y2 hph
      right; right
      refine ⟨h1.trans hph, ?_, h2.trans hl⟩
      rcases h3 with h3 | h3
      · exact memseg h3 hp
      · exact seg_progress hp y2_mem h3
  | arrive j =>
    obtain rfl : j = 2 := Option.some.inj hr
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · refine ⟨fun hc' => ?_, fun _ => ?_⟩
      · obtain ⟨y, hy⟩ := hc'.2; rw [hph] at hy; exact absurd hy (phase_ne_moving_idle y)
      · rw [arrive_still D adv s 2 (fun y => by rw [hph]; exact phase_ne_moving_idle y)]
        exact Or.inl ⟨hph, hc⟩
    · refine ⟨fun hc' => ?_, fun _ => ?_⟩
      · obtain ⟨y, hy⟩ := hc'.2; rw [hph] at hy; exact absurd hy (phase_ne_moving_looked y)
      · rw [arrive_still D adv s 2 (fun y => by rw [hph]; exact phase_ne_moving_looked y)]
        exact Or.inr (Or.inl ⟨⟨a, hph⟩, hc⟩)
    · obtain ⟨h1, h2, h3⟩ := arrive_moving D adv s 2 y2 hph
      exact ⟨fun _ => ⟨h1, Prod.ext h3 (h2.trans hl)⟩, fun hc => absurd ⟨rfl, y2, hph⟩ hc⟩

theorem stepB (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D)
    (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) (hab : AB D s)
    (h : HB D (s.conf 2).1 (s.phase 2)) :
    (Comp D s ev → (runE D adv s ev).phase 2 = .idle ∧
      @Eq (Pt × Fin 2) ((runE D adv s ev).conf 2).1 (y1, 0)) ∧
    (¬ Comp D s ev → HB D ((runE D adv s ev).conf 2).1 ((runE D adv s ev).phase 2)) := by
  by_cases hr : ev.robot = some 2
  swap
  · obtain ⟨h1, h2⟩ := run_other D adv s ev 2 hr
    refine ⟨fun hc => absurd (by rw [hc.1]; rfl) hr, fun _ => ?_⟩
    rw [h1, h2]; exact h
  cases ev with
  | idle => exact absurd hr (by simp [MobilityMatters.Assemble.PlaneEvents.Ev.robot])
  | look j =>
    obtain rfl : j = 2 := Option.some.inj hr
    refine ⟨fun hc => (by cases hc.1), fun _ => ?_⟩
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · obtain ⟨h1, h2⟩ := look_idle D adv s 2 hph
      right; left
      refine ⟨⟨adv, ?_⟩, ?_⟩
      · rw [h2, seen_eq hab hc]
      · rw [h1]; exact hc
    · rw [look_busy D adv s 2 (by rw [hph]; exact phase_ne_idle_looked)]
      exact Or.inr (Or.inl ⟨⟨a, hph⟩, hc⟩)
    · rw [look_busy D adv s 2 (by rw [hph]; exact phase_ne_idle_moving)]
      exact Or.inr (Or.inr ⟨hph, hp, hl⟩)
  | compute j =>
    obtain rfl : j = 2 := Option.some.inj hr
    refine ⟨fun hc => (by cases hc.1), fun _ => ?_⟩
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · rw [compute_idle D adv s 2 (fun a cf => by rw [hph]; exact phase_ne_looked_idle a cf)]
      exact Or.inl ⟨hph, hc⟩
    · obtain ⟨h1, h2, h3⟩ := compute_looked D adv s 2 a (cfg y2 1) hph
      obtain ⟨o1, o2⟩ := out_c4 D (s.conf 2).2 a
      right; right
      refine ⟨?_, memseg (h1.trans (congrArg Prod.fst hc)) y2_mem, h2.trans o1⟩
      rw [h3]; exact congrArg _ o2
    · rw [compute_idle D adv s 2 (fun a cf => by rw [hph]; exact phase_ne_looked_moving a cf)]
      exact Or.inr (Or.inr ⟨hph, hp, hl⟩)
  | progress j q =>
    obtain rfl : j = 2 := Option.some.inj hr
    refine ⟨fun hc => (by cases hc.1), fun _ => ?_⟩
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · rw [progress_still D adv s 2 q (fun y => by rw [hph]; exact phase_ne_moving_idle y)]
      exact Or.inl ⟨hph, hc⟩
    · rw [progress_still D adv s 2 q (fun y => by rw [hph]; exact phase_ne_moving_looked y)]
      exact Or.inr (Or.inl ⟨⟨a, hph⟩, hc⟩)
    · obtain ⟨h1, h2, h3⟩ := progress_moving D adv s 2 q y1 hph
      right; right
      refine ⟨h1.trans hph, ?_, h2.trans hl⟩
      rcases h3 with h3 | h3
      · exact memseg h3 hp
      · exact seg_progress hp y1_mem h3
  | arrive j =>
    obtain rfl : j = 2 := Option.some.inj hr
    rcases h with ⟨hph, hc⟩ | ⟨⟨a, hph⟩, hc⟩ | ⟨hph, hp, hl⟩
    · refine ⟨fun hc' => ?_, fun _ => ?_⟩
      · obtain ⟨y, hy⟩ := hc'.2; rw [hph] at hy; exact absurd hy (phase_ne_moving_idle y)
      · rw [arrive_still D adv s 2 (fun y => by rw [hph]; exact phase_ne_moving_idle y)]
        exact Or.inl ⟨hph, hc⟩
    · refine ⟨fun hc' => ?_, fun _ => ?_⟩
      · obtain ⟨y, hy⟩ := hc'.2; rw [hph] at hy; exact absurd hy (phase_ne_moving_looked y)
      · rw [arrive_still D adv s 2 (fun y => by rw [hph]; exact phase_ne_moving_looked y)]
        exact Or.inr (Or.inl ⟨⟨a, hph⟩, hc⟩)
    · obtain ⟨h1, h2, h3⟩ := arrive_moving D adv s 2 y1 hph
      exact ⟨fun _ => ⟨h1, Prod.ext h3 (h2.trans hl)⟩, fun hc => absurd ⟨rfl, y1, hph⟩ hc⟩

theorem pos_seg (D : SeqData) {c : Pt × Fin 2} {ph : Ph D} (h : HA D c ph ∨ HB D c ph) :
    c.1 ∈ seg := by
  rcases h with (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, h, -⟩) | (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, h, -⟩)
  all_goals first | exact h | exact y1_mem | exact y2_mem

theorem ab_step (D : SeqData) (adv : MobilityMatters.Plane.PlaneAdv 3) (s : St D)
    (ev : MobilityMatters.Assemble.PlaneEvents.Ev 3 Pt) (hab : AB D s)
    (hc : HA D (s.conf 2).1 (s.phase 2) ∨ HB D (s.conf 2).1 (s.phase 2)) :
    AB D (runE D adv s ev) := by
  have hseen : ∃ p l, p ∈ seg ∧ s.seen = cfg p l :=
    ⟨(s.conf 2).1.1, (s.conf 2).1.2, pos_seg D hc, seen_eq hab rfl⟩
  obtain ⟨h0, h1, p0, p1⟩ := hab
  obtain ⟨a1, a2⟩ := static_step D adv s ev 0 (by decide) a0 (fun _ _ => rfl) h0 p0 hseen
  obtain ⟨b1, b2⟩ := static_step D adv s ev 1 (by decide) b0 (fun _ _ => rfl) h1 p1 hseen
  exact ⟨a1, b1, a2, b2⟩

/-! ## The run -/

theorem inv_all (D : SeqData) (r : PlaneEventRun axesLA (prog.at D))
    (h0 : AB D (r.state 0) ∧
      (HA D ((r.state 0).conf 2).1 ((r.state 0).phase 2) ∨
        HB D ((r.state 0).conf 2).1 ((r.state 0).phase 2))) :
    ∀ t, AB D (r.state t) ∧
      (HA D ((r.state t).conf 2).1 ((r.state t).phase 2) ∨
        HB D ((r.state t).conf 2).1 ((r.state t).phase 2)) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨hab, hc⟩ := ih
    refine ⟨ab_step D (r.adv t) (r.state t) (r.ev t) hab hc, ?_⟩
    show HA D ((runE D (r.adv t) (r.state t) (r.ev t)).conf 2).1
        ((runE D (r.adv t) (r.state t) (r.ev t)).phase 2) ∨
      HB D ((runE D (r.adv t) (r.state t) (r.ev t)).conf 2).1
        ((runE D (r.adv t) (r.state t) (r.ev t)).phase 2)
    by_cases hcomp : Comp D (r.state t) (r.ev t)
    · rcases hc with hc | hc
      · obtain ⟨h1, h2⟩ := (stepA D (r.adv t) (r.state t) (r.ev t) hab hc).1 hcomp
        exact Or.inr (Or.inl ⟨h1, h2⟩)
      · obtain ⟨h1, h2⟩ := (stepB D (r.adv t) (r.state t) (r.ev t) hab hc).1 hcomp
        exact Or.inl (Or.inl ⟨h1, h2⟩)
    · rcases hc with hc | hc
      · exact Or.inl ((stepA D (r.adv t) (r.state t) (r.ev t) hab hc).2 hcomp)
      · exact Or.inr ((stepB D (r.adv t) (r.state t) (r.ev t) hab hc).2 hcomp)

/-- The third robot rests at `y1` with colour `0`. -/
def AtA (D : SeqData) (s : St D) : Prop :=
  s.phase 2 = .idle ∧ @Eq (Pt × Fin 2) (s.conf 2).1 (y1, 0)

/-- The third robot rests at `y2` with colour `1`. -/
def AtB (D : SeqData) (s : St D) : Prop :=
  s.phase 2 = .idle ∧ @Eq (Pt × Fin 2) (s.conf 2).1 (y2, 1)

theorem next_B (D : SeqData) (r : PlaneEventRun axesLA (prog.at D))
    (hinv : ∀ t, AB D (r.state t)) (hfair : ∀ T, ∃ t ≥ T, r.Completes t 2) (s : ℕ)
    (hs : AtA D (r.state s)) : ∃ t > s, AtB D (r.state t) := by
  classical
  have hex : ∃ t, s ≤ t ∧ r.Completes t 2 := by
    obtain ⟨t, ht, hc⟩ := hfair s; exact ⟨t, ht, hc⟩
  have ht2 := Nat.find_spec hex
  have hmin : ∀ t, s ≤ t → t < Nat.find hex → ¬ Comp D (r.state t) (r.ev t) :=
    fun t h1 h2 hc => Nat.find_min hex h2 ⟨h1, hc⟩
  have hA : ∀ d, s + d ≤ Nat.find hex →
      HA D ((r.state (s + d)).conf 2).1 ((r.state (s + d)).phase 2) := by
    intro d
    induction d with
    | zero => intro _; exact Or.inl ⟨hs.1, hs.2⟩
    | succ d ih =>
      intro hd
      exact (stepA D (r.adv (s + d)) (r.state (s + d)) (r.ev (s + d)) (hinv _)
        (ih (by omega))).2 (hmin (s + d) (by omega) (by omega))
  have hlast := hA (Nat.find hex - s) (by omega)
  rw [show s + (Nat.find hex - s) = Nat.find hex by omega] at hlast
  exact ⟨Nat.find hex + 1, by omega,
    (stepA D (r.adv _) (r.state _) (r.ev _) (hinv _) hlast).1 ht2.2⟩

theorem next_A (D : SeqData) (r : PlaneEventRun axesLA (prog.at D))
    (hinv : ∀ t, AB D (r.state t)) (hfair : ∀ T, ∃ t ≥ T, r.Completes t 2) (s : ℕ)
    (hs : AtB D (r.state s)) : ∃ t > s, AtA D (r.state t) := by
  classical
  have hex : ∃ t, s ≤ t ∧ r.Completes t 2 := by
    obtain ⟨t, ht, hc⟩ := hfair s; exact ⟨t, ht, hc⟩
  have ht2 := Nat.find_spec hex
  have hmin : ∀ t, s ≤ t → t < Nat.find hex → ¬ Comp D (r.state t) (r.ev t) :=
    fun t h1 h2 hc => Nat.find_min hex h2 ⟨h1, hc⟩
  have hB : ∀ d, s + d ≤ Nat.find hex →
      HB D ((r.state (s + d)).conf 2).1 ((r.state (s + d)).phase 2) := by
    intro d
    induction d with
    | zero => intro _; exact Or.inl ⟨hs.1, hs.2⟩
    | succ d ih =>
      intro hd
      exact (stepB D (r.adv (s + d)) (r.state (s + d)) (r.ev (s + d)) (hinv _)
        (ih (by omega))).2 (hmin (s + d) (by omega) (by omega))
  have hlast := hB (Nat.find hex - s) (by omega)
  rw [show s + (Nat.find hex - s) = Nat.find hex by omega] at hlast
  exact ⟨Nat.find hex + 1, by omega,
    (stepB D (r.adv _) (r.state _) (r.ev _) (hinv _) hlast).1 ht2.2⟩

/-! ## Alternation -/

open Classical in
/-- The next time of the alternation. -/
noncomputable def altNext (Q0 Q1 : ℕ → Prop) (i s : ℕ) : ℕ :=
  if i % 2 = 0 then (if h : ∃ t > s, Q1 t then h.choose else s + 1)
  else (if h : ∃ t > s, Q0 t then h.choose else s + 1)

/-- The times of the alternation. -/
noncomputable def altSeq (Q0 Q1 : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i + 1 => altNext Q0 Q1 i (altSeq Q0 Q1 i)

theorem altNext_gt (Q0 Q1 : ℕ → Prop) (i s : ℕ) : s < altNext Q0 Q1 i s := by
  unfold altNext
  split_ifs with h1 h2 h2
  · exact h2.choose_spec.1
  · omega
  · exact h2.choose_spec.1
  · omega

theorem alt (Q0 Q1 : ℕ → Prop) (h0 : Q0 0) (h01 : ∀ s, Q0 s → ∃ t > s, Q1 t)
    (h10 : ∀ s, Q1 s → ∃ t > s, Q0 t) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i, (i % 2 = 0 → Q0 (τ i)) ∧ (i % 2 = 1 → Q1 (τ i)) := by
  refine ⟨altSeq Q0 Q1, strictMono_nat_of_lt_succ fun i => altNext_gt Q0 Q1 i _, ?_⟩
  intro i
  induction i with
  | zero => exact ⟨fun _ => h0, fun h => absurd h (by norm_num)⟩
  | succ i ih =>
    show ((i + 1) % 2 = 0 → Q0 (altNext Q0 Q1 i (altSeq Q0 Q1 i))) ∧
      ((i + 1) % 2 = 1 → Q1 (altNext Q0 Q1 i (altSeq Q0 Q1 i)))
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · have hq := h01 _ (ih.1 he)
      refine ⟨fun h => by omega, fun _ => ?_⟩
      unfold altNext
      rw [if_pos he, dif_pos hq]
      exact hq.choose_spec.2
    · have hq := h10 _ (ih.2 ho)
      refine ⟨fun _ => ?_, fun h => by omega⟩
      unfold altNext
      rw [if_neg (by omega), dif_pos hq]
      exact hq.choose_spec.2

/-! ## The sets of the sequence -/

/-- The first set. -/
noncomputable def setA : Finset Pt := {a0, b0, y1}

/-- The second set. -/
noncomputable def setB : Finset Pt := {a0, b0, y2}

/-- The sequence `⟨A, B, A, B⟩`. -/
noncomputable def seqS : Fin 4 → Finset Pt := ![setA, setB, setA, setB]

/-- Some point sees two others at squared distances in the ratio `4 : 5`. -/
def Phi (V : Finset Pt) : Prop :=
  ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ y ∧ x ≠ z ∧ 4 * sqd x y = 5 * sqd x z

theorem sqd_dirSim (r θ : ℝ) (b x y : Pt) :
    sqd (Symmetricity.dirSim r θ b x) (Symmetricity.dirSim r θ b y) = r ^ 2 * sqd x y := by
  simp only [sqd, Symmetricity.dirSim]
  simp
  linear_combination (r ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2)) * Real.sin_sq_add_cos_sq θ

theorem phi_image {r θ : ℝ} {b : Pt} (hr : 0 < r) (V : Finset Pt) :
    Phi (V.image (Symmetricity.dirSim r θ b)) ↔ Phi V := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hne : ∀ x y, x ≠ y → Symmetricity.dirSim r θ b x ≠ Symmetricity.dirSim r θ b y := by
    intro x y hxy e
    apply hxy
    apply sqd_eq_zero
    have h := sqd_dirSim r θ b x y
    rw [e] at h
    have : sqd (Symmetricity.dirSim r θ b y) (Symmetricity.dirSim r θ b y) = 0 := by simp [sqd]
    rw [this] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hr2
  constructor
  · rintro ⟨x', hx', y', hy', z', hz', hxy, hxz, he⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    refine ⟨x, hx, y, hy, z, hz, fun e => hxy (by rw [e]), fun e => hxz (by rw [e]), ?_⟩
    rw [sqd_dirSim, sqd_dirSim] at he
    apply mul_left_cancel₀ hr2
    linear_combination he
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, he⟩
    refine ⟨_, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy, _,
      Finset.mem_image_of_mem _ hz, hne x y hxy, hne x z hxz, ?_⟩
    rw [sqd_dirSim, sqd_dirSim]
    linear_combination r ^ 2 * he

theorem not_phi_A : ¬ Phi setA := by
  rintro ⟨x, hx, y, hy, z, hz, hxy, hxz, he⟩
  simp only [setA, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;>
    first | exact hxy rfl | exact hxz rfl | (norm_num [sqd] at he)

theorem ne_of_0 {x y : Pt} (h : x 0 ≠ y 0) : x ≠ y := fun e => h (by rw [e])

theorem phi_B : Phi setB :=
  ⟨a0, by simp [setB], y2, by simp [setB], b0, by simp [setB],
    ne_of_0 (by simp), ne_of_0 (by norm_num), by norm_num [sqd]⟩

theorem not_sim_AB : ¬ Symmetricity.DirectSim setA setB := by
  rintro ⟨r, hr, θ, b, he⟩
  have h := phi_B
  rw [he] at h
  exact not_phi_A ((phi_image hr setA).1 h)

theorem not_sim_BA : ¬ Symmetricity.DirectSim setB setA := by
  rintro ⟨r, hr, θ, b, he⟩
  have h := (phi_image (θ := θ) (b := b) hr setB).2 phi_B
  rw [← he] at h
  exact not_phi_A h

theorem muS_seqS : 1 < muS seqS := by
  classical
  unfold muS
  refine lt_of_lt_of_le ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 4)))
  refine lt_of_lt_of_le (by decide : 1 < ({0, 2} : Finset (Fin 4)).card) (Finset.card_le_card ?_)
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Symmetricity.directSim_refl _⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Symmetricity.directSim_refl _⟩

theorem points_eq {D : SeqData} {s : St D} (hab : AB D s) {p : Pt} {l : Fin 2}
    (hc : @Eq (Pt × Fin 2) (s.conf 2).1 (p, l)) :
    MobilityMatters.Survey.PatternSequences.points (fun i => ((s.conf i).1.1 : Pt)) =
      {a0, b0, p} := by
  have e : (fun i => ((s.conf i).1.1 : Pt)) = ![a0, b0, p] := by
    funext j
    fin_cases j
    · exact congrArg Prod.fst hab.1
    · exact congrArg Prod.fst hab.2.1
    · exact congrArg Prod.fst hc
  rw [e, MobilityMatters.Survey.PatternSequences.points,
    show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
  simp [Finset.image_insert]

theorem seqS_even (f : Fin 4) (hf : f.val % 2 = 0) : seqS f = setA := by
  fin_cases f
  all_goals first | rfl | (exfalso; revert hf; decide)

theorem seqS_odd (f : Fin 4) (hf : f.val % 2 = 1) : seqS f = setB := by
  fin_cases f
  all_goals first | rfl | (exfalso; revert hf; decide)

/-- The witness instance: three robots at `a0`, `b0`, `y1`, and the sequence `⟨A, B, A, B⟩`. -/
noncomputable def instLA : SeqInstance 3 4 where
  start := ![a0, b0, y1]
  seq := seqS
  length := by decide
  nonempty := by
    intro i
    fin_cases i <;> exact Finset.insert_nonempty _ _
  startDistinct := by
    intro j k h
    have h0 := congrArg (fun x : Pt => x 0) h
    fin_cases j <;> fin_cases k <;> simp at h0 ⊢ <;> norm_num at h0
  consecutive := by
    intro i
    fin_cases i
    · exact not_sim_AB
    · exact not_sim_BA
    · exact not_sim_AB
    · exact not_sim_BA

theorem events_LA : (partsLA.readings axesLA goalLA).events := ⟨rfl, rfl⟩

theorem admissible_LA : SeqAdmissible axesLA partsLA 3 prog := by
  refine ⟨MobilityMatters.Common.lightConstraint_both _, ?_⟩
  intro S s s' v
  rfl

/-- **The program solves the instance in every admitted ASYNC event run.** -/
theorem solves_run (h : (3 : ℕ) = 3) (r : PlaneEventRun axesLA (prog.at instLA.data))
    (d : PlaneEventCrash r)
    (hadm : partsLA.eventAdmitted axesLA
      (PlaneInstance.initialConf axesLA (prog.at instLA.data) h instLA.planeInstance) r d) :
    MobilityMatters.Survey.PatternSequences.GoalSetDirect instLA.length r.posAt instLA.seq := by
  obtain ⟨hc0, -, hfault, hfair, -⟩ := hadm
  obtain ⟨hfin, hcard⟩ := hfault
  have h2 : (2 : Fin 3) ∉ d.crashed := fun h2 => by
    have h1 := (Set.ncard_pos hfin).2 ⟨2, h2⟩
    have hc : d.crashed.ncard ≤ 0 := hcard
    omega
  have hfair2 := hfair 2 h2 (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r 2)
  have h0 : AB instLA.data (r.state 0) ∧ AtA instLA.data (r.state 0) := by
    have hs : r.state 0 = ⟨r.c₀, fun _ => .idle⟩ := rfl
    rw [hs, hc0]
    exact ⟨⟨rfl, rfl, Or.inl rfl, Or.inl rfl⟩, rfl, rfl⟩
  have hinv := inv_all instLA.data r ⟨h0.1, Or.inl (Or.inl h0.2)⟩
  obtain ⟨τ, hmono, hq⟩ := alt (fun t => AtA instLA.data (r.state t))
    (fun t => AtB instLA.data (r.state t)) h0.2
    (next_B instLA.data r (fun t => (hinv t).1) hfair2)
    (next_A instLA.data r (fun t => (hinv t).1) hfair2)
  refine ⟨τ, hmono, fun i => ?_⟩
  have hpos : ∀ t, r.posAt t = fun j => (((r.state t).conf j).1.1 : Pt) := fun t => rfl
  rcases Nat.mod_two_eq_zero_or_one i with he | ho
  · have hA := (hq i).1 he
    rw [hpos, points_eq (hinv _).1 hA.2]
    show Symmetricity.DirectSim (seqS ⟨i % 4, _⟩) setA
    rw [seqS_even _ (show i % 4 % 2 = 0 by omega)]
    exact Symmetricity.directSim_refl _
  · have hB := (hq i).2 ho
    rw [hpos, points_eq (hinv _).1 hB.2]
    show Symmetricity.DirectSim (seqS ⟨i % 4, _⟩) setB
    rw [seqS_odd _ (show i % 4 % 2 = 1 by omega)]
    exact Symmetricity.directSim_refl _

theorem seqSolves_LA :
    SeqSolves axesLA goalLA partsLA .direct prog (⟨3, 4, instLA⟩ : SeqWorld) := by
  intro h
  rw [if_pos events_LA]
  intro r d hadm
  exact solves_run h r d hadm


theorem nonvacuous_lights_async :
    ∃ (alg : modelLA.Algo) (w : modelLA.World), modelLA.admits alg w ∧ modelLA.Solves alg w ∧
      (1 < muS w.1.2.2.seq ∨ w.1.2.2.HasContraction) := by
  refine ⟨(⟨3, prog, admissible_LA⟩ :
      Σ k : ℕ, { prog : SeqProgram axesLA k // SeqAdmissible axesLA partsLA k prog }),
    (⟨⟨3, 4, instLA⟩, trivial⟩ : { w : SeqWorld // partsLA.body.holds w.2.2.start }),
    rfl, ?_, Or.inl muS_seqS⟩
  show (3 : ℕ) = 3 ∧ SeqSolves axesLA goalLA partsLA .direct prog (⟨3, 4, instLA⟩ : SeqWorld)
  exact ⟨rfl, seqSolves_LA⟩

end MobilityMatters.Assemble.Plane.Sequence.NonVacuity
