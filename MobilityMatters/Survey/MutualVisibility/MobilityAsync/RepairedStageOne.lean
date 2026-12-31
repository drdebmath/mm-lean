module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsyncModel
public import MobilityMatters.Plane.SmallestDisk
public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayerRun

@[expose] public section

/-!
# A repaired program for mobility faults under ASYNC, stage 1, part (i): one layer, not on a line

Hub task 6909 (contract approved by the coordinator on 24 Dec 2026).  Source of the row:
[Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486: "Apart from the impossibility
configurations, our algorithm achieves mutual visibility of N − f non-faulty robots without
collisions in O(N) epochs under ASYNC using O(1) colors, where f (< N) robots may experience
mobility
faults".

**The program is our own, not the one of [Pramanick2026Mutual].**  It replaces the last step of the
paper's first part (p. 476) and Alg. 3 (pp. 479-482).  **No row is proved here: the row stays STATED
ONLY.**

**The program** (`layerRule`, `stageProgram`), five colours, one program for all teams.  OFF: take
OUTER on the boundary of the hull of the view, INNER inside it.  OUTER: wait while the view shows
OFF,
INNER or MOVE, or while the robot is strictly between two robots that are not DONE; otherwise take
MOVE and go towards the average of the points seen, by at most half the way and at most a sixteenth
of
the width of the view.  MOVE: take DONE.  DONE: stay.

**What is proved, and for which programs.**  The four statements hold for **every** program whose
rule
agrees with the table on every view that is not on a line and shows only the five colours
(`AgreesB`), whatever it does elsewhere.  `ViewsStmt` says that no other view occurs from the starts
of part (i).  `stageProgram` is an instance.

| source | Lean name | status |
|---|---|---|
| own, equivariance (reflections included) | `IsSim.tableB`, `IsSim.layerRule` | PROVED |
| own, only views of the table occur | `ViewsStmt`, `views_stmt` | PROVED for `AgreesB`, `LayerStart` |
| own, NoCollision | `NoCollisionStmt`, `noCollision_stmt` | PROVED for `AgreesB`, `LayerStart` |
| own, Detect: nobody shows INNER; after one epoch nobody is OFF | `DetectStmt`, `detect_stmt` | PROVED for `AgreesB`, `LayerStart` |
| own, Certify, second clause | `CertifyStmt`, `certify_stmt` | PROVED for `AgreesB`, `LayerStart` |
| own, Spread within `2 k + 2` epochs | `SpreadStmt`, `spread_stmt` | PROVED for `AgreesB`, `LayerStart` |
| own, the four statements give the goal | `goal_of_stmts`, `partOne_goal` | PROVED |
| own, the concrete program solves these starts in the model | `stageAlgo_solves` | PROVED for `LayerStart` |
| own, two neighbours move together, a third robot of the edge dies on its way | `neighbours_third_dies` | PROVED |
| part (ii), collinear starts | none | NOT FORMALISED; `stageProgram` stands still on a line |
| starts with more than one layer | none | NOT FORMALISED |
| p. 486 Theorem 1, the survey row | none | STATED ONLY elsewhere; not proved here |

**The exclusions of the model** (#6902).  E0 and E2 were not needed for one-layer starts.  Part (i)
uses none of the four: `partOne_goal` holds for every fault pattern.  In the contract, E1 and E3 are
used only in part (ii), where a robot that never moves can keep two others apart on a line; that
part is not proved here.

**Not formalised.**
* Detect for starts with a robot inside the hull ("nobody ever moves"): these starts belong to
  a later stage.
* The first clause of Certify: it speaks of the colours of the collinear part.
* The colour count of the whole program.  Part (i) uses 5 colours; the contract has 22 for stage 1.
  The 35 colours hoped for the whole program are not secured.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models

noncomputable section

open Classical

/-! ## Table B commutes with similarities -/

/-- `g` is a **similarity** of ratio `s` (rotations and reflections included). -/
def IsSim (g : P ≃ᵃ[ℝ] P) (s : ℝ) : Prop := 0 < s ∧ ∀ x y, dist (g x) (g y) = s * dist x y

variable {g : P ≃ᵃ[ℝ] P} {s : ℝ} {L : Type} {k : ℕ}

/-- The area of a triangle from its sides. -/
theorem cr_sq (a b c : P) : cr a b c ^ 2 = dist a b ^ 2 * dist a c ^ 2 -
    ((dist a b ^ 2 + dist a c ^ 2 - dist b c ^ 2) / 2) ^ 2 := by
  simp only [dist_eq_norm, norm_sq_coord, PiLp.sub_apply, cr, wedge]; ring

theorem IsSim.abs_cr (h : IsSim g s) (a b c : P) :
    |cr (g a) (g b) (g c)| = s ^ 2 * |cr a b c| := by
  rw [← abs_of_nonneg (sq_nonneg s), ← abs_mul]
  refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
  rw [mul_pow, cr_sq, cr_sq, h.2, h.2, h.2]; ring

theorem IsSim.cr_ne (h : IsSim g s) (a b c : P) :
    cr (g a) (g b) (g c) ≠ 0 ↔ cr a b c ≠ 0 := by
  rw [← abs_pos, h.abs_cr, ← abs_pos (a := cr a b c)]
  exact mul_pos_iff_of_pos_left (pow_pos h.1 2)

theorem map_openSegment (g : P ≃ᵃ[ℝ] P) (x a b : P) :
    g x ∈ openSegment ℝ (g a) (g b) ↔ x ∈ openSegment ℝ a b := by
  have h := image_openSegment ℝ (g : P →ᵃ[ℝ] P) a b
  simp only [AffineEquiv.coe_toAffineMap] at h
  rw [← h]
  exact g.injective.mem_set_image

theorem map_frontier_hull (g : P ≃ᵃ[ℝ] P) (p : P) (S : Finset P) :
    g p ∈ frontier (convexHull ℝ ((S.image g : Finset P) : Set P)) ↔
      p ∈ frontier (convexHull ℝ (S : Set P)) := by
  have h1 : convexHull ℝ ((S.image g : Finset P) : Set P) = g '' convexHull ℝ (S : Set P) := by
    rw [Finset.coe_image]
    exact ((g : P →ᵃ[ℝ] P).image_convexHull _).symm
  have h2 : g '' frontier (convexHull ℝ (S : Set P)) = frontier (g '' convexHull ℝ (S : Set P)) :=
    (AffineEquiv.toContinuousAffineEquiv g).toHomeomorph.image_frontier (convexHull ℝ (S : Set P))
  rw [h1, ← h2]
  exact g.injective.mem_set_image

theorem map_mean (g : P ≃ᵃ[ℝ] P) {S : Finset P} (hS : S.Nonempty) :
    mean (S.image g) = g (mean S) := by
  have e : ∀ x, g x = g.linear x + g 0 := fun x => by
    have := g.map_vadd 0 x
    simpa using this
  have c : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [e (mean S)]
  simp only [mean]
  rw [Finset.card_image_of_injective _ g.injective,
    Finset.sum_image (fun x _ y _ h => g.injective h),
    Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_const, smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ c, one_smul, map_smul, map_sum]

theorem map_step (g : P ≃ᵃ[ℝ] P) (p m : P) (e : ℝ) :
    g (p + e • (m - p)) = g p + e • (g m - g p) := by
  have h1 := g.map_vadd p (e • (m - p))
  have h2 := g.map_vadd p (m - p)
  simp only [vadd_eq_add, map_smul, sub_add_cancel] at h1 h2
  rw [add_comm p, h1, h2, add_sub_cancel_right, add_comm]

/-- A coloured view seen through `g`. -/
def mapView (g : P ≃ᵃ[ℝ] P) (O : Finset (P × L)) : Finset (P × L) :=
  O.image fun x => (g x.1, x.2)

theorem mem_mapView {g : P ≃ᵃ[ℝ] P} {O : Finset (P × L)} {x : P × L} :
    x ∈ mapView g O ↔ ∃ y ∈ O, (g y.1, y.2) = x := Finset.mem_image

theorem pts_mapView (g : P ≃ᵃ[ℝ] P) (O : Finset (P × L)) :
    pts (mapView g O) = (pts O).image g := by
  simp only [pts, mapView, Finset.image_image]; rfl

theorem waits_map (ι : LayerColour → L) (g : P ≃ᵃ[ℝ] P) (O : Finset (P × L)) :
    Waits ι (mapView g O) ↔ Waits ι O := by
  simp only [Waits, mapView, Finset.exists_mem_image]

theorem blocked_map (ι : LayerColour → L) (g : P ≃ᵃ[ℝ] P) (p : P) (O : Finset (P × L)) :
    Blocked ι (g p) (mapView g O) ↔ Blocked ι p O := by
  simp only [Blocked, mapView, Finset.exists_mem_image, map_openSegment, ne_eq,
    EmbeddingLike.apply_eq_iff_eq]

theorem IsSim.widthOK (h : IsSim g s) (S : Finset P) (δ : ℝ) :
    WidthOK (S.image g) (s * δ) ↔ WidthOK S δ := by
  simp only [WidthOK, Finset.forall_mem_image, h.cr_ne, h.abs_cr, h.2]
  have e : ∀ d R : ℝ, 16 * (s * δ * (s * d)) ≤ s ^ 2 * R ↔ 16 * (δ * d) ≤ R := fun d R => by
    rw [show 16 * (s * δ * (s * d)) = s ^ 2 * (16 * (δ * d)) by ring]
    exact mul_le_mul_iff_right₀ (pow_pos h.1 2)
  simp only [e]

theorem IsSim.norm_step (h : IsSim g s) (p m : P) (e : ℝ) :
    ‖e • (g m - g p)‖ = s * ‖e • (m - p)‖ := by
  rw [norm_smul, norm_smul, ← dist_eq_norm, ← dist_eq_norm, h.2]; ring

theorem IsSim.layerView (h : IsSim g s) (ι : LayerColour → L) (O : Finset (P × L)) :
    LayerView ι (mapView g O) ↔ LayerView ι O := by
  simp only [LayerView, pts_mapView, Finset.exists_mem_image, h.cr_ne]
  simp only [mapView, Finset.forall_mem_image]

/-- **Equivariance of table B**: it holds in the coordinates of a frame exactly when it holds in
global coordinates, for every similarity, reflections included. -/
theorem IsSim.tableB (h : IsSim g s) {ι : LayerColour → L} {p : P} {c : LayerColour}
    {O : Finset (P × L)} (hO : (pts O).Nonempty) {l : L} {y : P} :
    TableB ι (g p) c (mapView g O) (l, g y) ↔ TableB ι p c O (l, y) := by
  cases c with
  | off => simp only [TableB, pts_mapView, map_frontier_hull, Prod.mk.injEq,
      EmbeddingLike.apply_eq_iff_eq]
  | inner => simp [TableB]
  | outer =>
    simp only [TableB, waits_map, blocked_map, pts_mapView, map_mean g hO, h.norm_step, h.widthOK,
      ← map_step, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq]
  | move => simp [TableB]
  | done => simp [TableB]

/-! ## The concrete rule -/

/-- A bound that respects the width exists: only finitely many triples count. -/
theorem exists_width (S : Finset P) (d : P) : ∃ m : ℕ, WidthOK S ‖((1 / 2 : ℝ) ^ (m + 1)) • d‖ := by
  have h1 : Filter.Tendsto (fun m : ℕ => ‖((1 / 2 : ℝ) ^ (m + 1)) • d‖) Filter.atTop (nhds 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)).smul_const d
    simpa using this.norm
  have h2 : ∀ᶠ m : ℕ in Filter.atTop, WidthOK S ‖((1 / 2 : ℝ) ^ (m + 1)) • d‖ := by
    simp only [WidthOK]
    refine (Filter.eventually_all_finset S).2 fun a _ => (Filter.eventually_all_finset S).2
      fun b _ => (Filter.eventually_all_finset S).2 fun c _ => ?_
    by_cases hc : cr a b c = 0
    · exact Filter.Eventually.of_forall fun m h => absurd hc h
    · have h3 : Filter.Tendsto (fun m : ℕ => 16 * (‖((1 / 2 : ℝ) ^ (m + 1)) • d‖ * dist a b))
          Filter.atTop (nhds 0) := by simpa using (h1.mul_const (dist a b)).const_mul 16
      exact (h3.eventually (gt_mem_nhds (abs_pos.2 hc))).mono fun m hm _ => hm.le
  exact h2.exists

/-- The **step factor**: the largest power `1/2^m`, `m ≥ 1`, for which the step `d` respects the
width of `S`. -/
def stepLen (S : Finset P) (d : P) : ℝ := (1 / 2 : ℝ) ^ (Nat.find (exists_width S d) + 1)

theorem stepLen_pos (S : Finset P) (d : P) : 0 < stepLen S d := by unfold stepLen; positivity

theorem stepLen_le (S : Finset P) (d : P) : stepLen S d ≤ 1 / 2 := by
  unfold stepLen
  rw [pow_succ]
  have : (1 / 2 : ℝ) ^ Nat.find (exists_width S d) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem stepLen_ok (S : Finset P) (d : P) : WidthOK S ‖stepLen S d • d‖ :=
  Nat.find_spec (exists_width S d)

theorem IsSim.stepLen (h : IsSim g s) (S : Finset P) (m p : P) :
    stepLen (S.image g) (g m - g p) = stepLen S (m - p) := by
  unfold RepairedLayer.stepLen
  congr 2
  refine Nat.find_congr' fun {n} => ?_
  rw [h.norm_step, h.widthOK]

/-- **The one-layer rule** (ours): the robot at `p` with colour `c` and coloured view `O`. -/
def layerRule (ι : LayerColour → L) (p : P) (c : LayerColour) (O : Finset (P × L)) : L × P :=
  match c with
  | .off => (if p ∈ frontier (convexHull ℝ (pts O : Set P)) then ι .outer else ι .inner, p)
  | .inner => (ι .inner, p)
  | .outer => if Waits ι O ∨ Blocked ι p O then (ι .outer, p) else
      (ι .move, p + stepLen (pts O) (mean (pts O) - p) • (mean (pts O) - p))
  | .move => (ι .done, p)
  | .done => (ι .done, p)

/-- The rule follows table B. -/
theorem layerRule_tableB (ι : LayerColour → L) (p : P) (c : LayerColour) (O : Finset (P × L)) :
    TableB ι p c O (layerRule ι p c O) := by
  cases c with
  | outer =>
    simp only [TableB, layerRule]
    refine ⟨fun h => ite_eq_left h, fun h => ?_⟩
    rw [ite_eq_right h]
    exact ⟨rfl, _, stepLen_pos _ _, stepLen_le _ _, stepLen_ok _ _, rfl⟩
  | _ => simp [TableB, layerRule]

/-- **Equivariance of the rule**: `rule (g view) = g (rule view)` for every similarity `g`,
reflections included. -/
theorem IsSim.layerRule (h : IsSim g s) (ι : LayerColour → L) (p : P) (c : LayerColour)
    {O : Finset (P × L)} (hO : (pts O).Nonempty) :
    layerRule ι (g p) c (mapView g O) =
      ((layerRule ι p c O).1, g (layerRule ι p c O).2) := by
  cases c with
  | off => simp only [RepairedLayer.layerRule, pts_mapView, map_frontier_hull]
  | outer =>
    simp only [RepairedLayer.layerRule, waits_map, blocked_map, pts_mapView, map_mean g hO,
      h.stepLen]
    split_ifs
    · rfl
    · simp only [map_step]
  | _ => rfl

/-! ## Frames -/

/-- The local coordinates of a frame, as an affine equivalence. -/
def frameEquiv (F : Frame) : P ≃ᵃ[ℝ] P :=
  AffineEquiv.ofBijective (φ := UniformCircleFormation.AsyncCircle.affF F)
    ⟨fun x y h => by
      have := congrArg F.toGlobal h
      simpa only [UniformCircleFormation.AsyncCircle.affF_apply, Frame.toGlobal_toLocal] using this,
     fun y => ⟨F.toGlobal y, F.toLocal_toGlobal y⟩⟩

theorem frameEquiv_apply (F : Frame) (x : P) : frameEquiv F x = F.toLocal x := rfl

theorem frameEquiv_sim (F : Frame) : IsSim (frameEquiv F) F.scale :=
  ⟨F.scale_pos, fun x y => UniformCircleFormation.AsyncCircle.frame_dist F x y⟩

/-! ## Programs that agree with table B -/

/-- The view of a program of the variant. -/
abbrev MView (c k : ℕ) : Type := LightView Multiplicity.none (Fin c) k

/-- The coloured points of a view (own point included). -/
def MView.lights {c k : ℕ} (v : MView c k) : Finset (P × Fin c) := v.othersLights

/-- The *Compute* of a program of the variant: colour and target, in local coordinates. -/
def outOf (alg : PlaneAlgo axes_mobility_async k) (v : MView alg.c k) : Fin alg.c × P :=
  (alg.compute v).2

/-- **The program agrees with table B** on every view that is not on a line and shows only the five
colours `ι`; on the other views it may do anything.  It starts OFF. -/
structure AgreesB (alg : PlaneAlgo axes_mobility_async k) (ι : LayerColour → Fin alg.c) : Prop where
  inj : Function.Injective ι
  init : alg.initLight = ι .off
  rule : ∀ (v : MView alg.c k) (c : LayerColour), v.ownLight = some (ι c) →
    (v.own, ι c) ∈ v.lights → LayerView ι v.lights → TableB ι v.own c v.lights (outOf alg v)

/-- The view of robot `i` after a *Look*. -/
def engineView (alg : PlaneAlgo axes_mobility_async k) (a : PlaneAdv k)
    (cf : Fin k → P × Fin alg.c) (i : Fin k) : MView alg.c k :=
  planeSnapshot.view .both ((PlaneAlgo.system axes_mobility_async alg).look a cf i)

/-- What the engine shows a robot is its global view in the coordinates of its frame. -/
theorem engineView_lights (alg : PlaneAlgo axes_mobility_async k) (a : PlaneAdv k)
    (cf : Fin k → P × Fin alg.c) (i : Fin k) :
    (engineView alg a cf i).lights = mapView (frameEquiv (a.frames i)) (viewOf cf i) := by
  have h0 : ∀ x, x ∈ (engineView alg a cf i).lights ↔ x ∈
      (((a.frames i).toLocal (cf i).1, (cf i).2) ::ₘ
        sightColoredRobots .unlimited (fun c i j => axes_mobility_async.sight c i j)
          (a.frames i) (fun j => (cf j).1) (fun j => (cf j).2) i) := fun x =>
    Multiplicity.observe_none_mem _ x
  have hs : ∀ c i j, axes_mobility_async.sight (n := k) c i j ↔ SeesOpaque c i j :=
    fun _ _ _ => Iff.rfl
  have hv : ∀ c i j, Visibility.Sees (n := k) .unlimited c i j := fun _ _ _ => trivial
  ext x
  rw [h0, mem_mapView]
  simp only [Multiset.mem_cons, sightColoredRobots, Multiset.mem_map,
    Finset.mem_val, sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and, hs,
    hv, and_true, frameEquiv_apply]
  constructor
  · rintro (rfl | ⟨j, ⟨-, hj⟩, rfl⟩)
    · exact ⟨cf i, LayerRun.mem_view (Or.inl rfl), rfl⟩
    · exact ⟨cf j, LayerRun.mem_view (Or.inr hj), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨j, hj, rfl⟩ := LayerRun.mem_view_iff hy
    by_cases hji : j = i
    · subst hji; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨hji, hj.resolve_left hji⟩, rfl⟩

/-- **The *Compute* of the engine follows table B in global coordinates.** -/
theorem AgreesB.global {alg : PlaneAlgo axes_mobility_async k} {ι : LayerColour → Fin alg.c}
    (h : AgreesB alg ι) (a : PlaneAdv k) (cf : Fin k → P × Fin alg.c) (i : Fin k)
    {c : LayerColour} (hc : (cf i).2 = ι c) (hV : LayerView ι (viewOf cf i)) :
    TableB ι (cf i).1 c (viewOf cf i) ((outOf alg (engineView alg a cf i)).1,
      (a.frames i).toGlobal (outOf alg (engineView alg a cf i)).2) := by
  have hS := frameEquiv_sim (a.frames i)
  have hmem : cf i ∈ viewOf cf i := LayerRun.mem_view (Or.inl rfl)
  have T := h.rule (engineView alg a cf i) c (congrArg some hc) (by
    rw [engineView_lights]
    exact mem_mapView.2 ⟨cf i, hmem, by rw [← hc]; rfl⟩) (by
    rw [engineView_lights, hS.layerView]; exact hV)
  rw [engineView_lights] at T
  refine (hS.tableB ⟨_, LayerRun.mem_pts hmem⟩).1 ?_
  rw [frameEquiv_apply (a.frames i) ((a.frames i).toGlobal _), Frame.toLocal_toGlobal]
  exact T

/-! ## The runs of the model are layer runs -/

variable {alg : PlaneAlgo axes_mobility_async k} {ι : LayerColour → Fin alg.c}

/-- The phase of a robot, without the frame it looked with. -/
def toPhase (alg : PlaneAlgo axes_mobility_async k) :
    Phase (PlaneAlgo.system axes_mobility_async alg) → LPhase k (Fin alg.c)
  | .idle => .idle
  | .looked _ cf => .looked cf
  | .moving y => .moving y

/-- A state of the engine, in global coordinates. -/
def ofState (s : EState (PlaneAlgo.system axes_mobility_async alg)
    (planeState axes_mobility_async.memory)) : LState k (Fin alg.c) where
  pos := fun i => (s.conf i).1.1
  col := fun i => (s.conf i).1.2
  ph := fun i => toPhase alg (s.phase i)

/-- The state of a mobility run, in global coordinates. -/
def toState (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) : LState k (Fin alg.c) :=
  ofState (r.state t)

theorem toPhase_update (f : Fin k → Phase (PlaneAlgo.system axes_mobility_async alg)) (i : Fin k)
    (v : Phase (PlaneAlgo.system axes_mobility_async alg)) :
    (fun j => toPhase alg (Function.update f i v j)) =
      Function.update (fun j => toPhase alg (f j)) i (toPhase alg v) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- **Every event of a mobility run is a step of a layer run.** -/
theorem toState_step (hA : AgreesB alg ι) (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) :
    LStep ι r.data.faulty (toState r t) (toState r (t + 1)) := by
  have hs : r.state (t + 1) = (r.state t).mrun _ _ r.data (r.adv t) t (r.ev t) := rfl
  have rest : r.state (t + 1) = r.state t →
      LStep ι r.data.faulty (toState r t) (toState r (t + 1)) := fun h =>
    .rest (congrArg ofState h)
  have posU : ∀ (i : Fin k) (v : (P × Fin alg.c) × planeState axes_mobility_async.memory),
      (r.state (t + 1)).conf = Function.update (r.state t).conf i v →
      (toState r (t + 1)).pos = Function.update (toState r t).pos i v.1.1 ∧
      (toState r (t + 1)).col = Function.update (toState r t).col i v.1.2 := by
    intro i v h
    have e1 : (r.state (t + 1)).conf i = v := (congrFun h i).trans (conf_update_self _ _ _)
    have e2 : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj =>
      (congrFun h j).trans (conf_update_ne hj _ _)
    constructor <;> funext j <;> by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact congrArg (fun v => v.1.1) e1
    · rw [Function.update_of_ne hj]
      exact congrArg (fun v => v.1.1) (e2 j hj)
    · subst hj
      rw [Function.update_self]
      exact congrArg (fun v => v.1.2) e1
    · rw [Function.update_of_ne hj]
      exact congrArg (fun v => v.1.2) (e2 j hj)
  have phU : ∀ (i : Fin k) v, (r.state (t + 1)).phase = Function.update (r.state t).phase i v →
      (toState r (t + 1)).ph = Function.update (toState r t).ph i (toPhase alg v) := by
    intro i v h
    change (fun j => toPhase alg ((r.state (t + 1)).phase j)) = _
    rw [h]; exact toPhase_update _ _ _
  have confE : (r.state (t + 1)).conf = (r.state t).conf →
      (toState r (t + 1)).pos = (toState r t).pos ∧
        (toState r (t + 1)).col = (toState r t).col := by
    intro h
    constructor <;> funext j
    · exact congrArg (fun v => v.1.1) (congrFun h j)
    · exact congrArg (fun v => v.1.2) (congrFun h j)
  have phE : ∀ {i : Fin k} {v}, (r.state t).phase i = v → (toState r t).ph i = toPhase alg v :=
    fun h => congrArg (toPhase alg) h
  cases he : r.ev t with
  | idle => exact rest (by rw [hs, he]; rfl)
  | look i =>
    cases hp : (r.state t).phase i with
    | idle =>
      have h1 : r.state (t + 1) = ⟨(r.state t).conf, Function.update (r.state t).phase i
          (.looked (r.adv t) (r.state t).seen)⟩ := by
        rw [hs, he]; simp only [EState.mrun, EState.run, hp]
      have hc := confE ((congrArg EState.conf h1).trans rfl)
      have hph := phU i _ (congrArg EState.phase h1)
      exact .look i (phE hp) hc.1 hc.2 hph
    | looked a cf => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
    | moving y => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
  | compute i =>
    cases hp : (r.state t).phase i with
    | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
    | moving y => exact rest (by rw [hs, he]; simp only [EState.mrun, EState.run, hp])
    | looked a cf =>
      have hw := planePaths_plain (alg.noKeep_of_axes (axes := axes_mobility_async) rfl)
      have h1 : r.state (t + 1) =
          ⟨Function.update (r.state t).conf i
              ((((r.state t).conf i).1.1, (outOf alg (engineView alg a cf i)).1),
                (alg.compute (engineView alg a cf i)).1),
            Function.update (r.state t).phase i
              (.moving ((PlaneAdv.frames a i).toGlobal
                (outOf alg (engineView alg a cf i)).2))⟩ := by
        rw [hs, he]; simp only [EState.mrun, EState.run, hp]
        rw [hw]; rfl
      have hc := posU i _ (congrArg EState.conf h1)
      have hph := phU i _ (congrArg EState.phase h1)
      refine .compute i cf _ _ (phE hp) ?_ hc.2 hph ?_
      · rw [hc.1]; exact Function.update_eq_self i _
      · exact fun c h2 h3 => hA.global a cf i h2 h3
  | progress i q =>
    by_cases hI : r.data.Immobile t i
    · exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_true])
    · cases hp : (r.state t).phase i with
      | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | looked a cf =>
        exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | moving y =>
        by_cases hq : (planePaths axes_mobility_async alg).on ((r.state t).conf i).1.1 y q
        · have h1 : r.state (t + 1) = ⟨Function.update (r.state t).conf i
              ((q, ((r.state t).conf i).1.2), ((r.state t).conf i).2), (r.state t).phase⟩ := by
            rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp, hq, ite_true]
          have hc := posU i _ (congrArg EState.conf h1)
          refine .advance i y q (phE hp) hq hc.1 ?_ ?_
          · rw [hc.2]; exact Function.update_eq_self i _
          · change (fun j => toPhase alg ((r.state (t + 1)).phase j)) = _
            rw [h1]; rfl
        · exact rest (by
            rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp, hq])
  | arrive i =>
    by_cases hI : r.data.Immobile t i
    · cases hp : (r.state t).phase i with
      | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_true, hp])
      | looked a cf => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_true, hp])
      | moving y =>
        have h1 : r.state (t + 1) = ⟨(r.state t).conf,
            Function.update (r.state t).phase i .idle⟩ := by
          rw [hs, he]; simp only [EState.mrun, hI, ite_true, hp]
        have hc := confE ((congrArg EState.conf h1).trans rfl)
        have hph := phU i _ (congrArg EState.phase h1)
        refine .arrive i y ((toState r t).pos i) (phE hp) (Or.inr ⟨rfl, hI.1⟩) ?_ hc.2
          hph
        rw [hc.1]; exact (Function.update_eq_self i _).symm
    · cases hp : (r.state t).phase i with
      | idle => exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | looked a cf =>
        exact rest (by rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp])
      | moving y =>
        have h1 : r.state (t + 1) =
            ⟨Function.update (r.state t).conf i
                ((y, ((r.state t).conf i).1.2), ((r.state t).conf i).2),
              Function.update (r.state t).phase i .idle⟩ := by
          rw [hs, he]; simp only [EState.mrun, hI, ite_false, EState.run, hp]
        have hc := posU i _ (congrArg EState.conf h1)
        have hph := phU i _ (congrArg EState.phase h1)
        refine .arrive i y y (phE hp) (Or.inl rfl) hc.1 ?_ hph
        rw [hc.2]; exact Function.update_eq_self i _

/-- **A start of part (i)**: distinct points, not on a line, one layer. -/
structure LayerStart (w : Config k) : Prop where
  inj : Function.Injective w
  nonLinear : NonLinear w
  layer : OneLayer w

/-- A mobility run of a program that agrees with table B, from a one-layer start that is not on a
line, as a layer run. -/
def toLayerRun (hA : AgreesB alg ι) (r : PlaneMobilityRun axes_mobility_async alg)
    {w : PlaneInstance k} (hw : LayerStart w.start)
    (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w) : LayerRun ι k where
  st := toState r
  F := r.data.faulty
  step := toState_step hA r
  col0 := fun i => by
    change (r.c₀ i).1.2 = _
    rw [h0]; exact hA.init
  ph0 := fun _ => rfl
  inj := by
    have : (toState r 0).pos = w.start := by
      funext i; change (r.c₀ i).1.1 = _; rw [h0]; rfl
    rw [this]; exact hw.inj
  nonLinear := by
    have : (toState r 0).pos = w.start := by
      funext i; change (r.c₀ i).1.1 = _; rw [h0]; rfl
    rw [this]; exact hw.nonLinear
  layer := by
    have : (toState r 0).pos = w.start := by
      funext i; change (r.c₀ i).1.1 = _; rw [h0]; rfl
    rw [this]; exact hw.layer
  ιinj := hA.inj

/-- The epochs of the model are epochs of the layer run. -/
theorem toEpochs (hA : AgreesB alg ι) (r : PlaneMobilityRun axes_mobility_async alg)
    {w : PlaneInstance k} (hw : LayerStart w.start)
    (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w) :
    ∀ m u v, PlaneMobilityRun.EpochsOn r Set.univ m u v →
      (toLayerRun hA r hw h0).Epochs m u v := by
  intro m
  induction m with
  | zero => exact fun u v h => h
  | succ m ih =>
    rintro u v ⟨x, ⟨hux, hE⟩, hx⟩
    refine ⟨x, ⟨hux, fun i => ?_⟩, ih x v hx⟩
    rcases hE i trivial with ⟨t, -, h, -⟩ | ⟨a, b, h1, h2, h3, ⟨h4, h5⟩, -, y, h6⟩
    · exact absurd h (by decide)
    · refine ⟨a, b, h1, h2, h3, ?_, y, congrArg (toPhase alg) h6⟩
      change toPhase alg ((r.state (a + 1)).phase i) = _
      have : r.state (a + 1) = ⟨(r.state a).conf, Function.update (r.state a).phase i
          (.looked (r.adv a) (r.state a).seen)⟩ := by
        change (r.state a).mrun _ _ r.data (r.adv a) a (r.ev a) = _
        rw [h4]; simp only [EState.mrun, EState.run, h5]
      rw [this]
      simp only [Function.update_self]
      rfl

/-! ## The statements of stage 1, part (i) -/

/-- **Only views of the table occur**: at every time, in every frame, what a robot would see is not
on
a line and shows only the five colours. -/
def ViewsStmt (ι : LayerColour → Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) :
    Prop :=
  ∀ t i (a : PlaneAdv k), LayerView ι (engineView alg a (r.state t).seen i).lights

/-- **NoCollision**: at no time do two robots share a point (faulty ones included). -/
def NoCollisionStmt (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  ∀ t i j, i ≠ j → r.posAt t i ≠ r.posAt t j

/-- The colour of robot `i` at time `t`. -/
def colourAt (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) (i : Fin k) : Fin alg.c :=
  ((r.state t).conf i).1.2

/-- **Detect**: nobody ever shows INNER, and after one epoch nobody is OFF. -/
def DetectStmt (ι : LayerColour → Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) :
    Prop :=
  (∀ t i, colourAt r t i ≠ ι .inner) ∧
    ∀ T, PlaneMobilityRun.EpochsOn r Set.univ 1 0 T → ∀ t ≥ T, ∀ i, colourAt r t i ≠ ι .off

/-- **Certify** (second clause of the contract): a DONE robot that stands on a supporting line of
the
start on which it started is faulty, and it never moves in the run. -/
def CertifyStmt (ι : LayerColour → Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) :
    Prop :=
  ∀ t i n, Supp (r.posAt 0) i n → colourAt r t i = ι .done →
    wedge n (r.posAt t i) = wedge n (r.posAt 0 i) →
    i ∈ r.data.faulty ∧ ∀ t', r.posAt t' i = r.posAt 0 i

/-- **Spread**: after `2 k + 2` epochs every robot stands still for ever, and the robots that are
not
faulty see each other pairwise. -/
def SpreadStmt (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  ∀ T, PlaneMobilityRun.EpochsOn r Set.univ (2 * k + 2) 0 T →
    (∀ i, ∀ t ≥ T, r.posAt t i = r.posAt T i) ∧
      ∀ t ≥ T, SeeEachOtherOn (correctSet r.data) (r.posAt t)

section Proofs

variable (hA : AgreesB alg ι) (r : PlaneMobilityRun axes_mobility_async alg) {w : PlaneInstance k}
  (hw : LayerStart w.start) (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w)

include hA hw h0

/-- Only views of the table occur. -/
theorem views_stmt : ViewsStmt ι r := by
  intro t i a
  have h1 : LayerView ι (viewOf (toState r t).snap i) := (toLayerRun hA r hw h0).layerView t i
  have h2 := ((frameEquiv_sim (a.frames i)).layerView ι (viewOf (toState r t).snap i)).2 h1
  rw [← engineView_lights] at h2
  exact h2

/-- NoCollision, for every program that agrees with table B. -/
theorem noCollision_stmt : NoCollisionStmt r := fun t _ _ h =>
  (toLayerRun hA r hw h0).noCollision t h

/-- Detect, for every program that agrees with table B. -/
theorem detect_stmt : DetectStmt ι r := by
  let R := toLayerRun hA r hw h0
  refine ⟨fun t i h => ?_, fun T hT t ht i h => ?_⟩
  · have h1 : colourAt r t i = ι (R.lc t i) := R.col_eq t i
    exact R.lc_ne_inner t i (hA.inj (h1.symm.trans h))
  · have h1 : colourAt r t i = ι (R.lc t i) := R.col_eq t i
    obtain ⟨x, h2, h3⟩ := toEpochs hA r hw h0 1 0 T hT
    have h4 := (LayerRun.epoch_off h2 i).trans (R.rank_mono i (show x ≤ t from h3.trans ht))
    rw [hA.inj (h1.symm.trans h)] at h4
    simp [LayerRun.rank] at h4

/-- Certify (second clause), for every program that agrees with table B. -/
theorem certify_stmt : CertifyStmt ι r := by
  let R := toLayerRun hA r hw h0
  intro t i n hn hd h
  have h1 : colourAt r t i = ι (R.lc t i) := R.col_eq t i
  exact R.certify hn (hA.inj (h1.symm.trans hd)) h

/-- Spread, for every program that agrees with table B. -/
theorem spread_stmt : SpreadStmt r := by
  let R := toLayerRun hA r hw h0
  intro T hT
  obtain ⟨h1, h2⟩ := R.spread (toEpochs hA r hw h0 _ 0 T hT)
  refine ⟨h1, fun t ht i hi j hj hij => h2 t ht i j ?_ ?_ hij⟩
  · exact (Finset.mem_filter.1 hi).2
  · exact (Finset.mem_filter.1 hj).2

end Proofs

/-- **Assembly**: NoCollision and Spread give the goal of the model from every time by which
`2 k + 2` epochs have been completed. -/
theorem goal_of_stmts {r : PlaneMobilityRun axes_mobility_async alg} (h1 : NoCollisionStmt r)
    (h2 : SpreadStmt r) {T : ℕ} (hT : PlaneMobilityRun.EpochsOn r Set.univ (2 * k + 2) 0 T) :
    MobilityGoalFrom r T :=
  ⟨fun t i _ j hij => h1 t i j hij, fun i _ t ht => (h2 T hT).1 i t ht, (h2 T hT).2⟩

/-! ## Epochs exist -/

/-- In a fair run an epoch begins at every time. -/
theorem exists_epoch (r : PlaneMobilityRun axes_mobility_async alg) (hf : MRun.Fair r) (u : ℕ) :
    ∃ v, PlaneMobilityRun.EpochOn r Set.univ u v := by
  have one : ∀ i, ∃ a b, u ≤ a ∧ a ≤ b ∧ r.Looks a i ∧ r.Completes b i := by
    intro i
    obtain ⟨t₁, h1, e1, y, p1⟩ := hf i u
    obtain ⟨t₂, h2, e2, y', p2⟩ := hf i (t₁ + 1)
    have idle : (r.state (t₁ + 1)).phase i = .idle := by
      change ((r.state t₁).mrun _ _ r.data (r.adv t₁) t₁ (r.ev t₁)).phase i = _
      rw [EState.mrun_phase, e1]
      simp only [EState.run, p1, Function.update_self]
    have key : ∀ m, t₁ + 1 ≤ m → (r.state m).phase i = .idle ∨
        ∃ a, u ≤ a ∧ a < m ∧ r.Looks a i := by
      intro m hm
      induction hm with
      | refl => exact Or.inl idle
      | @step m hm ih =>
        have hm' : t₁ + 1 ≤ m := hm
        rcases ih with h | ⟨a, h3, h4, h5⟩
        · by_cases hl : r.ev m = .look i
          · exact Or.inr ⟨m, by omega, by omega, hl, h⟩
          · left
            change ((r.state m).mrun _ _ r.data (r.adv m) m (r.ev m)).phase i = _
            rw [EState.mrun_phase]
            cases he : r.ev m with
            | idle => exact h
            | look j =>
              have hj : i ≠ j := by rintro rfl; exact hl he
              simp only [EState.run]; split
              · simpa only [Function.update_of_ne hj] using h
              · exact h
            | compute j =>
              simp only [EState.run]; split
              · rename_i hp
                have hj : i ≠ j := by rintro rfl; rw [h] at hp; cases hp
                simpa only [Function.update_of_ne hj] using h
              · exact h
            | progress j q =>
              simp only [EState.run]; split
              · split <;> exact h
              · exact h
            | arrive j =>
              simp only [EState.run]; split
              · rename_i hp
                have hj : i ≠ j := by rintro rfl; rw [h] at hp; cases hp
                simpa only [Function.update_of_ne hj] using h
              · exact h
        · exact Or.inr ⟨a, h3, by omega, h5⟩
    rcases key t₂ h2 with h | ⟨a, h3, h4, h5⟩
    · rw [p2] at h; cases h
    · exact ⟨a, t₂, h3, h4.le, h5, e2, y', p2⟩
  choose a b h1 h2 h3 h4 using one
  refine ⟨u + ∑ i, (b i + 1), by omega, fun i _ => Or.inr ⟨a i, b i, h1 i, h2 i, ?_, h3 i, h4 i⟩⟩
  have : b i + 1 ≤ ∑ i, (b i + 1) := Finset.single_le_sum
    (f := fun i => b i + 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

/-- In a fair run any number of epochs is completed. -/
theorem exists_epochs (r : PlaneMobilityRun axes_mobility_async alg) (hf : MRun.Fair r) :
    ∀ m u, ∃ v, PlaneMobilityRun.EpochsOn r Set.univ m u v := by
  intro m
  induction m with
  | zero => exact fun u => ⟨u, le_rfl⟩
  | succ m ih =>
    intro u
    obtain ⟨x, hx⟩ := exists_epoch r hf u
    obtain ⟨v, hv⟩ := ih x
    exact ⟨v, x, hx, hv⟩

/-! ## The concrete program -/

/-- The five colours, numbered. -/
def colourNo : LayerColour → Fin 5
  | .off => 0
  | .outer => 1
  | .inner => 2
  | .move => 3
  | .done => 4

theorem colourNo_injective : Function.Injective colourNo := by
  intro a b h; cases a <;> cases b <;> simp_all [colourNo]

/-- The *Compute* of the concrete program: `layerRule` on the views of table B; on a line, or when a
view shows no colour of its own, the robot stays as it is (part (ii), collinear starts, is not in
this program). -/
def stageCompute {k : ℕ} (v : MView 5 k) : Fin 5 × P :=
  if h : LayerView colourNo v.lights ∧ ∃ c, v.ownLight = some (colourNo c) then
    layerRule colourNo v.own h.2.choose v.lights
  else (v.ownLight.getD 0, v.own)

theorem stageCompute_eq {k : ℕ} {v : MView 5 k} {c : LayerColour}
    (h1 : v.ownLight = some (colourNo c)) (h3 : LayerView colourNo v.lights) :
    stageCompute v = layerRule colourNo v.own c v.lights := by
  have hc : ∃ c, v.ownLight = some (colourNo c) := ⟨c, h1⟩
  have e2 : hc.choose = c :=
    colourNo_injective (Option.some_injective _ (hc.choose_spec.symm.trans h1))
  unfold stageCompute
  rw [dite_eq_left ⟨h3, hc⟩]
  exact congrArg (fun c => layerRule colourNo v.own c v.lights) e2

/-- **The program of stage 1, part (i)**: ours, not the one of [Pramanick2026Mutual]; five colours,
one program for all teams. -/
def stageProgram : PlaneUniformProgram axes_mobility_async where
  c := 5
  init := fun _ => false
  initLight := colourNo .off
  compute := fun _ v => (fun _ => false, stageCompute (k := 0) v)

/-- **The concrete program agrees with table B**, for every team and pattern. -/
theorem stageProgram_agrees (k : ℕ) (F : Multiset P) :
    AgreesB ((stageProgram.run k).at F) colourNo where
  inj := colourNo_injective
  init := rfl
  rule := by
    intro v c h1 _ h3
    have e : outOf ((stageProgram.run k).at F) v = layerRule colourNo v.own c v.lights :=
      stageCompute_eq (k := k) h1 h3
    rw [e]
    exact layerRule_tableB _ _ _ _

/-- The concrete program as an algorithm of the model. -/
def stageAlgo : model_mobility_async.Algo :=
  ⟨stageProgram, parts_mobility_async.uniform_admissible axes_mobility_async goal_mobility_async rfl
    _⟩

/-! ## Part (i) of stage 1 -/

/-- **Part (i) for any program that agrees with table B**: from a one-layer start that is not on a
line, every admitted run meets the goal of the model from every time by which `2 k + 2` epochs have
been completed.  The exclusions of the model are not used. -/
theorem partOne_goal (hA : AgreesB alg ι) {w : PlaneInstance k} (hw : LayerStart w.start)
    (r : PlaneMobilityRun axes_mobility_async alg)
    (hr : MobilityAdmitted parts_mobility_async axes_mobility_async
      (PlaneInstance.initialConf axes_mobility_async alg rfl w) r) {T : ℕ}
    (hT : PlaneMobilityRun.EpochsOn r Set.univ (2 * k + 2) 0 T) : MobilityGoalFrom r T :=
  goal_of_stmts (noCollision_stmt hA r hw hr.1) (spread_stmt hA r hw hr.1) hT

/-- **The concrete program solves every world of the model whose start is one layer and not on a
line**, whatever the faults. -/
theorem stageAlgo_solves (w : model_mobility_async.World) (hw : LayerStart w.1.2.start) :
    model_mobility_async.Solves stageAlgo w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hT : TeamOk goal_mobility_async.team k := hwf.1
  show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).Solves
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      stageAlgo () k) ⟨⟨k, inst⟩, hwf⟩
  have e : Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      stageAlgo () k = ⟨k, stageProgram.run k, stageAlgo.2 k hT⟩ := by
    unfold Compose.uniformRun; exact dite_eq_left hT
  rw [e]
  refine ⟨rfl, ?_⟩
  simp only [readings_mobility_async_events, ↓reduceIte]
  intro h r hadm
  obtain ⟨T, hE⟩ := exists_epochs r hadm.2.2.2.2 (2 * k + 2) 0
  exact ⟨T, partOne_goal (stageProgram_agrees k inst.pattern) hw r hadm hE⟩

/-- **Two neighbours that move together while a third robot of the edge dies in the middle of its
move.**  Robot `b` starts strictly between `a` and `c` on a start edge (the line of direction `n`).
At time `t₀`, the Look on which `b` commits, `c` is off the edge: it may be faulty and have stopped
anywhere on its way.  Robot `a` may have a stale Look and move at the same time as `b`, in any
order.  Then at every later time `b` is off the segment between `a` and `c`. -/
theorem neighbours_third_dies (hA : AgreesB alg ι) (r : PlaneMobilityRun axes_mobility_async alg)
    {w : PlaneInstance k} (hw : LayerStart w.start)
    (h0 : r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w) {t₀ t : ℕ} (ht : t₀ ≤ t)
    {a b c : Fin k} {δ : ℝ} {n : P} (C : (toLayerRun hA r hw h0).Commit t₀ b δ)
    (hd : ‖r.posAt t b - r.posAt 0 b‖ ≤ δ) (hn : Supp (r.posAt 0) b n) (hac : a ≠ c)
    (hb : r.posAt 0 b ∈ openSegment ℝ (r.posAt 0 a) (r.posAt 0 c))
    (hc : wedge n (r.posAt 0 c) < wedge n (r.posAt t₀ c)) :
    r.posAt t b ∉ openSegment ℝ (r.posAt t a) (r.posAt t c) :=
  (toLayerRun hA r hw h0).chain_run ht C hd hn hac hb (Or.inr hc)

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
