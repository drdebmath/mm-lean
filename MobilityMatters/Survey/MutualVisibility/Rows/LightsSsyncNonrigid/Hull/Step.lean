module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.Sharma2015Optimal.Program
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsSsyncNonrigid.Hull.Frame

@[expose] public section

/-!
# hullProg (hub task #1844): engine bridge: one round of an admitted run

Status: PROVED (`step_stmt : Program.StepStmt`), hub task #1919.

`hullProg` is a new program (see `Program.lean`); no source is attributed.  The proof reads one
round of the engine: the run has no faults (`Compose.Parts.none_holdsRun`), so every robot follows
`Common.step`; an inactive robot keeps its point and colour (`RelaxedExecution.inactive_unchanged`);
an active robot looks through `sightLook` at access `.both` (its own position-colour pair included),
so its local view is `locView`, whose image under `Frame.toGlobal` is the global view `gview`
(`locView_image`).  `rule_allowed` in the local frame and `Frame.allowed_sim` with
`g = Frame.toGlobal` (a similarity of ratio `scale⁻¹` with linear part `rotT`, `toGlobal_sub`) give
`Allowed` on the global view; the move is `stopPoint` with `δ = 1` (`stopPoint_eq_add`,
`stopPoint_reaches_or_far`).

| source | Lean name | status |
|---|---|---|
| `Frame.toGlobal` is a similarity | `rotTLin`, `rotTLin_inner`, `rotT`, `toGlobal_sub` | PROVED |
| the local view maps to the global view | `locView`, `locView_image` | PROVED |
| one active robot's round in the engine | `active_conf` | PROVED |
| one round of an admitted run in global coordinates | `step_stmt` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Step

open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- The rotation part of `Frame.toGlobal` as a linear map. -/
noncomputable def rotTLin (F : Frame) : P →ₗ[ℝ] P where
  toFun v := WithLp.toLp 2 (F.R.transpose.mulVec (WithLp.ofLp v))
  map_add' x y := by
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_add]
  map_smul' a x := by
    apply WithLp.ofLp_injective
    simp [Matrix.mulVec_smul]

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- For a frame `F` and points `x y : P`, applying the rotation part `rotTLin F` (multiplication by `F.R.transpose`) to both arguments preserves their real inner product. There are no hypotheses on `x` or `y` beyond their type; the statement uses the orthogonality of `F.R`, via `F.rot_mul_transpose`. This inner-product preservation is what makes `rotT` a linear isometry. -/
theorem rotTLin_inner (F : Frame) (x y : P) :
    inner ℝ (rotTLin F x) (rotTLin F y) = inner ℝ x y := by
  have hO := F.rot_mul_transpose
  have e00 := congrFun (congrFun hO 0) 0
  have e01 := congrFun (congrFun hO 0) 1
  have e11 := congrFun (congrFun hO 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e11
  simp only [rotTLin, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.transpose_apply]
  linear_combination (x 0 * y 0) * e00 + (x 1 * y 1) * e11 + (x 0 * y 1 + x 1 * y 0) * e01

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- The rotation part of `Frame.toGlobal` as a linear isometry. -/
noncomputable def rotT (F : Frame) : P ≃ₗᵢ[ℝ] P :=
  (LinearMap.isometryOfInner (rotTLin F) (rotTLin_inner F)).toLinearIsometryEquiv rfl

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- `F.toGlobal` is affine: for local points `x y : P`, the difference of the global points they denote is `F.scale⁻¹ • rotT F (x - y)`. The origin cancels, the scale factor of `F.toGlobal` is `F.scale⁻¹`, and its linear part is `rotT F`, the isometry built from `rotTLin F`. There are no hypotheses on `x` or `y` beyond their type. -/
theorem toGlobal_sub (F : Frame) (x y : P) :
    F.toGlobal x - F.toGlobal y = F.scale⁻¹ • rotT F (x - y) := by
  show _ = F.scale⁻¹ • rotTLin F (x - y)
  apply WithLp.ofLp_injective
  simp [Frame.toGlobal, rotTLin]
  constructor <;> ring

open Classical in
open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- The local view of robot `i` in frame `F`. -/
noncomputable def locView {k : ℕ} (F : Frame) (c : Config k) (l : Fin k → Fin 2) (i : Fin k) :
    Finset (P × Fin 2) :=
  ((F.toLocal (c i), l i) ::ₘ
    (sightRobots Visibility.unlimited (fun c i j => SeesOpaque c i j) c i).val.map
      (fun j => (F.toLocal (c j), l j))).toFinset

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- Pushing the local view `locView F c l i` of robot `i` through `F.toGlobal` (keeping each colour) gives exactly the global view `gview c l i`. Here `c : Config k` is the configuration and `l : Fin k → Fin 2` the colouring: the image is robot `i` itself together with every robot `j` with `SeesOpaque c i j`, at their global points `c j` with colours `l j`. -/
theorem locView_image {k : ℕ} (F : Frame) (c : Config k) (l : Fin k → Fin 2) (i : Fin k) :
    (locView F c l i).image (fun x => (F.toGlobal x.1, x.2)) = gview c l i := by
  classical
  ext ⟨x, a⟩
  simp only [locView, gview, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, sightRobots, visibleRobots, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨u, b, hu, rfl, rfl⟩
    rcases hu with ⟨rfl, rfl⟩ | ⟨j, ⟨⟨hji, -⟩, hs⟩, rfl, rfl⟩
    · exact ⟨i, Or.inl rfl, by rw [Frame.toGlobal_toLocal], rfl⟩
    · exact ⟨j, Or.inr hs, by rw [Frame.toGlobal_toLocal], rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩
    by_cases hji : j = i
    · subst hji
      exact ⟨F.toLocal (c j), l j, Or.inl ⟨rfl, rfl⟩, Frame.toGlobal_toLocal _ _, rfl⟩
    · refine ⟨F.toLocal (c j), l j, Or.inr ⟨j, ⟨⟨hji, trivial⟩, ?_⟩, rfl, rfl⟩,
        Frame.toGlobal_toLocal _ _, rfl⟩
      rcases hj with h | h
      · exact absurd h hji
      · exact h

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- One round of an active robot in a fault-free run. If `hNF : NoFaults e` holds for the run `e` and robot `i` is activated at round `t` (`hi : i ∈ e.sched t`), then at round `t + 1` its position is `stopPoint (pos e t i) D ((e.adv t).travel i) 1`, where `D` is the destination, converted to global coordinates by `(e.adv t).frames i`'s `toGlobal`, of `rule` applied to its own point in that frame and its local view `locView`, and its colour is the colour component of that same `rule` output. The travel budget is `(e.adv t).travel i` and the step parameter is `1`. -/
theorem active_conf {k : ℕ} {inst : PlaneInstance k} (e : MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2015Optimal.Program.Run k inst) (hNF : NoFaults e) (t : ℕ)
    (i : Fin k) (hi : i ∈ e.sched t) :
    pos e (t + 1) i = stopPoint (pos e t i) (((e.adv t).frames i).toGlobal
      (rule (((e.adv t).frames i).toLocal (pos e t i))
        (locView ((e.adv t).frames i) (pos e t) (col e t) i)).2) ((e.adv t).travel i) 1 ∧
    col e (t + 1) i = (rule (((e.adv t).frames i).toLocal (pos e t i))
        (locView ((e.adv t).frames i) (pos e t) (col e t) i)).1 := by
  have h := hNF t i
  unfold RelaxedExecution.FollowsStep at h
  unfold pos col
  rw [h]
  simp only [step, hi, ↓reduceIte]
  exact ⟨rfl, rfl⟩

open MobilityMatters MobilityMatters.Plane MobilityMatters.Common MobilityMatters.Assemble.Plane
  MobilityMatters.Survey.MutualVisibility.Models in
/-- **One round of an admitted run in global coordinates**, proved here. -/
theorem step_stmt_aux : StepStmt := by
  intro k inst hk e he
  obtain ⟨h0, -, -, hf⟩ := he
  have hNF : NoFaults e :=
    (Compose.Parts.none_holdsRun parts_lights_ssync_nonrigid e rfl).1 hf
  refine ⟨fun i => ?_, fun t _ i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · unfold pos col
    rw [h0]
    exact ⟨rfl, rfl⟩
  · have h := RelaxedExecution.inactive_unchanged (hNF t i) hi
    unfold pos col
    rw [h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hp, hc⟩ := active_conf e hNF t i hi
    set F := (e.adv t).frames i
    set r := rule (F.toLocal (pos e t i)) (locView F (pos e t) (col e t) i)
    obtain ⟨θ, hθ0, hθ1, hθ⟩ := stopPoint_eq_add (pos e t i) (F.toGlobal r.2)
      ((e.adv t).travel i) 1 one_pos
    have hA := MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Frame.allowed_sim F.toGlobal (rotT F) F.scale⁻¹ (inv_pos.2 F.scale_pos)
      (toGlobal_sub F) _ _ _ (rule_allowed (F.toLocal (pos e t i)) (locView F (pos e t) (col e t) i))
    rw [Frame.toGlobal_toLocal, locView_image] at hA
    refine ⟨F.toGlobal r.2, θ, ?_, hθ0, hθ1, hp.trans hθ, ?_⟩
    · rw [hc]
      exact hA
    · rw [hp]
      rcases stopPoint_reaches_or_far (pos e t i) (F.toGlobal r.2) ((e.adv t).travel i) 1 with
        h | h
      · exact Or.inl h
      · exact Or.inr h

/-- One round of an admitted run, in global coordinates: `step_stmt : StepStmt`. For every `k`, every instance `inst` with `2 ≤ k`, and every admitted run `e`, every robot starts at `inst.start i` with colour `cOff`; a robot not in `e.sched t` keeps its point and colour; and an activated robot ends at `pos e t i + θ • (D - pos e t i)` for some `0 < θ ≤ 1` and destination `D` with `(col e (t + 1) i, D)` allowed on its global view `gview (pos e t) (col e t) i`, reaching `D` unless it travelled at least `1`. The proof is `step_stmt_aux`. -/
theorem step_stmt : StepStmt := by
  exact step_stmt_aux

end MobilityMatters.Survey.MutualVisibility.LightsSsyncNonrigid.Hull.Step
