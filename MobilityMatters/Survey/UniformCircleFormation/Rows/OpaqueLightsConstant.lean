module

public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Bridge
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.Compose
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.CvPhase
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.CirclePhase
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.GeneralPhase
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.EquivalentPhase
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant.SmallPhase
public import MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsRemaining
public import Mathlib.Analysis.Convex.StrictConvexSpace

@[expose] public section

/-!
# Uniform circle formation, opaque robots with lights, ASYNC: O(1) epochs with O(1) colours (hub task #6287)

| Source | Lean name (each row states `Claims.uniform_circle_formation.<row>_at_model`) | Status |
|---|---|---|
| [Feletti2024Optimal] Thm 1 p. 20 | `obligation_Feletti2024Optimal_opaque_lights_3_discharged` | PROVED (the bound; the solver is not the paper's; collision-freedom is not in the goal, D2) |
| survey optimality, `colours` (constant order, as the row is stated) | `obligation_optimal_colours_opaque_lights_discharged` | PROVED |
| survey optimality, `time` | `obligation_optimal_time_opaque_lights_discharged` | PROVED (lower half from `OpaqueLightsRemaining`) |
| [Feletti2023Log] p. 1/p. 15 | `obligation_Feletti2023Log_opaque_lights_1_discharged` | PROVED (from the first row; argument of `Reductions`, repeated here) |
| [Pattanayak2024TimeColor] Thm 1 and Cor 2 p. 11 | `obligation_Pattanayak2024TimeColor_opaque_lights_2_discharged` | PROVED (from the first row, D5; argument of `Reductions`, repeated here) |
| the phases, one after the other | `solvable_regular` | PROVED |
| the case distinction on the circle | `circle_to_regular` | PROVED |

**The phases** (own files; each is a statement `Solvable Pre Post` of `Contract.lean`, proved there):
`cv_phase` (#6297), `circle_phase` (#6298), `general_phase` (#6299), `equivalent_phase` (#6300),
`small_phase` (#6301). **Proved here and in the helper files:** phases compose (`Solvable.comp`), the
team can agree by a colour on a case that every robot sees (`Solvable.branch`), and a solver in this
form is a program of the model (`claim_of_solvable`).

**Copied argument.** `constant_time_implies_bigO` and the proof of the trade-off row are those of
`Survey/UniformCircleFormation/Reductions.lean`, which also imports the FSYNC model; repeating them keeps
the import closure of this file at 60 files, the budget.

**Not the algorithm of the paper.** The rows ask for the existence of a solver. The phases follow the
order of [Feletti2024Optimal] (complete visibility, circle, regular polygon), but the rules inside the
phases are our own. In particular complete visibility (`cv_phase`) is not the algorithm of the paper's
reference [30], from which the paper takes this step. The rule is existential: it is noncomputable, uses
the axiom of choice, and robots read and reach exact real positions, in which the complete-visibility
and the general phase also encode information. The model allows this. The rows therefore do not verify
the algorithms of the cited papers.

**Declared deviations of the model** (audit #322). D1: none, the frame of a robot is fixed for the run,
as in the papers. D2: the goal does not ask for collision-freedom, which the papers also prove. D3:
teams of at least three. D4: the light is set at *Compute*. D5: one palette for all teams, so the
trade-off row follows from the constant palette and not from [Pattanayak2024TimeColor] Theorem 1.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

noncomputable section

/-! ## What every robot sees on a circle -/

/-- Three points of a circle are not on a line. -/
theorem OnCircle.sees {n : ℕ} {c : Config n} (h : OnCircle n c) (i j : Fin n) :
    j = i ∨ SeesOpaque c i j := by
  obtain ⟨hinj, o, r, -, hd⟩ := h
  by_cases hji : j = i
  · exact Or.inl hji
  · refine Or.inr fun l _ _ hl => ?_
    have := openSegment_subset_ball_of_ne (Metric.mem_closedBall.mpr (hd i).le)
      (Metric.mem_closedBall.mpr (hd j).le) (fun h => hji (hinj h).symm) hl
    exact (Metric.mem_ball.mp this).ne (hd l)

/-- A frame multiplies all distances by its unit. -/
theorem dist_loc (f : Frame) (o x y : P) :
    dist (loc f (x - o)) (loc f (y - o)) = f.scale * dist x y := by
  have h : loc f (x - o) - loc f (y - o) = loc f (x - y) := by
    apply WithLp.ofLp_injective
    simp only [loc, WithLp.ofLp_sub, Matrix.mulVec_sub, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, h]
  have hn : ‖loc f (x - y)‖ ^ 2 = (f.scale * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hR := f.orthogonal
    have h00 := congrFun (congrFun hR 0) 0
    have h01 := congrFun (congrFun hR 0) 1
    have h11 := congrFun (congrFun hR 1) 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
      ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne] at h00 h01 h11
    simp only [loc, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    generalize (WithLp.ofLp (x - y)) 0 = u
    generalize (WithLp.ofLp (x - y)) 1 = v
    linear_combination f.scale ^ 2 * u ^ 2 * h00 + 2 * f.scale ^ 2 * u * v * h01 +
      f.scale ^ 2 * v ^ 2 * h11
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg f.scale_pos.le (norm_nonneg _))).mp hn

open Classical in
/-- A map that multiplies all distances by `k > 0` keeps the equivalence of all points. -/
theorem allEquivalent_image {g : P → P} {k : ℝ} (hk : 0 < k)
    (hg : ∀ x y, dist (g x) (g y) = k * dist x y) (S : Finset P) :
    AllEquivalent (S.image g) ↔ AllEquivalent S := by
  have hinj : Function.Injective g := fun x y h => by
    have := hg x y
    rw [h, dist_self] at this
    exact dist_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left hk.ne')
  have hli : ∀ x, Function.invFun g (g x) = x := Function.leftInverse_invFun hinj
  constructor
  · intro h x hx y hy
    obtain ⟨e, he, hxy, hd⟩ := h (g x) (Finset.mem_image_of_mem g hx) (g y)
      (Finset.mem_image_of_mem g hy)
    have hback : ∀ a ∈ S, g (Function.invFun g (e (g a))) = e (g a) ∧
        Function.invFun g (e (g a)) ∈ S := by
      intro a ha
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp (he _ (Finset.mem_image_of_mem g ha))
      rw [← hab, hli]
      exact ⟨rfl, hb⟩
    refine ⟨fun a => Function.invFun g (e (g a)), fun a ha => (hback a ha).2, ?_, ?_⟩
    · simp only [hxy, hli]
    · intro a ha b hb
      have h1 := hd _ (Finset.mem_image_of_mem g ha) _ (Finset.mem_image_of_mem g hb)
      rw [← (hback a ha).1, ← (hback b hb).1, hg, hg] at h1
      exact mul_left_cancel₀ hk.ne' h1
  · intro h x hx y hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨e, he, hxy, hd⟩ := h x hx' y hy'
    refine ⟨fun a => g (e (Function.invFun g a)), ?_, by simp only [hli, hxy], ?_⟩
    · intro a ha
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
      simp only [hli]
      exact Finset.mem_image_of_mem g (he a ha')
    · intro a ha b hb
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp hb
      simp only [hli]
      rw [hg, hg, hd a ha' b hb']

open Classical in
theorem allEquivalent_loc (f : Frame) (o : P) (S : Finset P) :
    AllEquivalent (S.image fun x => loc f (x - o)) ↔ AllEquivalent S :=
  allEquivalent_image f.scale_pos (dist_loc f o) S

open Classical in
theorem card_loc (f : Frame) (o : P) (S : Finset P) :
    (S.image fun x => loc f (x - o)).card = S.card := by
  refine Finset.card_image_of_injective S fun x y h => ?_
  have h' := dist_loc f o x y
  have h : loc f (x - o) = loc f (y - o) := h
  rw [h, dist_self] at h'
  exact dist_eq_zero.mp ((mul_eq_zero.mp h'.symm).resolve_left f.scale_pos.ne')

theorem card_pts {n : ℕ} {c : Config n} (h : Function.Injective c) : (pts c).card = n := by
  classical
  unfold pts
  rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-! ## The solver -/

/-- **From a circle to the regular polygon**: small teams, regular and biangular teams, and the rest.
The team agrees on the case by a colour before it moves. -/
theorem circle_to_regular : Solvable OnCircle Regular := by
  classical
  refine Solvable.branch (fun S => S.card ≤ 6 ∧ ¬ (5 ≤ S.card ∧ AllEquivalent S))
    (fun f o S => by rw [card_loc, allEquivalent_loc]) (fun n c h => h.sees) ?_ ?_
  · refine small_phase.mono (fun n _ c h => ?_) fun _ _ _ h => h
    obtain ⟨h1, h2, h3⟩ := h
    rw [card_pts h1.1] at h2 h3
    exact ⟨h1, h2, h3⟩
  · refine Solvable.branch AllEquivalent allEquivalent_loc (fun n c h => h.1.sees) ?_ ?_
    · refine equivalent_phase.mono (fun n _ c h => ?_) fun _ _ _ h => h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [card_pts h1.1] at h2
      refine ⟨h1, ?_, h3⟩
      by_contra h5
      exact h2 ⟨by omega, fun h => h5 h.1⟩
    · refine general_phase.mono (fun n _ c h => ?_) fun _ _ _ h => h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      rw [card_pts h1.1] at h2
      refine ⟨h1, ?_, h3⟩
      by_contra h7
      exact h2 ⟨by omega, fun h => h3 h.2⟩

/-- **The solver**: complete visibility, then a circle, then the regular polygon. -/
theorem solvable_regular : Solvable Distinct Regular :=
  (cv_phase.comp circle_phase).comp circle_to_regular

/-! ## The rows -/

/-- Under the generated additive big-O convention, a constant time bound
implies the generated bound for any nonnegative size expression. -/
theorem constant_time_implies_bigO (M : Model) (a c b : Bound M.World)
    (f : M.World → ℕ)
    (h : ClaimT M a c b (Bound.bigO (fun _ => 1))) :
    ClaimT M a c b (Bound.bigO f) := by
  obtain ⟨alg, C, inhabited, colours, bits, ⟨⟨K, hK⟩, bounded⟩, solves⟩ := h
  refine ⟨alg, C, inhabited, colours, bits, ⟨⟨2*K, ?_⟩, bounded⟩, solves⟩
  intro w hw
  have hk := hK w hw
  simp only [Nat.mul_one] at hk
  have : 2 * K ≤ 2 * K * f w + 2 * K := Nat.le_add_left _ _
  change M.time alg w ≤ 2 * K * f w + 2 * K
  exact le_trans (by omega) this

/-- **[Feletti2024Optimal] Theorem 1** at the variant's model: O(1) epochs and O(1) colours. The solver
is not the paper's: its complete-visibility phase is not the algorithm of the paper's reference [30], and
the rule is existential (by choice) and uses exact real positions. -/
theorem obligation_Feletti2024Optimal_opaque_lights_3_discharged :
    Claims.uniform_circle_formation.obligation_Feletti2024Optimal_opaque_lights_3_at_model :=
  claim_of_solvable solvable_regular

/-- **Survey optimality, measure `colours`**, at the variant's model. -/
theorem obligation_optimal_colours_opaque_lights_discharged :
    Claims.uniform_circle_formation.obligation_optimal_colours_opaque_lights_at_model :=
  claim_of_solvable solvable_regular

/-- **Survey optimality, measure `time`**, at the variant's model: constantly many epochs suffice, and
every solver needs at least one epoch on some admitted instance. -/
theorem obligation_optimal_time_opaque_lights_discharged :
    Claims.uniform_circle_formation.obligation_optimal_time_opaque_lights_at_model :=
  ⟨claim_of_solvable solvable_regular,
    OpaqueLightsRemaining.obligation_lb_Feletti2024Optimal_opaque_lights_0_discharged⟩

/-- **[Feletti2023Log]**, O(log n) epochs with O(1) colours, at the variant's model. -/
theorem obligation_Feletti2023Log_opaque_lights_1_discharged :
    Claims.uniform_circle_formation.obligation_Feletti2023Log_opaque_lights_1_at_model :=
  constant_time_implies_bigO _ _ _ _ _ (claim_of_solvable solvable_regular)

/-- **[Pattanayak2024TimeColor] Theorem 1 and Corollary 2**, the trade-off, at the variant's model. -/
theorem obligation_Pattanayak2024TimeColor_opaque_lights_2_discharged :
    Claims.uniform_circle_formation.obligation_Pattanayak2024TimeColor_opaque_lights_2_at_model := by
  have h := claim_of_solvable solvable_regular
  refine ⟨fun x hx => ?_, constant_time_implies_bigO _ _ _ _ _ h⟩
  obtain ⟨alg, C, inhabited, ⟨Kc, hKc⟩, bits, ⟨⟨K, hK⟩, bounded⟩, solves⟩ := h
  refine ⟨alg, C, inhabited, ⟨2 * Kc, fun w hw => ?_⟩, bits, ⟨⟨K, fun w hw => ?_⟩, bounded⟩, solves⟩
  · have := hKc w hw
    simp only [Nat.mul_one] at this
    beta_reduce at this ⊢
    have h2 : 2 * Kc ≤ 2 * Kc * Nat.ceil (((model_opaque_lights.team w : ℕ) : ℝ) ^ ((1 : ℝ) / 2 ^ x))
        + 2 * Kc := Nat.le_add_left _ _
    omega
  · have := hK w hw
    simp only [Nat.mul_one] at this
    have hx' : K ≤ K * x := Nat.le_mul_of_pos_right K hx
    change model_opaque_lights.time alg w ≤ K * x + K
    omega

end

end MobilityMatters.Survey.UniformCircleFormation.Rows.OpaqueLightsConstant
