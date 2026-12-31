module

public import MobilityMatters.Techniques.CompleteVisibility.Phase2Contract
public import MobilityMatters.Techniques.CompleteVisibility.Sight
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

/-!
# Phase 2 of complete visibility: label corners and side robots in round 0

| Source | Lean | Status |
| --- | --- | --- |
| Sharma et al. (2016), pp. 332, 339–342 | `phase2_label` | PROVED |

Proof (hub task #1959): the rule keeps the position and writes colour `1` iff the view holds two
seen points, both different from the robot, on opposite rays from it (`lbSide`); otherwise `0`.
Through the frame (an affine bijection, `lbLoc` its linear part) this is a statement about the
global positions (`lb_side_iff`). A robot on the open segment between two others is not a
corner of the hull. Conversely, a non-corner lies in the hull of the others; by Carathéodory it
lies in a segment of two of them (opposed rays), or in a triangle: strictly inside it would put it
in the interior of the hull, which `OnBoundary` excludes (`lb_opposite_of_mem_hull`). Nearest robots
on the rays are seen (`exists_seen_ray`), so the opposed rays are seen rays (`lb_seen_opposite`).
-/

namespace MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV

open MobilityMatters.Plane

/-- The plane has dimension two. -/
theorem lb_finrank : Module.finrank ℝ P = 2 := finrank_euclideanSpace_fin

/-- The linear part of `Frame.toLocal`. -/
noncomputable def lbLoc (F : Frame) : P →ₗ[ℝ] P where
  toFun u := WithLp.toLp 2 (F.scale • F.R.mulVec (WithLp.ofLp u))
  map_add' u w := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, smul_add]
  map_smul' c u := by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, RingHom.id_apply]
    rw [smul_comm]

/-- Translating a point by `u` before applying `F.toLocal` equals applying `F.toLocal` and then adding the linear part `lbLoc F u`. -/
theorem lb_toLocal_add (F : Frame) (x u : P) :
    F.toLocal (x + u) = F.toLocal x + lbLoc F u := by
  apply WithLp.ofLp_injective
  simp only [Frame.toLocal, lbLoc, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub, smul_add, smul_sub]
  abel

/-- The difference of the local images of `x` and `y` is `lbLoc F` of their global difference `x - y`. -/
theorem lb_toLocal_sub (F : Frame) (x y : P) :
    F.toLocal x - F.toLocal y = lbLoc F (x - y) := by
  have h : F.toLocal x = F.toLocal y + lbLoc F (x - y) := by
    have := lb_toLocal_add F y (x - y)
    rwa [show y + (x - y) = x by abel] at this
  rw [h]
  abel

/-- `F.toLocal` is injective, since `F.toGlobal` is a left inverse. -/
theorem lb_toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

/-- The linear part `lbLoc F` of a frame is injective: it is recovered from `F.toLocal` on differences. -/
theorem lb_lbLoc_injective (F : Frame) : Function.Injective (lbLoc F) := by
  intro u w h
  have h1 := lb_toLocal_sub F u 0
  have h2 := lb_toLocal_sub F w 0
  rw [sub_zero] at h1 h2
  have e : F.toLocal u - F.toLocal 0 = F.toLocal w - F.toLocal 0 := by rw [h1, h2, h]
  exact lb_toLocal_injective F (sub_left_inj.1 e)

open MobilityMatters.Assemble.Plane in
/-- What a robot sees: its own position and the robots in its sight, in its frame. -/
theorem lb_mem_seen {c k : ℕ} (F : Frame) (x : Fin k → P × Fin c) (i : Fin k) (z : P) :
    z ∈ (viewOf F x i).seen ↔
      ∃ j, (j = i ∨ SeesOpaque (fun j => (x j).1) i j) ∧ F.toLocal (x j).1 = z := by
  classical
  simp [viewOf, Common.Multiplicity.observe, sightPositions, sightRobots, visibleRobots,
    Visibility.Sees, SeesUnlimited]
  constructor
  · rintro (h | ⟨j, ⟨hj, -⟩, h⟩)
    · first | exact Or.inl h | exact Or.inl h.symm
    · exact Or.inr ⟨j, hj, h⟩
  · rintro (h | ⟨j, hj, h⟩)
    · first | exact Or.inl h | exact Or.inl h.symm
    · by_cases hji : j = i
      · subst hji; first | exact Or.inl h | exact Or.inl h.symm
      · exact Or.inr ⟨j, ⟨hj, hji⟩, h⟩

/-- The view shows two points, both different from the robot, on opposite rays from it. -/
def lbSide (v : CView 4) : Prop :=
  ∃ a ∈ v.seen, ∃ b ∈ v.seen, a ≠ v.own ∧ b ≠ v.own ∧
    ∃ μ : ℝ, 0 < μ ∧ a - v.own = -(μ • (b - v.own))

open Classical in
/-- The round-0 rule: stay, and light `1` iff the robot is a side robot. -/
noncomputable def lbRule (v : CView 4) : P × Fin 4 := (v.own, if lbSide v then 1 else 0)

/-- For injective global positions `p` that the states `x` carry (`hx`), the local rule `lbSide` on robot `i`'s view holds iff two other robots `ja`, `jb` are seen by `i` (`SeesOpaque`) on opposite rays from `i`, i.e. `p ja - p i = -(μ • (p jb - p i))` for some `μ > 0`. -/
theorem lb_side_iff {k : ℕ} {p : Fin k → P} (hp : Function.Injective p) (F : Frame)
    (x : Fin k → P × Fin 4) (hx : ∀ j, (x j).1 = p j) (i : Fin k) :
    lbSide (viewOf F x i) ↔ ∃ ja jb, ja ≠ i ∧ jb ≠ i ∧ SeesOpaque p i ja ∧ SeesOpaque p i jb ∧
      ∃ μ : ℝ, 0 < μ ∧ p ja - p i = -(μ • (p jb - p i)) := by
  have hxf : (fun j => (x j).1) = p := funext hx
  have hown : (viewOf F x i).own = F.toLocal (p i) := by
    show F.toLocal (x i).1 = _
    rw [hx]
  constructor
  · rintro ⟨a, ha, b, hb, hao, hbo, μ, hμ, h⟩
    rw [lb_mem_seen, hxf] at ha hb
    obtain ⟨ja, hja, rfl⟩ := ha
    obtain ⟨jb, hjb, rfl⟩ := hb
    rw [hown] at hao hbo h
    simp only [hx] at hao hbo h
    have hja' : ja ≠ i := fun e => hao (by rw [e])
    have hjb' : jb ≠ i := fun e => hbo (by rw [e])
    rw [lb_toLocal_sub, lb_toLocal_sub] at h
    have h' : lbLoc F (p ja - p i) = lbLoc F (-(μ • (p jb - p i))) := by
      rw [map_neg, map_smul]
      exact h
    exact ⟨ja, jb, hja', hjb', hja.resolve_left hja', hjb.resolve_left hjb', μ, hμ,
      lb_lbLoc_injective F h'⟩
  · rintro ⟨ja, jb, hja, hjb, hsa, hsb, μ, hμ, h⟩
    refine ⟨F.toLocal (p ja), ?_, F.toLocal (p jb), ?_, ?_, ?_, μ, hμ, ?_⟩
    · rw [lb_mem_seen, hxf]
      exact ⟨ja, Or.inr hsa, by rw [hx]⟩
    · rw [lb_mem_seen, hxf]
      exact ⟨jb, Or.inr hsb, by rw [hx]⟩
    · rw [hown]
      intro e
      exact hja (hp (lb_toLocal_injective F e))
    · rw [hown]
      intro e
      exact hjb (hp (lb_toLocal_injective F e))
    · rw [hown, lb_toLocal_sub, lb_toLocal_sub, h, map_neg, map_smul]

/-- Two robots on opposed rays from `i` put `i` in the hull of the others. -/
theorem lb_mem_hull_of_opposite {k : ℕ} {p : Fin k → P} (i ja jb : Fin k) (hja : ja ≠ i)
    (hjb : jb ≠ i) (μ : ℝ) (hμ : 0 < μ) (h : p ja - p i = -(μ • (p jb - p i))) :
    p i ∈ convexHull ℝ (p '' {j | j ≠ i}) := by
  have h1μ : (1 + μ) ≠ 0 := by positivity
  have e : p ja + μ • p jb - (1 + μ) • p i = (p ja - p i) + μ • (p jb - p i) := by module
  have e2 : p ja + μ • p jb = (1 + μ) • p i := by
    have : p ja + μ • p jb - (1 + μ) • p i = 0 := by rw [e, h]; simp
    exact sub_eq_zero.1 this
  have hseg : p i ∈ openSegment ℝ (p ja) (p jb) := by
    refine ⟨1 / (1 + μ), μ / (1 + μ), by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_self h1μ]
    · calc (1 / (1 + μ)) • p ja + (μ / (1 + μ)) • p jb
          = (1 / (1 + μ)) • (p ja + μ • p jb) := by module
        _ = p i := by rw [e2, smul_smul, one_div, inv_mul_cancel₀ h1μ, one_smul]
  have hA : p ja ∈ p '' {j | j ≠ i} := ⟨ja, hja, rfl⟩
  have hB : p jb ∈ p '' {j | j ≠ i} := ⟨jb, hjb, rfl⟩
  exact (convex_convexHull ℝ (p '' {j | j ≠ i})).openSegment_subset (subset_convexHull ℝ _ hA)
    (subset_convexHull ℝ _ hB) hseg

/-- A robot in the hull of the others, not interior to the hull of all, lies between two others. -/
theorem lb_opposite_of_mem_hull {k : ℕ} {p : Fin k → P} (hp : Function.Injective p) (i : Fin k)
    (hint : p i ∉ interior (convexHull ℝ (Set.range p)))
    (hmem : p i ∈ convexHull ℝ (p '' {j | j ≠ i})) :
    ∃ ja jb, ja ≠ i ∧ jb ≠ i ∧ ∃ μ : ℝ, 0 < μ ∧ p ja - p i = -(μ • (p jb - p i)) := by
  obtain ⟨ι, _, z, w, hzs, hind, hw, hsum, hx⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  classical
  have hzj : ∀ a, ∃ j, j ≠ i ∧ p j = z a := fun a => by
    obtain ⟨j, hj, e⟩ := hzs ⟨a, rfl⟩
    exact ⟨j, hj, e⟩
  have hcard : Fintype.card ι ≤ 3 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [lb_finrank] at h2
    omega
  rcases isEmpty_or_nonempty ι with hE | hN
  · simp at hsum
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  have hcases : Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ Fintype.card ι = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · exfalso
    obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 h1
    have huniv : (Finset.univ : Finset ι) = {a} := by
      ext b
      simp [ha b]
    rw [huniv, Finset.sum_singleton] at hsum hx
    obtain ⟨j, hj, e⟩ := hzj a
    have : z a = p i := by
      rw [hsum, one_smul] at hx
      exact hx
    exact hj (hp (e.trans this))
  · rw [← Nat.card_eq_fintype_card, Nat.card_eq_two_iff] at h2
    obtain ⟨x, y, hxy, hset⟩ := h2
    have huniv : (Finset.univ : Finset ι) = {x, y} := by
      ext b
      have : b ∈ ({x, y} : Set ι) := by rw [hset]; trivial
      simpa using this
    rw [huniv, Finset.sum_pair hxy] at hsum hx
    obtain ⟨jx, hjx, ex⟩ := hzj x
    obtain ⟨jy, hjy, ey⟩ := hzj y
    have h3' : w x • (p jx - p i) = -(w y • (p jy - p i)) := by
      have e0 : w x • (z x - p i) + w y • (z y - p i) = 0 := by
        have : w x • (z x - p i) + w y • (z y - p i) =
            (w x • z x + w y • z y) - (w x + w y) • p i := by module
        rw [this, hx, hsum, one_smul, sub_self]
      rw [ex, ey]
      exact eq_neg_of_add_eq_zero_left e0
    refine ⟨jx, jy, hjx, hjy, w y / w x, div_pos (hw y) (hw x), ?_⟩
    calc p jx - p i = (w x)⁻¹ • (w x • (p jx - p i)) := by
          rw [smul_smul, inv_mul_cancel₀ (hw x).ne', one_smul]
      _ = (w x)⁻¹ • (-(w y • (p jy - p i))) := by rw [h3']
      _ = -((w y / w x) • (p jy - p i)) := by rw [smul_neg, smul_smul, div_eq_inv_mul]
  · exfalso
    have htot : affineSpan ℝ (Set.range z) = ⊤ :=
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by rw [lb_finrank]; omega)
    let b : AffineBasis ι ℝ P := ⟨z, hind, htot⟩
    have hcomb : Finset.univ.affineCombination ℝ b w = p i := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum]
      exact hx
    apply hint
    have hrb : Set.range b ⊆ Set.range p := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨j, -, e⟩ := hzj a
      exact ⟨j, e⟩
    refine interior_mono (convexHull_mono hrb) ?_
    rw [b.interior_convexHull]
    intro a
    rw [← hcomb, b.coord_apply_combination_of_mem (Finset.mem_univ a) hsum]
    exact hw a

/-- The opposed rays can be taken through robots in sight. -/
theorem lb_seen_opposite {k : ℕ} {p : Fin k → P} (hp : Function.Injective p) (i : Fin k)
    (hint : p i ∉ interior (convexHull ℝ (Set.range p)))
    (hmem : p i ∈ convexHull ℝ (p '' {j | j ≠ i})) :
    ∃ ja jb, ja ≠ i ∧ jb ≠ i ∧ SeesOpaque p i ja ∧ SeesOpaque p i jb ∧
      ∃ μ : ℝ, 0 < μ ∧ p ja - p i = -(μ • (p jb - p i)) := by
  obtain ⟨ja, jb, hja, hjb, μ, hμ, h⟩ := lb_opposite_of_mem_hull hp i hint hmem
  obtain ⟨la, hla, μa, hμa, ha⟩ := exists_seen_ray p hp i ja
  obtain ⟨lb, hlb, μb, hμb, hb⟩ := exists_seen_ray p hp i jb
  have hla' : la ≠ i := by
    rintro rfl
    rw [sub_self, smul_zero, sub_eq_zero] at ha
    exact hja (hp ha)
  have hlb' : lb ≠ i := by
    rintro rfl
    rw [sub_self, smul_zero, sub_eq_zero] at hb
    exact hjb (hp hb)
  have hμa0 : μa ≠ 0 := by linarith
  have h1 : μa • (p la - p i) = -((μ * μb) • (p lb - p i)) := by
    rw [← ha, h, hb, smul_smul]
  refine ⟨la, lb, hla', hlb', hla.resolve_left hla', hlb.resolve_left hlb', (μ * μb) / μa,
    div_pos (mul_pos hμ (by linarith)) (by linarith), ?_⟩
  calc p la - p i = μa⁻¹ • (μa • (p la - p i)) := by
        rw [smul_smul, inv_mul_cancel₀ hμa0, one_smul]
    _ = μa⁻¹ • (-((μ * μb) • (p lb - p i))) := by rw [h1]
    _ = -(((μ * μb) / μa) • (p lb - p i)) := by rw [smul_neg, smul_smul, div_eq_inv_mul]

/-- For a boundary layout `D` and states `x` at the layout's positions `p`, robot `i` satisfies `lbSide` in its view iff `i` is not a corner of `D`. -/
theorem lb_side_iff_not_corner {k : ℕ} {p : Fin k → P} (D : Phase2Layout p) (F : Frame)
    (x : Fin k → P × Fin 4) (hx : ∀ j, (x j).1 = p j) (i : Fin k) :
    lbSide (viewOf F x i) ↔ i ∉ D.corners := by
  have hp : Function.Injective p := D.boundary.1.1.1
  have hint := D.boundary.2 i
  rw [lb_side_iff hp F x hx i, D.corner_iff i]
  constructor
  · rintro ⟨ja, jb, hja, hjb, -, -, μ, hμ, h⟩ hnot
    exact hnot (lb_mem_hull_of_opposite i ja jb hja hjb μ hμ h)
  · intro hnot
    exact lb_seen_opposite hp i hint (not_not.1 hnot)

/-- Round 0 of phase 2 is realised by a rule: there is a rule (`lbRule`) such that `Phase2Realizes 0 rule`, labelling corners with colour `0` and side robots with colour `1` while keeping positions. -/
theorem phase2_label : ∃ rule, Phase2Realizes 0 rule := by
  refine ⟨lbRule, ?_⟩
  intro k p D F i
  have hx : ∀ j, (D.state 0 j).1 = p j := fun j => rfl
  have hside := lb_side_iff_not_corner D F (D.state 0) hx i
  have hown : (viewOf F (D.state 0) i).own = F.toLocal (p i) := rfl
  have h1 : D.state (0 + 1) i = (p i, if i ∈ D.corners then 0 else 1) := by
    simp [Phase2Layout.state]
  show (F.toGlobal (lbRule (viewOf F (D.state 0) i)).1, (lbRule (viewOf F (D.state 0) i)).2) =
    D.state (0 + 1) i
  rw [h1]
  refine Prod.ext ?_ ?_
  · show F.toGlobal (viewOf F (D.state 0) i).own = p i
    rw [hown, F.toGlobal_toLocal]
  · by_cases hc : i ∈ D.corners
    · have hn : ¬ lbSide (viewOf F (D.state 0) i) := fun h => hside.1 h hc
      simp [lbRule, hc, hn]
    · have hy : lbSide (viewOf F (D.state 0) i) := hside.2 hc
      simp [lbRule, hc, hy]

end MobilityMatters.Survey.UniformCircleFormation.OpaqueLightsFsync.Solver.CV
