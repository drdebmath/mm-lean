module

public import MobilityMatters.Plane.Robots
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The protocol `P_τ` of [Castenow2022Unifying]: Algorithm 3 and Lemmas 33 to 35

Hub task 6832, step S2 of the plan for [Castenow2022Unifying] Theorem 18 (pp. 23:13, 23:42) in
`Survey/NearGathering/SsyncDisorientedModel.lean`.  A pure plane file: no model, no engine, no
survey row.  The connectivity range is scaled to `V = 1`; the viewing range is `1 + τ`.

A protocol is given abstractly by its target function `T S p`: `S` is the set of points a robot
sees and `p ∈ S` is its own position.  `P_τ` calls a λ-contracting protocol for the viewing range
`1`, or its scaled copy for the viewing range `1 + τ/2` if all robots within `1` are pairwise within
`τ/2`, and cuts the move to the length `τ/2`.

| source | Lean name | status |
|---|---|---|
| Definition 1, p. 23:8 (λ-centred point) | `Centred` | DEFINED |
| Definition 2, p. 23:8 (λ-contracting), with the two edge bounds of remark F1 | `EdgeSafeContracting` | DEFINED |
| line 3 of Algorithm 3 (`P` scaled to another viewing range) | `scaled` | DEFINED |
| the scaled protocol is λ-contracting for its range | `scaled_centred` | PROVED |
| Algorithm 3, p. 23:15 | `rawTarget`, `cut`, `pTau` | DEFINED |
| "no robot moves more than `τ/2`", p. 23:15 | `dist_pTau_le` | PROVED |
| Lemma 33, pp. 23:39-40, for one edge of `UBG_1` | `pTau_edge_both`, `pTau_edge_one` | PROVED (for `P` with the two edge bounds) |
| Lemma 33, for the graph, any set of active robots | `pTau_connected` | PROVED (for `P` with the two edge bounds) |
| Lemma 34, p. 23:40, `λ' = λ τ / (4 (1 + τ))` | `pTau_centred` | PROVED |
| the segment inside Lemma 34, for the time bound | `pTau_segment` | PROVED |
| Lemma 35, pp. 23:38, 23:40 | `pTau_view` | PROVED |
| invariance (p. 23:8) passes from `P` to `P_τ` | `pTau_map` | PROVED |

## Remarks on the source text (no counterexample is claimed)

* **F1** (hub task 6827, approved deviation).  Definition 2 asks that `UBG_V` stays connected.
  Lemma 33 is proved here for protocols that keep every single edge: the targets of two robots
  within distance `1` are within distance `1`, and the target of one is within `1` of the position
  of the other.  These are the fields `edge_both` and `edge_one`; they are not derived from
  Definition 2.  Lemmas 34 and 35 do not use them.
* **Reading of Definition 2.**  `EdgeSafeContracting` asks for its properties on all finite sets of
  points, not only on reachable configurations.  A set within distance `1` of `p` is itself a
  connected configuration, so `centred` speaks of the views that occur.  Invariance, the other part
  of Definition 2, is not a field: only `pTau_map` needs it, and it is a hypothesis there.  That
  Go-to-the-centre is such a protocol is step S1 (hub task 6831), not proved here.
* The proof of Lemma 33 on p. 23:39 treats the robots that use the scaled protocol.  For two robots
  that both use `P`, lines 7 and 8 of Algorithm 3 may cut the moves; the bound then follows because
  discs are convex (`dist_cut_le`).
* The proof of Lemma 34 does not mention the cut of lines 7 and 8.  A cut move ends at the midpoint
  of a shorter segment, still of length at least `λ τ/2` (`cut_segment`), so `λ'` is unchanged.
* The proof of Lemma 34 takes `diam_i(t) ≥ τ/2` from Lemma 19, which needs a team of diameter above
  `τ/2`.  In a smaller team every robot sees all robots, and the statement holds too; so
  `pTau_centred` has no hypothesis on the diameter.
* Algorithm 3 has no stop test (remark F4 of hub task 6827), and none is added here.

The graph `UBG_1` is written `SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ 1`, the body of
`NearGathering.VisibilityGraph 1 c`, so that this file need not import the family's claims.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.NearGathering.Contracting.PTau

open MobilityMatters.Plane
open AffineMap (lineMap homothety)

noncomputable section

/-! ## Views, centred points and protocols -/

/-- The points of `C` within distance `r` of `p`: what a robot at `p` with viewing range `r` sees. -/
def view (r : ℝ) (C : Finset P) (p : P) : Finset P := C.filter fun q => dist p q ≤ r

theorem mem_view {r : ℝ} {C : Finset P} {p q : P} : q ∈ view r C p ↔ q ∈ C ∧ dist p q ≤ r := by
  simp [view]

theorem self_mem_view {r : ℝ} (hr : 0 ≤ r) {C : Finset P} {p : P} (hp : p ∈ C) :
    p ∈ view r C p := mem_view.2 ⟨hp, by rwa [dist_self]⟩

theorem view_mono {r R : ℝ} (h : r ≤ R) (C : Finset P) (p : P) : view r C p ⊆ view R C p :=
  fun _ hq => mem_view.2 ⟨(mem_view.1 hq).1, (mem_view.1 hq).2.trans h⟩

/-- A robot at `p` with viewing range `R` knows the view of range `r` of every `q` with
`dist p q + r ≤ R`. -/
theorem view_view {r R : ℝ} {p q : P} (h : dist p q + r ≤ R) (C : Finset P) :
    view r (view R C p) q = view r C q := by
  ext x
  simp only [mem_view]
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
    fun hx => ⟨⟨hx.1, by linarith [dist_triangle p q x, hx.2]⟩, hx.2⟩⟩

/-- Definition 1 (p. 23:8): `x` is the midpoint of a segment of the convex hull of `S` whose length
is `μ` times the diameter of `S`. -/
def Centred (μ : ℝ) (S : Finset P) (x : P) : Prop :=
  ∃ a ∈ convexHull ℝ (S : Set P), ∃ b ∈ convexHull ℝ (S : Set P),
    x = midpoint ℝ a b ∧ dist a b = μ * Metric.diam (S : Set P)

/-- A target function: the set of points seen, the robot's own position, and the target. -/
abbrev Protocol := Finset P → P → P

/-- A λ-contracting protocol for the viewing range `1` (Definition 2, p. 23:8) that keeps every edge
of `UBG_1`: `edge_both` if both robots move, `edge_one` if one of them is inactive (remark F1). -/
structure EdgeSafeContracting (μ : ℝ) (T : Protocol) : Prop where
  pos : 0 < μ
  le_one : μ ≤ 1
  centred : ∀ (S : Finset P) (p : P), p ∈ S → (∀ q ∈ S, dist p q ≤ 1) → Centred μ S (T S p)
  edge_both : ∀ (C : Finset P) (p q : P), p ∈ C → q ∈ C → dist p q ≤ 1 →
    dist (T (view 1 C p) p) (T (view 1 C q) q) ≤ 1
  edge_one : ∀ (C : Finset P) (p q : P), p ∈ C → q ∈ C → dist p q ≤ 1 →
    dist (T (view 1 C p) p) q ≤ 1

/-! ## Algorithm 3 -/

open scoped Classical in
/-- The protocol `T` scaled to the viewing range `r` (line 3 of Algorithm 3): the robot at `p`
shrinks its view about itself by the factor `r`, applies `T`, and scales the answer back. -/
def scaled (r : ℝ) (T : Protocol) : Protocol := fun S p =>
  homothety p r (T (S.image (homothety p r⁻¹)) p)

/-- The condition of line 2 of Algorithm 3: the robots within range `1` have pairwise distance at
most `τ/2`. -/
def Close (τ : ℝ) (S : Finset P) (p : P) : Prop :=
  ∀ a ∈ view 1 S p, ∀ b ∈ view 1 S p, dist a b ≤ τ / 2

open scoped Classical in
/-- Lines 2 to 6 of Algorithm 3: the target before the cut. -/
def rawTarget (τ : ℝ) (T : Protocol) : Protocol := fun S p =>
  if Close τ S p then scaled (1 + τ / 2) T (view (1 + τ / 2) S p) p else T (view 1 S p) p

/-- Lines 7 to 10 of Algorithm 3: the point at distance `δ` from `p` towards `x`, or `x` itself if it
is not farther than `δ`. -/
def cut (δ : ℝ) (p x : P) : P := if δ < dist p x then lineMap p x (δ / dist p x) else x

/-- **Algorithm 3** (p. 23:15), the target of `P_τ`. -/
def pTau (τ : ℝ) (T : Protocol) : Protocol := fun S p => cut (τ / 2) p (rawTarget τ T S p)

/-! ## The cut -/

theorem cut_eq {δ : ℝ} (hδ : 0 ≤ δ) (p x : P) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, cut δ p x = lineMap p x s ∧ s * dist p x ≤ δ ∧
      (s = 1 ∨ s * dist p x = δ) := by
  unfold cut
  split_ifs with h
  · have hd : 0 < dist p x := hδ.trans_lt h
    have he : δ / dist p x * dist p x = δ := div_mul_cancel₀ _ hd.ne'
    exact ⟨_, ⟨div_nonneg hδ hd.le, (div_le_one hd).2 h.le⟩, rfl, he.le, Or.inr he⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, (AffineMap.lineMap_apply_one p x).symm,
      by linarith, Or.inl rfl⟩

theorem dist_cut_le {δ : ℝ} (hδ : 0 ≤ δ) {p x z : P} {r : ℝ} (hp : dist p z ≤ r)
    (hx : dist x z ≤ r) : dist (cut δ p x) z ≤ r := by
  obtain ⟨s, hs, he, -⟩ := cut_eq hδ p x
  rw [he]
  exact (convex_closedBall z r).lineMap_mem (Metric.mem_closedBall.2 hp)
    (Metric.mem_closedBall.2 hx) hs

theorem dist_self_cut_le {δ : ℝ} (hδ : 0 ≤ δ) (p x : P) : dist p (cut δ p x) ≤ δ := by
  obtain ⟨s, hs, he, hle, -⟩ := cut_eq hδ p x
  rw [he, dist_eq_norm, AffineMap.lineMap_apply_module',
    show p - (s • (x - p) + p) = s • (p - x) by module, norm_smul, Real.norm_of_nonneg hs.1,
    ← dist_eq_norm]
  exact hle

/-- **No robot moves more than `τ/2`** (p. 23:15). -/
theorem dist_pTau_le {τ : ℝ} (hτ : 0 ≤ τ) (T : Protocol) (S : Finset P) (p : P) :
    dist p (pTau τ T S p) ≤ τ / 2 := dist_self_cut_le (by linarith) _ _

/-- Shrinking a segment towards `p` moves its midpoint towards `p` and scales its length. -/
theorem shrink_midpoint (p a b : P) (s : ℝ) :
    lineMap p (midpoint ℝ a b) s = midpoint ℝ (lineMap p a s) (lineMap p b s) := by
  simp only [← AffineMap.homothety_eq_lineMap]
  exact AffineMap.map_midpoint _ a b

theorem dist_shrink (p a b : P) {s : ℝ} (hs : 0 ≤ s) :
    dist (lineMap p a s : P) (lineMap p b s) = s * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
    show s • (a - p) + p - (s • (b - p) + p) = s • (a - b) by module, norm_smul,
    Real.norm_of_nonneg hs]

/-- A segment longer than asked for can be shortened, so "at least" is enough in Definition 1. -/
theorem centred_of_le {μ : ℝ} (hμ : 0 ≤ μ) {S : Finset P} {a b : P}
    (ha : a ∈ convexHull ℝ (S : Set P)) (hb : b ∈ convexHull ℝ (S : Set P))
    (h : μ * Metric.diam (S : Set P) ≤ dist a b) : Centred μ S (midpoint ℝ a b) := by
  have h0 : 0 ≤ μ * Metric.diam (S : Set P) := mul_nonneg hμ Metric.diam_nonneg
  rcases (dist_nonneg (x := a) (y := b)).eq_or_lt with hd | hd
  · exact ⟨a, ha, b, hb, rfl, by linarith⟩
  · have hm := (convex_convexHull ℝ (S : Set P)).midpoint_mem ha hb
    have hs : μ * Metric.diam (S : Set P) / dist a b ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h0 hd.le, (div_le_one hd).2 h⟩
    refine ⟨_, (convex_convexHull ℝ _).lineMap_mem hm ha hs, _,
      (convex_convexHull ℝ _).lineMap_mem hm hb hs, ?_, ?_⟩
    · rw [← shrink_midpoint, AffineMap.lineMap_same_apply]
    · rw [dist_shrink _ _ _ hs.1, div_mul_cancel₀ _ hd.ne']

theorem dist_le_diam_hull {S : Finset P} {x y : P} (hx : x ∈ convexHull ℝ (S : Set P))
    (hy : y ∈ convexHull ℝ (S : Set P)) : dist x y ≤ Metric.diam (S : Set P) := by
  rw [← convexHull_diam]
  exact Metric.dist_le_diam_of_mem (isBounded_convexHull.2 S.finite_toSet.isBounded) hx hy

theorem dist_le_diam {S : Finset P} {x y : P} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ Metric.diam (S : Set P) :=
  Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy

/-- The cut keeps a centred target centred, with a segment of length at least
`μ min(δ, diam S)`. -/
theorem cut_segment {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) {S : Finset P} {p x : P} (hp : p ∈ S)
    (hx : Centred μ S x) :
    ∃ a ∈ convexHull ℝ (S : Set P), ∃ b ∈ convexHull ℝ (S : Set P),
      cut δ p x = midpoint ℝ a b ∧ μ * min δ (Metric.diam (S : Set P)) ≤ dist a b := by
  obtain ⟨a, ha, b, hb, rfl, hab⟩ := hx
  have hconv := convex_convexHull ℝ (S : Set P)
  have hp' := subset_convexHull ℝ (S : Set P) hp
  obtain ⟨s, hs, he, -, hcase⟩ := cut_eq hδ p (midpoint ℝ a b)
  refine ⟨_, hconv.lineMap_mem hp' ha hs, _, hconv.lineMap_mem hp' hb hs,
    he.trans (shrink_midpoint p a b s), ?_⟩
  rw [dist_shrink _ _ _ hs.1, hab, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hμ
  rcases hcase with rfl | hcase
  · rw [one_mul]; exact min_le_right _ _
  · refine (min_le_left _ _).trans (hcase.symm.le.trans ?_)
    exact mul_le_mul_of_nonneg_left (dist_le_diam_hull hp' (hconv.midpoint_mem ha hb)) hs.1

/-! ## The scaled protocol -/

/-- The scaled protocol is λ-contracting for the viewing range `r`. -/
theorem scaled_centred {μ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) {r : ℝ} (hr : 0 < r)
    {S : Finset P} {p : P} (hp : p ∈ S) (hS : ∀ q ∈ S, dist p q ≤ r) :
    Centred μ S (scaled r T S p) := by
  classical
  set S' : Finset P := S.image (homothety p r⁻¹) with hS'
  have hback : ∀ q : P, homothety p r (homothety p r⁻¹ q) = q := by
    intro q
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  have hdist : ∀ x y : P, dist (homothety p r x) (homothety p r y) = r * dist x y := by
    intro x y
    rw [AffineMap.homothety_eq_lineMap, AffineMap.homothety_eq_lineMap, dist_shrink _ _ _ hr.le]
  have hfix : homothety p r⁻¹ p = p := AffineMap.homothety_apply_same p r⁻¹
  have hp' : p ∈ S' := Finset.mem_image.2 ⟨p, hp, hfix⟩
  have hview : ∀ q ∈ S', dist p q ≤ 1 := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    have h1 := hdist p (homothety p r⁻¹ z)
    rw [hback, AffineMap.homothety_apply_same] at h1
    have h2 := hS z hz
    rw [h1] at h2
    exact le_of_mul_le_mul_left (by linarith) hr
  have himg : (homothety p r : P → P) '' (S' : Set P) = (S : Set P) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      rw [hback]; exact hz
    · exact fun hz => ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz), hback z⟩
  have hhull : ∀ x ∈ convexHull ℝ (S' : Set P),
      homothety p r x ∈ convexHull ℝ (S : Set P) := by
    intro x hx
    rw [← himg, ← AffineMap.image_convexHull]
    exact Set.mem_image_of_mem _ hx
  have hdiam : Metric.diam (S : Set P) ≤ r * Metric.diam (S' : Set P) := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hr.le Metric.diam_nonneg) fun x hx y hy => ?_
    rw [← hback x, ← hback y, hdist]
    exact mul_le_mul_of_nonneg_left (dist_le_diam (Finset.mem_image_of_mem _ hx)
      (Finset.mem_image_of_mem _ hy)) hr.le
  obtain ⟨a, ha, b, hb, hx, hab⟩ := hT.centred S' p hp' hview
  have hmid : scaled r T S p = midpoint ℝ (homothety p r a) (homothety p r b) := by
    rw [← AffineMap.map_midpoint, ← hx]
    simp only [scaled, hS']
  rw [hmid]
  refine centred_of_le hT.pos.le (hhull a ha) (hhull b hb) ?_
  rw [hdist, hab, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hdiam hT.pos.le

/-! ## Lemma 35 -/

/-- **Lemma 35** (p. 23:40): a robot at `p` computes, from its own view of range `1 + τ`, the target
in `P_τ` of every robot `q` within distance `τ`. -/
theorem pTau_view {τ : ℝ} (hτ1 : τ ≤ 1) (T : Protocol) {C : Finset P} {p q : P}
    (hp : p ∈ C) (hq : q ∈ C) (h : dist p q ≤ τ) :
    pTau τ T (view (1 + τ) C p) q = pTau τ T C q := by
  have h1 : view 1 (view (1 + τ) C p) q = view 1 C q := view_view (by linarith) C
  have hc : Close τ (view (1 + τ) C p) q ↔ Close τ C q := by unfold Close; rw [h1]
  have hraw : rawTarget τ T (view (1 + τ) C p) q = rawTarget τ T C q := by
    unfold rawTarget
    by_cases hC : Close τ C q
    · have h2 : dist p q ≤ τ / 2 :=
        hC p (mem_view.2 ⟨hp, by rw [dist_comm]; linarith⟩) q (self_mem_view zero_le_one hq)
      rw [ite_eq_left hC, ite_eq_left (hc.2 hC), view_view (by linarith) C]
    · rw [ite_eq_right hC, ite_eq_right (fun h' => hC (hc.1 h')), h1]
  unfold pTau
  rw [hraw]

/-- The target of a robot in `P_τ` depends only on its own view of range `1 + τ`. -/
theorem pTau_own_view {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (T : Protocol) {C : Finset P} {p : P}
    (hp : p ∈ C) : pTau τ T (view (1 + τ) C p) p = pTau τ T C p :=
  pTau_view hτ1 T hp hp (by rwa [dist_self])

/-! ## Lemma 33 -/

theorem Close.dist_le {τ : ℝ} {C : Finset P} {p q : P} (h : Close τ C p) (hp : p ∈ C) (hq : q ∈ C)
    (hpq : dist p q ≤ 1) : dist p q ≤ τ / 2 :=
  h p (self_mem_view zero_le_one hp) q (mem_view.2 ⟨hq, hpq⟩)

/-- **Lemma 33 for one edge, one end inactive**: the target of `p` in `P_τ` is within `1` of `q`. -/
theorem pTau_edge_one {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 2 / 3) {C : Finset P} {p q : P} (hp : p ∈ C) (hq : q ∈ C) (hpq : dist p q ≤ 1) :
    dist (pTau τ T C p) q ≤ 1 := by
  by_cases hc : Close τ C p
  · have h1 := hc.dist_le hp hq hpq
    have h2 := dist_pTau_le hτ T C p
    rw [dist_comm] at h2
    linarith [dist_triangle (pTau τ T C p) p q]
  · refine dist_cut_le (by linarith) hpq ?_
    rw [rawTarget, ite_eq_right hc]
    exact hT.edge_one C p q hp hq hpq

/-- **Lemma 33 for one edge, both ends active** (pp. 23:39-40): the targets in `P_τ` of two robots
within distance `1` are within distance `1`. -/
theorem pTau_edge_both {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 2 / 3) {C : Finset P} {p q : P} (hp : p ∈ C) (hq : q ∈ C) (hpq : dist p q ≤ 1) :
    dist (pTau τ T C p) (pTau τ T C q) ≤ 1 := by
  have hqp : dist q p ≤ 1 := by rwa [dist_comm]
  by_cases hc : dist p q ≤ τ / 2
  · have h1 := dist_pTau_le hτ T C p
    have h2 := dist_pTau_le hτ T C q
    rw [dist_comm] at h1
    linarith [dist_triangle4 (pTau τ T C p) p q (pTau τ T C q)]
  · have hcp : ¬ Close τ C p := fun h => hc (h.dist_le hp hq hpq)
    have hcq : ¬ Close τ C q := fun h => hc (by rw [dist_comm]; exact h.dist_le hq hp hqp)
    refine dist_cut_le (by linarith) ?_ ?_
    · rw [dist_comm]
      exact pTau_edge_one hT hτ hτ1 hq hp hqp
    · rw [rawTarget, ite_eq_right hcp, dist_comm]
      refine dist_cut_le (by linarith) ?_ ?_
      · rw [dist_comm]
        exact hT.edge_one C p q hp hq hpq
      · rw [rawTarget, ite_eq_right hcq]
        exact hT.edge_both C q p hq hp hqp

theorem mem_plainSnapshot {n : ℕ} (c : Config n) (i : Fin n) : c i ∈ plainSnapshot c := by
  simp [plainSnapshot]

/-- **Lemma 33** (pp. 23:39-40), with inactive robots: if every robot stays or moves to its target
in `P_τ`, then the connected graph `UBG_1` stays connected, and keeps all its edges. -/
theorem pTau_connected {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 2 / 3) {n : ℕ} {c c' : Config n}
    (hstep : ∀ i, c' i = c i ∨ c' i = pTau τ T (plainSnapshot c) (c i))
    (hc : (SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ 1).Connected) :
    (SimpleGraph.fromRel fun i j => dist (c' i) (c' j) ≤ 1).Connected := by
  refine hc.mono fun i j hij => ?_
  rw [SimpleGraph.fromRel_adj] at hij ⊢
  refine ⟨hij.1, Or.inl ?_⟩
  have hd : dist (c i) (c j) ≤ 1 := hij.2.elim id fun h => by rwa [dist_comm]
  have hi := mem_plainSnapshot c i
  have hj := mem_plainSnapshot c j
  rcases hstep i with h1 | h1 <;> rcases hstep j with h2 | h2 <;> rw [h1, h2]
  · exact hd
  · rw [dist_comm]
    exact pTau_edge_one hT hτ hτ1 hj hi (by rwa [dist_comm])
  · exact pTau_edge_one hT hτ hτ1 hi hj hd
  · exact pTau_edge_both hT hτ hτ1 hi hj hd

/-! ## Lemma 34 -/

/-- The part of Lemma 19 (p. 23:16) used here: if the robots within `1 + σ` of a robot are within `σ`
of it, then it sees the whole team. -/
theorem view_eq_of_near {n : ℕ} {c : Config n}
    (hc : (SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ 1).Connected) {σ : ℝ} (hσ : 0 ≤ σ)
    (i : Fin n) (h : ∀ q ∈ view (1 + σ) (plainSnapshot c) (c i), dist (c i) q ≤ σ) :
    view (1 + σ) (plainSnapshot c) (c i) = plainSnapshot c := by
  have hall : ∀ j, dist (c i) (c j) ≤ 1 + σ := by
    intro j
    have hr := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hc.preconnected i j)
    induction hr with
    | refl => rw [dist_self]; linarith
    | @tail b d _ hbd ih =>
        have h1 := h (c b) (mem_view.2 ⟨mem_plainSnapshot c b, ih⟩)
        rw [SimpleGraph.fromRel_adj] at hbd
        have h2 : dist (c b) (c d) ≤ 1 := hbd.2.elim id fun h => by rwa [dist_comm]
        linarith [dist_triangle (c i) (c b) (c d)]
  ext q
  refine ⟨fun hq => (mem_view.1 hq).1, fun hq => mem_view.2 ⟨hq, ?_⟩⟩
  obtain ⟨j, -, rfl⟩ : ∃ j, j ∈ Finset.univ ∧ c j = q := by
    classical simpa [plainSnapshot] using hq
  exact hall j

/-- The target before the cut is λ-centred in the part `S'` of the view that `P_τ` uses, and `S'` has
diameter above `τ/2` or is the view of range `1 + τ/2`. -/
theorem rawTarget_centred {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    {C : Finset P} {p : P} (hp : p ∈ C) :
    ∃ S' ⊆ view (1 + τ) C p, p ∈ S' ∧ Centred μ S' (rawTarget τ T C p) ∧
      (τ / 2 < Metric.diam (S' : Set P) ∨ S' = view (1 + τ / 2) C p) := by
  unfold rawTarget
  split_ifs with hc
  · have hp' : p ∈ view (1 + τ / 2) C p := self_mem_view (by linarith) hp
    exact ⟨_, view_mono (by linarith) C p, hp',
      scaled_centred hT (by linarith) hp' fun q hq => (mem_view.1 hq).2, Or.inr rfl⟩
  · have hp' : p ∈ view 1 C p := self_mem_view zero_le_one hp
    refine ⟨_, view_mono (by linarith) C p, hp',
      hT.centred _ p hp' fun q hq => (mem_view.1 hq).2, Or.inl ?_⟩
    unfold Close at hc
    push Not at hc
    obtain ⟨a, ha, b, hb, hab⟩ := hc
    exact hab.trans_le (dist_le_diam ha hb)

/-- The target in `P_τ` lies in the convex hull of the robot's view. -/
theorem pTau_mem_hull {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    {C : Finset P} {p : P} (hp : p ∈ C) :
    pTau τ T C p ∈ convexHull ℝ (view (1 + τ) C p : Set P) := by
  obtain ⟨S', hsub, hpS, hcen, -⟩ := rawTarget_centred hT hτ hp
  obtain ⟨a, ha, b, hb, he, -⟩ := cut_segment hT.pos.le (by linarith : 0 ≤ τ / 2) hpS hcen
  have hmono := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hsub)
  unfold pTau
  rw [he]
  exact (convex_convexHull ℝ _).midpoint_mem (hmono ha) (hmono hb)

/-- **The segment of Lemma 34**: in a connected team, the target in `P_τ` is the midpoint of a
segment in the hull of the robot's view, of length at least `λ` times the smaller of `τ/2` and the
diameter of the team. -/
theorem pTau_segment {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    {n : ℕ} {c : Config n}
    (hc : (SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ 1).Connected) (i : Fin n) :
    ∃ a ∈ convexHull ℝ (view (1 + τ) (plainSnapshot c) (c i) : Set P),
      ∃ b ∈ convexHull ℝ (view (1 + τ) (plainSnapshot c) (c i) : Set P),
        pTau τ T (plainSnapshot c) (c i) = midpoint ℝ a b ∧
          μ * min (τ / 2) (Metric.diam (plainSnapshot c : Set P)) ≤ dist a b := by
  obtain ⟨S', hsub, hpS, hcen, hcase⟩ := rawTarget_centred hT hτ (mem_plainSnapshot c i)
  obtain ⟨a, ha, b, hb, he, hlen⟩ :=
    cut_segment hT.pos.le (by linarith : 0 ≤ τ / 2) hpS hcen
  have hmono := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hsub)
  refine ⟨a, hmono ha, b, hmono hb, he, le_trans ?_ hlen⟩
  refine mul_le_mul_of_nonneg_left (le_min (min_le_left _ _) ?_) hT.pos.le
  by_cases hbig : τ / 2 < Metric.diam (S' : Set P)
  · exact (min_le_left _ _).trans hbig.le
  · have hS' := hcase.resolve_left hbig
    have hall := view_eq_of_near hc (by linarith : 0 ≤ τ / 2) i fun q hq =>
      (dist_le_diam hpS (hS' ▸ hq)).trans (not_lt.1 hbig)
    rw [hS', hall]
    exact min_le_right _ _

/-- **Lemma 34** (p. 23:40): in a connected team, `P_τ` is `λ'`-contracting for the viewing range
`1 + τ`, with `λ' = λ τ / (4 (1 + τ))`. -/
theorem pTau_centred {μ τ : ℝ} {T : Protocol} (hT : EdgeSafeContracting μ T) (hτ : 0 ≤ τ)
    {n : ℕ} {c : Config n}
    (hc : (SimpleGraph.fromRel fun i j => dist (c i) (c j) ≤ 1).Connected) (i : Fin n) :
    Centred (μ * (τ / (4 * (1 + τ)))) (view (1 + τ) (plainSnapshot c) (c i))
      (pTau τ T (plainSnapshot c) (c i)) := by
  obtain ⟨a, ha, b, hb, he, hlen⟩ := pTau_segment hT hτ hc i
  have h4 : 0 < 4 * (1 + τ) := by linarith
  have hk : 0 ≤ τ / (4 * (1 + τ)) := div_nonneg hτ h4.le
  rw [he]
  refine centred_of_le (mul_nonneg hT.pos.le hk) ha hb (le_trans ?_ hlen)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hT.pos.le
  · have hD : Metric.diam (view (1 + τ) (plainSnapshot c) (c i) : Set P) ≤ 2 * (1 + τ) := by
      refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      have h1 := (mem_view.1 (Finset.mem_coe.1 hx)).2
      have h2 := (mem_view.1 (Finset.mem_coe.1 hy)).2
      rw [dist_comm] at h1
      linarith [dist_triangle x (c i) y]
    refine (mul_le_mul_of_nonneg_left hD hk).trans (le_of_eq ?_)
    field_simp
    ring
  · have hD : Metric.diam (view (1 + τ) (plainSnapshot c) (c i) : Set P) ≤
        Metric.diam (plainSnapshot c : Set P) :=
      Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
        (plainSnapshot c).finite_toSet.isBounded
    have hk1 : τ / (4 * (1 + τ)) ≤ 1 := (div_le_one h4).2 (by linarith)
    exact (mul_le_of_le_one_left Metric.diam_nonneg hk1).trans hD

/-! ## Invariance -/

section Invariance

open scoped Classical

theorem view_map (e : P →ᵃⁱ[ℝ] P) (r : ℝ) (S : Finset P) (p : P) :
    view r (S.image e) (e p) = (view r S p).image e := by
  ext x
  simp only [mem_view, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    exact ⟨y, ⟨hy, by rwa [e.dist_map] at h⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rwa [e.dist_map]⟩

theorem lineMap_map (e : P →ᵃⁱ[ℝ] P) (p x : P) (s : ℝ) :
    lineMap (e p) (e x) s = e (lineMap p x s) :=
  (AffineMap.apply_lineMap e.toAffineMap p x s).symm

theorem scaled_map (e : P →ᵃⁱ[ℝ] P) {T : Protocol}
    (hT : ∀ S p, p ∈ S → T (S.image e) (e p) = e (T S p)) (r : ℝ) {S : Finset P} {p : P}
    (hp : p ∈ S) : scaled r T (S.image e) (e p) = e (scaled r T S p) := by
  have himg : (S.image e).image (homothety (e p) r⁻¹) = (S.image (homothety p r⁻¹)).image e := by
    rw [Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun x _ => ?_
    simp only [Function.comp_apply, AffineMap.homothety_eq_lineMap]
    exact lineMap_map e p x r⁻¹
  have hp' : p ∈ S.image (homothety p r⁻¹) :=
    Finset.mem_image.2 ⟨p, hp, AffineMap.homothety_apply_same p r⁻¹⟩
  unfold scaled
  rw [himg, hT _ p hp', AffineMap.homothety_eq_lineMap, AffineMap.homothety_eq_lineMap]
  exact lineMap_map e p _ r

/-- **Invariance** (p. 23:8): if the target of `P` commutes with an isometry of the plane (a change
of a robot's frame: rotation, reflection, translation), so does the target of `P_τ`. -/
theorem pTau_map (e : P →ᵃⁱ[ℝ] P) {T : Protocol}
    (hT : ∀ S p, p ∈ S → T (S.image e) (e p) = e (T S p)) {τ : ℝ} (hτ : 0 ≤ τ) {S : Finset P}
    {p : P} (hp : p ∈ S) : pTau τ T (S.image e) (e p) = e (pTau τ T S p) := by
  have hc : Close τ (S.image e) (e p) ↔ Close τ S p := by
    unfold Close
    rw [view_map]
    simp only [Finset.forall_mem_image, e.dist_map]
  have hraw : rawTarget τ T (S.image e) (e p) = e (rawTarget τ T S p) := by
    unfold rawTarget
    by_cases h : Close τ S p
    · rw [ite_eq_left h, ite_eq_left (hc.2 h), view_map]
      exact scaled_map e hT _ (self_mem_view (by linarith) hp)
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.1 h')), view_map]
      exact hT _ p (self_mem_view zero_le_one hp)
  unfold pTau cut
  rw [hraw, e.dist_map]
  split_ifs
  · exact lineMap_map e p _ _
  · rfl

end Invariance

end

end MobilityMatters.Survey.NearGathering.Contracting.PTau
